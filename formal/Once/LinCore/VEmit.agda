-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VEmit — plan 0.159 R2/R4 (D524), EXPERIMENTAL: `VCode ℕ` on
-- the flat ISA as it is, every name in a frame slot of its own (the
-- allocator's fallback, D524 (3)). OUTSIDE THE PROOF (`--vcode`, as
-- `--unchecked`): it is here to run the register lowering's first stage on
-- the corpus and the benchmarks before its proof; R3/R4 replace it.
--
-- A function's frame: the buffer (slots 0…: a sigop's argument and answer,
-- a call's arguments and results, a jump's parallel move), the area save
-- slot, then a slot per name. A call passes, in `Input1`, the caller's
-- buffer, which holds the arguments and receives the results; a jump moves
-- its arguments through the buffer (a parallel move).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_)
open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (LabelId; mkLabelId; EntryId; e-fn; e-thunk)
import Once.Spec.Type as ST
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.CCC.Machine.SMCore
  using ( AbstractInstr; AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; c-entry; c-ret; c-call-fn
        ; c-start; c-leave; load-from-slot; store-at-slot; lea-slot; restore-input; mov-to-input; mov-to-output; load-at; store-at
        ; addr-at; instr-alloc-heap; instr-free-heap; instr-load-tag-lit; instr-load-code-addr; instr-save-closure-reg
        ; instr-call-closure; instr-sigop; instr-reg-op; out-nz; start-stack-words )
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.VEmit (fmt : TargetNum) where

open import Once.LinCore.Core fmt using (Sig; module Sig)
open import Once.LinCore.VCode fmt
open import Once.LinCore.VAlloc fmt using (allocF)

module Emit (ldConst : ∀ {b} → Lit b → AbstractInstr) where

  -- what a base's words are to a sigop (`VCode.Step.kind`)
  data Kind : Set where
    k-reg k-mem k-none : Kind

  kind : ∀ {A} → ST.Base ST.∅ₖ A → Kind
  kind (ST.b-var {i = ()} _)
  kind ST.b-Unit    = k-none
  kind ST.b-Void    = k-none
  kind ST.b-Int     = k-reg
  kind ST.b-Float   = k-reg
  kind (ST.b-* _ _) = k-mem
  kind (ST.b-+ _ _) = k-mem

  ----------------------------------------------------------------------
  -- the frame: the buffer's size, then the save slot, then the names
  ----------------------------------------------------------------------

  maxN : List ℕ → ℕ
  maxN []       = 0
  maxN (n ∷ ns) = suc n ⊔ maxN ns

  -- the names an instruction mentions; the buffer it needs
  namesI : VIns ℕ → List ℕ
  namesI (vmov d s)         = d ∷ s ∷ []
  namesI (vld d p k)        = d ∷ p ∷ []
  namesI (vst p k s)        = p ∷ s ∷ []
  namesI (vaddr d p k)      = d ∷ p ∷ []
  namesI (valloc d k)       = d ∷ []
  namesI (vfree p k)        = p ∷ []
  namesI (vlit d v)         = d ∷ []
  namesI (vtag d t)         = d ∷ []
  namesI (vcode d ℓ)        = d ∷ []
  namesI (vop s as rs)      = as ++ rs
  namesI (vnz d s)          = d ∷ s ∷ []
  namesI (vcall f as rs)    = as ++ rs
  namesI (vcallc c w as rs) = c ∷ as ++ rs

  bufI : VIns ℕ → ℕ
  bufI (vop s as rs)      = length as + length rs
  bufI (vcall f as rs)    = length as ⊔ length rs
  bufI (vcallc c w as rs) = length as ⊔ length rs
  {-# CATCHALL #-}
  bufI i                  = 0

  -- over a code: the largest name plus one, the buffer
  sizeC : VCode ℕ → ℕ × ℕ
  sizeC (i ⨾ c)              = let r = sizeC c in maxN (namesI i) ⊔ proj₁ r , bufI i ⊔ proj₂ r
  sizeC (jmp l as)           = maxN as , length as
  sizeC (brt t l₀ a₀ l₁ a₁)  = maxN (t ∷ a₀ ++ a₁) , length a₀ ⊔ length a₁
  sizeC (ret xs)             = maxN xs , length xs
  sizeC leave                = 0 , 0

  sizeF : VFun ℕ → ℕ × ℕ
  sizeF f = go (VFun.blocks f) (let r = sizeC (VFun.entry f) in maxN (VFun.params f) ⊔ proj₁ r , length (VFun.params f) ⊔ proj₂ r)
    where
      go : List (VBlock ℕ) → ℕ × ℕ → ℕ × ℕ
      go []       acc = acc
      go (b ∷ bs) acc = let r = sizeC (VBlock.body b) in go bs (maxN (VBlock.params b) ⊔ proj₁ r ⊔ proj₁ acc , length (VBlock.params b) ⊔ proj₂ r ⊔ proj₂ acc)

  ----------------------------------------------------------------------
  -- ★ the code, in a function's frame `B` (the buffer's size; the save slot `B`, name `n` at `suc B + n`)
  ----------------------------------------------------------------------

  module InFun (owner : CanonicalName) (B : ℕ) (fb : ℕ) (col : ℕ → ℕ) where
    -- a name's slot: its location number's (`VAlloc.allocF`), past the buffer and the save slot
    sl : ℕ → ℕ
    sl n = suc (B + col n)

    -- a block's label, a branch stub's
    lab : ℕ → LabelId
    lab l = mkLabelId owner [] (suc l)

    -- names into the buffer from slot `k`; the buffer into names
    toBuf : ℕ → List ℕ → AbstractTrace
    toBuf k []       = []
    toBuf k (n ∷ ns) = load-from-slot (sl n) ∷ store-at-slot k ∷ toBuf (suc k) ns

    fromBuf : ℕ → List ℕ → AbstractTrace
    fromBuf k []       = []
    fromBuf k (n ∷ ns) = load-from-slot k ∷ store-at-slot (sl n) ∷ fromBuf (suc k) ns

    -- the argument/parameter pairs whose slots differ
    differ : List ℕ → List ℕ → List ℕ × List ℕ
    differ (a ∷ as) (p ∷ ps) = let r = differ as ps in if sl a ≡ᵇ sl p then r else (a ∷ proj₁ r , p ∷ proj₂ r)
    differ []       ps       = [] , []
    differ (a ∷ as) []       = [] , []

    -- a jump: its arguments onto the target's parameters, through the buffer
    jumpTo : (ℕ → List ℕ) → ℕ → List ℕ → AbstractTrace
    -- (only the pairs whose slots differ: a coalesced move costs nothing)
    jumpTo ps l as = let d = differ as (ps l) in toBuf 0 (proj₁ d) ++ fromBuf 0 (proj₂ d) ++ instr-ctrl (c-jmp (lab l)) ∷ []

    -- the sigop's code (`VCode.Step.opRun`)
    argC : Kind → List ℕ → AbstractTrace
    argC k-reg  (a ∷ _) = restore-input (sl a) ∷ []
    argC k-reg  []      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-mem  as      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-none as      = lea-slot 0 ∷ mov-to-input ∷ []

    ansC : Kind → ℕ → AbstractTrace
    ansC k-mem  a = lea-slot a ∷ []
    ansC k-reg  a = []
    ansC k-none a = []

    outC : Kind → ℕ → List ℕ → AbstractTrace
    outC k-reg  a (r ∷ _) = store-at-slot (sl r) ∷ []
    outC k-reg  a []      = []
    outC k-mem  a rs      = fromBuf a rs
    outC k-none a rs      = []

    -- a call through `Input1`: the buffer
    callArea : List ℕ → AbstractTrace
    callArea as = toBuf 0 as ++ lea-slot 0 ∷ mov-to-input ∷ []

    insC : VIns ℕ → AbstractTrace
    insC (vmov d s)     = if sl s ≡ᵇ sl d then [] else load-from-slot (sl s) ∷ store-at-slot (sl d) ∷ []
    insC (vld d p k)    = restore-input (sl p) ∷ load-at k ∷ store-at-slot (sl d) ∷ []
    insC (vst p k s)    = restore-input (sl p) ∷ load-from-slot (sl s) ∷ store-at k ∷ []
    insC (vaddr d p k)  = restore-input (sl p) ∷ addr-at k ∷ store-at-slot (sl d) ∷ []
    insC (valloc d k)   = instr-alloc-heap k ∷ store-at-slot (sl d) ∷ []
    insC (vfree p k)    = restore-input (sl p) ∷ instr-free-heap k ∷ []
    insC (vlit d v)     = ldConst v ∷ store-at-slot (sl d) ∷ []
    insC (vtag d t)     = instr-load-tag-lit t ∷ store-at-slot (sl d) ∷ []
    insC (vcode d ℓ)    = instr-load-code-addr ℓ ∷ store-at-slot (sl d) ∷ []
    insC (vop s as rs)  =
      let kA = kind (SigOpInfo.baseA (Sig.info s)) ; kB = kind (SigOpInfo.conB (Sig.info s)) ; a = length as
      in toBuf 0 as ++ argC kA as ++ ansC kB a ++ instr-sigop (Sig.info s) ∷ outC kB a rs
    insC (vnz d s)      = load-from-slot (sl s) ∷ instr-reg-op out-nz ∷ store-at-slot (sl d) ∷ []
    insC (vcall f as rs) = callArea as ++ instr-ctrl (c-call-fn f) ∷ fromBuf 0 rs
    -- (the closure register the address of the code word before it: the call goes through `+1`)
    insC (vcallc c w as rs) =
      restore-input (sl c) ∷ addr-at (w ∸ 1) ∷ mov-to-input ∷ instr-save-closure-reg
      ∷ callArea as ++ instr-call-closure ∷ fromBuf 0 rs

    -- ★ a code; `ps` the blocks' parameters, `m` the next stub label (past the blocks')
    codeC : (ℕ → List ℕ) → ℕ → VCode ℕ → AbstractTrace × ℕ
    codeC ps m (i ⨾ c) = let r = codeC ps m c in insC i ++ proj₁ r , proj₂ r
    codeC ps m (jmp l as) = jumpTo ps l as , m
    codeC ps m (brt t l₀ a₀ l₁ a₁) =
      lea-slot (sl t) ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero (lab m))
      ∷ jumpTo ps l₁ a₁ ++ instr-ctrl (c-label (lab m)) ∷ jumpTo ps l₀ a₀ , suc m
    -- the results through the saved area, then the return
    codeC ps m (ret xs) = restore-input B ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ [] , m
      where
        retOut : ℕ → List ℕ → AbstractTrace
        retOut k []       = []
        retOut k (n ∷ ns) = load-from-slot (sl n) ∷ store-at k ∷ retOut (suc k) ns
    codeC ps m leave = instr-ctrl c-leave ∷ [] , m

    -- the parameters of block `l`
    paramsAt : List (VBlock ℕ) → ℕ → List ℕ
    paramsAt []       l       = []
    paramsAt (b ∷ bs) zero    = VBlock.params b
    paramsAt (b ∷ bs) (suc l) = paramsAt bs l

    -- ★ a function's body: its entry code, then each block under its label
    bodyC : VFun ℕ → AbstractTrace
    bodyC f = proj₁ e ++ go 0 (proj₂ e) bs
      where
        bs = VFun.blocks f
        ps = paramsAt bs
        e  = codeC ps (length bs) (VFun.entry f)
        go : ℕ → ℕ → List (VBlock ℕ) → AbstractTrace
        go l m []        = []
        go l m (b ∷ bs′) = let r = codeC ps m (VBlock.body b) in instr-ctrl (c-label (lab l)) ∷ proj₁ r ++ go (suc l) (proj₂ r) bs′

    -- the parameters copied in from the area (`Input1`)
    paramsIn : ℕ → List ℕ → AbstractTrace
    paramsIn k []       = []
    paramsIn k (n ∷ ns) = load-at k ∷ store-at-slot (sl n) ∷ paramsIn (suc k) ns

  -- an entry's owner, for its labels
  ownerOf : EntryId → CanonicalName
  ownerOf (e-fn f)    = f
  ownerOf (e-thunk ℓ) = LabelId.owner ℓ

  bufOf frOf : VFun ℕ → ℕ
  bufOf f = 1 ⊔ proj₂ (sizeF f)
  frOf f  = suc (bufOf f) + proj₂ (allocF f)

  colOf : VFun ℕ → ℕ → ℕ
  colOf f = proj₁ (allocF f)

  -- ★ a function: its entry (the area saved, the parameters copied in), its code
  funC : VFun ℕ → AbstractTrace
  funC f =
    instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ mov-to-output ∷ store-at-slot (bufOf f)
    ∷ InFun.paramsIn (ownerOf (VFun.name f)) (bufOf f) (frOf f) (colOf f) 0 (VFun.params f)
    ++ InFun.bodyC (ownerOf (VFun.name f)) (bufOf f) (frOf f) (colOf f) f

  funsC : List (VFun ℕ) → AbstractTrace
  funsC []       = []
  funsC (f ∷ fs) = funC f ++ funsC fs

  -- ★ the program: main from the start, then every function
  progC : VFun ℕ → List (VFun ℕ) → AbstractTrace
  progC mainF fs =
    instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ InFun.bodyC (ownerOf (VFun.name mainF)) (bufOf mainF) (frOf mainF) (colOf mainF) mainF
    ++ funsC fs
