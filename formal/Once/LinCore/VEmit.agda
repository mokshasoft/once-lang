-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VEmit — plan 0.159 R2/R4 (D524, D537), EXPERIMENTAL: `VCode ℕ`
-- on the flat ISA, each name at its colour's location (`VCheck.allocV k`: the allocator's, checked): a
-- colour `< k` the register `Gp` of it (the arch's `arch-gp`; a name live
-- across a call never has one), the others a frame slot each. OUTSIDE THE
-- PROOF (`--vcode`, as `--unchecked`): it runs the register lowering on the
-- corpus and the benchmarks before its proof (`LayerSim.EmitSim`, R4).
--
-- A function's frame: the buffer (slots 0…: a sigop's argument and answer,
-- a call's arguments and results, a jump's parallel move), the area save
-- slot, then a slot per colour. A call passes, in `Input1`, the caller's
-- buffer, which holds the arguments and receives the results; a jump moves
-- its arguments through the buffer (a parallel move).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_; _<ᵇ_)
open import Data.Bool using (Bool; if_then_else_; _∧_)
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
        ; instr-call-closure; instr-sigop; instr-reg-op; out-nz; start-stack-words
        ; AbstractReg; Gp; Input1; Output; Src; s-reg; s-word; s-addr-at; s-tag; s-code; p-slot; p-at; instr-load; instr-store )
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.VEmit (fmt : TargetNum) where

open import Once.LinCore.Core fmt using (Sig; module Sig)
open import Once.LinCore.VCode fmt
open import Once.LinCore.VCheck fmt using (allocV)

-- `k`: the target's registers (`Target.Arch.arch-gp`; D537: colours `< k` in `Gp`, 0 every name in a slot)
-- ★ D552: a function's block and stub labels, unique in the image: a function `f`'s under `f`, a thunk
-- `ℓ`'s under `ℓ`'s own path and index (a trampoline shares its block's owner name: `Lower.tl`)
labOf : EntryId → ℕ → LabelId
labOf (e-fn f)    l = mkLabelId f [] (suc l)
labOf (e-thunk ℓ) l = mkLabelId (LabelId.owner ℓ) (LabelId.path ℓ ++ LabelId.idx ℓ ∷ []) (suc l)

module Emit (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) where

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

  -- over the blocks, from the entry's
  sizeBs : List (VBlock ℕ) → ℕ × ℕ → ℕ × ℕ
  sizeBs []       acc = acc
  sizeBs (b ∷ bs) acc = let r = sizeC (VBlock.body b) in sizeBs bs (maxN (VBlock.params b) ⊔ proj₁ r ⊔ proj₁ acc , length (VBlock.params b) ⊔ proj₂ r ⊔ proj₂ acc)

  sizeF : VFun ℕ → ℕ × ℕ
  sizeF f = sizeBs (VFun.blocks f) (let r = sizeC (VFun.entry f) in maxN (VFun.params f) ⊔ proj₁ r , length (VFun.params f) ⊔ proj₂ r)

  ----------------------------------------------------------------------
  -- ★ the code, in a function's frame `B` (the buffer's size; the save slot `B`, name `n` at `suc B + n`)
  ----------------------------------------------------------------------

  module InFun (owner : EntryId) (B : ℕ) (fb : ℕ) (col : ℕ → ℕ) where
    -- a name's slot: its location number's (`VCheck.allocV`), past the buffer and the save slot
    sl : ℕ → ℕ
    sl n = suc (B + col n)

    -- ★ D537: a colour `< k` is a register, `Gp` of it
    inReg : ℕ → Bool
    inReg n = col n <ᵇ k

    gp : ℕ → AbstractReg
    gp n = Gp (col n)

    -- a name's location, as a number (registers first, then slots): equal iff the same location
    locN : ℕ → ℕ
    locN n = if inReg n then col n else k + sl n

    -- a name's word into a role register; a role register's word into a name
    get : AbstractReg → ℕ → AbstractInstr
    get r n = if inReg n then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r

    put : ℕ → AbstractTrace
    put n = if inReg n then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ []

    -- a source's word into a name (into its register directly)
    into : ℕ → Src → AbstractTrace
    into n s = if inReg n then instr-load s (gp n) ∷ [] else instr-load s Output ∷ store-at-slot (sl n) ∷ []

    -- a name's word into a slot; a slot's word into a name
    toSlot : ℕ → ℕ → AbstractTrace
    toSlot n j = if inReg n then instr-store (gp n) (p-slot j) ∷ [] else load-from-slot (sl n) ∷ store-at-slot j ∷ []

    fromSlot : ℕ → ℕ → AbstractTrace
    fromSlot j n = into n (s-word (p-slot j))

    -- a name's word, as a pointer base: its register, or `Input1` loaded from its slot
    base : ℕ → AbstractTrace × AbstractReg
    base n = if inReg n then [] , gp n else restore-input (sl n) ∷ [] , Input1

    -- a block's label, a branch stub's
    lab : ℕ → LabelId
    lab l = labOf owner l

    -- names into the buffer from slot `k`; the buffer into names
    toBuf : ℕ → List ℕ → AbstractTrace
    toBuf j []       = []
    toBuf j (n ∷ ns) = toSlot n j ++ toBuf (suc j) ns

    fromBuf : ℕ → List ℕ → AbstractTrace
    fromBuf j []       = []
    fromBuf j (n ∷ ns) = fromSlot j n ++ fromBuf (suc j) ns

    -- the argument/parameter pairs whose locations differ
    differ : List ℕ → List ℕ → List ℕ × List ℕ
    differ (a ∷ as) (p ∷ ps) = let r = differ as ps in if locN a ≡ᵇ locN p then r else (a ∷ proj₁ r , p ∷ proj₂ r)
    differ []       ps       = [] , []
    differ (a ∷ as) []       = [] , []

    -- a jump: its arguments onto the target's parameters, through the buffer
    jumpTo : (ℕ → List ℕ) → ℕ → List ℕ → AbstractTrace
    -- (only the pairs whose slots differ: a coalesced move costs nothing)
    jumpTo ps l as = let d = differ as (ps l) in toBuf 0 (proj₁ d) ++ fromBuf 0 (proj₂ d) ++ instr-ctrl (c-jmp (lab l)) ∷ []

    -- the sigop's code (`VCode.Step.opRun`)
    argC : Kind → List ℕ → AbstractTrace
    argC k-reg  (a ∷ _) = get Input1 a ∷ []
    argC k-reg  []      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-mem  as      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-none as      = lea-slot 0 ∷ mov-to-input ∷ []

    ansC : Kind → ℕ → AbstractTrace
    ansC k-mem  a = lea-slot a ∷ []
    ansC k-reg  a = []
    ansC k-none a = []

    outC : Kind → ℕ → List ℕ → AbstractTrace
    outC k-reg  a (r ∷ _) = put r
    outC k-reg  a []      = []
    outC k-mem  a rs      = fromBuf a rs
    outC k-none a rs      = []

    -- a call through `Input1`: the buffer
    callArea : List ℕ → AbstractTrace
    callArea as = toBuf 0 as ++ lea-slot 0 ∷ mov-to-input ∷ []

    insC : VIns ℕ → AbstractTrace
    insC (vmov d s)     = if locN s ≡ᵇ locN d then [] else
                            (if inReg s then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                             else into d (s-word (p-slot (sl s))))
    insC (vld d p j)    = let b = base p in proj₁ b ++ into d (s-word (p-at (proj₂ b) j))
    insC (vst p j s)    = let b = base p in
                          proj₁ b ++ (if inReg s then instr-store (gp s) (p-at (proj₂ b) j) ∷ []
                                      else load-from-slot (sl s) ∷ instr-store Output (p-at (proj₂ b) j) ∷ [])
    insC (vaddr d p j)  = let b = base p in proj₁ b ++ into d (s-addr-at (proj₂ b) j)
    insC (valloc d j)   = instr-alloc-heap j ∷ put d
    insC (vfree p j)    = get Input1 p ∷ instr-free-heap j ∷ []
    insC (vlit d v)     = ldConst v ∷ put d
    insC (vtag d t)     = into d (s-tag t)
    insC (vcode d ℓ)    = into d (s-code ℓ)
    insC (vop s as rs)  =
      let kA = kind (SigOpInfo.baseA (Sig.info s)) ; kB = kind (SigOpInfo.conB (Sig.info s)) ; a = length as
      in toBuf 0 as ++ argC kA as ++ ansC kB a ++ instr-sigop (Sig.info s) ∷ outC kB a rs
    insC (vnz d s)      = get Output s ∷ instr-reg-op out-nz ∷ put d
    insC (vcall f as rs) = callArea as ++ instr-ctrl (c-call-fn f) ∷ fromBuf 0 rs
    -- (the closure register the address of the code word before it: the call goes through `+1`)
    insC (vcallc c w as rs) =
      get Input1 c ∷ addr-at (w ∸ 1) ∷ mov-to-input ∷ instr-save-closure-reg
      ∷ callArea as ++ instr-call-closure ∷ fromBuf 0 rs

    -- (D571) the results out through the caller's area (`Input1`), word `j` on
    retOut : ℕ → List ℕ → AbstractTrace
    retOut j []       = []
    retOut j (n ∷ ns) = (if inReg n then instr-store (gp n) (p-at Input1 j) ∷ [] else load-from-slot (sl n) ∷ store-at j ∷ [])
                        ++ retOut (suc j) ns

    -- ★ a code; `ps` the blocks' parameters, `m` the next stub label (past the blocks')
    codeC : (ℕ → List ℕ) → ℕ → VCode ℕ → AbstractTrace × ℕ
    codeC ps m (i ⨾ c) = let r = codeC ps m c in insC i ++ proj₁ r , proj₂ r
    codeC ps m (jmp l as) = jumpTo ps l as , m
    codeC ps m (brt t l₀ a₀ l₁ a₁) =
      -- (the branch reads the word at `Input1`: a register's through the buffer's first slot)
      (if inReg t then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ [])
      ++ mov-to-input ∷ instr-ctrl (c-branch-tag-zero (lab m))
      ∷ jumpTo ps l₁ a₁ ++ instr-ctrl (c-label (lab m)) ∷ jumpTo ps l₀ a₀ , suc m
    -- the results through the saved area, then the return
    codeC ps m (ret xs) = restore-input B ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ [] , m
    codeC ps m leave = instr-ctrl c-leave ∷ [] , m

    -- the parameters of block `l`
    paramsAt : List (VBlock ℕ) → ℕ → List ℕ
    paramsAt []       l       = []
    paramsAt (b ∷ bs) zero    = VBlock.params b
    paramsAt (b ∷ bs) (suc l) = paramsAt bs l

    -- the blocks from label `l` on, each under its label (`m` the next stub label)
    blocksC : (ℕ → List ℕ) → ℕ → ℕ → List (VBlock ℕ) → AbstractTrace
    blocksC ps l m []        = []
    blocksC ps l m (b ∷ bs′) = let r = codeC ps m (VBlock.body b) in instr-ctrl (c-label (lab l)) ∷ proj₁ r ++ blocksC ps (suc l) (proj₂ r) bs′

    -- ★ a function's body: its entry code, then each block under its label
    bodyC : VFun ℕ → AbstractTrace
    bodyC f = proj₁ e ++ blocksC ps 0 (proj₂ e) bs
      where
        bs = VFun.blocks f
        ps = paramsAt bs
        e  = codeC ps (length bs) (VFun.entry f)

    -- the parameters copied in from the area (`Input1`)
    paramsIn : ℕ → List ℕ → AbstractTrace
    paramsIn j []       = []
    paramsIn j (n ∷ ns) = into n (s-word (p-at Input1 j)) ++ paramsIn (suc j) ns


  bufOf frOf : VFun ℕ → ℕ
  bufOf f = 1 ⊔ proj₂ (sizeF f)
  -- (D584) on a target with no registers (`k = 0`), at least one name slot, so the clamped colour below has
  -- one (a word, only in a function with no names); with registers the clamped colour is a register
  frOf f  = suc (bufOf f) + (proj₂ (allocV k f) ⊔ (1 ∸ k))

  -- (D584) a name's colour: the allocation's, inside its colours (every name of the function is, by the
  -- checker or the fallback); `0` past them — a total layout, every name's slot inside the frame
  -- (the allocation an ARGUMENT: `colOf f` computes it once, not again per name looked up, which an
  -- Agda `let` — substituted — made MAlonzo do, three times per name)
  colA : (ℕ → ℕ) × ℕ → ℕ → ℕ
  colA a n = if proj₁ a n <ᵇ proj₂ a then proj₁ a n else 0

  colOf : VFun ℕ → ℕ → ℕ
  colOf f = colA (allocV k f)

  -- ★ a function: its entry (the area saved, the parameters copied in), its code
  funC : VFun ℕ → AbstractTrace
  funC f =
    instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ mov-to-output ∷ store-at-slot (bufOf f)
    ∷ InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) 0 (VFun.params f)
    ++ InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) f

  funsC : List (VFun ℕ) → AbstractTrace
  funsC []       = []
  funsC (f ∷ fs) = funC f ++ funsC fs

  -- ★ the program: main from the start, then every function
  progC : VFun ℕ → List (VFun ℕ) → AbstractTrace
  progC mainF fs =
    instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) mainF
    ++ funsC fs
