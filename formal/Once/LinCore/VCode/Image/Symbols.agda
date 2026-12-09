-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Symbols (was `VImgSym`, T4b) — plan 0.159 (D743 item 7, D535): ★ THE --vcode
-- IMAGE'S SYMBOL INVARIANTS (`ImageSyms.Inv.SymInv`), at the program over
-- a variable block evidence `es` (D700, as `VCode.Image.Owed`), from O1–O3 (the
-- functions' and main's shapes: their targets) and a universe `Uo` whose
-- ops cover the program's, canonical (the file's table, as `named-op`).
--
--   * labels (`labs-shape`, `labs-dst`): main and every block's function
--     are named `e-fn (nameOf j)` (`VCode.Lowering.FindFunction.FB.name-block`), so their labels
--     are `jl j _`; a trampoline (`tfun`) has no blocks and no branch, so no
--     label (`tr-nl`); each counted once, names unique (`namesU`, as
--     `VCode.Apex.EmissionFacts.Names`, restated here: its module's cone is the apex's);
--   * entries (`ents-shape`, `ents-dst`): the functions' names, a block's or
--     a trampoline's (`names-in`), apart (`namesU`);
--   * jumps (`jumps-in`): each function's targets checked (the shape's);
--   * references (`refs`, a `VCode.Image.EveryInstruction.Forms.QR` over `VCode.Image.Refers.R.RI`): a call
--     names a key's block, found (`VCode.Shape.Program.G.lookup-block`,
--     `VCode.Image.EmittedFields.E.found`); a code word a trampoline, found
--     (`VCode.Image.Owed.P.code-of`); an op one of `Uo`'s blocks
--     (`ImageOwned.named-call`); no record word.
--   The image `found` reads (`progC mainV VP`) meets `Inv`'s spelling by
--   `subst` over `VCode.Image.EveryInstruction.Forms.progC-tail` (a `refl`), never by conversion.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module Once.LinCore.VCode.Image.Symbols (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                            (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.Nat.Base using (suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; <-irrefl; m<m+n; +-suc; ≤-trans; n≤1+n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≢_; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (One; Defs; LTm; Sig; module Sig; LF∙; Nu)
open import Once.LinCore.Image.Machine (fs-numerics FS) bw using (Key; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (Univ; module Univ; univ; allK; cty; module In; module ProgramW)
open import Once.LinCore.Lower (fs-numerics FS) bw using (nameOf; tl; idx)
open import Once.LinCore.LabelsI (fs-numerics FS) (fs-ffi FS) bw using (nameOf-inj)
open import Once.LinCore.Core.Values (fs-numerics FS) bw using (wsz; hdr)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; module VFun; VCode; _⨾_; ret; vfree; vcall; vcode)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (module ProgramV; module Lowering; ldN)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (lookupF)
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (LdC; module E)
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.Owed
import Once.LinCore.VCode.Image.SymbolsAny
import Once.LinCore.ImageSyms
import Once.LinCore.ImageOwned
import Once.LinCore.Image.ArithBlocks
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (find-entry)

-- (named, not applied: a module application copies every module nested in it)
open Once.LinCore.VCode.Image.SymbolsAny (fs-numerics FS) (fs-ffi FS) bw {FS} using (NB)

private
  e-fn-inj : ∀ {a b} → e-fn a ≡ e-fn b → a ≡ b
  e-fn-inj refl = refl

  e-thunk-inj : ∀ {a b} → e-thunk a ≡ e-thunk b → a ≡ b
  e-thunk-inj refl = refl

  tl-inj : ∀ {a b} → tl a ≡ tl b → a ≡ b
  tl-inj {a} {b} e = nameOf-inj {a} {b} (cong LabelId.owner e)

  fn≢thunk : ∀ {n l} → ¬ e-fn n ≡ e-thunk l
  fn≢thunk ()

------------------------------------------------------------------------
-- ★ names: an entry's index, a block's function or its trampoline (as `VCode.Apex.EmissionFacts`)
------------------------------------------------------------------------

-- `g` is index `i`'s entry
Nm : ℕ → VFun ℕ → Set
Nm i g = VFun.name g ≡ e-fn (nameOf i) ⊎ VFun.name g ≡ e-thunk (tl i)

-- `g` is the entry of an index in `[j, n)`
Idx : ℕ → ℕ → VFun ℕ → Set
Idx j n g = Σ ℕ λ i → j ≤ i × i < n × Nm i g

-- two different indices' entries are named apart
apart : ∀ {i i′} (h g : VFun ℕ) → Nm i h → Nm i′ g → ¬ i ≡ i′ → VFun.name h ≢ VFun.name g
apart {i} {i′} h g (inj₁ a) (inj₁ b) ne q = ne (nameOf-inj {i} {i′} (e-fn-inj {nameOf i} {nameOf i′} (trans (sym a) (trans q b))))
apart          h g (inj₁ a) (inj₂ b) ne q = fn≢thunk (trans (sym a) (trans q b))
apart          h g (inj₂ a) (inj₁ b) ne q = fn≢thunk (trans (sym b) (trans (sym q) a))
apart {i} {i′} h g (inj₂ a) (inj₂ b) ne q = ne (tl-inj {i} {i′} (e-thunk-inj {tl i} {tl i′} (trans (sym a) (trans q b))))

-- a block's trampolines: none, or one, named by the block's index
TrOK : ℕ → List (VFun ℕ) → Set
TrOK j xs = xs ≡ [] ⊎ Σ (VFun ℕ) λ g → VFun.name g ≡ e-thunk (tl j) × xs ≡ g ∷ []

private
  trIf : ∀ j (b : Bool) (g : VFun ℕ) → VFun.name g ≡ e-thunk (tl j) → TrOK j (if b then g ∷ [] else [])
  trIf j true  g n = inj₂ (g , n , refl)
  trIf j false g n = inj₁ refl

  past : ∀ {j i} → suc j ≤ i → ¬ j ≡ i
  past le q = <-irrefl q le

  allIf : ∀ (b : Bool) {P : VFun ℕ → Set} (xs : List (VFun ℕ)) → All P xs → All P (if b then xs else [])
  allIf true  xs a = a
  allIf false xs a = []

------------------------------------------------------------------------
-- ★★ AT THE PROGRAM, over the evidence `es`
------------------------------------------------------------------------

module P {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Lowering U ncty using (blockFun; tramp; tfun; seqI; recloseIs; nth)
  open In U using (BIn)
  module IO = Once.LinCore.VCode.Image.Owed.P o FS slot-size word-eq bw ds f ldConst ld k ro es
  module IP = IO.IP
  module SG = IO.SG
  open Once.LinCore.VCode.Image.SymbolsAny.F (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro
    using (FunOK; funNoLab; labsShape; entsShape; labsDst; entsDst; jumpsIn)
  module EE = E ldConst ld k ro
  open Once.LinCore.VCode.Image.EveryInstruction.Forms (fs-numerics FS) {FS} ldConst k ro using (QR; tailOf; progQ; progC-tail)
  open Once.LinCore.VCode.Compile.Emit.Emit (fs-numerics FS) ldConst k ro using (funC; frOf)
  open IP using (VP; mainV)

  ----------------------------------------------------------------------
  -- ★ names pairwise apart (`VCode.Apex.EmissionFacts.Names`, at this copy)
  ----------------------------------------------------------------------

  tr-ok : ∀ {σ} j (κ : Key σ) → TrOK j (tramp j κ)
  tr-ok j (kbody1 _ _ _)   = inj₂ (_ , refl , refl)
  tr-ok j (kbodyω _ _ _)   = inj₂ (_ , refl , refl)
  tr-ok j (kobs _ _ _)     = inj₂ (_ , refl , refl)
  tr-ok j (kcopy _)        = trIf j _ _ refl
  tr-ok j (kfree _)        = trIf j _ _ refl
  tr-ok j (kfold _ _ _)    = inj₁ refl
  tr-ok j (kbfold _ _ _ _) = inj₁ refl
  tr-ok j (ktr1 _ _ _)     = inj₁ refl
  tr-ok j (ktrω _ _ _)     = inj₁ refl
  tr-ok j (ktro _ _ _)     = inj₁ refl
  tr-ok j (ktrc _ _)       = inj₁ refl
  tr-ok j (ktrf _ _)       = inj₁ refl

  private
    up : ∀ j n {g} → Idx (suc j) (suc j + n) g → Idx j (j + suc n) g
    up j n (i , le , lt , nm) = i , ≤-trans (n≤1+n j) le , subst (i <_) (sym (+-suc j n)) lt , nm

    trs : ∀ j n xs → TrOK j xs → All (Idx j (j + suc n)) xs
    trs j n xs (inj₁ q)           = subst (All (Idx j (j + suc n))) (sym q) []
    trs j n xs (inj₂ (g , m , q)) = subst (All (Idx j (j + suc n))) (sym q) ((j , ≤-refl , m<m+n j (s≤s z≤n) , inj₂ m) ∷ [])

  names-in : ∀ ks (es′ : All BIn ks) j → All (Idx j (j + length ks)) (funsOf ks es′ j)
  names-in []             []        j = []
  names-in ((σ , κ) ∷ ks) (e ∷ es′) j =
    (j , ≤-refl , m<m+n j (s≤s z≤n) , inj₁ (IO.FB.name-block j κ e))
    ∷ ++⁺ (trs j (length ks) (tramp j κ) (tr-ok j κ)) (Data.List.Relation.Unary.All.map (λ {g} → up j (length ks) {g}) (names-in ks es′ (suc j)))

  private
    NamesU : List (VFun ℕ) → Set
    NamesU = Once.LinCore.VCode.Emit.ImageFacts.NamesU (fs-numerics FS) {FS}

    missR : ∀ j n (h : VFun ℕ) → Nm j h → ∀ {g} → Idx (suc j) n g → VFun.name h ≢ VFun.name g
    missR j n h nh {g} (i , le , lt , nm) = apart h g nh nm (past le)

    missT : ∀ j (h : VFun ℕ) → VFun.name h ≡ e-fn (nameOf j) → ∀ xs → TrOK j xs → All (λ g → VFun.name h ≢ VFun.name g) xs
    missT j h nh xs (inj₁ q)           = subst (All (λ g → VFun.name h ≢ VFun.name g)) (sym q) []
    missT j h nh xs (inj₂ (g , m , q)) =
      subst (All (λ g′ → VFun.name h ≢ VFun.name g′)) (sym q) ((λ z → fn≢thunk (trans (sym nh) (trans z m))) ∷ [])

    tailU : ∀ j ks (es′ : All BIn ks) → NamesU (funsOf ks es′ (suc j)) → All (Idx (suc j) (suc j + length ks)) (funsOf ks es′ (suc j))
          → ∀ xs → TrOK j xs → NamesU (xs ++ funsOf ks es′ (suc j))
    tailU j ks es′ nR iR xs (inj₁ q)           = subst (λ ys → NamesU (ys ++ funsOf ks es′ (suc j))) (sym q) nR
    tailU j ks es′ nR iR xs (inj₂ (g , m , q)) =
      subst (λ ys → NamesU (ys ++ funsOf ks es′ (suc j))) (sym q)
        (Data.List.Relation.Unary.All.map (λ {h} → missR j (suc j + length ks) g (inj₂ m) {h}) iR , nR)

  namesU : ∀ ks (es′ : All BIn ks) j → NamesU (funsOf ks es′ j)
  namesU []             []        j = tt
  namesU ((σ , κ) ∷ ks) (e ∷ es′) j =
    ++⁺ (missT j (blockFun j κ e) (IO.FB.name-block j κ e) (tramp j κ) (tr-ok j κ))
        (Data.List.Relation.Unary.All.map (λ {g} → missR j (suc j + length ks) (blockFun j κ e) (inj₁ (IO.FB.name-block j κ e)) {g}) (names-in ks es′ (suc j)))
    , tailU j ks es′ (namesU ks es′ (suc j)) (names-in ks es′ (suc j)) (tramp j κ) (tr-ok j κ)

  -- ★ main's and the program's names pairwise apart
  nu : NamesU (mainV ∷ VP)
  nu = Data.List.Relation.Unary.All.map (λ {g} → main-miss {g}) (names-in (allK U) es 0) , namesU (allK U) es 0
    where
      main-miss : ∀ {g} → Idx 0 (length (allK U)) g → VFun.name mainV ≢ VFun.name g
      main-miss {g} (i , le , lt , nm) = apart mainV g (inj₁ refl) nm (λ e → <-irrefl (sym e) lt)

  ----------------------------------------------------------------------
  -- ★ a trampoline: no blocks, no branch, so no label
  ----------------------------------------------------------------------

  NLF : VFun ℕ → Set
  NLF g = VFun.blocks g ≡ [] × NB (VFun.entry g)

  nb-seq : ∀ is {c} → NB c → NB (seqI is c)
  nb-seq []       nb = nb
  nb-seq (i ∷ is) nb = nb-seq is nb

  tfun-ok : ∀ j n (body : ℕ → List ℕ → List ℕ → VCode ℕ) m → (∀ c as ns → NB (body c as ns)) → NLF (tfun j n body m)
  tfun-ok j n body m h = refl , h _ _ _

  tr-nl : ∀ {σ} j (κ : Key σ) → All NLF (tramp j κ)
  tr-nl j (kbody1 {X = X} {A = A} {B = B} ds′ b γ) =
    tfun-ok j (wsz A)
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz X) ns) ++ vfree c (hdr + wsz X) ∷ [])
                        (vcall (nameOf j) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns → nb-seq (ldN c hdr (Data.List.take (wsz X) ns) ++ vfree c (hdr + wsz X) ∷ []) tt)
    ∷ []
  tr-nl j (kbodyω {X = X} {A = A} {B = B} ds′ b γ) =
    tfun-ok j (wsz A)
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz X) ns))
                        (vcall (nameOf j) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns → nb-seq (ldN c hdr (Data.List.take (wsz X) ns)) tt)
    ∷ []
  tr-nl j (kobs ds′ F S) =
    tfun-ok j 0
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz (cty (F , S))) ns) ++ vfree c (hdr + wsz (cty (F , S))) ∷ [])
                        (vcall (nameOf j) (Data.List.take (wsz (cty (F , S))) ns) (Data.List.drop (wsz (cty (F , S))) ns)
                         ⨾ ret (Data.List.drop (wsz (cty (F , S))) ns)))
      (wsz (cty (F , S)) + wsz (LF∙ F (Nu F)))
      (λ c as ns → nb-seq (ldN c hdr (Data.List.take (wsz (cty (F , S))) ns) ++ vfree c (hdr + wsz (cty (F , S))) ∷ []) tt)
    ∷ []
  tr-nl j (kcopy T₀) =
    allIf (Lowering.liveT U ncty j)
      (tfun j 0
         (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz T₀) ns))
                           (vcall (nameOf j) (Data.List.take (wsz T₀) ns) (Data.List.take (wsz T₀) (Data.List.drop (wsz T₀) ns))
                            ⨾ seqI (recloseIs c (wsz T₀) (Data.List.take (wsz T₀) (Data.List.drop (wsz T₀) ns)) (Data.List.drop (wsz T₀ + wsz T₀) ns))
                                   (ret (nth (Data.List.drop (wsz T₀ + wsz T₀) ns) 0 ∷ []))))
         (wsz T₀ + wsz T₀ + 5) ∷ [])
      (tfun-ok j 0
         (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz T₀) ns))
                           (vcall (nameOf j) (Data.List.take (wsz T₀) ns) (Data.List.take (wsz T₀) (Data.List.drop (wsz T₀) ns))
                            ⨾ seqI (recloseIs c (wsz T₀) (Data.List.take (wsz T₀) (Data.List.drop (wsz T₀) ns)) (Data.List.drop (wsz T₀ + wsz T₀) ns))
                                   (ret (nth (Data.List.drop (wsz T₀ + wsz T₀) ns) 0 ∷ []))))
         (wsz T₀ + wsz T₀ + 5)
         (λ c as ns → nb-seq (ldN c hdr (Data.List.take (wsz T₀) ns))
                        (nb-seq (recloseIs c (wsz T₀) (Data.List.take (wsz T₀) (Data.List.drop (wsz T₀) ns)) (Data.List.drop (wsz T₀ + wsz T₀) ns))
                                {ret (nth (Data.List.drop (wsz T₀ + wsz T₀) ns) 0 ∷ [])} tt))
       ∷ [])
  tr-nl j (kfree T₀) =
    allIf (Lowering.liveT U ncty j)
      (tfun j 0 (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + wsz T₀) ∷ []) (vcall (nameOf j) xs [] ⨾ ret [])) (wsz T₀) ∷ [])
      (tfun-ok j 0 (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + wsz T₀) ∷ []) (vcall (nameOf j) xs [] ⨾ ret [])) (wsz T₀)
         (λ c as xs → nb-seq (ldN c hdr xs ++ vfree c (hdr + wsz T₀) ∷ []) tt)
       ∷ [])
  tr-nl j (kfold _ _ _)    = []
  tr-nl j (kbfold _ _ _ _) = []
  tr-nl j (ktr1 _ _ _)     = []
  tr-nl j (ktrω _ _ _)     = []
  tr-nl j (ktro _ _ _)     = []
  tr-nl j (ktrc _ _)       = []
  tr-nl j (ktrf _ _)       = []

  -- ★ every function: a block's, or label-free
  funs-ok : ∀ ks (es′ : All BIn ks) j → All FunOK (funsOf ks es′ j)
  funs-ok []             []        j = []
  funs-ok ((σ , κ) ∷ ks) (e ∷ es′) j =
    inj₁ (j , IO.FB.name-block j κ e)
    ∷ ++⁺ (Data.List.Relation.Unary.All.map (λ {g} n → inj₂ (funNoLab g (proj₁ n) (proj₂ n))) (tr-nl j κ)) (funs-ok ks es′ (suc j))

  ----------------------------------------------------------------------
  -- ★★ the invariants, at a universe `Uo` covering the program's ops
  ----------------------------------------------------------------------

  module R (Uo : Univ) (incl : ∀ {s} → s ∈ Univ.ops U → s ∈ Univ.ops Uo)
           (canon : ∀ {s} → s ∈ Univ.ops Uo → Canonical (Sig.info s)) where
    module I = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS}
                 (Once.LinCore.Image.ArithBlocks.imageBlocks (fs-numerics FS) bw Uo) (frOf mainV) (tailOf mainV VP)

    -- an entry the program has: the image's scan finds it (`found`, met at `Inv`'s spelling by `progC-tail`)
    found′ : ∀ q {F} → lookupF VP q ≡ just F → Σ ℕ λ j → find-entry I.image q ≡ just j
    found′ q e = subst (λ im → Σ ℕ λ j → find-entry im q ≡ just j) (progC-tail mainV VP) (EE.found mainV VP q e)

    private
      callRef : ∀ g as rs → IO.RR.RI (vcall g as rs) → I.RefI (Once.CCC.Machine.SMCore.instr-ctrl (Once.CCC.Machine.SMCore.c-call-fn g))
      callRef .(nameOf (idx p)) as rs ((σ , κ) , p , refl) = (idx p , refl) , found′ (e-fn (nameOf (idx p))) (SG.lookup-block p)

      codeRef : ∀ d ℓ → IO.RR.RI (vcode d ℓ) → ∀ r → I.RefI (Once.CCC.Machine.SMCore.instr-load (Once.CCC.Machine.SMCore.s-code ℓ) r)
      codeRef d ℓ ri r = found′ (e-thunk ℓ) (proj₂ (IO.code-of (vcode d ℓ) ri))

      sigRef : ∀ s → IO.RR.OpK s → I.RefI (Once.CCC.Machine.SMCore.instr-sigop (Sig.info s))
      sigRef s ok = Once.LinCore.ImageOwned.named-call (fs-numerics FS) bw Uo canon (Sig.info s)
                      (proj₁ ok , incl (proj₁ (proj₂ ok)) , proj₂ (proj₂ ok))

    QRef : QR I.RefI IO.RR.RI
    QRef = record
      { q-lreg = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
      ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ → tt ; q-lcode = codeRef
      ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
      ; q-alloc = λ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
      ; q-op = λ _ → tt ; q-sig = λ s _ _ ok → sigRef s ok ; q-lit = λ d v _ → EE.litQ {I.RefI} (λ p x → tt) v
      ; q-call = callRef ; q-cc = tt ; q-sv = tt
      ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
      ; q-lv = tt ; q-ent = λ _ _ → tt }

    -- ★★ the symbol invariants, from O1–O3
    sym-inv : SG.LowShE → SG.LowRetE → SG.ShapeE mainV → I.SymInv
    sym-inv LS LR SM = record
      { labs-shape = labsShape mainV VP (length (allK U)) refl (funs-ok (allK U) es 0)
      ; ents-shape = entsShape {λ e → Σ ℕ λ j → e ≡ e-fn (nameOf j) ⊎ e ≡ e-thunk (tl j)} mainV VP
                       (Data.List.Relation.Unary.All.map (λ { (i , _ , _ , nm) → i , nm }) (names-in (allK U) es 0))
      ; labs-dst   = labsDst mainV VP nu (labsShape mainV VP (length (allK U)) refl (funs-ok (allK U) es 0))
      ; ents-dst   = entsDst mainV VP (proj₂ nu)
      ; jumps-in   = jumpsIn mainV VP (proj₁ (proj₂ (proj₂ SM)))
                       (Data.List.Relation.Unary.All.map (λ sh → proj₁ (proj₂ (proj₂ sh))) (SG.all-shape-of LS LR))
      ; refs       = progQ QRef mainV VP IO.main-RI IO.all-RI }
