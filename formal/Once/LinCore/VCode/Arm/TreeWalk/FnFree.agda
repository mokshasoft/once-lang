-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnFree — plan 0.159, the other tree walks, drop D3: ★★ A TREE'S FREE (`Lowering.
-- treeFreeOr`), RUN AT ITS NAME: the owned walk (`FnWalk.FW.Walk`) with no terms and nothing carried — its meaning no
-- answer (0 at every tree, `freeSem`), its node's terms' run no step (`free-terms`), its entry the root's test itself
-- (`free-entry`), its answer's names none — called (`TreeWalk.Call.TWC.callNone`): the tree's cells freed, the
-- caller's names and every other word as the call found them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; suc; _<ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false; T)
open import Data.Unit.Base using (⊤; tt)
open import Data.Integer using (+_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)
open import Once.Spec.Name using (CanonicalName)
import Data.Nat.Properties

module Once.LinCore.VCode.Arm.TreeWalk.FnFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW; module In)
open import Once.LinCore.Image.Machine fmt bw using (blockᴵ; kfree)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; mone)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf; cellW; muLay; st)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; flatL)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; flat-of)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW; v[])
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module KC)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (layerSem; noAns)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; norm-norm)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Arm.TreeWalk.FnWalk
import Once.LinCore.VCode.Arm.TreeWalk.LoopOwn
import Once.LinCore.VCode.Arm.TreeWalk.TermsRun
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus)

  -- (children's answers, all 0, sum to 0)
  zeros : ∀ {Y : Set} (ks : List Y) → norm (sumW (map (λ _ → norm 0) ks)) ≡ norm (norm 0)
  zeros []       = refl
  zeros (k ∷ ks) = M.trans (M.∙-congˡ {norm 0} (zeros ks)) (M.identityˡ (norm 0))

-- ★ a tree's free's meaning, as the owned walk's loop reads it: no answer (0 at every tree); the children, their
-- fields and the layer's words those of any walk (`MapSem.layerSem`, at counters unread)
freeSem : ∀ {G} (fG : Flat G) → SM.SumSem fG []
freeSem fG = record
  { ansW       = λ _ → norm 0
  ; kidsN      = SM.LayerSem.kidsN L
  ; syms       = SM.LayerSem.syms L
  ; node-sum   = λ i pv nv → [] , v[] , M.sym (M.trans (M.∙-congˡ {norm 0} (zeros (SM.LayerSem.kidsN L pv nv))) (M.identityˡ (norm 0)))
  ; nil-zero   = λ j nv → refl
  ; ans-normed = λ vn → norm-norm 0
  ; sym-field  = SM.LayerSem.sym-field L
  ; kid-slot   = SM.LayerSem.kid-slot L
  ; kids-len   = SM.LayerSem.kids-len L
  ; sz-kids    = SM.LayerSem.sz-kids L }
  where L = layerSem {E = One} fG (λ _ _ n → n) mone

module FF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; findFn; ∅; susp; enterM; Susp)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; Cells; kept-refl)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-enter)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (callNone)
  open Once.LinCore.VCode.Arm.TreeWalk.FnWalk.FW fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (EntryRun; module Walk)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0)
  open Lowering U ncty using (module TreeRead; module TreeNames; noLeaf; asIs; cellOff; mkFun; blockFun; lowBlock; treeFreeOr; listFreeOr)
  open In U using (CIn)

  -- ★ the free's function at block `j` (`Lowering.treeFreeOr` at a tree's fields)
  freeF : ℕ → LF → ℕ → List ℕ → VFun ℕ
  freeF j F p qs = mkFun (e-fn (nameOf j)) (0 ∷ []) (TreeRead.entryC true 0 wC p qs [] noLeaf [] ,
                                                      st 3 (TreeRead.blocks true 0 wC p qs [] noLeaf [] asIs (TreeRead.nextC true 0 wC p qs [] noLeaf [])))
    where wC = cellW (muLay F) (wsz (LF∙ F (μt F)))

  -- ★ THE CODE'S FACTS OF A TREE'S FREE
  record CovF (G : LF) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      p      : ℕ
      qs     : List ℕ
      tO     : treeOf (Kone ⊕f G) ≡ just (p , qs)
      kE     : p ∷ qs ≡ kidsOf G 0
      wE     : (proj₂ (layIn G 0) Data.Nat.≡ᵇ wCT G) ≡ true

  -- ★ the free's code facts decided, at a tree's fields (the key's `treeOf`)
  covF? : ∀ G p qs → treeOf (Kone ⊕f G) ≡ just (p , qs) → Maybe (CovF G)
  covF? G p qs tO =
    go (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl (Data.List.Properties.≡-dec Data.Nat._≟_ (p ∷ qs) (kidsOf G 0))
       (proj₂ (layIn G 0) Data.Nat.≡ᵇ wCT G) refl
    where
      go : ∀ a → flatL G ≡ a → ∀ b → (1 <ᵇ length (kidsOf G 0)) ≡ b → Dec (p ∷ qs ≡ kidsOf G 0)
         → ∀ c → (proj₂ (layIn G 0) Data.Nat.≡ᵇ wCT G) ≡ c → Maybe (CovF G)
      go true ef true ek (yes kE) true ew =
        just (record { fG = flat-of G ef ; kids = ek ; p = p ; qs = qs ; tO = tO ; kE = kE ; wE = ew })
      {-# CATCHALL #-}
      go a ef b ek d c ew = nothing

  -- ★ a covered free's block is the free's function (`Lowering.blockFun` at `treeFreeOr`)
  block-free : ∀ j {G} (ev : CIn (blockᴵ (kfree (μt (Kone ⊕f G))))) (Cv : CovF G)
             → blockFun j (kfree (μt (Kone ⊕f G))) ev ≡ freeF j (Kone ⊕f G) (CovF.p Cv) (CovF.qs Cv)
  block-free j {G} ev Cv = cong (λ m → treeFreeOr j (Kone ⊕f G) m (listFreeOr j (Kone ⊕f G) (lowBlock j (kfree (μt (Kone ⊕f G))) ev))) (CovF.tO Cv)

  -- ★★ THE FREE'S RUN at the name `g`: called with the tree's word, it returns nothing, the tree's cells freed, every
  -- other word (the caller's names among them) as the call found it
  FreeRunAt : ∀ {G : LF} (fG : Flat G) → CanonicalName → Set
  FreeRunAt {G} fG g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as xw (θ : Id → ℕ) (v : MV (μt (Kone ⊕f G)))
    → gets e₀ as ≡ just (xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → Cells (wCT G) (Mem.alloc m₀) (map (place θ) (Once.LinCore.VCode.Arm.Recursion.Cells.TC.tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v))
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as [] ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK e₀ m′ st₀
         × Freed m₀ m′ (map (place θ) (Once.LinCore.VCode.Arm.Recursion.Cells.TC.tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v))
         × Tr N (vstate frm₀ bl₀ (vcall g as [] ⨾ cK) e₀ m₀ st₀)

  free-run : ∀ {G : LF} (C : CovF G) → cellOff (wCT G) (CovF.p C) ≡ suc (CovF.p C) → ∀ j
           → findFn Pv (e-fn (nameOf j)) ≡ just (freeF j (Kone ⊕f G) (CovF.p C) (CovF.qs C))
           → FreeRunAt (CovF.fG C) (nameOf j)
  free-run {G} C offP j fF frm₀ bl₀ cK st₀ e₀ m₀ as xw θ v eg vvV CE hm =
    callNone Fw (nameOf j) fF frm₀ bl₀ cK st₀ e₀ m₀ as (xw ∷ []) eg hm
      (proj₁ BODY , proj₁ (proj₂ BODY) , proj₁ (proj₂ (proj₂ BODY)) , proj₁ (proj₂ (proj₂ (proj₂ BODY)))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ BODY))))) , proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ BODY))))))
    where
      fG = CovF.fG C
      p = CovF.p C
      qs = CovF.qs C
      wC = wCT G
      Fw = freeF j (Kone ⊕f G) p qs
      mE = enterM (fr Fw) m₀
      eP = sets ∅ (0 ∷ []) (xw ∷ [])
      stF = susp frm₀ bl₀ e₀ cK [] ∷ st₀
      KW = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.kid-word fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} vvV
      EX : eP 0 ≡ just (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.treeW fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} θ v)
      EX = cong just (Data.List.Properties.∷-injectiveˡ KW)
      nE : proj₂ (layIn G 0) ≡ wC
      nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst T (sym (CovF.wE C)) tt)
      wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC
      wlen = trans (sym (wsz-layIn {G} fG 0)) nE
      nodeC = TreeRead.nextC true 0 wC p qs [] noLeaf []
      free-terms : Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.TsRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} [] 0 wC p qs (fr Fw) (VFun.blocks Fw) stF nodeC (λ _ _ → ⊤) 0
      free-terms ci H ss sym-ok v[] e₁ m ex ea hO hm′ = record
        { N = 0 ; e′ = e₁ ; m′ = m ; run = refl ; hold = tt ; keepE = λ _ _ _ → refl ; kept = kept-refl m hm′ ; stk = λ _ _ → refl ; tr = λ _ () }
      open Walk fG (freeSem fG) 0 wC p qs (CovF.kE C) nE wlen offP Fw nodeC [] refl refl refl refl refl
             θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) stF (Mem.alloc mE) (AllocState.freed (Mem.alloc mE))
             (λ y q → q) (λ y → refl) (λ pv nv → KC.csL-kids fG noAns (λ _ _ n → n) mone fG pv nv)
             (λ _ _ → ⊤) (λ _ _ _ _ _ → tt) free-terms
             (λ eP′ mE′ S → 0 , eP′ , mE′ , refl , tr-0 , (λ _ _ → refl) , tt , S , (λ _ → refl) , refl , refl)
        using (walk-body)
      BODY = walk-body (v , 0) (subst (VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v) KW vvV) eP mE EX (λ _ → refl)
               (record { al = refl ; sf = tt ; hlt = hm }) refl (cells-enter CE)
