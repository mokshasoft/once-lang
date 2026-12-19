-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.CellTrampolines — plan 0.159: ★ A CELL TYPE'S COPY AND FREE TRAMPOLINES
-- (`Lowering.trampCm`, `trampFm`) as runs of the builder. Each is its prologue, then its point's lowering
-- (`copyTail`, `freeTail`: the block's call, tested at the call for a null-nil list), so `Shape.Lowering`'s
-- invariant holds of it whole:
--
--   * `free-run`, `copy-run`: the run, at any block index whose call checks (`CallAt`);
--   * `free-ret`, `copy-ret`: the returns (a free no word, a copy the fresh cell's pointer), the callee fact a
--     cell call's trace takes (`Trace.CellCall.callOK-cell`).
--
-- The shape (`Shape.Trampolines`) is `Tp.fun-ok` at the same run.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.VCode.Shape.CellTrampolines (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool.Base using (true)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.CCC.Label using (e-thunk)
open import Once.LinCore.Core.Syntax fmt using (LTy; One; Nu; Kone)
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image.Machine fmt bw using (bsig; kcopy; kfree; _⨾_; end; epop; reclose)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Lower fmt bw using (tl)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; vfree; ret)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Check.Soundness fmt using (retF)
open import Once.LinCore.VCode.Shape.Scope fmt using (_⊆_; module _⊆_; ∈h; ∈t; ⊆-all; mem-∈ₙ; ∈ₙ-mem)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Shape.Lowering fmt ans bw {FS} using (⊆-[]; ⊆-pre; hd-in; here-m; len-freshV; module L; module K; module Cl; module Rt)

module CT (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) where
  open Lowering U ncty

  -- the contents' names, the cell `0` their only predecessor
  xsT : LTy → Nm
  xsT X = proj₁ (freshV (wsz X) 1)

  -- each trampoline's builder result (`mkFun`'s argument)
  freeR : ℕ → (X : LTy) → Maybe (FlatK (kfree X)) → VCode ℕ × St
  freeR j X m = seqI (ldN 0 hdr (xsT X) ++ vfree 0 (hdr + wsz X) ∷ []) (proj₁ (freeTail j X m)) , proj₂ (freeTail j X m)

  copyR : ℕ → (X : LTy) → Maybe (FlatK (kcopy X)) → VCode ℕ × St
  copyR j X m = seqI (ldN 0 hdr (xsT X)) (proj₁ (copyTail j X m)) , proj₂ (copyTail j X m)

  ----------------------------------------------------------------------
  -- 1. ★ the free: the contents out, the cell freed, the contents' free
  ----------------------------------------------------------------------

  module _ (j : ℕ) (X : LTy) where
    open L U ncty ldConst VP (just 0)
    open K U ncty ldConst VP (just 0) using (ldN-ok; ldN-def)
    open Cl U ncty ldConst VP (just 0) using (callN-ok)
    open Rt U ncty ldConst VP (just 0) using (fun-ret; kret-ok)

    private
      D₀ D₁ : List ℕ
      D₀ = 0 ∷ []
      D₁ = afterL D₀ (ldN 0 hdr (xsT X))

      0∈ : memN 0 D₁ ≡ true
      0∈ = _⊆_.get (after-⊇ D₀ (ldN 0 hdr (xsT X))) 0 (here-m 0 [])

      is : List (VIns ℕ)
      is = ldN 0 hdr (xsT X) ++ vfree 0 (hdr + wsz X) ∷ []

      gl : GoodL D₀ is
      gl = goodL-++ D₀ (ldN 0 hdr (xsT X)) (vfree 0 (hdr + wsz X) ∷ []) (ldN-ok D₀ 0 hdr (xsT X) (here-m 0 []))
                    ((⊆-all (mem-∈ₙ 0 D₁ 0∈ ∷ []) , (λ _ → refl) , refl) , tt)

      xs⊆ : xsT X ⊆ afterL D₀ is
      xs⊆ = subst (xsT X ⊆_) (sym (after-++ D₀ (ldN 0 hdr (xsT X)) (vfree 0 (hdr + wsz X) ∷ []))) (ldN-def D₀ 0 hdr (xsT X))

    free-run : ∀ m → CallAt j (bsig nothing X One) → Run (λ _ _ → ⊤) [] D₀ (freeR j X m)
    free-run m cj =
      run-seqI is (proj₁ (freeTail j X m)) (proj₂ (freeTail j X m)) gl
        (callN-ok (kfree X) j ([] ∥ₙ (xsT X ∷ [])) trampRet (st (proj₂ (freshV (wsz X) 1)) []) m cj
                  (tt , ((xs⊆ , len-freshV (wsz X) 1) , tt)) ⊆-[] (kret-ok refl))

    free-ret : ∀ m → CallAt j (bsig nothing X One) → retF (just 0) (trampFm j X m) ≡ true
    free-ret m cj = fun-ret 1 (e-thunk (tl j)) D₀ (freeR j X m) (free-run m cj)

  ----------------------------------------------------------------------
  -- 2. ★ the copy: the contents out, their copy, a fresh cell of the same code words
  ----------------------------------------------------------------------

  module _ (j : ℕ) (X : LTy) where
    open L U ncty ldConst VP (just 1)
    open K U ncty ldConst VP (just 1) using (ldN-ok; ldN-def; stN-ok; stN-after)
    open Cl U ncty ldConst VP (just 1) using (callJ-ok)
    open Rt U ncty ldConst VP (just 1) using (fun-ret)

    private
      D₀ D₁ : List ℕ
      D₀ = 0 ∷ []
      D₁ = afterL D₀ (ldN 0 hdr (xsT X))

    private
      fifth : ∀ a b c d e D → memN e (a ∷ b ∷ c ∷ d ∷ e ∷ D) ≡ true
      fifth a b c d e D = ∈ₙ-mem {e} {a ∷ b ∷ c ∷ d ∷ e ∷ D} (∈t (∈t (∈t (∈t ∈h))))

    -- the reclose: every name read defined, the new cell's first
    recl-ok : ∀ c w rs qs D → memN c D ≡ true → rs ⊆ D → GoodL D (recloseIs c w rs qs)
    recl-ok c w rs qs D mc sr =
      (⊆-[] , (λ _ → refl) , refl)
      , (⊆-all (∈h ∷ ∈h ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t mc′ ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t ∈h ∷ ∈h ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t mc′) ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t ∈h) ∷ ∈h ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t (∈t mc′)) ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t (∈t ∈h)) ∷ ∈h ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t (∈t (∈t mc′))) ∷ []) , (λ _ → refl) , refl)
      , (⊆-all (∈t (∈t (∈t (∈t ∈h))) ∷ ∈h ∷ []) , (λ _ → refl) , refl)
      , stN-ok (q₄ ∷ q₃ ∷ q₂ ∷ q₁ ∷ q₀ ∷ D) q₀ hdr rs (fifth q₄ q₃ q₂ q₁ q₀ D) (⊆-pre (q₄ ∷ q₃ ∷ q₂ ∷ q₁ ∷ q₀ ∷ []) sr)
      where
        mc′ = mem-∈ₙ c D mc
        q₀ = nth qs 0 ; q₁ = nth qs 1 ; q₂ = nth qs 2 ; q₃ = nth qs 3 ; q₄ = nth qs 4

    recl-def : ∀ c w rs qs D → memN (nth qs 0) (afterL D (recloseIs c w rs qs)) ≡ true
    recl-def c w rs qs D =
      subst (λ Z → memN (nth qs 0) Z ≡ true) (sym (stN-after (nth qs 4 ∷ nth qs 3 ∷ nth qs 2 ∷ nth qs 1 ∷ nth qs 0 ∷ D) (nth qs 0) hdr rs))
            (fifth (nth qs 4) (nth qs 3) (nth qs 2) (nth qs 1) (nth qs 0) D)

    -- the rest of the point: the view dropped, the cell closed again, its pointer returned
    recl-kh : KH {X ∷ Nu Kone ∷ [] ∣ X ∷ []} (λ _ _ → ⊤) []
                 (λ nm′ σ′ → lowC nm′ (epop ⨾ reclose {X = X} {C = Nu Kone} ⨾ end) (tt , tt , tt) trampRet σ′)
    recl-kh ((e ∷ c ∷ []) ∥ₙ (x ∷ [])) σ D ((_ , ((sc , lc) , tt)) , ((sx , _) , tt)) _ =
      run-pre (recloseIs (hd c) (wsz X) x qs) (ret (nth qs 0 ∷ []) , proj₂ (freshN 5 σ)) (recl-ok (hd c) (wsz X) x qs D (hd-in lc sc) sx)
        (run-none (proj₂ (freshN 5 σ)) refl
           (λ _ _ _ → gc (⊆-all (mem-∈ₙ (nth qs 0) (afterL D (recloseIs (hd c) (wsz X) x qs)) (recl-def (hd c) (wsz X) x qs D) ∷ []))
                         refl (λ _ → refl) refl refl))
      where qs = proj₁ (freshN 5 σ)

    copy-run : ∀ m → CallAt j (bsig (just X) One X) → Run (λ _ _ → ⊤) [] D₀ (copyR j X m)
    copy-run m cj =
      run-seqI (ldN 0 hdr (xsT X)) (proj₁ (copyTail j X m)) (proj₂ (copyTail j X m)) (ldN-ok D₀ 0 hdr (xsT X) (here-m 0 []))
        (callJ-ok (kcopy X) j ((xsT X ∷ (0 ∷ []) ∷ []) ∥ₙ ([] ∷ [])) _ (st (proj₂ (freshV (wsz X) 1)) []) m cj
                  (((ldN-def D₀ 0 hdr (xsT X) , len-freshV (wsz X) 1) , ((after-⊇ D₀ (ldN 0 hdr (xsT X)) , refl) , tt)) , ((⊆-[] , refl) , tt))
                  ⊆-[] recl-kh)

    copy-ret : ∀ m → CallAt j (bsig (just X) One X) → retF (just 1) (trampCm j X m) ≡ true
    copy-ret m cj = fun-ret 1 (e-thunk (tl j)) D₀ (copyR j X m) (copy-run m cj)
