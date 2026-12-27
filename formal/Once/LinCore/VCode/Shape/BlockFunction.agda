-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.BlockFunction (was `VShBF`, T4b) — plan 0.159, D743 item 4 (the lowering's half of
-- `pv`): ★ A BLOCK'S FUNCTION, BY WHAT `VCode.Compile.Lower.blockFun` CHOSE: the image
-- code's (`lowBlock`), the monoid fold's schema (`monoidFoldFun`, op or case form) where
-- `monoidFold?` read one, or a lent fold's read-only loop (`lentFoldFun`, T3b S6b) where
-- `Recognise.Verdict.lentRead` read one (`bf`, an equation per case). Over these, per key:
-- its `Shape` (the schemas' whole by `VCode.Arm.Monoid.{Shape,ShapeCase,ShapeLent}`, the image
-- code's owed: `LowSh`) and its widths as a callee (`Callee`: the image code's returns
-- owed, `LowRet`).
--
-- Everything here is over an ABSTRACT universe `U` and program `VP`
-- (module parameters): a type compared here can never reduce a concrete
-- program's universe (D700). `VShProg` instantiates it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Shape.BlockFunction (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Maybe.Base using (just; nothing)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Sig; One; _⊗t_; shapeF; lentOn; Bt)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.VCode.Check.Soundness fmt using (retF; allIF)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (monoidFold-inv; MonoidInv; monoid-inv; monoid-case; monoid-nat; module MonoidAlg; module NatAlg)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (LentInv; lent-case; lent-op; lent-nat; lentRead-inv)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (ArmKey; NotArm; arm?)
import Once.LinCore.VCode.Lowering.BlockChoice
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges
import Once.LinCore.VCode.Arm.Monoid.Shape
import Once.LinCore.VCode.Arm.Monoid.ShapeCase
import Once.LinCore.VCode.Arm.Monoid.ShapeLent

-- a key's argument words (its top view's, then its argument's)
argW : BSig → ℕ
argW (bsig nothing  A B) = wsz A
argW (bsig (just E) A B) = wsz E + wsz A

private
  len-freshV : ∀ n c → length (proj₁ (freshV n c)) ≡ n
  len-freshV zero    c = refl
  len-freshV (suc n) c = cong suc (len-freshV n (suc c))

module BFv (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; lowBlock; monoidFoldFun; lentFoldFun)
  open Once.LinCore.VCode.Lowering.BlockChoice.Choice fmt ans bw U ncty using (block-sum; block-lent; fold-rest; lent-rest; free-rest; copy-rest)
  open In U using (BIn)
  module SS = Once.LinCore.VCode.Arm.Monoid.Shape.Sum fmt {FS} bw U ncty
  module SC = Once.LinCore.VCode.Arm.Monoid.ShapeCase.Case fmt {FS} bw U ncty
  module SL = Once.LinCore.VCode.Arm.Monoid.ShapeLent.LentCase fmt {FS} bw U ncty
  module SO = Once.LinCore.VCode.Arm.Monoid.ShapeLent.LentOp fmt {FS} bw U ncty

  ----------------------------------------------------------------------
  -- ★ what `blockFun` chose
  ----------------------------------------------------------------------

  data BF {σ} (j : ℕ) (κ : Key σ) (e : BIn (σ , κ)) : Set where
    bf-low : blockFun j κ e ≡ lowBlock j κ e → BF j κ e
    -- (plan 0.159) another arm's: its function's facts are that arm's proof's (`ArmRet`, `Sh.ArmSh`)
    bf-arm : ArmKey κ → BF j κ e
    bf-sum : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A} (c : ℤ) (g : Gen) (s : Sig) (hf : Bool)
           → monoidFold? ds′ F alg ≡ just (mfold c g s hf)
           → _≡_ {A = AKey} (σ , κ) (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg)
           → blockFun j κ e ≡ monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (mfold c g s hf) → BF j κ e
    -- (T3b S6a) the case form's drain loop
    bf-case : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A} (c z : Bool)
            → monoidFold? ds′ F alg ≡ just (mcase c z)
            → _≡_ {A = AKey} (σ , κ) (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg)
            → blockFun j κ e ≡ monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (mcase c z) → BF j κ e
    -- (T3b S6b) the lent case form's loop
    bf-lent : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} (c z : Bool)
            → lentRead ds′ F alg ≡ just (mcase c z)
            → _≡_ {A = AKey} (σ , κ) (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg)
            → blockFun j κ e ≡ lentFoldFun j (wsz E) (mcase c z) → BF j κ e
    -- (T3b S6b) the lent op form's read-only loop
    bf-lop : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
               (c : ℤ) (g : Gen) (s : Sig) (hf : Bool)
           → lentRead ds′ F alg ≡ just (mfold c g s hf)
           → _≡_ {A = AKey} (σ , κ) (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg)
           → blockFun j κ e ≡ lentFoldFun j (wsz E) (mfold c g s hf) → BF j κ e

  bf : ∀ {σ} j (κ : Key σ) e → BF j κ e
  bf j κ@(kfold ds′ F alg) e = go (monoidFold? ds′ F alg) refl (arm? κ)
    where
      go : ∀ m → monoidFold? ds′ F alg ≡ m → ArmKey κ ⊎ NotArm κ → BF j κ e
      go (just (mfold c g s hf)) q _         = bf-sum {ds′ = ds′} {F = F} {alg = alg} c g s hf q refl (block-sum j ds′ F alg e q)
      go (just (mcase c z))      q _         = bf-case {ds′ = ds′} {F = F} {alg = alg} c z q refl (block-sum j ds′ F alg e q)
      go nothing                 q (inj₁ a)  = bf-arm a
      go nothing                 q (inj₂ na) = bf-low (fold-rest j ds′ F alg e q na)
  bf j κ@(kbfold ds′ F p alg) e = go (lentRead ds′ F alg) refl (arm? κ)
    where
      go : ∀ m → lentRead ds′ F alg ≡ m → ArmKey κ ⊎ NotArm κ → BF j κ e
      go (just (mcase c z))      q _         = bf-lent {ds′ = ds′} {F = F} {alg = alg} c z q refl (block-lent j ds′ F p alg e q)
      go (just (mfold c g s hf)) q _         = bf-lop {ds′ = ds′} {F = F} {alg = alg} c g s hf q refl (block-lent j ds′ F p alg e q)
      go nothing                 q (inj₁ a)  = bf-arm a
      go nothing                 q (inj₂ na) = bf-low (lent-rest j ds′ F p alg e q na)
  bf j κ@(kfree T) e = go (arm? κ)
    where
      go : ArmKey κ ⊎ NotArm κ → BF j κ e
      go (inj₁ a)  = bf-arm a
      go (inj₂ na) = bf-low (free-rest j T e na)
  bf j (kbody1 _ _ _)   e = bf-low refl
  bf j (kbodyω _ _ _)   e = bf-low refl
  bf j (kobs _ _ _)     e = bf-low refl
  bf j κ@(kcopy T) e = go (arm? κ)
    where
      go : ArmKey κ ⊎ NotArm κ → BF j κ e
      go (inj₁ a)  = bf-arm a
      go (inj₂ na) = bf-low (copy-rest j T e na)
  bf j (ktr1 _ _ _)     e = bf-low refl
  bf j (ktrω _ _ _)     e = bf-low refl
  bf j (ktro _ _ _)     e = bf-low refl
  bf j (ktrc _ _)       e = bf-low refl
  bf j (ktrf _ _)       e = bf-low refl

  ----------------------------------------------------------------------
  -- ★ a block's function as a callee: its parameters the key's argument words, every return the
  -- key's result words
  ----------------------------------------------------------------------

  CalleeF : BSig → VFun ℕ → Set
  CalleeF σ g = length (VFun.params g) ≡ argW σ × retF (just (wsz (BSig.cod σ))) g ≡ true

  Callee : ∀ {σ} (j : ℕ) (κ : Key σ) → BIn (σ , κ) → Set
  Callee {σ} j κ e = CalleeF σ (blockFun j κ e)

  -- the image code's parameters: the key's argument words
  params-low : ∀ {σ} j (κ : Key σ) e → length (VFun.params (lowBlock j κ e)) ≡ argW σ
  params-low {bsig nothing  A B} j κ e = len-freshV (wsz A) 0
  params-low {bsig (just E) A B} j κ e =
    trans (Data.List.Properties.length-++ (proj₁ (freshV (wsz E) 0)))
          (cong₂ _+_ (len-freshV (wsz E) 0) (len-freshV (wsz A) (proj₂ (freshV (wsz E) 0))))

  -- ★ what the image code owes as a callee: every return the key's result words
  LowRet : Set
  LowRet = ∀ {σ} j (κ : Key σ) e → retF (just (wsz (BSig.cod σ))) (lowBlock j κ e) ≡ true

  -- …and what another arm's function owes as one
  ArmRet : Set
  ArmRet = ∀ {σ} j (κ : Key σ) e → ArmKey κ → Callee j κ e

  -- (`monoidFold?` read a list of words into an `Int`: the schema's widths are the key's; over the
  -- cell's width a variable, so each user's spelling of it is substituted, never compared)
  -- (the callee shape depends on the block function alone)
  sum-callee′ : ∀ {F} E j wC c g s hf → CalleeF (bsig (just E) (μt F) (Bt int)) (monoidFoldFun j (wsz E) wC (mfold c g s hf))
  sum-callee′ E j wC c g s hf =
    trans (Data.List.Properties.length-++ (Data.List.upTo (wsz E))) (cong (_+ 1) (Data.List.Properties.length-upTo (wsz E)))
    , ret1 c g hf
    where
      ret1 : ∀ c g hf → retF (just 1) (monoidFoldFun j (wsz E) wC (mfold c g s hf)) ≡ true
      ret1 (+_ zero)    g-head    hf = refl
      ret1 (+_ zero)    (g-lit _) hf = refl
      ret1 (+_ (suc n)) g-head    hf = refl
      ret1 (+_ (suc n)) (g-lit _) hf = refl
      ret1 -[1+ n ]     g-head    hf = refl
      ret1 -[1+ n ]     (g-lit _) hf = refl

  sum-callee : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) j wC c g s hf → MonoidInv ds′ F alg (mfold c g s hf)
             → CalleeF (bsig (just E) (μt F) A) (monoidFoldFun j (wsz E) wC (mfold c g s hf))
  sum-callee ds′ F {E} alg j wC c g s hf (monoid-inv _) = sum-callee′ {F} E j wC c g s hf
  sum-callee ds′ F {E} alg j wC c g s hf (monoid-nat _) = sum-callee′ {F} E j wC c g s hf

  -- (S6a) the case form's: a list of `Unit + Unit` into `Unit + Unit`, one word
  case-callee : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) j wC c z → MonoidInv ds′ F alg (mcase c z)
              → CalleeF (bsig (just E) (μt F) A) (monoidFoldFun j (wsz E) wC (mcase c z))
  case-callee ds′ F {E} alg j wC c z (monoid-case ca) =
    trans (Data.List.Properties.length-++ (Data.List.upTo (wsz E))) (cong (_+ 1) (Data.List.Properties.length-upTo (wsz E)))
    , ret1 c z
    where
      ret1 : ∀ c z → retF (just 1) (monoidFoldFun j (wsz E) wC (mcase c z)) ≡ true
      ret1 false false = refl
      ret1 false true  = refl
      ret1 true  false = refl
      ret1 true  true  = refl

  -- (S6b) the lent case form's: the lent pair's words (the list, then `E`'s), `Unit + Unit` out, one word
  lent-callee : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) j c z → LentInv ds′ F alg (mcase c z)
              → CalleeF (bsig (just (μt F ⊗t E)) One A) (lentFoldFun j (wsz E) (mcase c z))
  lent-callee ds′ F {E} alg j c z (lent-case _ _) =
    trans (cong suc (Data.List.Properties.length-upTo (wsz E))) (sym (Data.Nat.Properties.+-identityʳ (suc (wsz E))))
    , ret1 c z
    where
      ret1 : ∀ c z → retF (just 1) (lentFoldFun j (wsz E) (mcase c z)) ≡ true
      ret1 false false = refl
      ret1 false true  = refl
      ret1 true  false = refl
      ret1 true  true  = refl

  -- (the callee shape depends on the block function alone)
  lop-callee′ : ∀ {F} E j c g s hf → CalleeF (bsig (just (μt F ⊗t E)) One (Bt int)) (lentFoldFun j (wsz E) (mfold c g s hf))
  lop-callee′ E j c g s hf =
    trans (cong suc (Data.List.Properties.length-upTo (wsz E))) (sym (Data.Nat.Properties.+-identityʳ (suc (wsz E))))
    , ret1 c g hf
    where
      ret1 : ∀ c g hf → retF (just 1) (lentFoldFun j (wsz E) (mfold c g s hf)) ≡ true
      ret1 (+_ zero)    g-head    hf = refl
      ret1 (+_ zero)    (g-lit _) hf = refl
      ret1 (+_ (suc n)) g-head    hf = refl
      ret1 (+_ (suc n)) (g-lit _) hf = refl
      ret1 -[1+ n ]     g-head    hf = refl
      ret1 -[1+ n ]     (g-lit _) hf = refl

  -- (S6b) the lent op form's: the lent pair's words, an `Int` out, one word
  lop-callee : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) j c g s hf → LentInv ds′ F alg (mfold c g s hf)
             → CalleeF (bsig (just (μt F ⊗t E)) One A) (lentFoldFun j (wsz E) (mfold c g s hf))
  lop-callee ds′ F {E} alg j c g s hf (lent-op _ _) = lop-callee′ {F} E j c g s hf
  lop-callee ds′ F {E} alg j c g s hf (lent-nat _ _) = lop-callee′ {F} E j c g s hf

  calleeF-eq : ∀ σ {g h : VFun ℕ} → g ≡ h → CalleeF σ h → CalleeF σ g
  calleeF-eq σ refl x = x

  callee-of : LowRet × ArmRet → ∀ {σ} j {κ : Key σ} {e} → BF j κ e → Callee j κ e
  callee-of (R , _) {σ} j {κ} {e} (bf-low q) = calleeF-eq σ q (params-low j κ e , R j κ e)
  callee-of (_ , A) j {κ} {e} (bf-arm a) = A j κ e a
  callee-of R j (bf-sum {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c g s hf q refl eq) =
    calleeF-eq (bsig (just E) (μt F) A) eq
      (sum-callee ds′ F {E} {A} alg j (cellW (muLay F) (wsz (LF∙ F (μt F)))) c g s hf (monoidFold-inv {E = E} {A = A} ds′ F alg q))

  callee-of R j (bf-case {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c z q refl eq) =
    calleeF-eq (bsig (just E) (μt F) A) eq
      (case-callee ds′ F {E} {A} alg j (cellW (muLay F) (wsz (LF∙ F (μt F)))) c z (monoidFold-inv {E = E} {A = A} ds′ F alg q))

  callee-of R j (bf-lent {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c z q refl eq) =
    calleeF-eq (bsig (just (μt F ⊗t E)) One A) eq (lent-callee ds′ F {E} {A} alg j c z (lentRead-inv ds′ F alg q))

  callee-of R j (bf-lop {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c g s hf q refl eq) =
    calleeF-eq (bsig (just (μt F ⊗t E)) One A) eq (lop-callee ds′ F {E} {A} alg j c g s hf (lentRead-inv ds′ F alg q))

  -- ★★ every block's function a callee of its key's widths
  callee-all : LowRet × ArmRet → ∀ {σ} j (κ : Key σ) e → Callee j κ e
  callee-all R j κ e = callee-of R j (bf j κ e)

  ----------------------------------------------------------------------
  -- ★★ THE SHAPE OF EVERY KEY'S BLOCK FUNCTION, over any program `VP`
  ----------------------------------------------------------------------

  module Sh (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) where
    open Once.LinCore.VCode.Check.FromShape.Sh fmt {FS} ldConst VP using (Shape)
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    -- (`Shape` wrapped in a record: a record type is injective, so a `Shape` of an unknown function is
    -- solved by unification, never unfolded into the liveness rounds of a stuck one)
    record ShR (g : VFun ℕ) : Set where
      constructor ⟪_⟫
      field sh : Shape g

    -- the schema's, whole
    sum-shape : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) j wC c g s hf
              → monoidFold? ds′ F alg ≡ just (mfold c g s hf) → ShR (monoidFoldFun j (wsz E) wC (mfold c g s hf))
    sum-shape {Γ′} ds′ F {E} {A} alg j wC c g s hf q = ⟪
      At.closed c g hf , At.uniq c g hf , At.targets c g hf , At.calls VP c g hf
      , SS.VopAt.allI-sum ldConst j (wsz E) wC s (addS (monoidFold-inv {E = E} {A = A} ds′ F alg q)) c g hf ⟫
      where
        module At = SS.At j (wsz E) wC s
        addS : ∀ {F′ A′} {alg′ : Tm Γ′ E (LF∙ F′ A′) A′} → MonoidInv ds′ F′ alg′ (mfold c g s hf) → isAdd s ≡ true
        addS (monoid-inv sa) = MonoidAlg.addS sa
        addS (monoid-nat na) = NatAlg.addS na

    -- (S6a) the case form's, whole
    case-shape : ∀ j wE wC c z → ShR (monoidFoldFun j wE wC (mcase c z))
    case-shape j wE wC c z = ⟪ At.closed c z , At.uniq c z , At.targets c z , At.calls VP c z , SC.VopAt.allI-case ldConst j wE wC c z ⟫
      where
        module At = SC.At j wE wC

    -- (S6b) the lent case form's, whole
    lent-shape : ∀ j wE c z → ShR (lentFoldFun j wE (mcase c z))
    lent-shape j wE c z = ⟪ At.closed c z , At.uniq c z , At.targets c z , At.calls VP c z , SL.VopAt.allI-lent ldConst j wE c z ⟫
      where
        module At = SL.At j wE

    -- (S6b) the lent op form's, whole
    lop-shape : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) j c g s hf
              → lentRead ds′ F alg ≡ just (mfold c g s hf) → ShR (lentFoldFun j (wsz E) (mfold c g s hf))
    lop-shape {Γ′} ds′ F {E} {A} alg j c g s hf q = ⟪
      At.closed c g hf , At.uniq c g hf , At.targets c g hf , At.calls VP c g hf
      , SO.VopAt.allI-lop ldConst j (wsz E) s (addS (lentRead-inv ds′ F alg q)) c g hf ⟫
      where
        module At = SO.At j (wsz E) s
        addS : ∀ {F′ A′} {alg′ : Tm Γ′ (LF∙ F′ (μt F′) ⊗t E) (LF∙ (shapeF F′) A′) A′} → LentInv ds′ F′ alg′ (mfold c g s hf) → isAdd s ≡ true
        addS (lent-op _ sa) = MonoidAlg.addS sa
        addS (lent-nat _ na) = NatAlg.addS na

    -- ★ what the image code owes, per key
    LowSh : Set
    LowSh = ∀ {σ} j (κ : Key σ) e → Shape (lowBlock j κ e)

    -- …and another arm's function, where its instructions are the ones covered (`vopI`: no word pushed, no free list
    -- held in a register; the programs with those are owed whole)
    ArmSh : Set
    ArmSh = ∀ {σ} j (κ : Key σ) e → ArmKey κ → allIF vopI (blockFun j κ e) ≡ true → Shape (blockFun j κ e)

    shape-eq : ∀ {g h : VFun ℕ} → g ≡ h → ShR h → ShR g
    shape-eq refl x = x

    shape-of : LowSh × ArmSh → ∀ {σ} j {κ : Key σ} {e} → BF j κ e → allIF vopI (blockFun j κ e) ≡ true → ShR (blockFun j κ e)
    shape-of (L , _) j {κ} {e} (bf-low q) np = shape-eq q ⟪ L j κ e ⟫
    shape-of (_ , A) j {κ} {e} (bf-arm a) np = ⟪ A j κ e a np ⟫
    shape-of L j (bf-sum {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c g s hf q eκ eq) np =
      shape-eq eq (sum-shape ds′ F {E} {A} alg j (cellW (muLay F) (wsz (LF∙ F (μt F)))) c g s hf q)

    shape-of L j (bf-case {F = F} {E = E} c z q eκ eq) np =
      shape-eq eq (case-shape j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) c z)

    shape-of L j (bf-lent {E = E} c z q eκ eq) np =
      shape-eq eq (lent-shape j (wsz E) c z)

    shape-of L j (bf-lop {ds′ = ds′} {F = F} {E = E} {A = A} {alg = alg} c g s hf q eκ eq) np =
      shape-eq eq (lop-shape ds′ F {E} {A} alg j c g s hf q)

    -- ★★ every key's block function
    block-shape : LowSh × ArmSh → ∀ {σ} j (κ : Key σ) e → allIF vopI (blockFun j κ e) ≡ true → Shape (blockFun j κ e)
    block-shape L j κ e np = ShR.sh (shape-of L j (bf j κ e) np)
