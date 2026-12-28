-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.WhichCall (was `VBaseCall`, T4b) — plan 0.159 R2b (D710): ★ WHICH CALL THE ARM
-- TAKES. A call's key is a recognised monoid fold (`SumKey`: `kfold` of
-- `LIST` whose algebra `monoidFold?` reads as the op form, `sk`; or, T3b S6a, of `BLIST` read as the
-- case form, `ck`; T3b S6b, a lent fold read by `Recognise.Verdict.lentRead`: of `BLIST`, `lk`; of `LIST b`, `lo`;
-- D798, of a counter, `ln`) or not
-- (`NotSum`), decided on the key (`sum?`): `monoidFold-inv` (`lentRead-inv`) makes the functor `LIST`
-- (`BLIST`) when the reading succeeds. The base simulation's call case dispatches on
-- it: a recognised fold runs its arm (`VCode.Sim.Base.FoldCall.land-sum`, `land-case`), any other
-- call is the lowering's general call (an obligation). A third class (`ArmKey`, plan 0.159): a key whose block is
-- another arm, its landing owed to the arm's proof (`VCode.Sim.Base.Assembly.BB.Owed.o-arm`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Nullary.Decidable.Core
open import Data.Empty using (⊥; ⊥-elim)
import Data.Unit
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Sim.Base.WhichCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt; Sig; shapeF; lentOn)
open import Data.Bool.Base using (Bool)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?)
open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; BLIST; BOOL; NAT; monoidFold-inv; monoid-inv; monoid-case; monoid-nat)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead; store-map; forward-monoid; general)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (verdictOf; treeOf; listOf; recOn; genOf; listOn; walkOn)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (treeFold?)
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (cong)
import Data.Bool.Base
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (lentRead-inv; lent-case; lent-op; lent-nat)

-- ★ a recognised list sum fold's key
data SumKey : ∀ {σ : BSig} → Key σ → Set where
  sk : ∀ {Γ′} {ds′ : Defs Γ′} {E b} {alg : Tm Γ′ E (LF∙ (LIST b) (Bt int)) (Bt int)} {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → monoidFold? ds′ (LIST b) alg ≡ just (mfold c g s hf) → SumKey (kfold {at = pa} ds′ (LIST b) alg)
  ck : ∀ {Γ′} {ds′ : Defs Γ′} {E} {alg : Tm Γ′ E (LF∙ BLIST BOOL) BOOL} {c z : Bool} {pa : SrcPath}
     → monoidFold? ds′ BLIST alg ≡ just (mcase c z) → SumKey (kfold {at = pa} ds′ BLIST alg)
  -- (D798) an owned fold of a counter that `monoidFold?` reads (the op form over a literal)
  sn : ∀ {Γ′} {ds′ : Defs Γ′} {E} {alg : Tm Γ′ E (LF∙ NAT (Bt int)) (Bt int)} {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → monoidFold? ds′ NAT alg ≡ just (mfold c g s hf) → SumKey (kfold {at = pa} ds′ NAT alg)
  -- (T3b S6b) a lent fold of `BLIST` that `Recognise.Verdict.lentRead` reads (the case form)
  lk : ∀ {Γ′} {ds′ : Defs Γ′} {E} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL} {c z : Bool} {pa : SrcPath}
     → lentRead ds′ BLIST alg ≡ just (mcase c z) → SumKey (kbfold {at = pa} ds′ BLIST p alg)
  -- (T3b S6b) a lent fold of `LIST b` that it reads (the op form)
  lo : ∀ {Γ′} {ds′ : Defs Γ′} {E b} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int)}
         {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → lentRead ds′ (LIST b) alg ≡ just (mfold c g s hf) → SumKey (kbfold {at = pa} ds′ (LIST b) p alg)
  -- (D798) a lent fold of a counter that it reads (the op form over a literal)
  ln : ∀ {Γ′} {ds′ : Defs Γ′} {E} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int)}
         {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → lentRead ds′ NAT alg ≡ just (mfold c g s hf) → SumKey (kbfold {at = pa} ds′ NAT p alg)

NotSum : ∀ {σ : BSig} → Key σ → Set
NotSum κ = SumKey κ → ⊥

private
  just≢nothing : ∀ {X : Set} {x : X} → just x ≡ nothing → ⊥
  just≢nothing ()
  t≢f : true ≡ false → ⊥
  t≢f ()

  -- the fold's reading, with its equation
  fold? : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (m : Maybe MonoidFold)
        → monoidFold? ds′ F alg ≡ m → SumKey (kfold {at = pa} ds′ F alg) ⊎ NotSum (kfold {at = pa} ds′ F alg)
  fold? ds′ F alg (just (mfold c g s hf)) q = case monoidFold-inv ds′ F alg q of λ where
    (monoid-inv _) → inj₁ (sk q)
    (monoid-nat _) → inj₁ (sn q)
  fold? ds′ F alg (just (mcase c z)) q = case monoidFold-inv ds′ F alg q of λ where
    (monoid-case _) → inj₁ (ck q)
  fold? ds′ F alg nothing q = inj₂ λ where
    (sk q′) → just≢nothing (trans (sym q′) q)
    (ck q′) → just≢nothing (trans (sym q′) q)
    (sn q′) → just≢nothing (trans (sym q′) q)

  -- the lent fold's reading, with its equation
  lfold? : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
           (m : Maybe MonoidFold) → lentRead ds′ F alg ≡ m → SumKey (kbfold {at = pa} ds′ F p alg) ⊎ NotSum (kbfold {at = pa} ds′ F p alg)
  lfold? ds′ F p alg (just r) q = case lentRead-inv ds′ F alg q of λ where
    (lent-case _ _) → inj₁ (lk q)
    (lent-op _ _)   → inj₁ (lo q)
    (lent-nat _ _)  → inj₁ (ln q)
  lfold? ds′ F p alg nothing q = inj₂ λ where
    (lk q′) → just≢nothing (trans (sym q′) q)
    (lo q′) → just≢nothing (trans (sym q′) q)
    (ln q′) → just≢nothing (trans (sym q′) q)

-- ★ the decision, on the key
sum? : ∀ {σ : BSig} (κ : Key σ) → SumKey κ ⊎ NotSum κ
sum? (kbody1 _ _ _)       = inj₂ λ ()
sum? (kbodyω _ _ _)       = inj₂ λ ()
sum? (kfold ds′ F alg)    = fold? ds′ F alg (monoidFold? ds′ F alg) refl
sum? (kbfold ds′ F p alg) = lfold? ds′ F p alg (lentRead ds′ F alg) refl
sum? (kobs _ _ _)         = inj₂ λ ()
sum? (kcopy _)            = inj₂ λ ()
sum? (kfree _)            = inj₂ λ ()
sum? (ktr1 _ _ _)         = inj₂ λ ()
sum? (ktrω _ _ _)         = inj₂ λ ()
sum? (ktro _ _ _)         = inj₂ λ ()
sum? (ktrc _ _)           = inj₂ λ ()
sum? (ktrf _ _)           = inj₂ λ ()

-- ★ plan 0.159 P2–P11: a key whose block may be another arm: a fold the store recogniser reads (a map, a scan, a
-- filter, an expansion, a right fold), a tree's free, or (arm 2 B) a fold the tree recursion takes (`recOn`)
data ArmKey : ∀ {σ : BSig} → Key σ → Set where
  store-key : ∀ {σ : BSig} {κ : Key σ} {m} → verdictOf κ ≡ just (store-map m) → ArmKey κ
  rec-key   : ∀ {σ : BSig} {κ : Key σ} → recOn κ ≡ true → ArmKey κ
  tree-key  : ∀ {F pq} → treeOf F ≡ just pq → ArmKey (kfree (μt F))
  -- (the drop of an owned list) a list's free (`Lowering.listFreeOr`: the hand's freeL), no tree's
  lfree-key : ∀ {F} → treeOf F ≡ nothing → listOf F ≡ true → ArmKey (kfree (μt F))
  -- (the other tree walks, drop D1) a tree's copy (`Lowering.treeCopyOr`: the lent tree map's copy at the identity)
  copy-key  : ∀ {F pq} → treeOf F ≡ just pq → ArmKey (kcopy (μt F))
  -- (plan 0.159 arm 5 B0) a fold the list write takes (`listOn`, `Lowering.listArm?`)
  list-key  : ∀ {σ : BSig} {κ : Key σ} → listOn κ ≡ true → ArmKey κ
  -- (plan 0.159, the other tree walks B0) a fold a tree walk takes (`walkOn`, `Lowering.walkArm?`, `lentWalkArm?`)
  walk-key  : ∀ {σ : BSig} {κ : Key σ} → walkOn κ ≡ true → ArmKey κ

-- (arm 2 B) an arm key other than the recursion's: what `Shape.OwedArmLands.arm-lands-owed` still covers
NonRec : ∀ {σ : BSig} {κ : Key σ} → ArmKey κ → Set
NonRec (store-key _) = Data.Unit.⊤
NonRec (tree-key _)  = Data.Unit.⊤
NonRec (copy-key _)  = Data.Unit.⊤
NonRec (lfree-key _ _) = ⊥
NonRec (rec-key _)   = ⊥
NonRec (list-key _)  = Data.Unit.⊤
NonRec (walk-key _)  = Data.Unit.⊤

NotArm : ∀ {σ : BSig} → Key σ → Set
NotArm κ = ArmKey κ → ⊥

private
  -- a fold's key: a store map's, else the recursion's, else neither (`no`: a fold's key is no tree's free)
  NoFold : ∀ {σ : BSig} → Key σ → Set
  NoFold κ = ∀ {v} → verdictOf κ ≡ v → recOn κ ≡ false → (∀ {m} → v ≡ just (store-map m) → ⊥) → NotArm κ

  verdict? : ∀ {σ : BSig} (κ : Key σ) v → verdictOf κ ≡ v → ∀ b → recOn κ ≡ b → NoFold κ → ArmKey κ ⊎ NotArm κ
  verdict? κ (just (store-map m))      q b     r no = inj₁ (store-key q)
  verdict? κ (just (forward-monoid m)) q true  r no = inj₁ (rec-key r)
  verdict? κ (just (general w))        q true  r no = inj₁ (rec-key r)
  verdict? κ nothing                   q true  r no = inj₁ (rec-key r)
  verdict? κ (just (forward-monoid m)) q false r no = inj₂ (no q r λ ())
  verdict? κ (just (general w))        q false r no = inj₂ (no q r λ ())
  verdict? κ nothing                   q false r no = inj₂ (no q r λ ())

  -- (a list's free, the tree's fallback)
  list? : ∀ F → treeOf F ≡ nothing → ∀ b → listOf F ≡ b → ArmKey (kfree (μt F)) ⊎ NotArm (kfree (μt F))
  list? F q true  r = inj₁ (lfree-key q r)
  list? F q false r = inj₂ λ where
    (store-key ())
    (rec-key ())
    (list-key ())
    (walk-key ())
    (tree-key q′) → just≢nothing (trans (sym q′) q)
    (lfree-key _ r′) → t≢f (trans (sym r′) r)

  tree? : ∀ F m → treeOf F ≡ m → ArmKey (kfree (μt F)) ⊎ NotArm (kfree (μt F))
  tree? F (just pq) q = inj₁ (tree-key q)
  tree? F nothing   q = list? F q (listOf F) refl

  -- (drop D1) a tree's copy, as its free
  treeC? : ∀ F m → treeOf F ≡ m → ArmKey (kcopy (μt F)) ⊎ NotArm (kcopy (μt F))
  treeC? F (just pq) q = inj₁ (copy-key q)
  treeC? F nothing   q = inj₂ λ where
    (store-key ())
    (rec-key ())
    (list-key ())
    (walk-key ())
    (copy-key q′) → just≢nothing (trans (sym q′) q)

  copy? : ∀ T → ArmKey (kcopy T) ⊎ NotArm (kcopy T)
  copy? (μt F)   = treeC? F (treeOf F) refl
  copy? One      = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? Zero     = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (A ⊗t B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (A ⊕t B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (Ct l X) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (Fn m g A B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (Nu F)   = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  copy? (Bt b)   = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())

  free? : ∀ T → ArmKey (kfree T) ⊎ NotArm (kfree T)
  free? (μt F)   = tree? F (treeOf F) refl
  free? One      = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? Zero     = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (A ⊗t B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (A ⊕t B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (Ct l X) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (Fn m g A B) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (Nu F)   = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
  free? (Bt b)   = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())

-- a key no arm's: the recursion does not take it
rec-off : ∀ {σ : BSig} {κ : Key σ} → NotArm κ → recOn κ ≡ false
rec-off {κ = κ} na = by (recOn κ) refl
  where
    by : ∀ b → recOn κ ≡ b → recOn κ ≡ false
    by false e = e
    by true  e = ⊥-elim (na (rec-key e))

-- ★ the decision, on the key
arm? : ∀ {σ : BSig} (κ : Key σ) → ArmKey κ ⊎ NotArm κ
arm? κ@(kfold ds′ F alg)    = walked (walkOn κ) refl
  where
    -- (the other tree walks B0) a walk's, else (plan 0.159 arm 5 B0) the list write's, else as a lent fold's
    walked : ∀ b → walkOn κ ≡ b → ArmKey κ ⊎ NotArm κ
    listed : ∀ b → listOn κ ≡ b → walkOn κ ≡ false → ArmKey κ ⊎ NotArm κ
    walked true  w = inj₁ (walk-key w)
    walked false w = listed (listOn κ) refl w
    listed true  l w = inj₁ (list-key l)
    listed false l w = verdict? κ (verdictOf κ) refl (recOn κ) refl λ q r n → λ where
      (store-key q′) → n (trans (sym q) q′)
      (rec-key r′)   → case trans (sym r′) r of λ ()
      (list-key l′)  → case trans (sym l′) l of λ ()
      (walk-key w′)  → case trans (sym w′) w of λ ()
arm? κ@(kbfold ds′ F p alg) = walked (walkOn κ) refl
  where
    -- (the other tree walks B0) a lent walk's, else (plan 0.159 arm 6 B0) the lent list write's, else as before
    walked : ∀ b → walkOn κ ≡ b → ArmKey κ ⊎ NotArm κ
    listed : ∀ b → listOn κ ≡ b → walkOn κ ≡ false → ArmKey κ ⊎ NotArm κ
    walked true  w = inj₁ (walk-key w)
    walked false w = listed (listOn κ) refl w
    listed true  l w = inj₁ (list-key l)
    listed false l w = verdict? κ (verdictOf κ) refl (recOn κ) refl λ q r n → λ where
      (store-key q′) → n (trans (sym q) q′)
      (rec-key r′)   → case trans (sym r′) r of λ ()
      (list-key l′)  → case trans (sym l′) l of λ ()
      (walk-key w′)  → case trans (sym w′) w of λ ()
arm? (kfree T)              = free? T
arm? (kbody1 _ _ _) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (kbodyω _ _ _) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (kobs _ _ _  ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (kcopy T)              = copy? T
arm? (ktr1 _ _ _  ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (ktrω _ _ _  ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (ktro _ _ _  ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (ktrc _ _    ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())
arm? (ktrf _ _    ) = inj₂ λ where (store-key ()); (rec-key ()); (list-key ()); (walk-key ())

-- ★ (arm 2 B) a store map's key or a tree's free is no recursion's (`NonRec`): the recursion takes neither
private
  ∧-l : ∀ {a b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  gen-store : ∀ {v m} → v ≡ just (store-map m) → genOf v ≡ true → ⊥
  gen-store refl ()

  store-rec : ∀ {σ : BSig} {κ : Key σ} {m} → verdictOf κ ≡ just (store-map m) → recOn κ ≡ true → ⊥
  store-rec {κ = kfold _ _ _}    q r = gen-store q (∧-l r)
  store-rec {κ = kbfold _ _ _ _} q r = gen-store q (∧-l r)
  store-rec {κ = kbody1 _ _ _} () r
  store-rec {κ = kbodyω _ _ _} () r
  store-rec {κ = kobs _ _ _} () r
  store-rec {κ = kcopy _} () r
  store-rec {κ = kfree _} () r
  store-rec {κ = ktr1 _ _ _} () r
  store-rec {κ = ktrω _ _ _} () r
  store-rec {κ = ktro _ _ _} () r
  store-rec {κ = ktrc _ _} () r
  store-rec {κ = ktrf _ _} () r

  -- (plan 0.159 arm 5 B0) the list write takes a written list, the recursion none
  ∧-r : ∀ {a b} → a Data.Bool.Base.∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  jn : ∀ {X : Set} (m : Data.Maybe.Maybe X) → Data.Maybe.is-just m ≡ true → Data.Maybe.is-nothing m ≡ true → ⊥
  jn (just _) _  ()
  jn nothing  () _

  list-rec : ∀ {σ : BSig} {κ : Key σ} → listOn κ ≡ true → recOn κ ≡ true → ⊥
  list-rec {κ = κ@(kfold ds F alg)} l r =
    jn (listWrite? ds F alg)
       (∧-r {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} l))
       (∧-l {a = Data.Maybe.is-nothing (listWrite? ds F alg)}
            (∧-r {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} r)))
  list-rec {κ = κ@(kbfold ds F p alg)} l r =
    jn (listWrite? ds F alg)
       (∧-r {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} l))
       (∧-l {a = Data.Maybe.is-nothing (listWrite? ds F alg)}
            (∧-r {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} r)))
  list-rec {κ = kbody1 _ _ _} () r
  list-rec {κ = kbodyω _ _ _} () r
  list-rec {κ = kobs _ _ _} () r
  list-rec {κ = kcopy _} () r
  list-rec {κ = kfree _} () r
  list-rec {κ = ktr1 _ _ _} () r
  list-rec {κ = ktrω _ _ _} () r
  list-rec {κ = ktro _ _ _} () r
  list-rec {κ = ktrc _ _} () r
  list-rec {κ = ktrf _ _} () r

private
  -- (the other tree walks B0) a walk takes a tree's fold, the recursion none
  walk-rec : ∀ {σ : BSig} {κ : Key σ} → walkOn κ ≡ true → recOn κ ≡ true → ⊥
  walk-rec {κ = κ@(kfold ds F alg)} w r =
    jn (treeFold? ds F alg) (∧-r {a = genOf (verdictOf κ)} w) (∧-l {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} r))
  walk-rec {κ = κ@(kbfold ds F p alg)} w r =
    jn (treeFold? ds F alg) (∧-r {a = genOf (verdictOf κ)} w) (∧-l {a = Data.Maybe.is-nothing (treeFold? ds F alg)} (∧-r {a = genOf (verdictOf κ)} r))
  walk-rec {κ = kbody1 _ _ _} () r
  walk-rec {κ = kbodyω _ _ _} () r
  walk-rec {κ = kobs _ _ _} () r
  walk-rec {κ = kcopy _} () r
  walk-rec {κ = kfree _} () r
  walk-rec {κ = ktr1 _ _ _} () r
  walk-rec {κ = ktrω _ _ _} () r
  walk-rec {κ = ktro _ _ _} () r
  walk-rec {κ = ktrc _ _} () r
  walk-rec {κ = ktrf _ _} () r

nonrec-rec : ∀ {σ : BSig} {κ : Key σ} (ak : ArmKey κ) → NonRec ak → recOn κ ≡ true → ⊥
nonrec-rec (store-key q) _ r  = store-rec q r
nonrec-rec (tree-key q)  _ ()
nonrec-rec (rec-key _)   () r
nonrec-rec (lfree-key _ _) () r
nonrec-rec {κ = κ} (list-key l)  _ r  = list-rec {κ = κ} l r
nonrec-rec {κ = κ} (walk-key w)  _ r  = walk-rec {κ = κ} w r

-- ★ (the drop of an owned list) a list's free: the key whose call lands by its own proof (`Shape.ListFreeLands`), so a
-- universe's decisions (`Shape.NoArm.RecArm`) take it beside the recursion's
data LFree : ∀ {σ : BSig} → Key σ → Set where
  lf : ∀ {F} → treeOf F ≡ nothing → listOf F ≡ true → LFree (kfree (μt F))

private
  lfreeF? : ∀ F m → treeOf F ≡ m → ∀ b → listOf F ≡ b → Relation.Nullary.Decidable.Core.Dec (LFree (kfree (μt F)))
  lfreeF? F nothing   q true  r = Relation.Nullary.Decidable.Core.yes (lf q r)
  lfreeF? F nothing   q false r = Relation.Nullary.Decidable.Core.no λ { (lf q′ r′) → t≢f (trans (sym r′) r) }
  lfreeF? F (just pq) q b     r = Relation.Nullary.Decidable.Core.no λ { (lf q′ r′) → just≢nothing (trans (sym q) q′) }

  lfreeT? : ∀ T → Relation.Nullary.Decidable.Core.Dec (LFree (kfree T))
  lfreeT? (μt F)       = lfreeF? F (treeOf F) refl (listOf F) refl
  lfreeT? One          = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? Zero         = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (A ⊗t B)     = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (A ⊕t B)     = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (Ct l X)     = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (Fn m g A B) = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (Nu F)       = Relation.Nullary.Decidable.Core.no λ ()
  lfreeT? (Bt b)       = Relation.Nullary.Decidable.Core.no λ ()

lfree? : ∀ {σ : BSig} (κ : Key σ) → Relation.Nullary.Decidable.Core.Dec (LFree κ)
lfree? (kfree T)          = lfreeT? T
lfree? (kbody1 _ _ _)     = Relation.Nullary.Decidable.Core.no λ ()
lfree? (kbodyω _ _ _)     = Relation.Nullary.Decidable.Core.no λ ()
lfree? (kfold _ _ _)      = Relation.Nullary.Decidable.Core.no λ ()
lfree? (kbfold _ _ _ _)   = Relation.Nullary.Decidable.Core.no λ ()
lfree? (kobs _ _ _)       = Relation.Nullary.Decidable.Core.no λ ()
lfree? (kcopy _)          = Relation.Nullary.Decidable.Core.no λ ()
lfree? (ktr1 _ _ _)       = Relation.Nullary.Decidable.Core.no λ ()
lfree? (ktrω _ _ _)       = Relation.Nullary.Decidable.Core.no λ ()
lfree? (ktro _ _ _)       = Relation.Nullary.Decidable.Core.no λ ()
lfree? (ktrc _ _)         = Relation.Nullary.Decidable.Core.no λ ()
lfree? (ktrf _ _)         = Relation.Nullary.Decidable.Core.no λ ()

-- ★ no other arm key's block is a list's free
nonrec-lf : ∀ {σ : BSig} {κ : Key σ} (ak : ArmKey κ) → NonRec ak → LFree κ → ⊥
nonrec-lf (store-key ()) _ (lf q r)
nonrec-lf (tree-key q′)  _ (lf q r) = just≢nothing (trans (sym q′) q)
nonrec-lf (rec-key _)    () _
nonrec-lf (list-key ())  _ (lf q r)
nonrec-lf (walk-key ())  _ (lf q r)
nonrec-lf (lfree-key _ _) () _
