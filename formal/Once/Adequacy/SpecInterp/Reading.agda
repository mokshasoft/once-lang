{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.SpecInterp.Reading (of `SpecSig`, plan 0.111 S5) — a Spec
-- Interpretation, read as the compiler's (`SpecInterp`): which declaration of
-- Σ each reading is of.
--
-- The compiler finds a declaration by its RENDERED name (`showCanonical`); the
-- reading is the declaration's when no two of Σ's declarations render alike
-- (`uniq`). Each reading of `toImpl` is first described by the declaration it
-- comes from (`PureG`, `AnsG`), then pinned to it by that uniqueness. No
-- source semantics here: the back end reads this half (`CPU.DeclaredReads`),
-- and the back end does not depend on the front end (`make layer-gate`).
------------------------------------------------------------------------

open import Data.List using (List; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Name using (showCanonical)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Signature using (Signature; WellFormed; Decl)
import Once.Spec.Observation as Obs

module Once.Adequacy.SpecInterp.Reading
  (Σ : Signature) (wf : WellFormed Σ) (J : Obs.Interp Σ)
  (uniq : Unique (map (λ d → showCanonical (Decl.name d)) Σ)) (fmt : TargetNum) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
open import Relation.Nullary using (yes)
open import Once.Spec.Word using (Carrier)
import Once.IR.Semantics.Value Carrier Carrier as M
import Once.Spec.Type as T
import Once.Type.Concrete as LW
import Once.Spec.Type as LW
open import Once.IR.Semantics.Event using (SigOpEvent; toEvent; baseOf; valOf)
open import Once.Contract using (Key; key; valueKeys; answerKeys; value-step; answer-step; module Key)
open Key using (kdom; kcod; kname)
import Once.Spec.Signature as S
open S using (constant; value; operation; _∶_; argAt; NotEmpty; notEmpty?; op)
open Obs Σ using (Model; World; module Model; module World)
import Once.Adequacy.SpecInterp as SI
open SI using (declTy; ⌞_⌟)
open import Once.Core.Decl using (toISig)

private
  sname : Decl → String
  sname d = showCanonical (Decl.name d)

  mo : Model
  mo = Obs.Interp.model J

  w : World
  w = Obs.Interp.world J

------------------------------------------------------------------------
-- Σ's declarations, by rendered name
------------------------------------------------------------------------

-- Two declarations of a list with distinct rendered names, rendered alike,
-- are one.
one-decl : ∀ {Σ′ : Signature} → Unique (map sname Σ′) → ∀ {d₁ d₂} (m₁ : d₁ ∈ Σ′) (m₂ : d₂ ∈ Σ′)
         → sname d₁ ≡ sname d₂ → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ′} (d₁ , m₁) (d₂ , m₂)
one-decl (h ∷ u) (here refl) (here refl) e = refl
one-decl (h ∷ u) (here refl) (there m₂)  e = ⊥-elim (All.lookup h (∈-map⁺ sname m₂) e)
one-decl (h ∷ u) (there m₁)  (here refl) e = ⊥-elim (All.lookup h (∈-map⁺ sname m₁) (sym e))
one-decl (h ∷ u) (there m₁)  (there m₂)  e = cong (λ { (d , m) → d , there m }) (one-decl u m₁ m₂ e)

-- A compiler declaration is a Spec one, at its type read as the compiler's.
mem-view : ∀ {Σ′ : Signature} {s A} → (s , A) ∈ toISig Σ′
         → Σ[ d ∈ Decl ] (d ∈ Σ′) × (sname d ≡ s) × (declTy (Decl.type d) ≡ A)
mem-view {(c ∶ t) ∷ Σ′} (here refl) = (c ∶ t) , here refl , refl , refl
mem-view {_ ∷ Σ′} (there m) = let (d , md , es , eA) = mem-view {Σ′} m in d , there md , es , eA

wf-at : ∀ {Σ′ : Signature} → WellFormed Σ′ → ∀ {d} → d ∈ Σ′ → S.WellFormedDecl (Decl.type d)
wf-at (x S.∷ _)  (here refl) = x
wf-at (_ S.∷ ws) (there m)   = wf-at ws m

------------------------------------------------------------------------
-- Base types and values
------------------------------------------------------------------------

base-of : ∀ b .(ib : (LW.Base LW.∅ₖ) ⌞ b ⌟) → baseOf ⌞ b ⌟ ib ≡ b
base-of S.unit    _ = refl
base-of S.void    _ = refl
base-of S.int     _ = refl
base-of S.float   _ = refl
base-of (a S.* b) _ = cong₂ S._*_ (base-of a _) (base-of b _)
base-of (a S.+ b) _ = cong₂ S._+_ (base-of a _) (base-of b _)

-- A base type read as the compiler's is `Void`, or `Unit`, only as itself.
⌞⌟-void : ∀ b → ⌞ b ⌟ ≡ T.Void → b ≡ S.void
⌞⌟-void S.void refl = refl
⌞⌟-void S.unit  ()
⌞⌟-void S.int   ()
⌞⌟-void S.float ()
⌞⌟-void (a S.* b) ()
⌞⌟-void (a S.+ b) ()

⌞⌟-unit : ∀ b → ⌞ b ⌟ ≡ T.Unit → b ≡ S.unit
⌞⌟-unit S.unit refl = refl
⌞⌟-unit S.void  ()
⌞⌟-unit S.int   ()
⌞⌟-unit S.float ()
⌞⌟-unit (a S.* b) ()
⌞⌟-unit (a S.+ b) ()

-- An event, read as the Spec's, at a declaration's argument type.
private
  BV′ : Set
  BV′ = Σ[ b ∈ S.BTy ] S.⟦ b ⟧ᵇ

  ev-p : ∀ {p q : BV′} {a′ b′ x′ y′} → p ≡ (a′ , x′) → q ≡ (b′ , y′)
       → _≡_ {A = BV′} (proj₁ p S.* proj₁ q , (proj₂ p , proj₂ q)) (a′ S.* b′ , (x′ , y′))
  ev-p refl refl = refl

  ev-l : ∀ {p : BV′} {a′ x′} {b″ b′ : S.BTy} → p ≡ (a′ , x′) → b″ ≡ b′
       → _≡_ {A = BV′} (proj₁ p S.+ b″ , inj₁ (proj₂ p)) (a′ S.+ b′ , inj₁ x′)
  ev-l refl refl = refl

  ev-r : ∀ {q : BV′} {b′ y′} {a″ a′ : S.BTy} → q ≡ (b′ , y′) → a″ ≡ a′
        → _≡_ {A = BV′} (a″ S.+ proj₁ q , inj₂ (proj₂ q)) (a′ S.+ b′ , inj₂ y′)
  ev-r refl refl = refl

ev-val : ∀ a .(ib : (LW.Base LW.∅ₖ) ⌞ a ⌟) (x : M.⟦ ⌞ a ⌟ ⟧)
       → _≡_ {A = BV′} (baseOf ⌞ a ⌟ ib , valOf (TargetNum.float-format fmt) ⌞ a ⌟ ib x) (a , SI.toB fmt a x)
ev-val S.unit  _ x = refl
ev-val S.void  _ x = refl
ev-val S.int   _ x = refl
ev-val S.float _ x = refl
ev-val (a S.* b) _ (x , y)  = ev-p (ev-val a _ x) (ev-val b _ y)
ev-val (a S.+ b) _ (inj₁ x) = ev-l (ev-val a _ x) (base-of b _)
ev-val (a S.+ b) _ (inj₂ y) = ev-r (ev-val b _ y) (base-of a _)

------------------------------------------------------------------------
-- What `toImpl` reads, by the declaration it reads
------------------------------------------------------------------------

Fn : Key → Set
Fn k = M.⟦ kdom k ⟧ → M.⟦ kcod k ⟧

-- A value key reads the model at a constant or a pure function of Σ.
data PureG : (k : Key) → Fn k → Set where
  pg-const : ∀ {c b} (m : (c ∶ constant b) ∈ Σ)
           → PureG (key (showCanonical c) T.Unit ⌞ b ⌟) (λ _ → SI.fromB fmt b (Model.constantᵐ mo m))
  pg-value : ∀ {c a q b} (m : (c ∶ value a q b) ∈ Σ)
           → PureG (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟) (λ x → SI.fromB fmt b (Model.valueᵐ mo m (SI.toB fmt (argAt q a) x)))

pure-G : ∀ (Σ′ : Signature) (inj : ∀ {d} → d ∈ Σ′ → d ∈ Σ) k (p : k ∈ valueKeys (toISig Σ′)) → PureG k (SI.pureAt fmt Σ J Σ′ inj k p)
pure-step : ∀ {c t ct} (Σ′ : Signature) (inj : ∀ {d} → d ∈ ((c ∶ t) ∷ Σ′) → d ∈ Σ) (dc : SI.DeclContract (showCanonical c) t ct)
            k (p : k ∈ value-step ct (valueKeys (toISig Σ′))) → PureG k (SI.pureStep fmt Σ J Σ′ inj dc k p)
pure-G []              inj k ()
pure-G ((c ∶ t) ∷ Σ′) inj k p = pure-step Σ′ inj (SI.declContract (showCanonical c) t) k p
pure-step {t = constant b}  Σ′ inj SI.dc-const k (here refl) = pg-const (inj (here refl))
pure-step {t = value a q b} Σ′ inj SI.dc-value k (here refl) = pg-value (inj (here refl))
pure-step Σ′ inj SI.dc-const           k (there p) = pure-G Σ′ (λ m → inj (there m)) k p
pure-step Σ′ inj SI.dc-value           k (there p) = pure-G Σ′ (λ m → inj (there m)) k p
pure-step Σ′ inj (SI.dc-op-answer _ _) k p         = pure-G Σ′ (λ m → inj (there m)) k p
pure-step Σ′ inj SI.dc-op-effect       k p         = pure-G Σ′ (λ m → inj (there m)) k p

-- …so a value key of a declaration reads that declaration.
pure-const : ∀ {k f} → PureG k f → ∀ {c b} (m : (c ∶ constant b) ∈ Σ) (e : k ≡ key (showCanonical c) T.Unit ⌞ b ⌟)
           → subst Fn e f ≡ (λ _ → SI.fromB fmt b (Model.constantᵐ mo m))
pure-const (pg-const m′) m e = pc (one-decl uniq m′ m (cong kname e)) e
  where
    pc : ∀ {c c′ b b′} {m : (c ∶ constant b) ∈ Σ} {m′ : (c′ ∶ constant b′) ∈ Σ}
       → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ} ((c′ ∶ constant b′) , m′) ((c ∶ constant b) , m)
       → (e : key (showCanonical c′) T.Unit ⌞ b′ ⌟ ≡ key (showCanonical c) T.Unit ⌞ b ⌟)
       → subst Fn e (λ _ → SI.fromB fmt b′ (Model.constantᵐ mo m′)) ≡ (λ _ → SI.fromB fmt b (Model.constantᵐ mo m))
    pc refl refl = refl
pure-const (pg-value m′) m e = ⊥-elim (vc (one-decl uniq m′ m (cong kname e)))
  where
    vc : ∀ {c c′ a q b b′} {m : (c ∶ constant b) ∈ Σ} {m′ : (c′ ∶ value a q b′) ∈ Σ}
       → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ} ((c′ ∶ value a q b′) , m′) ((c ∶ constant b) , m) → ⊥
    vc ()

pure-value : ∀ {k f} → PureG k f → ∀ {c a q b} (m : (c ∶ value a q b) ∈ Σ) (e : k ≡ key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
           → subst Fn e f ≡ (λ x → SI.fromB fmt b (Model.valueᵐ mo m (SI.toB fmt (argAt q a) x)))
pure-value (pg-value m′) m e = pv (one-decl uniq m′ m (cong kname e)) e
  where
    pv : ∀ {c c′ a a′ q q′ b b′} {m : (c ∶ value a q b) ∈ Σ} {m′ : (c′ ∶ value a′ q′ b′) ∈ Σ}
       → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ} ((c′ ∶ value a′ q′ b′) , m′) ((c ∶ value a q b) , m)
       → (e : key (showCanonical c′) ⌞ argAt q′ a′ ⌟ ⌞ b′ ⌟ ≡ key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
       → subst Fn e (λ x → SI.fromB fmt b′ (Model.valueᵐ mo m′ (SI.toB fmt (argAt q′ a′) x)))
         ≡ (λ x → SI.fromB fmt b (Model.valueᵐ mo m (SI.toB fmt (argAt q a) x)))
    pv refl refl = refl
pure-value (pg-const m′) m e = ⊥-elim (cv (one-decl uniq m′ m (cong kname e)))
  where
    cv : ∀ {c c′ a q b b′} {m : (c ∶ value a q b) ∈ Σ} {m′ : (c′ ∶ constant b′) ∈ Σ}
       → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ} ((c′ ∶ constant b′) , m′) ((c ∶ value a q b) , m) → ⊥
    cv ()

-- An answer key reads the world at an operation of Σ, after the calls `h`.
data AnsG (h : List SigOpEvent) : (k : Key) → Fn k → Set where
  ag : ∀ {c a q b} (m : (c ∶ operation a q b) ∈ Σ) (ne : NotEmpty b)
     → AnsG h (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
              (λ x → SI.fromB fmt b (SI.answerAt-dec fmt Σ J (op m) (map (toEvent (TargetNum.float-format fmt)) h) (SI.toB fmt (argAt q a) x) (notEmpty? b) ne))

ans-G : ∀ (Σ′ : Signature) (inj : ∀ {d} → d ∈ Σ′ → d ∈ Σ) (wf′ : WellFormed Σ′) h k (p : k ∈ answerKeys (toISig Σ′))
      → AnsG h k (SI.answerAt fmt Σ J Σ′ inj wf′ h k p)
ans-step : ∀ {c t ct} (Σ′ : Signature) (inj : ∀ {d} → d ∈ ((c ∶ t) ∷ Σ′) → d ∈ Σ) (w′ : S.WellFormedDecl t) (wf′ : WellFormed Σ′)
           (dc : SI.DeclContract (showCanonical c) t ct) h k (p : k ∈ answer-step ct (answerKeys (toISig Σ′)))
         → AnsG h k (SI.answerStep fmt Σ J Σ′ inj w′ wf′ dc h k p)
ans-G []              inj wf′          h k ()
ans-G ((c ∶ t) ∷ Σ′) inj (w′ S.∷ wf′) h k p = ans-step Σ′ inj w′ wf′ (SI.declContract (showCanonical c) t) h k p
ans-step {t = operation a q b} Σ′ inj w′ wf′ (SI.dc-op-answer ¬v ¬u) h k (here refl) = ag (inj (here refl)) _
ans-step Σ′ inj w′ wf′ (SI.dc-op-answer _ _) h k (there p) = ans-G Σ′ (λ m → inj (there m)) wf′ h k p
ans-step Σ′ inj w′ wf′ SI.dc-const           h k p         = ans-G Σ′ (λ m → inj (there m)) wf′ h k p
ans-step Σ′ inj w′ wf′ SI.dc-value           h k p         = ans-G Σ′ (λ m → inj (there m)) wf′ h k p
ans-step Σ′ inj w′ wf′ SI.dc-op-effect       h k p         = ans-G Σ′ (λ m → inj (there m)) wf′ h k p

-- …so an operation's answer key reads that operation, at the decided inhabitant.
ans-op : ∀ {h k f} → AnsG h k f → ∀ {c a q b} (m : (c ∶ operation a q b) ∈ Σ) (e : k ≡ key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
       → ∀ p → notEmpty? b ≡ yes p → ∀ x
       → subst Fn e f x ≡ SI.fromB fmt b (World.answer w (op m) (map (toEvent (TargetNum.float-format fmt)) h) (SI.toB fmt (argAt q a) x) p)
ans-op {h} (ag m′ ne) m e p d x = ao (one-decl uniq m′ m (cong kname e)) e x p d
  where
    ao : ∀ {c c′ a a′ q q′ b b′} {m : (c ∶ operation a q b) ∈ Σ} {m′ : (c′ ∶ operation a′ q′ b′) ∈ Σ} {ne : NotEmpty b′}
       → _≡_ {A = Σ[ d ∈ Decl ] d ∈ Σ} ((c′ ∶ operation a′ q′ b′) , m′) ((c ∶ operation a q b) , m)
       → (e : key (showCanonical c′) ⌞ argAt q′ a′ ⌟ ⌞ b′ ⌟ ≡ key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟) → ∀ x p
       → notEmpty? b ≡ yes p
       → subst Fn e (λ x → SI.fromB fmt b′ (SI.answerAt-dec fmt Σ J (op m′) (map (toEvent (TargetNum.float-format fmt)) h) (SI.toB fmt (argAt q′ a′) x) (notEmpty? b′) ne)) x
         ≡ SI.fromB fmt b (World.answer w (op m) (map (toEvent (TargetNum.float-format fmt)) h) (SI.toB fmt (argAt q a) x) p)
    ao {a = a} {q = q} {b = b} {m = m} {ne = ne} refl refl x p d′ =
      cong (λ dd → SI.fromB fmt b (SI.answerAt-dec fmt Σ J (op m) (map (toEvent (TargetNum.float-format fmt)) h) (SI.toB fmt (argAt q a) x) dd ne)) d′
