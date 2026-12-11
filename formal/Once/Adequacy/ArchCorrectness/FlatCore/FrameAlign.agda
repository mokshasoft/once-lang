-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.FrameAlign — THE STACK POINTER IS
-- ALIGNED AT AN EXTERNAL CALL (plan 0.111 S4, D772): at every reached point
-- that is no leaf point (`CCC.Machine.LeafPoints`) and has no call pending, the
-- current frame's base is a multiple of `suc A` words. By induction on the run:
-- the Host starts it aligned; a call makes a frame one word below an aligned
-- one; an entry deepens that by a rounded reservation; a return goes back to an
-- aligned frame.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.FrameAlign (o : CanonicalName)
  (FS : FrameSemantics) (slot-size : ℕ) (word-eq : frame-word FS ≡ slot-size) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (_∸_; _+_)
open import Data.Nat.Properties using (*-assoc; *-distribʳ-∸; ∸-+-assoc; *-distribʳ-+; *-identityˡ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open FrameSemantics FS using (Frame; frame-base; shift-frame; shift-base)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS}
open FlatState using (fpc; floc; falloc; flink; fret)
open AllocState using (current-frame; frame-slots; saved-frames)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Machine.FrameFree using (FrameFreeI)
open import Once.CCC.Machine.FrameStep {FS} using (frames; frame-step; FrameStep; kept; called; entered; returned; Enters; e-entry; e-start; Calls; c-clos; c-fn)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Falls; Leaves; module Leaves)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq using (RunLow; mkRunLow; LowView; at-check; at-image; low-view; image-at)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
  using (PcView; pv-suc; pv-jump; pv-thunk; pv-ret; pv-start; pv-leave; pv-call; pv-call-fn; pcView
       ; JumpPost; jp-suc; jp-halt; jp-to; NotJmpI; RetMatch; rm-[]; rm-∷; module FrameWF; run-frame-wf-at; frame-op-absurd
       ; entry-link; run-link-nothing; fetch-zero)

private
  A = FrameSemantics.frame-align FS

-- an aligned address
Al : ℕ → Set
Al = Multiple (suc A * slot-size)

private
  -- a whole number of `suc A` words below an aligned address is aligned
  al-∸ : ∀ {x} n → Al x → Multiple (suc A) n → Al (x ∸ n * slot-size)
  al-∸ n (k , refl) (m , refl) =
    k ∸ m , sym (trans (*-distribʳ-∸ (suc A * slot-size) k m)
                       (cong (k * (suc A * slot-size) ∸_) (sym (*-assoc m (suc A) slot-size))))

  base-at : ∀ f n → frame-base (shift-frame f n) ≡ frame-base f ∸ n * slot-size
  base-at f n = trans (shift-base f n) (cong (λ w → frame-base f ∸ n * w) word-eq)

  -- the current frame, by the pending call and the point: below a call's return word; at a leaf point; aligned
  Head : Maybe ℕ → Bool → ℕ → Set
  Head (just _) _     x = Σ ℕ (λ y → Al y × (x ≡ y ∸ 1 * slot-size))
  Head nothing  true  x = ⊤
  Head nothing  false x = Al x

  data Inv (m : Maybe ℕ) (b : Bool) : List (Frame × ℕ) → Set where
    inv : ∀ {q L} → Head m b (frame-base (proj₁ q)) → All (λ p → Al (frame-base (proj₁ p))) L → Inv m b (q ∷ L)

  hd : ∀ {m b q L} → Inv m b (q ∷ L) → Head m b (frame-base (proj₁ q))
  hd (inv h _) = h

  tl : ∀ {m b q L} → Inv m b (q ∷ L) → All (λ p → Al (frame-base (proj₁ p))) L
  tl (inv _ l) = l

  -- the same, at an equal pending call and equal frames
  re : ∀ {m m′ b L L′} → m ≡ m′ → L ≡ L′ → Inv m′ b L′ → Inv m b L
  re refl refl I = I

module Run {prog : AbstractTrace} (LF : Leaves A prog) where
  open Leaves LF

  -- ★ the invariant
  Aligned : FlatState → Set
  Aligned fs = Inv (flink fs) (leaf (fpc fs)) (frames (falloc fs))

  private
    top : ∀ {m b} {x} → m ≡ nothing → b ≡ false → Head m b x → Al x
    top refl refl h = h

    -- an aligned frame serves any point with no call pending
    any : ∀ b {x} → Al x → Head nothing b x
    any true  a = tt
    any false a = a

    -- a pending call's frame does not look at the point
    move : ∀ m {b b′ L} → (m ≡ nothing → b′ ≡ b) → Inv m b L → Inv m b′ L
    move (just _)        h (inv a l) = inv a l
    move nothing {L = L} h I         = subst (λ z → Inv nothing z L) (sym (h refl)) I

    nj : ∀ {i} → NotJmpI i → ∀ l → i ≡ instr-ctrl (c-jmp l) → ⊥
    nj n l refl = n

    nr : ∀ {i} → FrameFreeI i → ∀ b → i ≡ instr-ctrl (c-ret b) → ⊥
    nr n b refl = n

  step : ∀ {i} fs → RunAt prog fs → fetch prog (fpc fs) ≡ just i → Aligned fs → Aligned (flat-exec-instr i prog fs)
  step {i} fs r ftq I = go (pcView i (frame-op-absurd prog fs i (run-emitted r) ftq))
    where
      -- a frame-free instruction
      free : FrameFreeI i → (flink fs ≡ nothing → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs)) → Aligned (flat-exec-instr i prog fs)
      free ff lf = by (frame-step i prog fs)
        where
          no-call : Calls i → ⊥
          no-call c-clos = ff
          no-call c-fn   = ff
          no-ent : ∀ {b} → Enters i b → ⊥
          no-ent e-entry = ff
          no-ent e-start = ff
          by : FrameStep i fs (flat-exec-instr i prog fs) → Aligned (flat-exec-instr i prog fs)
          by (kept e l)         = re l e (move (flink fs) lf I)
          by (called c _ _ _)   = ⊥-elim (no-call c)
          by (entered _ n _ _)  = ⊥-elim (no-ent n)
          by (returned b e _ _) = ⊥-elim (nr ff b e)

      -- what is at the point is no entry: no call is pending
      none : (∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥) → flink fs ≡ nothing
      none ne = run-link-nothing prog fs r (λ ℓ b e → ne ℓ b (just-of (trans (sym ftq) e)))
        where just-of : ∀ {x y : AbstractInstr} → just x ≡ just y → x ≡ y
              just-of refl = refl

      -- a call
      call : CallI i → (∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥) → Aligned (flat-exec-instr i prog fs)
      call ci ne = by (frame-step i prog fs)
        where
          ln = none ne
          al : Al (frame-base (current-frame (falloc fs)))
          al = top ln (lf-call (fpc fs) i ftq ci) (hd I)
          ent : ∀ {b} → Enters i b → ⊥
          ent e-entry = ci
          ent e-start = ci
          ret : ∀ {b} → i ≡ instr-ctrl (c-ret b) → ⊥
          ret refl = ci
          by : FrameStep i fs (flat-exec-instr i prog fs) → Aligned (flat-exec-instr i prog fs)
          by (kept e l) = re (trans l ln) e (inv (any _ al) (tl I))
          by (called _ e x l) = re l e (inv (_ , al , base-at _ 1) (al ∷ tl I))
          by (entered b en _ _)  = ⊥-elim (ent en)
          by (returned b e _ _)  = ⊥-elim (ret e)

      go : PcView i → Aligned (flat-exec-instr i prog fs)
      go (pv-suc ff n adv) = free ff (λ _ → pick (adv prog fs))
        where
          pick : _ → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs)
          pick (inj₁ e) = trans (cong leaf e) (lf-fall (fpc fs) i ftq (nj n , nr ff))
          pick (inj₂ e) = cong (λ t → leaf (fpc t)) e
      go (pv-jump ff m ml jp) = free ff (λ _ → pick (jp prog fs))
        where
          pick : JumpPost i m prog fs → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs)
          pick (jp-suc e n)   = trans (cong leaf e) (lf-fall (fpc fs) i ftq (nj n , nr ff))
          pick (jp-halt e)    = cong leaf e
          pick (jp-to q fq e) = trans (cong leaf e) (lf-jump (fpc fs) i m q ftq ml fq)
      go (pv-leave refl)      = I
      go (pv-call refl)       = call tt (λ _ _ ())
      go (pv-call-fn f refl)  = call tt (λ _ _ ())
      go (pv-start b x refl)  =
        let (lf , m) = lf-start (fpc fs) b x ftq
        in inv (any _ (subst Al (sym (base-at _ b)) (al-∸ b (top (none (λ _ _ ())) lf (hd I)) m))) (tl I)
      go (pv-thunk ℓ b refl) = enter (entry-link prog fs ℓ b r ftq)
        where
          enter : Σ ℕ (λ x → flink fs ≡ just x) → Aligned (flat-exec-instr i prog fs)
          enter (x , lk) = inv (at (leaf (fpc fs)) refl) (tl I)
            where
              H : Head (just x) (leaf (fpc fs)) (frame-base (current-frame (falloc fs)))
              H = subst (λ m → Head m (leaf (fpc fs)) (frame-base (current-frame (falloc fs)))) lk (hd I)
              at : ∀ c → leaf (fpc fs) ≡ c → Head nothing (leaf (suc (fpc fs))) (frame-base (shift-frame (current-frame (falloc fs)) b))
              at true  e = subst (λ z → Head nothing z (frame-base (shift-frame (current-frame (falloc fs)) b))) (sym (trans (lf-fall (fpc fs) _ ftq ((λ _ ()) , (λ _ ()))) e)) tt
              at false e = any _ (subst Al (sym eq) (al-∸ (suc b) (proj₁ (proj₂ H)) (lf-entry (fpc fs) ℓ b ftq e)))
                where
                  y = proj₁ H
                  eq : frame-base (shift-frame (current-frame (falloc fs)) b) ≡ y ∸ suc b * slot-size
                  eq = trans (base-at _ b) (trans (cong (_∸ b * slot-size) (proj₂ (proj₂ H)))
                         (trans (∸-+-assoc y (1 * slot-size) (b * slot-size)) (cong (y ∸_) (sym (*-distribʳ-+ slot-size 1 b)))))
      go (pv-ret b refl) = by (retView b fs)
        where
          ln = none (λ _ _ ())
          by : RetPost b fs → Aligned (flat-exec-instr i prog fs)
          by (rp-fault e)          = subst Aligned (sym e) I
          by (rp-ret p ps e be eq) =
            subst Aligned (sym eq)
              (re ln refl
                (land (saved-frames (falloc fs)) (subst (RetMatch prog (saved-frames (falloc fs))) e (FrameWF.fw-stack (run-frame-wf-at prog fs r))) (tl I)))
            where
              land : ∀ L → RetMatch prog L (p ∷ ps) → All (λ q → Al (frame-base (proj₁ q))) L → Inv nothing (leaf p) (frames (leave-frame-aux L (falloc fs)))
              land (_ ∷ _) (rm-∷ _ _) (a ∷ as) = inv (any (leaf p) a) as

  -- ★★ every reached state
  reach-aligned : Emitted prog → ∀ {fs} → Reachable prog 0 fs → Aligned fs
  reach-aligned em (reach-start fs (_ , _ , _ , nf , _ , _ , _ , _ , _ , fl , _ , al) b0 _) =
    re fl refl (inv (any _ al) (subst (All (λ p → Al (frame-base (proj₁ p)))) (sym nf) []))
  reach-aligned em (reach-step i fs r ftq h) = step fs (mkRunAt em r) ftq (reach-aligned em r)

  -- ★★★ at an external call's point
  sigop-aligned : ∀ {fs} → RunAt prog fs → Aligned fs → ∀ {X Y} (si : SigOpInfo X Y) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                → Al (frame-base (current-frame (falloc fs)))
  sigop-aligned {fs} r I si ftq = top (run-link-nothing prog fs r (λ ℓ b e → absurd (trans (sym ftq) e))) (lf-sigop (fpc fs) si ftq) (hd I)
    where absurd : ∀ {X Y} {x : SigOpInfo X Y} {ℓ b} → just (instr-sigop x) ≡ just (instr-ctrl (c-entry ℓ b)) → ⊥
          absurd ()

-- ★★★ the same, in the lowered image's run (the checks move the pcs alone)
low-sigop-aligned : ∀ {prog fs} → RunLow prog fs → ∀ {X Y} (si : SigOpInfo X Y) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                  → Al (frame-base (current-frame (falloc fs)))
low-sigop-aligned (mkRunLow src fs₀ p refl r refl pc) si ftq = go (low-view src fs₀ p pc ftq)
  where
    open Run (Emitted.em-leaves (run-emitted r)) using (reach-aligned; sigop-aligned)
    go : LowView src fs₀ p (instr-sigop si) → Al (frame-base (current-frame (falloc fs₀)))
    go (at-check k () _)
    go (at-image y _ fy ey) = sigop-aligned r (reach-aligned (run-emitted r) (RunAt.run-reach r)) si (image-at {src} {fs₀} fy ey (λ _ _ ()))
