-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.FrameAlign — THE STACK POINTER IS
-- ALIGNED AT AN EXTERNAL CALL (plan 0.111 S4, D772): at every reached point
-- that is no leaf point (`CCC.Machine.LeafPoints`) and has no call pending, the
-- current frame's base is a multiple of `suc A` words. By induction on the run:
-- the Host starts it aligned; a call from a point that is no leaf point makes a
-- frame one word below an aligned one; an entry that is no leaf point deepens
-- that by a rounded reservation; a return to a point that is no leaf point goes
-- back to an aligned frame. A saved frame is paired with its return address
-- (one past its call, `RunWF.RetMatch`), so it is aligned when its call was at
-- no leaf point. Leaf points (code reaching no external call) keep no alignment.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.FrameAlign (o : CanonicalName)
  (FS : FrameSemantics) (slot-size : ℕ) (word-eq : frame-word FS ≡ slot-size) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Data.Nat.Base using (_∸_; _+_)
open import Data.Nat.Properties using (*-assoc; *-distribʳ-∸; ∸-+-assoc; *-distribʳ-+; *-identityˡ; 1+n≢n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open FrameSemantics FS using (Frame; frame-base; shift-frame; shift-base)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS}
open FlatState using (fpc; floc; falloc; flink; fret)
open AllocState using (current-frame; frame-slots; saved-frames; marks)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open import Once.CCC.Machine.FrameFree using (FrameFreeI)
open import Once.CCC.Machine.FrameStep {FS} using (frames; frame-step; FrameStep; kept; called; entered; returned; pushed; popped; Enters; e-entry; e-start; Calls; c-clos; c-fn; c-top; Pushes; p-push; p-keep; p-at)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
import Once.CCC.Machine.PushPop
open import Once.CCC.Machine.FlatStackSlot FS using (flat-same-frames; module SameFrames)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Falls; Leaves; module Leaves; wd-push; wd-pop)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq using (RunLow; mkRunLow; LowView; at-check; at-image; low-view; image-at)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
  using (PcView; pv-suc; pv-jump; pv-thunk; pv-ret; pv-start; pv-leave; pv-call; pv-call-fn; pv-push; pv-pop; pcView; fn-step; fn-not-entry; push-not-entry; push-not-jmp; push-not-ret; push-not-leave
       ; JumpPost; jp-suc; jp-halt; jp-to; NotJmpI; RetMatch; rm-[]; rm-∷; rm-w; module FrameWF; run-frame-wf-at; frame-op-absurd
       ; entry-link; run-link-nothing; fetch-zero)

private
  module PP = Once.CCC.Machine.PushPop {FS}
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

  -- an address, aligned when the point is no leaf point
  AlAt : Bool → ℕ → Set
  AlAt b x = b ≡ false → Al x

  -- the current frame, by the pending call and the point: below a call's return word, when the callee is no
  -- leaf point; aligned, at no leaf point
  Head : Maybe ℕ → Bool → ℕ → Set
  Head (just _) b x = b ≡ false → Σ ℕ (λ y → Al y × (x ≡ y ∸ 1 * slot-size))
  Head nothing  b x = AlAt b x

module Run {prog : AbstractTrace} (LF : Leaves A prog) where
  open Leaves LF

  -- the callers' frames, each beside its return address: aligned when that is no leaf point
  -- (plan 0.159: …and one under a pushed word beside none: words are pushed at leaf points only)
  data Saved : List (Frame × ℕ) → List Bool → List ℕ → Set where
    sv-[] : ∀ {ms rs} → Saved [] ms rs
    sv-∷  : ∀ {q L ms r rs} → AlAt (leaf r) (frame-base (proj₁ q)) → Saved L ms rs → Saved (q ∷ L) (true ∷ ms) (r ∷ rs)
    sv-w  : ∀ {q L ms rs} → Saved L ms rs → Saved (q ∷ L) (false ∷ ms) rs

  data Inv (m : Maybe ℕ) (b : Bool) : List (Frame × ℕ) → List Bool → List ℕ → Set where
    inv : ∀ {q L ms rs} → Head m b (frame-base (proj₁ q)) → Saved L ms rs → Inv m b (q ∷ L) ms rs

  -- ★ the invariant
  Aligned : FlatState → Set
  Aligned fs = Inv (flink fs) (leaf (fpc fs)) (frames (falloc fs)) (marks (falloc fs)) (fret fs)

  private
    hd : ∀ {m b q L ms rs} → Inv m b (q ∷ L) ms rs → Head m b (frame-base (proj₁ q))
    hd (inv h _) = h

    tl : ∀ {m b q L ms rs} → Inv m b (q ∷ L) ms rs → Saved L ms rs
    tl (inv _ l) = l

    -- the same, at an equal pending call, equal frames and equal return addresses
    re : ∀ {m m′ b L L′ ms ms′ rs rs′} → m ≡ m′ → L ≡ L′ → ms ≡ ms′ → rs ≡ rs′ → Inv m′ b L′ ms′ rs′ → Inv m b L ms rs
    re refl refl refl refl I = I

    top : ∀ {m b} {x} → m ≡ nothing → b ≡ false → Head m b x → Al x
    top refl e h = h e

    -- an aligned frame serves any point with no call pending
    any : ∀ b {x} → Al x → Head nothing b x
    any _ a _ = a

    -- at an equal point, no call pending
    move : ∀ {b b′ L ms rs} → b′ ≡ b → Inv nothing b L ms rs → Inv nothing b′ L ms rs
    move refl I = I

    -- …and at a leaf point any frame does
    off : ∀ {b x} → b ≡ true → Head nothing b x
    off refl ()

    t≢f : true ≡ false → ⊥
    t≢f ()

    nj : ∀ {i} → NotJmpI i → ∀ l → i ≡ instr-ctrl (c-jmp l) → ⊥
    nj n l refl = n

    nr : ∀ {i} → FrameFreeI i → ∀ b → i ≡ instr-ctrl (c-ret b) → ⊥
    nr n b refl = n

    -- the leave halts where it stands: a step past it is no leave, and neither is what names a label
    nl-step : ∀ {i} fs → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs) → i ≡ instr-ctrl c-leave → ⊥
    nl-step fs e refl = 1+n≢n (sym e)

    nl-lab : ∀ {i m} → once-label-of i ≡ just m → i ≡ instr-ctrl c-leave → ⊥
    nl-lab () refl

  step : ∀ {i} fs → RunAt prog fs → fetch prog (fpc fs) ≡ just i → Aligned fs → Aligned (flat-exec-instr i prog fs)
  step {i} fs r ftq I = go (pcView i (frame-op-absurd prog fs i (run-emitted r) ftq))
    where
      just-of : ∀ {x y : AbstractInstr} → just x ≡ just y → x ≡ y
      just-of refl = refl

      -- what is at the point is no entry: no call is pending
      none : (∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥) → flink fs ≡ nothing
      none ne = run-link-nothing prog fs r (λ ℓ b e → ne ℓ b (just-of (trans (sym ftq) e)))

      I₀ : (∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥) → Inv nothing (leaf (fpc fs)) (frames (falloc fs)) (marks (falloc fs)) (fret fs)
      I₀ ne = subst (λ m → Inv m (leaf (fpc fs)) (frames (falloc fs)) (marks (falloc fs)) (fret fs)) (none ne) I

      -- a frame-free instruction
      free : FrameFreeI i → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs) → Aligned (flat-exec-instr i prog fs)
      free ff lf = by (frame-step i prog fs)
        where
          no-call : Calls i → ⊥
          no-call c-clos = ff
          no-call c-fn   = ff
          no-call c-top  = ff
          no-push : Pushes i → ⊥
          no-push p-push = ff
          no-push p-keep = ff
          no-push p-at   = ff
          no-ent : ∀ {b} → Enters i b → ⊥
          no-ent e-entry = ff
          no-ent e-start = ff
          ne : ∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥
          ne ℓ b refl = ff
          by : FrameStep i fs (flat-exec-instr i prog fs) → Aligned (flat-exec-instr i prog fs)
          same = flat-same-frames i prog fs ff
          by (kept e l)         = re (trans l (none ne)) e (SameFrames.sf-marks same) (SameFrames.sf-ret same) (move lf (I₀ ne))
          by (called c _ _ _)   = ⊥-elim (no-call c)
          by (entered _ n _ _)  = ⊥-elim (no-ent n)
          by (returned b e _ _) = ⊥-elim (nr ff b e)
          by (pushed p _ _)     = ⊥-elim (no-push p)
          by (popped r refl _ _) = ⊥-elim ff

      -- a call: the current frame saved beside its return address (one past the call: the point's kind), the
      -- callee's frame a return word below it
      called-at : (ne : ∀ ℓ b → i ≡ instr-ctrl (c-entry ℓ b) → ⊥) → ∀ j → (leaf j ≡ false → leaf (fpc fs) ≡ false)
                → leaf (suc (fpc fs)) ≡ leaf (fpc fs)
                → Inv (just (suc (fpc fs))) (leaf j) (frames (enter-call (falloc fs))) (true ∷ marks (falloc fs)) (suc (fpc fs) ∷ fret fs)
      called-at ne j lj fl =
        inv (λ e → _ , hd (I₀ ne) (lj e) , base-at _ 1) (sv-∷ (λ e → hd (I₀ ne) (trans (sym fl) e)) (tl (I₀ ne)))

      go : PcView i → Aligned (flat-exec-instr i prog fs)
      go (pv-suc ff n adv) = free ff (pick (adv prog fs))
        where
          pick : _ → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs)
          pick (inj₁ e) = trans (cong leaf e) (lf-fall (fpc fs) i ftq (nj n , nr ff , nl-step fs e))
          pick (inj₂ e) = cong (λ t → leaf (fpc t)) e
      go (pv-jump ff m ml jp) = free ff (pick (jp prog fs))
        where
          pick : JumpPost i m prog fs → leaf (fpc (flat-exec-instr i prog fs)) ≡ leaf (fpc fs)
          pick (jp-suc e n)   = trans (cong leaf e) (lf-fall (fpc fs) i ftq (nj n , nr ff , nl-lab ml))
          pick (jp-halt e _)  = cong leaf e
          pick (jp-to q fq e) = trans (cong leaf e) (lf-jump (fpc fs) i m q ftq ml fq)
      go (pv-leave refl)      = I
      -- a closure call: never at a leaf point
      go (pv-call refl)       = by (callView prog fs)
        where
          by : CallPost prog fs → Aligned (do-call prog fs)
          by (cp-fault e)              = subst Aligned (sym e) I
          by (cp-enter ℓ j _ _ _ _ e) =
            subst Aligned (sym e) (called-at (λ _ _ ()) j (λ _ → lf-clos (fpc fs) ftq) (lf-fall (fpc fs) _ ftq ((λ _ ()) , (λ _ ()) , (λ ()))))
      -- a direct call: at a leaf point, to a leaf point
      go (pv-call-fn f c)  = subst Aligned (sym (fn-step c)) (by (find-fn prog f) refl)
        where
          by : ∀ mj → find-fn prog f ≡ mj → Aligned (do-call-at mj fs)
          by nothing  fe = I
          by (just j) fe = called-at (fn-not-entry c) j lj (lf-fall (fpc fs) _ ftq (falls c))
            where
              falls : ∀ {i} → FnCall i f → Falls i
              falls fc-fn  = (λ _ ()) , (λ _ ()) , (λ ())
              falls fc-top = (λ _ ()) , (λ _ ()) , (λ ())
              lj : leaf j ≡ false → leaf (fpc fs) ≡ false
              lj e = at (leaf (fpc fs)) refl
                where
                  at : ∀ c′ → leaf (fpc fs) ≡ c′ → leaf (fpc fs) ≡ false
                  at true  l = ⊥-elim (t≢f (trans (sym (lf-fn (fpc fs) i f j ftq c l fe)) e))
                  at false l = l
      -- a word pushed and popped: at a leaf point
      go (pv-push p) = push-at p
        where
          ln : flink fs ≡ nothing
          ln = none (push-not-entry p)
          on : leaf (suc (fpc fs)) ≡ true
          on = trans (lf-fall (fpc fs) i ftq (push-not-jmp p , push-not-ret p , push-not-leave p)) (lf-words (fpc fs) i ftq (wd-push p))
          onto : ∀ v → Aligned (push-word v fs)
          onto v = re ln refl refl refl (inv (off on) (sv-w (tl I)))
          past : Aligned (record fs { fpc = suc (fpc fs) })
          past = re ln refl refl refl (move (trans on (sym (lf-words (fpc fs) i ftq (wd-push p)))) (I₀ (push-not-entry p)))
          push-at : Pushes i → Aligned (flat-exec-instr i prog fs)
          push-at (p-push {r})   = PP.push-keeps Aligned r fs (λ v _ → onto v) I
          push-at (p-keep {r})   = PP.push-keeps Aligned r fs (λ v _ → onto v) I
          push-at (p-at {r} {k}) = PP.push-at-keeps Aligned r k fs (λ v _ → onto v) past I
      go (pv-pop r refl) = PP.pop-keeps Aligned r fs (λ ok → re ln refl refl refl (left (saved-frames (falloc fs)) refl (∧r (regIn FS r) ok) (tl I))) I
        where
          ln : flink fs ≡ nothing
          ln = none (λ _ _ ())
          ∧r : ∀ a {b c} → a ∧ b ∧ c ≡ true → c ≡ true
          ∧r true {true} e = e
          on : leaf (suc (fpc fs)) ≡ true
          on = trans (lf-fall (fpc fs) _ ftq ((λ _ ()) , (λ _ ()) , (λ ()))) (lf-words (fpc fs) _ ftq (wd-pop r refl))
          left : ∀ L {ms} → marks (falloc fs) ≡ ms → by-push L ms ≡ true → Saved L ms (fret fs)
               → Inv nothing (leaf (suc (fpc fs))) (frames (leave-frame-aux L (falloc fs))) (marks (leave-frame-aux L (falloc fs))) (fret fs)
          left .(_ ∷ _) {false ∷ ms} me _ (sv-w {L = L} t) = inv (off on) (subst (λ m → Saved L (under m) (fret fs)) (sym me) t)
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
              fl : leaf (suc (fpc fs)) ≡ leaf (fpc fs)
              fl = lf-fall (fpc fs) _ ftq ((λ _ ()) , (λ _ ()) , (λ ()))
              at : ∀ c → leaf (fpc fs) ≡ c → Head nothing (leaf (suc (fpc fs))) (frame-base (shift-frame (current-frame (falloc fs)) b))
              at true  e l = ⊥-elim (t≢f (trans (sym (trans fl e)) l))
              at false e _ = subst Al (sym eq) (al-∸ (suc b) (proj₁ (proj₂ H′)) (lf-entry (fpc fs) ℓ b ftq e))
                where
                  H′ = H e
                  y = proj₁ H′
                  eq : frame-base (shift-frame (current-frame (falloc fs)) b) ≡ y ∸ suc b * slot-size
                  eq = trans (base-at _ b) (trans (cong (_∸ b * slot-size) (proj₂ (proj₂ H′)))
                         (trans (∸-+-assoc y (1 * slot-size) (b * slot-size)) (cong (y ∸_) (sym (*-distribʳ-+ slot-size 1 b)))))
      go (pv-ret b refl) = by (retView b fs)
        where
          ln = none (λ _ _ ())
          by : RetPost b fs → Aligned (flat-exec-instr i prog fs)
          by (rp-fault e)          = subst Aligned (sym e) I
          by (rp-ret p ps e ce be eq) =
            subst Aligned (sym eq)
              (re ln refl refl refl
                (land (saved-frames (falloc fs)) refl ce (subst (RetMatch prog (saved-frames (falloc fs)) (marks (falloc fs))) e (FrameWF.fw-stack (run-frame-wf-at prog fs r)))
                      (subst (Saved (saved-frames (falloc fs)) (marks (falloc fs))) e (tl I))))
            where
              land : ∀ L {ms} → marks (falloc fs) ≡ ms → by-call ms ≡ true → RetMatch prog L ms (p ∷ ps) → Saved L ms (p ∷ ps)
                   → Inv nothing (leaf p) (frames (leave-frame-aux L (falloc fs))) (marks (leave-frame-aux L (falloc fs))) ps
              land (_ ∷ _) me _  (rm-∷ _ _) (sv-∷ {L = L} a as) = inv a (subst (λ m → Saved L (under m) ps) (sym me) as)
              land (_ ∷ _) me () (rm-w _)   s′

  -- ★★ every reached state
  reach-aligned : Emitted prog → ∀ {fs} → Reachable prog 0 fs → Aligned fs
  reach-aligned em (reach-start fs (_ , _ , _ , nf , _ , _ , _ , _ , _ , fl , _ , al) b0 _) =
    re fl refl refl refl (inv (any _ al) (subst (λ L → Saved L (marks (falloc fs)) (fret fs)) (sym nf) sv-[]))
  reach-aligned em (reach-step i fs r ftq h) = step fs (mkRunAt em r) ftq (reach-aligned em r)

  -- ★★★ at an external call's point
  sigop-aligned : ∀ {fs} → RunAt prog fs → Aligned fs → ∀ {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si)
                → fetch prog (fpc fs) ≡ just (instr-sigop si) → Al (frame-base (current-frame (falloc fs)))
  sigop-aligned {fs} r I si ext ftq = top (run-link-nothing prog fs r (λ ℓ b e → absurd (trans (sym ftq) e))) (lf-sigop (fpc fs) si ext ftq) (hd I)
    where absurd : ∀ {X Y} {x : SigOpInfo X Y} {ℓ b} → just (instr-sigop x) ≡ just (instr-ctrl (c-entry ℓ b)) → ⊥
          absurd ()

-- ★★★ the same, in the lowered image's run (the checks move the pcs alone)
low-sigop-aligned : ∀ {prog fs} → RunLow prog fs → ∀ {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si)
                  → fetch prog (fpc fs) ≡ just (instr-sigop si) → Al (frame-base (current-frame (falloc fs)))
low-sigop-aligned (mkRunLow src fs₀ p refl r refl pc) si ext ftq = go (low-view src fs₀ p pc ftq)
  where
    open Run (Emitted.em-leaves (run-emitted r)) using (reach-aligned; sigop-aligned)
    go : LowView src fs₀ p (instr-sigop si) → Al (frame-base (current-frame (falloc fs₀)))
    go (at-check k () _)
    go (at-image y _ fy ey) = sigop-aligned r (reach-aligned (run-emitted r) (RunAt.run-reach r)) si ext (image-at {src} {fs₀} fy ey (λ _ _ ()))
