-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedChain — plan 0.159 step 4a (3b) (x86-32's tree walks): ★ A RUN OF A FUNCTION'S PLAIN CODE IS A
-- RUN OF ITS CODE THROUGH THE FRAME REGISTER, THE PUSHED WORDS PUT BACK.
--
-- `P` holds the function's code with its slots named, `R` the code emitted, its slots through the register (`EmitAt.viaF`),
-- at the same pcs; `In` are the function's (`Twin`: what `R` has where `P` has an instruction, and where that leads). A chain
-- of steps of `P` from `fs` that moves no frame (`Steady.shifts`) and does not halt is one of `R` from `onto A fs`, step for
-- step (`carry`): a straight instruction by `FramedCode.one`, a label and a jump read no frame, a branch's test that had an
-- answer without the pushed frames has it with them (`FramedGate.test-up`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_)
open import Data.Nat.Properties using (m+n≡0⇒m≡0; m+n≡0⇒n≡0; n≤0⇒n≡0)
open import Data.Bool.Base using (Bool; false; true)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Emit.FramedStep

module Once.LinCore.VCode.Emit.FramedChain (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                           (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ)
                                           (A : Once.LinCore.VCode.Emit.FramedStep.Frames fmt {FS}) (P R : AbstractTrace) (In : ℕ → Set) where

open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames; ontoA; onto; Based; module Based; based)
open import Once.LinCore.VCode.Emit.FramedGate fmt {FS} using (Above; test-up)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own; Lowest; _≼_)
open import Once.LinCore.VCode.Emit.FramedBelow fmt {FS} ldConst k ro H FR using (step-below)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Keeps)
open import Once.LinCore.VCode.Emit.Straight {FS} using (module Straight; pc-step)
open import Once.LinCore.VCode.Emit.Frames {FS} using (step-saved; step-fret)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shift-of; shifts; shift-≤)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (viaF; rF)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls; chain-ctrls-subst-start)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; flat-exec-instr; fetch; find-label; do-jump; do-branch-test; reg-test; polar)
open FlatState using (floc; falloc; fpc; fret)
open LocState using (halted; stackMem)
open FrameSemantics FS using (_≺_)
open AllocState using (frame-slots; current-frame)
open ExecFinal {FS} using (live-frames)

-- ★ what `R` has where `P` has the instruction, and that the run stays in the function
data Fit (pc : ℕ) : AbstractInstr → Set where
  f-one   : ∀ {i i′} → One i → viaF i ≡ i′ ∷ [] → fetch R pc ≡ just i′ → In (suc pc) → Fit pc i
  f-label : ∀ {l} → fetch R pc ≡ just (instr-ctrl (c-label l)) → In (suc pc) → Fit pc (instr-ctrl (c-label l))
  f-jmp   : ∀ {l} → fetch R pc ≡ just (instr-ctrl (c-jmp l)) → find-label R l ≡ find-label P l
          → (∀ p → find-label P l ≡ just p → In p) → Fit pc (instr-ctrl (c-jmp l))
  f-br    : ∀ {c z l} → fetch R pc ≡ just (instr-ctrl (c-branch-reg c z l)) → find-label R l ≡ find-label P l
          → (∀ p → find-label P l ≡ just p → In p) → In (suc pc) → Fit pc (instr-ctrl (c-branch-reg c z l))
  -- one that moves the frames: no step of the chains carried
  -- (`FramedPush` steps it): as it is, and where it runs on the body does
  f-move  : ∀ {i} → Move i → fetch R pc ≡ just i → (flows i ≡ true → In (suc pc)) → Fit pc i

Twin : Set
Twin = ∀ pc {i} → In pc → fetch P pc ≡ just i → Fit pc i

-- ★ the peeled state while the function runs
record At (fs : FlatState) : Set where
  constructor at-st
  field
    slots : frame-slots (falloc fs) ≡ FR
    base  : Based rF A fs
    above : Above A (falloc fs)
    here  : In (fpc fs)

-- ★ what a stretch of the function's own steps leaves: its frame and those saved, and every cell below it (the pushed words)
record Same (fs fs′ : FlatState) : Set where
  constructor same
  field
    frames : own (falloc fs′) ≡ own (falloc fs)
    backs  : fret fs′ ≡ fret fs
    below  : Lowest (falloc fs) → ∀ g → g ≺ current-frame (falloc fs) → ∀ j → stackMem (floc fs′) g j ≡ stackMem (floc fs) g j

private
  -- `Lowest`, of the frames alone
  LowF : Frames → Set
  LowF F = ∀ f j → ExecFinal.in-window {FS} ((Frames.cur F , Frames.slots F) ∷ Frames.saved F) f j ≡ true → Frames.cur F ≼ f

  same-trans : ∀ {a b c} → Same a b → Same b c → Same a c
  same-trans {a} {b} {c} (same e r p) (same e′ r′ p′) =
    same (trans e′ e) (trans r′ r) (λ L g l j → trans (p′ (subst LowF (sym e) L) g (subst (λ F → g ≺ Frames.cur F) (sym e) l) j) (p L g l j))

  t≢f : true ≡ false → ⊥
  t≢f ()

  -- the pc moved
  to : ∀ {fs} p → In p → At fs → At (record fs { fpc = p })
  to p q (at-st s b a h) = at-st s (based (Based.word b) (Based.rd b) (Based.under b)) a q

-- one step carried over
record Link (fs : FlatState) (i : AbstractInstr) : Set where
  constructor lnk
  field
    it   : AbstractInstr
    got  : fetch R (fpc fs) ≡ just it
    run  : flat-exec-instr it R (onto A fs) ≡ onto A (flat-exec-instr i P fs)
    ctrl : ctrl-of it ≡ ctrl-of i
    still : shift-of it ≡ 0
    next : At (flat-exec-instr i P fs)
    kept : Same fs (flat-exec-instr i P fs)

private
  straight : ∀ {fs i i′} (o : One i) → viaF i ≡ i′ ∷ [] → fetch R (fpc fs) ≡ just i′ → In (suc (fpc fs)) → At fs
           → halted (floc (flat-step-straight i fs)) ≡ false → Link fs i
  straight {fs} {i} o v f n S h =
    lnk (Via.it V) (trans f (cong just (head-eq (trans (sym v) (Via.is V)))))
        (trans (Straight.s-exec (Via.plain V) R (onto A fs)) (trans (Via.run V) (cong (onto A) (sym ex))))
        (trans (Straight.s-ctrl (Via.plain V)) (sym (Straight.s-ctrl (one-straight o))))
        (n≤0⇒n≡0 (subst (shift-of (Via.it V) ≤_) (Straight.s-ctrl (Via.plain V)) (shift-≤ (Via.it V))))
        (subst At (sym ex) (at-st (trans ks (At.slots S)) (based-step o (At.base S)) ab (subst In (sym (pc-step i fs h)) n)))
        (subst (Same fs) (sym ex) (same (own-eq {falloc (flat-step-straight i fs)} {falloc fs} (Keeps.k-cur (one-keeps o) fs) ks (step-saved i fs)) (step-fret i fs) (step-below o fs)))
    where
      own-eq : ∀ {a b : AllocState {FS}} → current-frame a ≡ current-frame b → frame-slots a ≡ frame-slots b
             → (AllocState.saved-frames a , AllocState.marks a) ≡ (AllocState.saved-frames b , AllocState.marks b) → own a ≡ own b
      own-eq {a} {b} c s v =
        trans (cong₂ (λ x y → Once.LinCore.VCode.Emit.FramedStep.frames x y (AllocState.saved-frames a) (AllocState.marks a)) c s)
              (cong (λ w → Once.LinCore.VCode.Emit.FramedStep.frames (current-frame b) (frame-slots b) (proj₁ w) (proj₂ w)) v)
      V  = one {A} {fs} o (At.above S) h (At.slots S) (At.base S)
      ex = Straight.s-exec (one-straight o) P fs
      ks = Keeps.k-slots (one-keeps o) fs
      head-eq : ∀ {x y : AbstractInstr} → x ∷ [] ≡ y ∷ [] → x ≡ y
      head-eq refl = refl
      live : live-frames (falloc (flat-step-straight i fs)) ≡ live-frames (falloc fs)
      live = cong₂ _∷_ (cong₂ _,_ (Keeps.k-cur (one-keeps o) fs) ks) (cong proj₁ (step-saved i fs))
      ab : Above A (falloc (flat-step-straight i fs))
      ab f j w = At.above S f j (subst (λ L → ExecFinal.in-window {FS} L f j ≡ true) live w)

  -- a jump, its label found
  jump : ∀ {fs l} → find-label R l ≡ find-label P l → (∀ p → find-label P l ≡ just p → In p) → At fs
       → halted (floc (do-jump (find-label P l) fs)) ≡ false
       → (do-jump (find-label R l) (onto A fs) ≡ onto A (do-jump (find-label P l) fs)) × At (do-jump (find-label P l) fs) × Same fs (do-jump (find-label P l) fs)
  jump {fs} {l} e t S h = by (find-label P l) refl h
    where
      by : ∀ m → find-label P l ≡ m → halted (floc (do-jump m fs)) ≡ false
         → (do-jump (find-label R l) (onto A fs) ≡ onto A (do-jump (find-label P l) fs)) × At (do-jump (find-label P l) fs) × Same fs (do-jump (find-label P l) fs)
      by (just p) q _ = trans (cong (λ m → do-jump m (onto A fs)) (trans e q)) (cong (λ m → onto A (do-jump m fs)) (sym q))
                      , subst (λ m → At (do-jump m fs)) (sym q) (to p (t p q) S)
                      , subst (λ m → Same fs (do-jump m fs)) (sym q) (same refl refl (λ _ _ _ _ → refl))
      by nothing  q h′ = ⊥-elim (t≢f h′)

  polar-up : ∀ z m m′ → (∀ {b} → m ≡ just b → m′ ≡ just b) → ∀ {b} → polar z m ≡ just b → polar z m′ ≡ just b
  polar-up true  m        m′ u e = u e
  polar-up false (just x) m′ u e = trans (cong (polar false) (u refl)) e
  polar-up false nothing  m′ u ()

  branch : ∀ {fs c z l} → find-label R l ≡ find-label P l → (∀ p → find-label P l ≡ just p → In p) → In (suc (fpc fs)) → At fs
         → ∀ t → polar z (reg-test (falloc fs) (floc fs) c) ≡ t → halted (floc (do-branch-test t l P fs)) ≡ false
         → (do-branch-test (polar z (reg-test (ontoA A (falloc fs)) (floc fs) c)) l R (onto A fs) ≡ onto A (do-branch-test t l P fs))
           × At (do-branch-test t l P fs) × Same fs (do-branch-test t l P fs)
  branch {fs} {c} {z} {l} e t n S m q h = by m q h
    where
      up : ∀ {b} → polar z (reg-test (falloc fs) (floc fs) c) ≡ just b → polar z (reg-test (ontoA A (falloc fs)) (floc fs) c) ≡ just b
      up = polar-up z (reg-test (falloc fs) (floc fs) c) _ (test-up {A} {falloc fs} (At.above S) (floc fs) c)
      by : ∀ t′ → polar z (reg-test (falloc fs) (floc fs) c) ≡ t′ → halted (floc (do-branch-test t′ l P fs)) ≡ false
         → (do-branch-test (polar z (reg-test (ontoA A (falloc fs)) (floc fs) c)) l R (onto A fs) ≡ onto A (do-branch-test t′ l P fs))
           × At (do-branch-test t′ l P fs) × Same fs (do-branch-test t′ l P fs)
      by (just true)  q′ h′ = let J = jump {fs} {l} e t S h′ in
        trans (cong (λ x → do-branch-test x l R (onto A fs)) (up q′)) (proj₁ J) , proj₂ J
      by (just false) q′ h′ = cong (λ x → do-branch-test x l R (onto A fs)) (up q′) , to (suc (fpc fs)) n S , same refl refl (λ _ _ _ _ → refl)
      by nothing      q′ h′ = ⊥-elim (t≢f h′)

-- ★ one step
carry1 : ∀ {fs i} → Fit (fpc fs) i → shift-of i ≡ 0 → At fs → halted (floc (flat-exec-instr i P fs)) ≡ false → Link fs i
carry1 {fs} (f-one {i} o v f n)    z S h = straight o v f n S (subst (λ x → halted (floc x) ≡ false) (Straight.s-exec (one-straight o) P fs) h)
carry1 {fs} (f-label f n)          z S h = lnk _ f refl refl refl (to (suc (fpc fs)) n S) (same refl refl (λ _ _ _ _ → refl))
carry1 {fs} (f-jmp {l} f e t)      z S h = let J = jump {fs} {l} e t S h in lnk _ f (proj₁ J) refl refl (proj₁ (proj₂ J)) (proj₂ (proj₂ J))
carry1 {fs} (f-br {c} {y} {l} f e t n) z S h =
  let J = branch {fs} {c} {y} {l} e t n S _ refl h in lnk _ f (proj₁ J) refl refl (proj₁ (proj₂ J)) (proj₂ (proj₂ J))
carry1 (f-move (m-push r) _ _)     () S h
carry1 (f-move (m-keep r) _ _)     () S h
carry1 (f-move (m-at r j) _ _)     () S h
carry1 (f-move (m-pop r _) _ _)    () S h
carry1 (f-move (m-ret b) _ _)      () S h

private
  -- a chain that does not end halted starts so
  starts : ∀ {n a b} → FlatSteps P n a b → halted (floc b) ≡ false → halted (floc a) ≡ false
  starts []            h = h
  starts ((r , _) ∷ _) h = r

private
  shifts-subst-start : ∀ {prog n a b c} (eq : a ≡ b) (ch : FlatSteps prog n a c) → shifts (subst (λ s → FlatSteps prog n s c) eq ch) ≡ shifts ch
  shifts-subst-start refl ch = refl

-- ★★ THE CHAIN
carry : Twin → ∀ {n fs fs′} (ch : FlatSteps P n fs fs′) → shifts ch ≡ 0 → halted (floc fs′) ≡ false → At fs
      → Σ (FlatSteps R n (onto A fs) (onto A fs′)) λ ch′ → chain-ctrls ch′ ≡ chain-ctrls ch × shifts ch′ ≡ 0 × At fs′ × Same fs fs′
carry tw []                                       z h S = [] , refl , refl , S , same refl refl (λ _ _ _ _ → refl)
carry tw (_∷_ {fs = fs} {k = n} {fs' = fs′} {i = i} (r , f) rest) z h S =
  let L = carry1 (tw (fpc fs) (At.here S) f) (m+n≡0⇒m≡0 (shift-of i) z) S (starts rest h)
      (ch , c , z′ , S′ , o) = carry tw rest (m+n≡0⇒n≡0 (shift-of i) z) h (Link.next L)
      ch₁ = subst (λ s → FlatSteps R n s (onto A fs′)) (sym (Link.run L)) ch
  in (r , Link.got L) ∷ ch₁
   , cong₂ _+_ (Link.ctrl L) (trans (chain-ctrls-subst-start (sym (Link.run L)) ch) c)
   , cong₂ _+_ (Link.still L) (trans (shifts-subst-start (sym (Link.run L)) ch) z′)
   , S′ , same-trans (Link.kept L) o

-- ★ one step that moves no frame, its end given
carry-one : Twin → ∀ {fs F i} → At fs → halted (floc fs) ≡ false → halted (floc F) ≡ false → fetch P (fpc fs) ≡ just i → shift-of i ≡ 0
          → flat-exec-instr i P fs ≡ F → Σ (FlatSteps R 1 (onto A fs) (onto A F)) λ ch′ → At F × shifts ch′ ≡ 0
carry-one tw S h hF f z refl = let X = carry tw ((h , f) ∷ []) (cong₂ _+_ z refl) hF S in proj₁ X , proj₁ (proj₂ (proj₂ (proj₂ X))) , proj₁ (proj₂ (proj₂ X))
