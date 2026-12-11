-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalCaller (plan 0.111 S4 (c))
--
-- THE CALLER'S HALF of an external call (`ExternalJoint.Owed`): the machine at
-- the call meets the callee's precondition (`Spec.ABI.Asks`), its frames stand
-- above the callee's window, and what a callee keeps the caller keeps. Read off
-- the run: the step does not fault, so the machine's check passed
-- (`SMCore.sigop-gate`); the room check left the callee's window (`Budget`);
-- the frames are whole, aligned and under the stack's top.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; NonZero; suc; _≤_)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-out; role-in1; role-sp)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles)

open import Once.CCC.Codegen.StackDepth using (callee-window-words; sigop-need; call-words; sigop-scratch)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalCaller
  (o : CanonicalName)
  (FS : FrameSemantics)
  {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) (roles : RegRoles Reg)
  ⦃ slot-size-nz : NonZero (Convention.word-bytes κ) ⦄
  (word-eq : frame-word FS ≡ Convention.word-bytes κ)
  (xhalted : Machine.State M → Bool)
  (heap-base : ℕ)
  -- the arch's registers are the convention's
  (arg-is  : RegRoles.in1-reg roles ≡ Convention.arg κ)
  (sp-is   : RegRoles.sp-reg roles ≡ Convention.sp κ)
  (saved   : ∀ ρ → RegRoles.Realised roles ρ → ¬ (ρ ≡ role-out) → ¬ (ρ ≡ role-in1) → RegRoles.reg-of roles ρ ∈ Convention.preserved κ)
  (dst-own : ∀ {r} → r ∈ Convention.preserved κ → ¬ (r ≡ Convention.dst κ))
  (arg-dst : ¬ (Convention.arg κ ≡ Convention.dst κ))
  (window  : Convention.stack-words κ ≡ callee-window-words)
  (align   : suc (FrameSemantics.frame-align FS) ≡ Convention.sp-align-words κ)
  (running : ∀ {s s′} → Machine.Resumes M s s′ → xhalted s′ ≡ false)
  -- the program's memory reaches from 0 to `limit` (the stack's region)
  (limit   : ℕ)
  (owned   : ∀ {a} → a ≤ limit → Machine.Owned M a)
  (below   : ∀ f → FrameSemantics.frame-base FS f ≤ limit)
  where

open import Data.Nat.Base using (zero; _+_; _*_; _∸_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <-≤-trans; ≤-<-trans; <⇒≤; <-irrefl; m≤m+n; m∸n+n≡m; m+n≤o⇒n≤o; +-monoʳ-≤; *-monoˡ-≤; +-assoc; +-comm; *-distribʳ-+; +-identityʳ; <ᵇ⇒<)
import Data.Bool
open import Data.List.Relation.Unary.Any using (here)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; SigOpSem; sigop-owner; External; ext-ffi; ext-calls; ext-emits; ext-halts)
open SigOpInfo using (sem; baseA)
import Once.Spec.Signature as S
open S using (BTy; ⟦_⟧ᵇ)
open import Once.Spec.Type using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
open import Once.Spec.ABI using (place; by-ref; inMemory)
open import Once.Spec.ABI.Layout using (words)
open import Once.IR.Semantics.Event using (baseOf)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; fetch; module FlatState)
open FlatState using (flink; floc; fpc; falloc)
open LocState using (regs)
open FrameSemantics FS using (Frame; frame-base; _≟F_; slot-addr-linear)
open AbstractExec {FS} using (sigop-gate; sigop-regs-ok; arg-words; ans-words; tsize)
open ExecFinal {FS} using (in-window; range-ok; ans-ok; after-arg; same-frame)
open Convention κ using (word-bytes; arg; dst; sp; stack-words; sp-align-words; preserved)
open Machine M using (State; reg; Owned)
open Call M κ tn using (Asks; _∈ʷ_; Aligned; WordsAt; []; _∷_; At; at-none; at-reg; at-mem; _⊩ᵃ_∋_; stack-window; arg-window; dst-window)
module C = Call M κ tn using (Frame)
open RegRoles roles using (out-reg; sp-reg)

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds as FB
import Once.Adequacy.ArchCorrectness.FlatCore.FrameAlign as FA
import Once.Adequacy.ArchCorrectness.FlatCore.Budget as BG
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded as GE
import Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded as NE
import Once.Adequacy.ArchCorrectness.FlatCore.CalleeFrame as CF
open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller word-bytes Reg roles State reg (Machine.load M) xhalted
  using (PreservesCaller; module PreservesCaller; CallerWord)
private
  module CFC = FC FS word-bytes word-eq Reg roles State reg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; FlatCorr; module FlatCorr; enc-sv; frames-of; window-floor; windows-reanchor; StackWindows; amap)
  module FBo = FB o FS word-bytes word-eq using (In; run-frames)
  module FAo = FA o FS word-bytes word-eq using (low-sigop-aligned)
  module BGo = BG o FS word-bytes word-eq Reg roles State reg (Machine.load M) xhalted heap-base using (Budget; sigop-room)
  module RLo = RL o FS word-bytes word-eq using (RunLow; run-link-nothing; sigop-gated)
  module CFo = CF M κ tn roles xhalted sp-is saved running limit owned using (frame-preserves)
open CFC using (HeapView; FlatCorr; enc-sv; frames-of; StackWindows; amap)
open CFC.HeapView using (hfront; lo; front-pos; front-lo)
open FBo using (In)

ty : BTy → Type
ty = S.⌜_⌝ {0}

------------------------------------------------------------------------
-- The state at the call: the caller's, past the move of the destination
------------------------------------------------------------------------
record Moved (b : BTy) (s s₁ : State) : Set where
  field
    mo-reg  : ∀ r → ¬ (r ≡ dst) → reg s₁ r ≡ reg s r
    mo-mem  : ∀ x → Machine.load M s₁ x ≡ Machine.load M s x
    mo-halt : xhalted s₁ ≡ xhalted s
    mo-dst  : place b ≡ by-ref → reg s₁ dst ≡ reg s out-reg
open Moved

private
  ∧-l : ∀ {a b} → a Data.Bool.∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl
  ∧-r : ∀ {a b} → a Data.Bool.∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  -- the answer's check is the argument's
  ans-range : ∀ fr n v → ans-ok fr n v ≡ true → range-ok fr n v ≡ true
  ans-range fr zero    v                        e = refl
  ans-range fr (suc n) (SV-Ptr (AtStack f j))   e = e
  ans-range fr (suc n) (SV-Ptr (AtDynamic _))   ()
  ans-range fr (suc n) (SV-Lit _ _)             ()
  ans-range fr (suc n) (SV-Tag _)               ()
  ans-range fr (suc n) (SV-Code _)              ()

  -- what passes it is a live frame's
  on-stack : ∀ fr n v → range-ok fr (suc n) v ≡ true → Σ Frame λ f → Σ ℕ λ j → (v ≡ SV-Ptr (AtStack f j)) × (in-window fr f (n + j) ≡ true)
  on-stack fr n (SV-Ptr (AtStack f j)) e = f , j , refl , e
  on-stack fr n (SV-Ptr (AtDynamic _)) ()
  on-stack fr n (SV-Lit _ _) ()
  on-stack fr n (SV-Tag _) ()
  on-stack fr n (SV-Code _) ()

  -- a live slot's frame, and its extent
  live : ∀ {T} fr f k → All (In T) fr → in-window fr f k ≡ true → Σ ℕ λ b → In T (f , b) × (k < b)
  live []             f k _        ()
  live {T} ((g , b) ∷ fr) f k (i ∷ is) e = pick (g ≟F f) e
    where
      pick : ∀ (d : Dec (g ≡ f)) → win-pick d (k Data.Nat.Base.<ᵇ b) (in-window fr f k) ≡ true → Σ ℕ λ b → In T (f , b) × (k < b)
      pick (no _)     e′ = live fr f k is e′
      pick (yes refl) e′ = or (k Data.Nat.Base.<ᵇ b) refl e′
        where or : ∀ x → (k Data.Nat.Base.<ᵇ b) ≡ x → x Data.Bool.∨ in-window fr f k ≡ true → Σ ℕ λ b → In T (f , b) × (k < b)
              or true  q _ = b , i , <ᵇ⇒< k b (subst Data.Bool.T (sym q) _)
              or false _ r = live fr f k is r

  same : ∀ {f g : Frame} {b} → (d : Dec (f ≡ g)) → same-frame d b ≡ true → (f ≡ g) × (b ≡ true)
  same (yes e) q = e , q
  same (no _)  ()

------------------------------------------------------------------------
-- THE CALLER, at the SigOp
------------------------------------------------------------------------
module Caller {hv : HeapView} {prog fs} {s s₁ : State} {X} {b : BTy} (si : SigOpInfo X (ty b))
  (rl  : RLo.RunLow prog fs) (run : LocState.halted (floc fs) ≡ false) (ftq : fetch prog (fpc fs) ≡ just (instr-sigop si))
  (ext : External (sem si)) (corr : FlatCorr hv fs s) (bud : BGo.Budget hv prog fs) (mv : Moved b s s₁) where

  module G = GE FS M κ tn (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (words-tsize)
  module N = NE FS M κ tn (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (words-tsize; stored)

  a : BTy
  a = baseOf X (baseA si)

  top : Frame
  top = proj₁ (FBo.run-frames rl)

  frames : All (In (frame-base top)) (frames-of (falloc fs))
  frames = proj₂ (FBo.run-frames rl)

  no-link : flink fs ≡ nothing
  no-link = RLo.run-link-nothing prog fs rl ftq (λ _ ()) (λ _ _ f → nofn (trans (sym ftq) f))
    where nofn : ∀ {ℓ bb} → just (instr-sigop si) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
          nofn ()

  private
    I O : StoredValue FS
    I = readReg (regs (floc fs)) Input1
    O = readReg (regs (floc fs)) Output
    fr = frames-of (falloc fs)
    T  = frame-base top

    -- the machine's check, at a step that does not fault
    gate : sigop-gate (falloc fs) si (floc fs) ≡ true
    gate = RLo.sigop-gated prog fs si rl run ftq

  in-ok : reg-ok (regs (floc fs)) Input1 ≡ true
  in-ok = ∧-l (∧-l {sigop-regs-ok (ty b) (floc fs)} gate)

  arg-range : range-ok fr (arg-words (baseA si)) I ≡ true
  arg-range = ∧-l {range-ok fr (arg-words (baseA si)) I} (∧-r {sigop-regs-ok (ty b) (floc fs)} gate)

  private
    ans-range′ : ans-ok fr (ans-words (ty b)) O ≡ true
    ans-range′ = ∧-l {ans-ok fr (ans-words (ty b)) O} (∧-r {range-ok fr (arg-words (baseA si)) I} (∧-r {sigop-regs-ok (ty b) (floc fs)} gate))

    after : (Data.Bool.not (in-memory? (ty b)) Data.Bool.∨ after-arg (arg-words (baseA si)) I O) ≡ true
    after = ∧-l {Data.Bool.not (in-memory? (ty b)) Data.Bool.∨ after-arg (arg-words (baseA si)) I O}
              (∧-r {ans-ok fr (ans-words (ty b)) O} (∧-r {range-ok fr (arg-words (baseA si)) I} (∧-r {sigop-regs-ok (ty b) (floc fs)} gate)))

    sp-s : reg s sp ≡ frame-base (AllocState.current-frame (falloc fs))
    sp-s = trans (cong (reg s) (sym sp-is)) (CFC.FlatCorr.sp-eq corr)

    sp-at : reg s₁ sp ≡ reg s sp
    sp-at = mo-reg mv sp (dst-own (here refl))

    arg-at : reg s₁ arg ≡ reg s arg
    arg-at = mo-reg mv arg arg-dst

  -- the callee's window is below the caller's stack pointer, above its heap
  callee-room : hfront hv + stack-words * word-bytes ≤ reg s₁ sp
  callee-room = subst (hfront hv + stack-words * word-bytes ≤_) (trans (cong (reg s) sp-is) (sym sp-at))
           (subst (λ n → hfront hv + n * word-bytes ≤ reg s sp-reg) (trans (need ext) (sym window)) (BGo.sigop-room bud corr ftq))
    where
      need : External (sem si) → sigop-need si ≡ callee-window-words
      need = go (sem si)
        where
          go : ∀ {A B} (c : SigOpSem A B) → External c → call-words (sigop-owner c) + sigop-scratch c ≡ callee-window-words
          go _ ext-ffi   = refl
          go _ ext-calls = refl
          go _ ext-emits = refl
          go _ ext-halts = refl

  private
    sp-top : reg s₁ sp ≤ T
    sp-top = subst (_≤ T) (trans (sym sp-s) (sym sp-at)) (head frames)
      where
        pos : 0 < frame-base (AllocState.current-frame (falloc fs))
        pos = subst (0 <_) (trans sp-at sp-s) (<-≤-trans (front-pos hv) (≤-trans (m≤m+n (hfront hv) (stack-words * word-bytes)) callee-room))
        head : All (In T) fr → frame-base (AllocState.current-frame (falloc fs)) ≤ T
        head ((_ , inj₁ z) ∷ _) = ⊥-elim (<-irrefl refl (subst (0 <_) z pos))
        head ((_ , inj₂ l) ∷ _) = ≤-trans (m≤m+n _ _) l

    sp-pos : 0 < reg s₁ sp
    sp-pos = <-≤-trans (front-pos hv) (≤-trans (m≤m+n (hfront hv) (stack-words * word-bytes)) callee-room)

    T-owned : ∀ {x} → x ≤ T → Owned x
    T-owned le = owned (≤-trans le (below top))

    -- the live frames, from the stack pointer
    stands : StackWindows (amap hv) (Machine.load M s) (LocState.stackMem (floc fs)) (reg s₁ sp) fr
    stands = CFC.windows-reanchor (lo hv) (reg s₁ sp) (AllocState.current-frame (falloc fs)) (AllocState.frame-slots (falloc fs))
               (AllocState.saved-frames (falloc fs)) (≤-reflexive (trans sp-at sp-s)) (CFC.FlatCorr.stack-eq corr)

    -- WORDS OF A LIVE FRAME: `suc n` of them, from the address `base`
    record Words (v : StoredValue FS) (base n : ℕ) : Set where
      field
        frame : Frame
        slot  : ℕ
        ptr   : v ≡ SV-Ptr (AtStack frame slot)
        win   : in-window fr frame (n + slot) ≡ true
        addr  : base ≡ frame-base frame + slot * word-bytes

    module Spot {v base n} (w : Words v base n) where
      open Words w
      private
        L = live fr frame (n + slot) frames win
        b′ = proj₁ L

      floor : reg s₁ sp ≤ frame-base frame
      floor = CFC.window-floor (reg s₁ sp) fr frame (n + slot) win stands

      whole : Aligned base
      whole = let (k , e) = proj₁ (proj₁ (proj₂ L)) in
        k + slot , trans addr (trans (cong (_+ slot * word-bytes) e) (sym (*-distribʳ-+ word-bytes k slot)))

      above : ∀ {x} → base ≤ x → reg s₁ sp ≤ x
      above le = ≤-trans floor (≤-trans (m≤m+n (frame-base frame) (slot * word-bytes)) (subst (_≤ _) addr le))

      end : base + suc n * word-bytes ≡ frame-base frame + suc (n + slot) * word-bytes
      end = trans (cong (_+ suc n * word-bytes) addr)
              (trans (+-assoc (frame-base frame) (slot * word-bytes) (suc n * word-bytes))
                (cong (frame-base frame +_) (trans (sym (*-distribʳ-+ word-bytes slot (suc n))) (cong (_* word-bytes) (+-comm slot (suc n))))))

      under : base + suc n * word-bytes ≤ T
      under = subst (_≤ T) (sym end) (by (proj₂ (proj₁ (proj₂ L))))
        where
          by : _ → frame-base frame + suc (n + slot) * word-bytes ≤ T
          by (inj₁ z) = ⊥-elim (<-irrefl refl (<-≤-trans sp-pos (subst (reg s₁ sp ≤_) z floor)))
          by (inj₂ l) = ≤-trans (+-monoʳ-≤ (frame-base frame) (*-monoˡ-≤ word-bytes (proj₂ (proj₂ L)))) l

    enc-stack : ∀ f j → enc-sv hv (SV-Ptr (AtStack f j)) ≡ frame-base f + j * word-bytes
    enc-stack f j = trans (slot-addr-linear f j) (cong (λ w → frame-base f + j * w) word-eq)

    words-of : ∀ n v {base} → range-ok fr (suc n) v ≡ true → base ≡ enc-sv hv v → Words v base n
    words-of n v ok e = let (f , j , p , w) = on-stack fr n v ok in
      record { frame = f ; slot = j ; ptr = p ; win = w ; addr = trans e (trans (cong (enc-sv hv) p) (enc-stack f j)) }

    -- a word of a window of `m` words is in one of `suc n`
    inside : ∀ {x base} m → base ≤ x → x < base + m * word-bytes → Σ ℕ λ n → m ≡ suc n
    inside {x} {base} zero    lo hi = ⊥-elim (<-irrefl refl (<-≤-trans (subst (x <_) (+-identityʳ base) hi) lo))
    inside         (suc n) lo hi = n , refl

    -- what is passed in memory is what the machine's check counts
    arg-mem : ∀ {X} (bt : Base ∅ₖ X) → inMemory (place (baseOf X bt)) (words (baseOf X bt)) ≡ arg-words bt
    arg-mem (b-var {i = ()} _)
    arg-mem b-Unit       = refl
    arg-mem b-Void       = refl
    arg-mem b-Int        = refl
    arg-mem b-Float      = refl
    arg-mem bt@(b-* _ _) = G.words-tsize bt
    arg-mem bt@(b-+ _ _) = G.words-tsize bt

    dst-mem : ∀ c → inMemory (place c) (words c) ≡ ans-words (ty c)
    dst-mem S.unit      = refl
    dst-mem S.void      = refl
    dst-mem S.int       = refl
    dst-mem S.float     = refl
    dst-mem c@(_ S.* _) = N.words-tsize c
    dst-mem c@(_ S.+ _) = N.words-tsize c

    dst-ref : ∀ c {n} → ans-words (ty c) ≡ suc n → place c ≡ by-ref
    dst-ref S.unit    ()
    dst-ref S.void    ()
    dst-ref S.int     ()
    dst-ref S.float   ()
    dst-ref (_ S.* _) _ = refl
    dst-ref (_ S.+ _) _ = refl

    ref-mem : ∀ c → place c ≡ by-ref → in-memory? (ty c) ≡ true
    ref-mem S.unit    ()
    ref-mem S.void    ()
    ref-mem S.int     ()
    ref-mem S.float   ()
    ref-mem (_ S.* _) _ = refl
    ref-mem (_ S.+ _) _ = refl

  -- the answer's buffer: `Output` has its address
  handle : place b ≡ by-ref → reg s₁ dst ≡ enc-sv hv O
  handle ref = trans (mo-dst mv ref) (CFC.FlatCorr.out-eq corr out-ok)
    where out-ok : reg-ok (regs (floc fs)) Output ≡ true
          out-ok = subst (λ m → (Data.Bool.not m Data.Bool.∨ reg-ok (regs (floc fs)) Output) ≡ true) (ref-mem b ref)
                     (∧-r {reg-ok (regs (floc fs)) Input1} (∧-l {sigop-regs-ok (ty b) (floc fs)} gate))

  private
    arg-spot : ∀ {x} → x ∈ʷ arg-window a s₁ → Σ ℕ λ n → (arg-words (baseA si) ≡ suc n) × Words I (reg s₁ arg) n × (x < reg s₁ arg + suc n * word-bytes)
    arg-spot {x} (lo , hi) = by (inside (arg-words (baseA si)) lo hi′)
      where
        hi′ = subst (λ m → x < reg s₁ arg + m * word-bytes) (arg-mem (baseA si)) hi
        by : (Σ ℕ λ n → arg-words (baseA si) ≡ suc n) → _
        by (n , e) = n , e
          , words-of n I (subst (λ m → range-ok fr m I ≡ true) e arg-range)
              (trans arg-at (trans (cong (reg s) (sym arg-is)) (CFC.FlatCorr.in1-eq corr in-ok)))
          , subst (λ m → x < reg s₁ arg + m * word-bytes) e hi′

    dst-words : ∀ {n} → ans-words (ty b) ≡ suc n → Words O (reg s₁ dst) n
    dst-words {n} e = words-of n O (ans-range fr (suc n) O (subst (λ m → ans-ok fr m O ≡ true) e ans-range′)) (handle (dst-ref b e))

    dst-spot : ∀ {x} → x ∈ʷ dst-window b s₁ → Σ ℕ λ n → (ans-words (ty b) ≡ suc n) × Words O (reg s₁ dst) n × (x < reg s₁ dst + suc n * word-bytes)
    dst-spot {x} (lo , hi) = by (inside (ans-words (ty b)) lo hi′)
      where
        hi′ = subst (λ m → x < reg s₁ dst + m * word-bytes) (dst-mem b) hi
        by : (Σ ℕ λ n → ans-words (ty b) ≡ suc n) → _
        by (n , e) = n , e , dst-words e , subst (λ m → x < reg s₁ dst + m * word-bytes) e hi′

    -- the argument's words end where the answer's begin, or before
    past : ∀ {n m} → arg-words (baseA si) ≡ suc n → ans-words (ty b) ≡ suc m → (A : Words I (reg s₁ arg) n) → (D : Words O (reg s₁ dst) m)
         → reg s₁ arg + suc n * word-bytes ≤ reg s₁ dst
    past {n} ea ed A D =
      subst₂ _≤_ (sym (Spot.end A)) (trans (cong (λ f → frame-base f + Words.slot D * word-bytes) (proj₁ S)) (sym (Words.addr D)))
        (+-monoʳ-≤ (frame-base (Words.frame A)) (*-monoˡ-≤ word-bytes (<ᵇ⇒< (n + Words.slot A) (Words.slot D) (subst Data.Bool.T (sym (proj₂ S)) _))))
      where
        checked : after-arg (suc n) (SV-Ptr (AtStack (Words.frame A) (Words.slot A))) (SV-Ptr (AtStack (Words.frame D) (Words.slot D))) ≡ true
        checked = subst₂ (λ v w → after-arg (suc n) v w ≡ true) (Words.ptr A) (Words.ptr D)
                    (subst (λ k → after-arg k I O ≡ true) ea
                      (subst (λ q → (Data.Bool.not q Data.Bool.∨ after-arg (arg-words (baseA si)) I O) ≡ true) (ref-mem b (dst-ref b ed)) after))
        S = same (Words.frame A ≟F Words.frame D) checked

    stack-under : ∀ {x} → x ∈ʷ stack-window s₁ → x < reg s₁ sp
    stack-under {x} (_ , hi) = subst (x <_) (m∸n+n≡m (m+n≤o⇒n≤o (hfront hv) callee-room)) hi

  -- ★ THE CALLEE IS ASKED
  asks : ∀ {v : ⟦ a ⟧ᵇ} → s ⊩ᵃ a ∋ v → Asks a b s₁ v
  asks (ws , lay , at) = record
    { argument    = ws , lay , moved at
    ; sp-aligned  = let (k , e) = FAo.low-sigop-aligned rl si ftq in
                    k , trans sp-at (trans sp-s (trans e (cong (λ w → k * (w * word-bytes)) align)))
    ; arg-aligned = λ i → Spot.whole (proj₁ (proj₂ (proj₂ (arg-spot i))))
    ; dst-aligned = λ i → Spot.whole (proj₁ (proj₂ (proj₂ (dst-spot i))))
    ; stack-own   = λ i → T-owned (≤-trans (<⇒≤ (stack-under i)) sp-top)
    ; arg-own     = λ i → let (n , _ , w , lt) = arg-spot i in T-owned (≤-trans (<⇒≤ lt) (Spot.under w))
    ; dst-own     = λ i → let (n , _ , w , lt) = dst-spot i in T-owned (≤-trans (<⇒≤ lt) (Spot.under w))
    ; arg-apart   = λ i st → let (n , _ , w , _) = arg-spot i in <-irrefl refl (<-≤-trans (stack-under st) (Spot.above w (proj₁ i)))
    ; dst-apart   = λ i → let (m , em , w , _) = dst-spot i in
                      (λ ia → let (n , en , u , lt) = arg-spot ia in <-irrefl refl (<-≤-trans lt (≤-trans (past en em u w) (proj₁ i))))
                    , (λ st → <-irrefl refl (<-≤-trans (stack-under st) (Spot.above w (proj₁ i)))) }
    where
      wordsAt : ∀ {y cs} → WordsAt s y cs → WordsAt s₁ y cs
      wordsAt []       = []
      wordsAt (e ∷ es) = trans (mo-mem mv _) e ∷ wordsAt es
      moved : ∀ {p cs} → At s arg (reg s arg) p cs → At s₁ arg (reg s₁ arg) p cs
      moved at-none      = at-none
      moved (at-reg e)   = at-reg (trans arg-at e)
      moved (at-mem _ w) = at-mem refl (subst (λ y → WordsAt s₁ y _) (sym arg-at) (wordsAt w))

  -- ★ what the callee keeps, the caller keeps
  kept : ∀ {s′} → C.Frame b s₁ s′ → PreservesCaller (hfront hv) T (λ x → x ∈ʷ dst-window b s₁) s s′
  kept {s′} f = record
    { pv-role = λ ρ {re} no ni → trans (PreservesCaller.pv-role pv ρ {re} no ni) (mo-reg mv _ (dst-own (saved ρ re no ni)))
    ; pv-mem  = λ x c nd → trans (PreservesCaller.pv-mem pv x (subst (λ q → CallerWord (hfront hv) q T x) (sym role-sp₁) c) nd) (mo-mem mv x)
    ; pv-halt = trans (PreservesCaller.pv-halt pv) (mo-halt mv) }
    where
      role-sp₁ : reg s₁ sp-reg ≡ reg s sp-reg
      role-sp₁ = trans (cong (reg s₁) sp-is) (trans sp-at (cong (reg s) (sym sp-is)))
      pv = CFo.frame-preserves s₁ s′ f (trans (mo-halt mv) (trans (CFC.FlatCorr.halt-eq corr) run)) callee-room sp-top (below top)

  -- ★ the answer's buffer, when it is in memory
  buffer-at : ∀ {m} → place b ≡ by-ref → tsize (ty b) ≡ suc m
            → Σ Frame λ f → Σ ℕ λ j → (O ≡ SV-Ptr (AtStack f j)) × (in-window fr f (m + j) ≡ true) × (reg s₁ dst ≡ frame-base f + j * word-bytes)
  buffer-at ref e = let w = dst-words (trans (ans-size b ref) e) in
    Words.frame w , Words.slot w , Words.ptr w , Words.win w , Words.addr w
    where ans-size : ∀ c → place c ≡ by-ref → ans-words (ty c) ≡ tsize (ty c)
          ans-size S.unit    ()
          ans-size S.void    ()
          ans-size S.int     ()
          ans-size S.float   ()
          ans-size (_ S.* _) _ = refl
          ans-size (_ S.+ _) _ = refl
