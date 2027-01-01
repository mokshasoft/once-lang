-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedCode — plan 0.159 step 4a (x86-32's tree walks): ★ THE CODE OF A FUNCTION THAT PUSHES AND
-- HAS A FRAME (`Emit.EmitAt.viaF` of each instruction) RUNS AS THE PLAIN CODE WITH THE PUSHED WORDS PEELED OFF.
--
-- The instructions such a function's straight code is of (`One`): a slot's word loaded or stored, its slot inside the
-- frame; a word, a heap word, a block, a free, a register's computation; each writing below the frame's register
-- (`Gp (k ∸ 1)`, `EmitAt.colF`). `viaF` turns each into one instruction that does, with the pushed frames on, what it does
-- without them (`FramedStep`), and the register stands (`RegsKept.step-above`), so the next one finds it (`based-step`).
-- What is asked of the state is that the plain step did not halt: a pointer it read through is then into a frame live
-- without the pushed ones, so with them too (`FramedGate`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_; _<ᵇ_; _≤ᵇ_; _∸_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Bool.Base using (Bool; false; true; _∧_; if_then_else_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.Type using (FitsInReg)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedCode (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                          (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ) where

open import Once.LinCore.VCode.Emit.FramedGate fmt {FS} using (Above; load-up; store-up; sigop-up; call-up)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (ctrl-of)
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (RBelow; Below; step-above)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; module Keeps; keeps-of; kp-load; kp-store; kp-alloc; kp-chain)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS}
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (viaF; rF)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; flat-exec-instr)
open FlatState using (floc; falloc)
open LocState using (regs; halted)
open AllocState using (current-frame; frame-slots)

-- (writes below the frame's register)
Low : AbstractReg → Set
Low = RBelow (k ∸ 1)

-- ★ the instructions of its straight code
data One : AbstractInstr → Set where
  o-get   : ∀ j r → (j <ᵇ FR) ≡ true → Low r → One (instr-load (s-word (p-slot j)) r)
  o-put   : ∀ r j → (j <ᵇ FR) ≡ true → One (instr-store r (p-slot j))
  o-reg   : ∀ r′ r → Low r → One (instr-load (s-reg r′) r)
  o-tag   : ∀ n r → Low r → One (instr-load (s-tag n) r)
  o-const : ∀ {b} (p : FitsInReg b) v r → Low r → One (instr-load (s-const p v) r)
  o-code  : ∀ ℓ r → Low r → One (instr-load (s-code ℓ) r)
  o-addr  : ∀ r′ j r → Low r → One (instr-load (s-addr-at r′ j) r)
  o-ld    : ∀ r′ j r → Low r → One (instr-load (s-word (p-at r′ j)) r)
  o-st    : ∀ r r′ j → One (instr-store r (p-at r′ j))
  o-alloc : ∀ r n → Low r → One (instr-alloc-heap r n)
  o-bumpt : ∀ r n → Low r → One (instr-list (l-bumpt r n))
  o-chain : ∀ n f l → One (instr-free-chain n f l)
  o-z     : One (instr-reg-op out-z)
  o-fits  : One (instr-list l-fits)
  o-room  : ∀ n → One (instr-list (l-room n))
  o-bit   : ∀ d → Low d → One (instr-reg-op (r-bit d))
  o-sig   : ∀ {X Y} (si : SigOpInfo X Y) as d → Low d → One (instr-reg-op (r-sigop si as d))
  -- (a sigop by call: its argument's address the frame's first slot, its answer a word, the frame's register none of those it
  -- may write)
  o-slot₀ : ∀ r → (0 <ᵇ FR) ≡ true → Low r → One (instr-load (s-addr-slot 0) r)
  o-call  : ∀ {X Y} (si : SigOpInfo X Y) → in-memory? Y ≡ false → FrameSemantics.fs-sclob FS ≤ k ∸ 1 → (k ≤ᵇ RegOps.sig-clob ro) ≡ false → One (instr-sigop si)

-- (so the register is not saved around it)
call-one : ∀ {X Y} (si : SigOpInfo X Y) → (k ≤ᵇ RegOps.sig-clob ro) ≡ false → viaF (instr-sigop si) ≡ instr-sigop si ∷ []
call-one si e = cong (λ b → if b then instr-ctrl (c-push rF) ∷ instr-sigop si ∷ instr-ctrl (c-pop rF) ∷ [] else instr-sigop si ∷ []) e

-- (each writes below the register, and keeps the frame)
one-below : ∀ {i} → One i → Below (k ∸ 1) i
one-below (o-get j r _ b)   = b
one-below (o-put r j _)     = _
one-below (o-reg r′ r b)    = b
one-below (o-tag n r b)     = b
one-below (o-const p v r b) = b
one-below (o-code ℓ r b)    = b
one-below (o-addr r′ j r b) = b
one-below (o-ld r′ j r b)   = b
one-below (o-st r r′ j)     = _
one-below (o-alloc r n b)   = b
one-below (o-bumpt r n b)   = b
one-below (o-chain n f l)   = _
one-below o-z               = _
one-below o-fits            = _
one-below (o-room n)        = _
one-below (o-bit d b)       = b
one-below (o-sig si as d b) = b
one-below (o-slot₀ r _ b)   = b
one-below (o-call si _ b _) = b

one-keeps : ∀ {i} → One i → Keeps i
one-keeps (o-get j r _ _)   = kp-load _ r
one-keeps (o-put r j _)     = kp-store r _
one-keeps (o-reg r′ r _)    = kp-load _ r
one-keeps (o-tag n r _)     = kp-load _ r
one-keeps (o-const p v r _) = kp-load _ r
one-keeps (o-code ℓ r _)    = kp-load _ r
one-keeps (o-addr r′ j r _) = kp-load _ r
one-keeps (o-ld r′ j r _)   = kp-load _ r
one-keeps (o-st r r′ j)     = kp-store r _
one-keeps (o-alloc r n _)   = kp-alloc r n
one-keeps (o-bumpt r n _)   = keeps-of (instr-list (l-bumpt r n)) (λ _ _ → refl) (λ _ _ → refl)
one-keeps (o-chain n f l)   = kp-chain n f l
one-keeps o-z               = keeps-of (instr-reg-op out-z) (λ _ _ → refl) (λ _ _ → refl)
one-keeps o-fits            = keeps-of (instr-list l-fits) (λ _ _ → refl) (λ _ _ → refl)
one-keeps (o-room n)        = keeps-of (instr-list (l-room n)) (λ _ _ → refl) (λ _ _ → refl)
one-keeps (o-bit d _)       = keeps-of (instr-reg-op (r-bit d)) (λ _ _ → refl) (λ _ _ → refl)
one-keeps (o-sig si as d _) = keeps-of (instr-reg-op (r-sigop si as d)) (λ _ _ → refl) (λ _ _ → refl)
one-keeps (o-slot₀ r _ _)   = kp-load _ r
one-keeps (o-call si _ _ _) = keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl)

-- ★ the register stands over one
based-step : ∀ {A fs i} → One i → Based rF A fs → Based rF A (flat-step-straight i fs)
based-step {A} {fs} {i} o b = record
  { word  = trans (proj₁ up) (trans (Based.word b) (cong (λ f → SV-Ptr (AtStack f 0)) (sym kc)))
  ; rd    = trans (cong (regIn FS rF ∧_) (proj₂ up)) (Based.rd b)
  ; under = λ j q → subst (λ f → Under A f (frame-slots (falloc fs))) (sym kc) (Based.under b) j (subst (λ n → (j <ᵇ n) ≡ true) ks q) }
  where
    up = step-above i fs (one-below o) (k ∸ 1) ≤-refl
    kc = Keeps.k-cur (one-keeps o) fs
    ks = Keeps.k-slots (one-keeps o) fs

private
  str : ∀ {i} → (∀ prog fs → flat-exec-instr i prog fs ≡ flat-step-straight i fs) → ctrl-of i ≡ 0 → Straight i
  str e c = record { s-exec = e ; s-ctrl = c }

-- (each a straight one)
one-straight : ∀ {i} → One i → Straight i
one-straight (o-get j r _ _)   = str (λ _ _ → refl) refl
one-straight (o-put r j _)     = str (λ _ _ → refl) refl
one-straight (o-reg r′ r _)    = str (λ _ _ → refl) refl
one-straight (o-tag n r _)     = str (λ _ _ → refl) refl
one-straight (o-const p v r _) = str (λ _ _ → refl) refl
one-straight (o-code ℓ r _)    = str (λ _ _ → refl) refl
one-straight (o-addr r′ j r _) = str (λ _ _ → refl) refl
one-straight (o-ld r′ j r _)   = str (λ _ _ → refl) refl
one-straight (o-st r r′ j)     = str (λ _ _ → refl) refl
one-straight (o-alloc r n _)   = str (λ _ _ → refl) refl
one-straight (o-bumpt r n _)   = str (λ _ _ → refl) refl
one-straight (o-chain n f l)   = str (λ _ _ → refl) refl
one-straight o-z               = str (λ _ _ → refl) refl
one-straight o-fits            = str (λ _ _ → refl) refl
one-straight (o-room n)        = str (λ _ _ → refl) refl
one-straight (o-bit d _)       = str (λ _ _ → refl) refl
one-straight (o-sig si as d _) = str (λ _ _ → refl) refl
one-straight (o-slot₀ r _ _)   = str (λ _ _ → refl) refl
one-straight (o-call si _ _ _) = str (λ _ _ → refl) refl

-- ★ one instruction: `viaF`'s for it is one instruction, alike
record Via (A : Frames) (fs : FlatState) (i : AbstractInstr) : Set where
  constructor via
  field
    it    : AbstractInstr
    is    : viaF i ≡ it ∷ []
    plain : Straight it
    run   : flat-step-straight it (onto A fs) ≡ onto A (flat-step-straight i fs)

one : ∀ {A fs i} (o : One i) → Above A (falloc fs) → halted (floc (flat-step-straight i fs)) ≡ false → frame-slots (falloc fs) ≡ FR → Based rF A fs → Via A fs i
one {A} {fs} (o-get j r lt _)   up h sl b = via _ refl (str (λ _ _ → refl) refl) (load-via b j r (subst (λ n → (j <ᵇ n) ≡ true) (sym sl) lt))
one {A} {fs} (o-put r j lt)     up h sl b = via _ refl (str (λ _ _ → refl) refl) (store-via b j r (subst (λ n → (j <ᵇ n) ≡ true) (sym sl) lt))
one {A} {fs} (o-reg r′ r _)     up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-reg r′ r A fs)
one {A} {fs} (o-tag n r _)      up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-tag n r A fs)
one {A} {fs} (o-const p v r _)  up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-const p v r A fs)
one {A} {fs} (o-code ℓ r _)     up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-code ℓ r A fs)
one {A} {fs} (o-addr r′ j r _)  up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-addr r′ j r A fs)
one {A} {fs} (o-ld r′ j r _)    up h sl b = via _ refl (str (λ _ _ → refl) refl) (load-up {A} {fs} r′ j r up h)
one {A} {fs} (o-st r r′ j)      up h sl b = via _ refl (str (λ _ _ → refl) refl) (store-up {A} {fs} r r′ j up h)
one {A} {fs} (o-alloc r n _)    up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-alloc r n A fs)
one {A} {fs} (o-bumpt r n _)    up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-bumpt r n A fs)
one {A} {fs} (o-chain n f l)    up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-chain n f l A fs)
one {A} {fs} o-z                up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-z A fs)
one {A} {fs} o-fits             up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-fits A fs)
one {A} {fs} (o-room n)         up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-room n A fs)
one {A} {fs} (o-bit d _)        up h sl b = via _ refl (str (λ _ _ → refl) refl) (nf-bit d A fs)
one {A} {fs} (o-sig si as d _)  up h sl b = via _ refl (str (λ _ _ → refl) refl) (sigop-up {A} {fs} si as d up h)
one {A} {fs} (o-slot₀ r lt _)   up h sl b = via _ refl (str (λ _ _ → refl) refl) (addr-via b r (subst (λ n → (0 <ᵇ n) ≡ true) (sym sl) lt) refl refl)
one {A} {fs} (o-call si _ _ q)  up h sl b = via _ (call-one si q) (str (λ _ _ → refl) refl) (call-up {A} {fs} si up h)

-- (the instruction `viaF` gives, whatever the state)
as-one : ∀ {i} → One i → Σ AbstractInstr λ i′ → viaF i ≡ i′ ∷ []
as-one (o-get j r _ _)   = _ , refl
as-one (o-put r j _)     = _ , refl
as-one (o-reg r′ r _)    = _ , refl
as-one (o-tag n r _)     = _ , refl
as-one (o-const p v r _) = _ , refl
as-one (o-code ℓ r _)    = _ , refl
as-one (o-addr r′ j r _) = _ , refl
as-one (o-ld r′ j r _)   = _ , refl
as-one (o-st r r′ j)     = _ , refl
as-one (o-alloc r n _)   = _ , refl
as-one (o-bumpt r n _)   = _ , refl
as-one (o-chain n f l)   = _ , refl
as-one o-z               = _ , refl
as-one o-fits            = _ , refl
as-one (o-room n)        = _ , refl
as-one (o-bit d _)       = _ , refl
as-one (o-sig si as d _) = _ , refl
as-one (o-slot₀ r _ _)   = _ , refl
as-one (o-call si _ _ q) = _ , call-one si q

----------------------------------------------------------------------
-- a push, a pop, the return: no step of a chain carried (`FramedPush` steps them); a pop writes below the frame register
data Move : AbstractInstr → Set where
  m-push : ∀ r   → Move (instr-ctrl (c-push r))
  m-keep : ∀ r   → Move (instr-ctrl (c-keep r))
  m-at   : ∀ r j → Move (instr-ctrl (c-push-at r j))
  m-pop  : ∀ r   → Low r → Move (instr-ctrl (c-pop r))
  m-ret  : ∀ b   → Move (instr-ctrl (c-ret b))

-- an instruction past which the next one runs
flows : AbstractInstr → Bool
flows (instr-ctrl (c-jmp _))       = false
flows (instr-ctrl (c-ret _))       = false
{-# CATCHALL #-}
flows _                            = true
