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
-- What is asked of the state is that a word read or written through a pointer is behind no stack address (`Sides`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_; _∸_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Bool.Base using (false; true; _∧_)
open import Data.List.Base using ([]; _∷_; _++_; concatMap)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤)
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

open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (RBelow; Below; step-above)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; module Keeps; keeps-of; kp-load; kp-store; kp-alloc; kp-chain)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS}
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (viaF; rF)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight)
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
  o-bit   : ∀ d → Low d → One (instr-reg-op (r-bit d))
  o-sig   : ∀ {X Y} (si : SigOpInfo X Y) as d → Low d → One (instr-reg-op (r-sigop si as d))

-- what one asks of the state it runs at
Side : ∀ {i} → One i → FlatState → Set
Side (o-ld r′ j r _)    fs = NS (readReg (regs (floc fs)) r′)
Side (o-st r r′ j)      fs = NS (readReg (regs (floc fs)) r′)
Side (o-sig si as d _)  fs = OpNS (floc fs) as
{-# CATCHALL #-}
Side o                  fs = ⊤

-- a run's: each where the run gets to it
Sides : ∀ {t} → All One t → FlatState → Set
Sides []                _  = ⊤
Sides (_∷_ {x = i} o os) fs = halted (floc fs) ≡ false → Side o fs × Sides os (flat-step-straight i fs)

private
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
  one-below (o-bit d b)       = b
  one-below (o-sig si as d b) = b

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
  one-keeps (o-bit d _)       = keeps-of (instr-reg-op (r-bit d)) (λ _ _ → refl) (λ _ _ → refl)
  one-keeps (o-sig si as d _) = keeps-of (instr-reg-op (r-sigop si as d)) (λ _ _ → refl) (λ _ _ → refl)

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

-- ★ one instruction: `viaF`'s for it is one instruction, alike
record Via (A : Frames) (fs : FlatState) (i : AbstractInstr) : Set where
  constructor via
  field
    it  : AbstractInstr
    is  : viaF i ≡ it ∷ []
    run : flat-step-straight it (onto A fs) ≡ onto A (flat-step-straight i fs)

one : ∀ {A fs i} (o : One i) → Side o fs → frame-slots (falloc fs) ≡ FR → Based rF A fs → Via A fs i
one {A} {fs} (o-get j r lt _)   s sl b = via _ refl (load-via b j r (subst (λ n → (j <ᵇ n) ≡ true) (sym sl) lt))
one {A} {fs} (o-put r j lt)     s sl b = via _ refl (store-via b j r (subst (λ n → (j <ᵇ n) ≡ true) (sym sl) lt))
one {A} {fs} (o-reg r′ r _)     s sl b = via _ refl (nf-reg r′ r A fs)
one {A} {fs} (o-tag n r _)      s sl b = via _ refl (nf-tag n r A fs)
one {A} {fs} (o-const p v r _)  s sl b = via _ refl (nf-const p v r A fs)
one {A} {fs} (o-code ℓ r _)     s sl b = via _ refl (nf-code ℓ r A fs)
one {A} {fs} (o-addr r′ j r _)  s sl b = via _ refl (nf-addr r′ j r A fs)
one {A} {fs} (o-ld r′ j r _)    s sl b = via _ refl (load-heap A fs r′ j r s)
one {A} {fs} (o-st r r′ j)      s sl b = via _ refl (store-heap A fs r r′ j s)
one {A} {fs} (o-alloc r n _)    s sl b = via _ refl (nf-alloc r n A fs)
one {A} {fs} (o-bumpt r n _)    s sl b = via _ refl (nf-bumpt r n A fs)
one {A} {fs} (o-chain n f l)    s sl b = via _ refl (nf-chain n f l A fs)
one {A} {fs} o-z                s sl b = via _ refl (nf-z A fs)
one {A} {fs} (o-bit d _)        s sl b = via _ refl (nf-bit d A fs)
one {A} {fs} (o-sig si as d _)  s sl b = via _ refl (sigop-onto A fs si as d s)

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
as-one (o-bit d _)       = _ , refl
as-one (o-sig si as d _) = _ , refl

-- ★★ a stretch of them
code-alike : ∀ {A} t (os : All One t) fs → Sides os fs → frame-slots (falloc fs) ≡ FR → Based rF A fs → Alike A t (concatMap viaF t) fs
code-alike []      []       fs ss sl b = _
code-alike {A} (i ∷ t) (o ∷ os) fs ss sl b =
  subst (λ v → Alike A (i ∷ t) (v ++ concatMap viaF t) fs) (sym (proj₂ (as-one o)))
    (λ run → let V = one o (proj₁ (ss run)) sl b in
        trans (cong (λ i′ → flat-step-straight i′ (onto A fs)) (∷-injectiveˡ (trans (sym (proj₂ (as-one o))) (Via.is V)))) (Via.run V)
      , code-alike t os (flat-step-straight i fs) (proj₂ (ss run)) (trans (Keeps.k-slots (one-keeps o) fs) sl) (based-step o b))

code-runs : ∀ {A} t (os : All One t) fs → Sides os fs → frame-slots (falloc fs) ≡ FR → Based rF A fs
          → runS (concatMap viaF t) (onto A fs) ≡ onto A (runS t fs)
code-runs {A} t os fs ss sl b = runS-onto A t (concatMap viaF t) fs (code-alike t os fs ss sl b)
