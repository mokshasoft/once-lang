-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.ClosureKept — D925 on x86-32: THE SAVED CLOSURE IN `edx`.
--
-- `edx` holds the closure pointer from its save to the call only (`RegRoles.clos-on` false). Each load and store of the
-- flat machine is one instruction here, and none writes `edx`: no register of the flat machine's is `edx` (`no-edx`).
-- What `EventEngine.Supply` asks: `move-keeps` and `save-sets`.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.Adequacy.ArchCorrectness.X86-32.ClosureKept (FS : FrameSemantics) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_; drop)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.CCC.Label using (thunk)
open import Once.CCC.Machine.ClosureMoves using (MoveI; mv-load; mv-store)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; module FlatState)
open FlatState using (fpc)
open import Once.CCC.Machine.SMCore
  using (AbstractReg; Input1; Output; Gp; AbstractTrace; Place; p-slot; p-at; p-rec; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code
        ; instr-load; instr-store; instr-save-closure-reg)
import Once.CCC.Target.X86-32.Semantics as X
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-trace; place-of; reg-for)
open import Once.CCC.Target.X86-32.Syntax using (Program; Mem; Operand; mem; mov; reg; mov-code)
open import Once.Target.GpOrder using (at-all; kept-by)
open import Once.Target.X86-32.PhysReg using (Reg; edx; ecx; gp-order)
open import Once.Type using (fits-int; fits-float)
open import Once.Adequacy.ArchCorrectness.X86-32.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-len; blk-off; fetch-block-head)
import Once.Adequacy.ArchCorrectness.X86-32.RegFacts as XF
open import Once.Adequacy.ArchCorrectness.X86-32.StepLemmas
  using (fetch-exec; exec-mov-none; step-mov-rr; step-mov-ri; step-mov-rm; step-mov-mr; step-mov-code; step-mov-code-miss; step-lea)

private
  rd : X.State → Reg → X.Word
  rd s r = X.readReg (X.State.regs s) r

  -- no register of the flat machine's is `edx`
  no-edx : ∀ r → ¬ (edx ≡ reg-for r)
  no-edx Input1 ()
  no-edx Output ()
  no-edx (Gp i) = at-all {P = λ q → ¬ (edx ≡ q)} gp-order [] (kept-by (λ ()) ((λ ()) ∷ (λ ()) ∷ [])) i

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  -- one instruction's run is its step
  if-same : ∀ (b : Bool) (t : X.State) → (if b then just t else just t) ≡ just t
  if-same true  t = refl
  if-same false t = refl

  cont : ∀ {cp} m {s′} → X.exec-cont 0 cp m ≡ just s′ → m ≡ just s′
  cont nothing  ()
  cont (just t) e = trans (sym (if-same (X.State.halted t) t)) e

  one : ∀ cp s {s′} → X.State.halted s ≡ false → X.exec 1 cp s ≡ just s′ → X.step-not-halted cp s ≡ just s′
  one cp s h ex = cont (X.step-not-halted cp s)
    (trans (sym (cong (λ b → if b then just s else X.exec-cont 0 cp (X.step-not-halted cp s)) h)) ex)

  -- a step to a known state that keeps `edx`
  to : ∀ {m : Maybe X.State} {t s′ v} → m ≡ just s′ → m ≡ just t → rd t edx ≡ v → rd s′ edx ≡ v
  to a b k = subst (λ z → rd z edx ≡ _) (just-inj (trans (sym b) a)) k

  miss : ∀ s r v → rd (record s { regs = X.writeReg (X.State.regs s) (reg-for r) v }) edx ≡ rd s edx
  miss s r v = XF.RX.write-miss (X.State.regs s) (reg-for r) edx v (no-edx r)

  -- a load from memory: from a word it holds (else the step is stuck, and there is no state past it)
  stuck : ∀ {cp s r m} → X.fetch cp (X.State.pc s) ≡ just (mov (reg r) (mem m)) → X.readMem (X.State.memory s) (X.effectiveAddr s m) ≡ nothing
        → X.step-not-halted cp s ≡ nothing
  stuck {cp} {s} {r} {m} ft e = trans (fetch-exec {cp} ft) (exec-mov-none {cp} {s} {reg r} {mem m} e)

  no-state : ∀ {A : Set} {a : A} {m : Maybe A} → m ≡ just a → ¬ (m ≡ nothing)
  no-state refl ()

  mem-load : ∀ cp s s′ r m → X.fetch cp (X.State.pc s) ≡ just (mov (reg (reg-for r)) (mem m)) → X.step-not-halted cp s ≡ just s′ → rd s′ edx ≡ rd s edx
  mem-load cp s s′ r m ft st = by (X.readMem (X.State.memory s) (X.effectiveAddr s m)) refl
    where
      by : ∀ w → X.readMem (X.State.memory s) (X.effectiveAddr s m) ≡ w → rd s′ edx ≡ rd s edx
      by (just v) e = to st (step-mov-rm {cp} {s} {reg-for r} {m} {v} ft e) (miss s r v)
      by nothing  e = ⊥-elim (no-state st (stuck {cp} {s} {reg-for r} {m} ft e))

  code-load : ∀ cp s s′ r ℓ → X.fetch cp (X.State.pc s) ≡ just (mov-code (reg-for r) ℓ) → X.step-not-halted cp s ≡ just s′ → rd s′ edx ≡ rd s edx
  code-load cp s s′ r ℓ ft st = by (X.find-label cp (thunk ℓ)) refl
    where
      by : ∀ w → X.find-label cp (thunk ℓ) ≡ w → rd s′ edx ≡ rd s edx
      by (just j) e = to st (step-mov-code {cp} {s} {reg-for r} {ℓ} {j} ft e) (miss s r j)
      by nothing  e = to st (step-mov-code-miss {cp} {s} {reg-for r} {ℓ} ft e) refl

  place-mem : ∀ p → Σ Mem (λ m → place-of p ≡ mem m)
  place-mem (p-slot k) = _ , refl
  place-mem (p-at r k) = _ , refl
  place-mem (p-rec k)  = _ , refl

-- ★ a load or a store keeps `edx`
move-keeps : ∀ prog fs s s′ i → MoveI i → fetch prog (fpc fs) ≡ just i → X.State.pc s ≡ blk-off prog (fpc fs) → X.State.halted s ≡ false
           → X.exec (blk-len i) (compile-trace prog) s ≡ just s′ → rd s′ edx ≡ rd s edx
move-keeps prog fs s s′ i mv ft po h ex = go mv ft ex
  where
    cp = compile-trace prog
    hd : ∀ {j} → fetch prog (fpc fs) ≡ just j → X.fetch cp (X.State.pc s) ≡ X.fetch (compile-trace (j ∷ drop (suc (fpc fs)) prog)) 0
    hd {j} f = trans (cong (X.fetch cp) po) (fetch-block-head prog (fpc fs) j f)
    go : ∀ {i} → MoveI i → fetch prog (fpc fs) ≡ just i → X.exec (blk-len i) cp s ≡ just s′ → rd s′ edx ≡ rd s edx
    go (mv-load (s-reg r′) r) f e = to (one cp s h e) (step-mov-rr {cp} {s} {reg-for r} {reg-for r′} (hd f)) (miss s r _)
    go (mv-load (s-word p) r) f e = let (m , q) = place-mem p in
      mem-load cp s s′ r m (trans (hd f) (cong (λ o → just (mov (reg (reg-for r)) o)) q)) (one cp s h e)
    go (mv-load (s-addr-slot k) r) f e = to (one cp s h e) (step-lea {cp} {s} {reg-for r} (hd f)) (miss s r _)
    go (mv-load (s-addr-at r′ k) r) f e = to (one cp s h e) (step-lea {cp} {s} {reg-for r} (hd f)) (miss s r _)
    go (mv-load (s-tag n) r) f e = to (one cp s h e) (step-mov-ri {cp} {s} {reg-for r} (hd f)) (miss s r _)
    go (mv-load (s-const fits-int v) r) f e = to (one cp s h e) (step-mov-ri {cp} {s} {reg-for r} (hd f)) (miss s r _)
    go (mv-load (s-const fits-float v) r) f e = to (one cp s h e) (step-mov-ri {cp} {s} {reg-for r} (hd f)) (miss s r _)
    go (mv-load (s-code ℓ) r) f e = code-load cp s s′ r ℓ (hd f) (one cp s h e)
    go (mv-store r p) f e = let (m , q) = place-mem p in
      to (one cp s h e) (step-mov-mr {cp} {s} {m} {reg-for r} (trans (hd f) (cong (λ o → just (mov o (reg (reg-for r)))) q))) refl

-- ★ the save puts it there
save-sets : ∀ prog fs s s′ → fetch prog (fpc fs) ≡ just instr-save-closure-reg → X.State.pc s ≡ blk-off prog (fpc fs) → X.State.halted s ≡ false
          → X.exec (blk-len instr-save-closure-reg) (compile-trace prog) s ≡ just s′ → rd s′ edx ≡ rd s ecx
save-sets prog fs s s′ ft po h ex =
  to (one cp s h ex)
     (step-mov-rr {cp} {s} {edx} {ecx} (trans (cong (X.fetch cp) po) (fetch-block-head prog (fpc fs) instr-save-closure-reg ft)))
     (XF.RX.write-hit (X.State.regs s) edx (rd s ecx) refl)
  where cp = compile-trace prog
