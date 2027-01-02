-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RSigopStep — D644/D645/D646 (plan 0.159): ★ the block step
-- of a register SigOp on x86-32 (`RSigopStep`, the field `x86-32-block-steps` takes).
--
-- Past the gate the operand words are there (through the frame gate), decode as the argument, the
-- destination is a register the target has, and the body is a chain the target computes inline
-- (`rsig-eq`: the frame semantics' `fs-rsig` is this arch's `inline?`). So the code is the chain's
-- (`chainCode`); each operand holds its word's literal (`RSigopCorr.opnd-at`) and reads no `edx`, the
-- spare; `TwoAddrRun.chain-run` runs it to `chainW` in the destination, the other registers but the
-- spare and memory kept; that is the SigOp's answer (`rsig-chain-lit`), and no role is `edx`, so the
-- write is the destination role's alone; where the chain divides, `Output` and `Input1` are killed
-- (decision b, `fs-rkill`: `eax`, `ecx` are the divide's) and the gate kept them off the operands (`sim-set-k`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-32.Syntax using (slot-size; imm)
open import Once.Spec.Float.Dyadic using (binary32)
open import Once.Spec.Name using (CanonicalName)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Once.SigOp.Info using (SigOpInfo; effect)
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
open import Once.CCC.Target.X86-32.RegSigop using (arch; imm32-bound; eqR; readsO)

import Data.Bool
module Once.Adequacy.ArchCorrectness.X86-32.RSigopStep
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary32)
  (rsig-eq : ∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rsig FS si ls ≡ Data.Bool._∨_ (TwoAddr.inline? arch si) (TwoAddr.inlineL arch si ls))
  (rkill-eq : ∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rkill FS si ls ≡ TwoAddr.killsL arch si ls)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _^_)
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow
open import Once.CCC.Machine.FlatStoreWF FS using (opnd-below; svm-below)
import Once.Spec.Word as OnceWord
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (⊤)
open import Data.Nat.Properties using (+-identityʳ; +-assoc)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; drop; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Type using (fits-int; fits-in-reg?)
open import Once.Target.X86-32.PhysReg using (Reg; edx; eax; ecx)
import Once.CCC.Target.X86-32.Semantics as X
open X.State using (memory; pc) renaming (regs to xregs; halted to xhalted)
open import Once.CCC.Target.X86-32.Syntax using (Program)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-trace; compile-abstract; reg-for; ropnd-of; slot-to-disp)
open import Once.CCC.Machine.SMCore
open LocState using (regs)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (floc; falloc; fpc; flink; fret)
open import Once.Arith.Machine.Chain using (Chain; chain; chainSem; safeL; safeDiv; divL; divides; cadd; csub; cmul; cdiv; crem; ccmp)
import Once.Arith.Machine.Chain as Chain
import Once.Arith.Machine.ChainLits as ChainLits
import Once.Arith.Machine.ZeroWalk
open import Once.Arith.Machine.ChainSem using (chainW; ChainOK; chainOK-map)
open import Once.CCC.Machine.RSigopChain using (LitAt; rsig-leavesL; rsig-chainL; lits-words; opAt; words-at; wordAt)
open import Once.Arith.Machine.TwoAddrRun using (module Regs)
open Regs arch using (inR; readsK; readsK-eq)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
open import Once.Adequacy.ArchCorrectness.X86-32.RegRoles using (x86-32-roles)
open RegRoles x86-32-roles using (reg-of; Realised)
import Once.Adequacy.ArchCorrectness.X86-32.RSigopRun as RR
open RR using (AtPC; Stable)
import Once.Adequacy.ArchCorrectness.X86-32.RegFacts as XF
import Once.Adequacy.ArchCorrectness.X86-32.StepLemmas as SL
open import Once.Adequacy.ArchCorrectness.X86-32.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-off-suc; fetch-block-nth)
import Once.Adequacy.ArchCorrectness.X86-32.FlatSimulation as FSim
open FSim o FS word-eq fmt-eq using (ZeroFlag; xrreg; module C; module CompiledCorrespondence)
open CompiledCorrespondence using (RSigopStep; CompiledCorr; module CompiledCorr)
open C.FlatCorrespondence using (HeapView; FlatCorr; enc-sv; RetAddrs; frames-of; module FlatCorr)
import Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
module RC = Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
  FS slot-size word-eq Reg x86-32-roles X.State xrreg X.State.memory X.State.halted X.heap-base

private
  ∧-tt : ∀ x {y} → (x ∧ y) ≡ true → (x ≡ true) × (y ≡ true)
  ∧-tt true  e = refl , e
  ∧-tt false ()

  present-just : ∀ {Y : Set} (m : Maybe Y) → present m ≡ true → Σ Y (λ y → m ≡ just y)
  present-just (just y) _ = y , refl
  present-just nothing  ()

  isChain-just : ∀ (m : Maybe Chain) → TwoAddr.isChain arch m ≡ true → Σ Chain (λ c → m ≡ just c)
  isChain-just (just c) _ = c , refl
  isChain-just nothing  ()

  decodeM-just : ∀ {A} b (m : Maybe (List (StoredValue FS))) {y} → decodeM {FS} {A} b m ≡ just y
               → Σ (List (StoredValue FS)) (λ ws → (m ≡ just ws) × (decodeWs b ws ≡ just y))
  decodeM-just b (just ws) e = ws , refl , e
  decodeM-just b nothing   ()

  -- operand `i` of the lowering is the operand's
  nth-map : ∀ as i {q} → opAt as i ≡ just q → TwoAddr.nth arch (map ropnd-of as) i ≡ ropnd-of q
  nth-map []       i       ()
  nth-map (q ∷ qs) zero    refl = refl
  nth-map (q ∷ qs) (suc i) e    = nth-map qs i e

  -- no realised role's register is `edx` (the spare): computed (`RegFacts`), not enumerated
  role-edx : ∀ ρ → Realised ρ → eqR (reg-of ρ) edx ≡ false
  role-edx ρ re = RR.eqR-false (reg-of ρ) edx (XF.no-role-≢ edx XF.no-role-edx ρ re)

  -- nor is a realised register of the flat machine's
  no-edx : ∀ r → Realised (role-of r) → eqR (reg-for r) edx ≡ false
  no-edx r re = trans (cong (λ x → eqR x edx) (C.reg-for-areg r)) (role-edx (role-of r) re)

  -- an operand's register is realised (a literal reads none)
  OpRe : ROpnd → Set
  OpRe (ro-reg r)  = Realised (role-of r)
  OpRe (ro-at r k) = Realised (role-of r)
  OpRe (ro-lit n)  = ⊤

  reads-edx : ∀ q → OpRe q → readsO (ropnd-of q) edx ≡ false
  reads-edx (ro-reg r)  re = no-edx r re
  reads-edx (ro-at r k) re = no-edx r re
  reads-edx (ro-lit n)  re = refl

  -- an operand with a word passed the register check (`regRd`)
  rd-in : ∀ b c {X : Set} {m : Maybe X} {w} → ifRd (b ∧ c) m ≡ just w → b ≡ true
  rd-in true  c e = refl
  rd-in false c ()

  opnd-re : (rr : RC.FC.RegsReal) → ∀ (loc : LocState FS) q {w} → opndWord loc q ≡ just w → OpRe q
  opnd-re rr loc (ro-reg r)  e = rr r (rd-in (regIn FS r) (reg-ok (regs loc) r) e)
  opnd-re rr loc (ro-at r k) e = rr r (rd-in (regIn FS r) (reg-ok (regs loc) r) e)
  opnd-re rr loc (ro-lit n)  e = tt

  -- two realised roles apart are two registers apart (`RegFacts.reg-of-inj`)
  off-eqR : ∀ ρ′ ρ → Realised ρ′ → Realised ρ → ¬ (ρ′ ≡ ρ) → eqR (reg-of ρ′) (reg-of ρ) ≡ false
  off-eqR ρ′ ρ re′ re ne = RR.eqR-false (reg-of ρ′) (reg-of ρ) (λ e → ne (XF.OR.reg-of-inj ρ′ ρ re′ re e))

  -- an operand's literal word, as x86-32 reads the operand (a literal: its word at the target's width)
  opnd-lv : ∀ {hv} s q x → RC.OpndAt hv s q (SV-Lit fits-int x) → Stable (ropnd-of q) × (X.readOperand s (ropnd-of q) ≡ just x)
  opnd-lv s (ro-reg r)  x e = tt , cong just (trans (cong (X.readReg (xregs s)) (C.reg-for-areg r)) e)
  opnd-lv s (ro-at r k) x e =
    tt , trans (cong (λ a → X.readMem (memory s) (a + slot-to-disp k)) (cong (X.readReg (xregs s)) (C.reg-for-areg r))) e
  opnd-lv s (ro-lit n)  x e = tt , cong just (trans (cong (λ B → OnceWord.Width.norm B n) (cong (8 *_) (sym word-eq))) e)

  -- the lowering's literal map is the flat machine's (`ropnd-of` keeps a literal an immediate)
  lits-agree : ∀ as i → TwoAddr.litsOf arch (map ropnd-of as) i ≡ litsOf as i
  lits-agree []                 i       = refl
  lits-agree (ro-reg r ∷ as)    zero    = refl
  lits-agree (ro-at r k ∷ as)   zero    = refl
  lits-agree (ro-lit n ∷ as)    zero    = refl
  lits-agree (ro-reg r ∷ as)    (suc i) = lits-agree as i
  lits-agree (ro-at r k ∷ as)   (suc i) = lits-agree as i
  lits-agree (ro-lit n ∷ as)    (suc i) = lits-agree as i

  -- a gate's chain: there, and safe
  ∨-tt : ∀ x y → (x Data.Bool.∨ y) ≡ true → (x ≡ true) ⊎ (y ≡ true)
  ∨-tt true  y e = inj₁ refl
  ∨-tt false y e = inj₂ e

  sd-just : ∀ (m : Maybe Chain) → safeDiv m ≡ true → Σ Chain (λ c → (m ≡ just c) × (safeL (Chain.rest c) ≡ true))
  sd-just (just (chain f os)) e = chain f os , refl , e
  sd-just nothing             ()

  not-tt : ∀ b → not b ≡ true → b ≡ false
  not-tt false _ = refl
  not-tt true  ()

  -- the gate's operand check (decision b): no operand in `Output`/`Input1`, the answer no `Input1`
  offIO-at : ∀ as j {q} → offIO as ≡ true → opAt as j ≡ just q → ioOpnd q ≡ false
  offIO-at []       j       h ()
  offIO-at (o ∷ as) zero    h refl = not-tt (ioOpnd o) (proj₁ (∧-tt (not (ioOpnd o)) h))
  offIO-at (o ∷ as) (suc j) h e    = offIO-at as j (proj₂ (∧-tt (not (ioOpnd o)) h)) e

  -- the registers past `Output`/`Input1`'s roles: no `eax`, `ecx`
  io-roles : ∀ r → ioReg r ≡ false → ¬ (role-of r ≡ role-out) × ¬ (role-of r ≡ role-in1)
  io-roles (Gp i) e = (λ ()) , (λ ())
  io-roles Input1 ()
  io-roles Output ()

  -- the chain's clobbers (`RSigopRun.clob`): `edx` alone where it divides not; else `eax`, `edx`, `ecx`
  Out3 : Reg → Set
  Out3 x = (eqR x eax ≡ false) × (eqR x edx ≡ false) × (eqR x ecx ≡ false)

  out3-role : ∀ ρ → Realised ρ → ¬ (ρ ≡ role-out) → ¬ (ρ ≡ role-in1) → Out3 (reg-of ρ)
  out3-role ρ re no ni = off-eqR ρ role-out re tt no , role-edx ρ re , off-eqR ρ role-in1 re tt ni

  -- out of the divide's registers: out of every op's clobbers
  clobs-all : ∀ prog x t os → Out3 x → inR x (RR.x86-32-chain.clobs prog t os) ≡ false
  clobs-all prog x t []                  o = refl
  clobs-all prog x t ((cadd , l) ∷ os)   o = clobs-all prog x t os o
  clobs-all prog x t ((csub , l) ∷ os)   o = clobs-all prog x t os o
  clobs-all prog x t ((cmul , l) ∷ os)   o = clobs-all prog x t os o
  clobs-all prog x t ((ccmp c , l) ∷ os) o = cong₂ Data.Bool._∨_ (proj₁ (proj₂ o)) (clobs-all prog x t os o)
  clobs-all prog x t ((cdiv , l) ∷ os)   o =
    cong₂ Data.Bool._∨_ (proj₁ o) (cong₂ Data.Bool._∨_ (proj₁ (proj₂ o)) (cong₂ Data.Bool._∨_ (proj₂ (proj₂ o)) (clobs-all prog x t os o)))
  clobs-all prog x t ((crem , l) ∷ os)   o =
    cong₂ Data.Bool._∨_ (proj₁ o) (cong₂ Data.Bool._∨_ (proj₁ (proj₂ o)) (cong₂ Data.Bool._∨_ (proj₂ (proj₂ o)) (clobs-all prog x t os o)))

  clobs-at : ∀ prog x t os (b : Bool) → divL os ≡ b → eqR x edx ≡ false → (b ≡ true → Out3 x)
           → inR x (RR.x86-32-chain.clobs prog t os) ≡ false
  clobs-at prog x t []                   b e ne h = refl
  clobs-at prog x t ((cadd , l) ∷ os)    b e ne h = clobs-at prog x t os b e ne h
  clobs-at prog x t ((csub , l) ∷ os)    b e ne h = clobs-at prog x t os b e ne h
  clobs-at prog x t ((cmul , l) ∷ os)    b e ne h = clobs-at prog x t os b e ne h
  clobs-at prog x t ((ccmp c , l) ∷ os)  b e ne h = cong₂ Data.Bool._∨_ ne (clobs-at prog x t os b e ne h)
  clobs-at prog x t ((cdiv , l) ∷ os)    true  e ne h = clobs-all prog x t ((cdiv , l) ∷ os) (h refl)
  clobs-at prog x t ((crem , l) ∷ os)    true  e ne h = clobs-all prog x t ((crem , l) ∷ os) (h refl)
  clobs-at prog x t ((cdiv , l) ∷ os)    false () ne h
  clobs-at prog x t ((crem , l) ∷ os)    false () ne h

  -- ★ a register the chain's code keeps: no spare, and where it divides none of the divide's
  clobs-free : ∀ prog x t os → eqR x edx ≡ false → (divL os ≡ true → Out3 x)
             → inR x (RR.x86-32-chain.clobs prog t os) ≡ false
  clobs-free prog x t os ne h = clobs-at prog x t os (divL os) refl ne h

  -- the register operand reads its register; a literal none
  OpFree : ROpnd → List Reg → Set
  OpFree (ro-reg r)  K = inR (reg-for r) K ≡ false
  OpFree (ro-at r k) K = inR (reg-for r) K ≡ false
  OpFree (ro-lit n)  K = ⊤

  readsK-imm : ∀ n K → readsK (imm n) K ≡ false
  readsK-imm n []      = refl
  readsK-imm n (x ∷ K) = readsK-imm n K

  nc-op : ∀ q K → OpFree q K → readsK (ropnd-of q) K ≡ false
  nc-op (ro-reg r)  K h = trans (readsK-eq (ropnd-of (ro-reg r)) (reg-for r) (λ _ → refl) K) h
  nc-op (ro-at r k) K h = trans (readsK-eq (ropnd-of (ro-at r k)) (reg-for r) (λ _ → refl) K) h
  nc-op (ro-lit n)  K h = readsK-imm n K

  op-free : ∀ prog q t os → OpRe q → (divL os ≡ true → ioOpnd q ≡ false) → OpFree q (RR.x86-32-chain.clobs prog t os)
  op-free prog (ro-reg r)  t os re h =
    clobs-free prog (reg-for r) t os (no-edx r re)
      (λ dv → let ir = io-roles r (h dv) in subst Out3 (sym (C.reg-for-areg r)) (out3-role (role-of r) re (proj₁ ir) (proj₂ ir)))
  op-free prog (ro-at r k) t os re h =
    clobs-free prog (reg-for r) t os (no-edx r re)
      (λ dv → let ir = io-roles r (h dv) in subst Out3 (sym (C.reg-for-areg r)) (out3-role (role-of r) re (proj₁ ir) (proj₂ ir)))
  op-free prog (ro-lit n)  t os re h = tt

  -- a role kept by the kill
  spared-io : ∀ ρ → RC.FC.Spared true ρ → ¬ (ρ ≡ role-out) × ¬ (ρ ≡ role-in1)
  spared-io role-sp     _ = (λ ()) , (λ ())
  spared-io role-clos   _ = (λ ()) , (λ ())
  spared-io role-heap   _ = (λ ()) , (λ ())
  spared-io (role-gp i) _ = (λ ()) , (λ ())
  spared-io role-hd     _ = (λ ()) , (λ ())
  spared-io role-out    ()
  spared-io role-in1    ()

  -- the gate's kill check, where the chain divides
  rk-true : ∀ k as d → rk-ok k as d ≡ true → k ≡ true → (offIO as ≡ true) × (isIn1 d ≡ false)
  rk-true true as d h refl = proj₁ (∧-tt (offIO as) h) , not-tt (isIn1 d) (proj₂ (∧-tt (offIO as) h))

  -- the block's code, at the pc
  at-code : ∀ cp p (is R : Program) → (∀ n → X.fetch cp (p + n) ≡ X.fetch (drop n (is ++ R)) zero) → AtPC cp p is
  at-code cp p []       R h = tt
  at-code cp p (i ∷ is) R h =
    trans (cong (X.fetch cp) (sym (+-identityʳ p))) (h zero)
    , at-code cp (p + 1) is R (λ n → trans (cong (X.fetch cp) (+-assoc p 1 n)) (h (suc n)))

-- ★ the block step; and where the body's root writes the flags (`SMCore.zfRoot`), the zero flag past it is the
-- answer's zero test (`RSigopRun.chain-zero`)
block-step-zero : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B) as d → CompiledCorr hv prog fs s
  → LocState.halted (floc fs) ≡ false
  → FlatMachine.fetch {FS} prog (fpc fs) ≡ just (instr-reg-op (r-sigop si as d))
  → Once.Adequacy.ArchCorrectness.FlatCore.RunLow.RunLow o FS slot-size word-eq prog fs
  → RC.FC.RegsReal
  → FlatMachine.gate-ok {FS} (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs) ≡ true
  → Σ (CompiledCorrespondence.BlockStep hv prog fs s (instr-reg-op (r-sigop si as d)))
      (λ b → zfRoot (SigOpInfo.sem si) (litsOf as) ≡ true → RR.ZeroOf (proj₁ b) (reg-for d))
block-step-zero {hv} prog fs s {A} {B} si as d cc h ft rl rr gk = go , zero-at
  where
    i = instr-reg-op (r-sigop si as d)
    b = SigOpInfo.baseA si
    cp = compile-trace prog
    rs = map ropnd-of as
    d′ = reg-for d
    dc = CompiledCorr.dataCorr cc
    po = CompiledCorr.pc-off cc
    ls = litsOf as
    k = FrameSemantics.fs-rkill FS si ls
    halt-s : xhalted s ≡ false
    halt-s = trans (FlatCorr.halt-eq dc) h
    -- the gate, in its parts
    g₁ = ∧-tt (opnds-gated (falloc fs) (floc fs) as) gk
    g₂ = ∧-tt (present (decodeM b (opndWords (floc fs) as))) (proj₂ g₁)
    g₃ = ∧-tt (regIn FS d) (proj₂ g₂)
    g₄ = ∧-tt (FrameSemantics.fs-rsig FS si ls) (proj₂ g₃)
    g₅ = ∧-tt (opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as) (proj₂ g₄)
    gT : opnds-gated (falloc fs) (floc fs) as ≡ true
    gT = proj₁ g₁
    xT : present (decodeM b (opndWords (floc fs) as)) ≡ true
    xT = proj₁ g₂
    dT : regIn FS d ≡ true
    dT = proj₁ g₃
    iT : FrameSemantics.fs-rsig FS si ls ≡ true
    iT = proj₁ g₄
    kT : rk-ok k as d ≡ true
    kT = proj₂ g₅
    dec = present-just (decodeM b (opndWords (floc fs) as)) xT
    dm : decodeM b (opndWords (floc fs) as) ≡ just (proj₁ dec)
    dm = proj₂ dec
    wd = decodeM-just b (opndWords (floc fs) as) dm
    ws = proj₁ wd
    ew : opndWords (floc fs) as ≡ just ws
    ew = proj₁ (proj₂ wd)
    ed : decodeWs b ws ≡ just (proj₁ dec)
    ed = proj₂ (proj₂ wd)
    -- the chain the lowering emits (at its literals, the flat machine's: `lits-agree`), there and safe
    ext : Chain.chainSemL imm32-bound ls (SigOpInfo.sem si) ≡ Chain.chainSemL imm32-bound (TwoAddr.litsOf arch rs) (SigOpInfo.sem si)
    ext = ChainLits.chainSemL-ext imm32-bound ls (TwoAddr.litsOf arch rs) (λ j → sym (lits-agree as j)) (SigOpInfo.sem si)
    sdL : safeDiv (Chain.chainSemL imm32-bound ls (SigOpInfo.sem si)) ≡ true
    sdL = [ (λ e → ChainLits.safeDiv-mono imm32-bound ls (SigOpInfo.sem si) e) , (λ e → e) ]′
            (∨-tt (TwoAddr.inline? arch si) (TwoAddr.inlineL arch si ls) (trans (sym (rsig-eq si ls)) iT))
    ch = sd-just (Chain.chainSemL imm32-bound (TwoAddr.litsOf arch rs) (SigOpInfo.sem si)) (trans (cong safeDiv (sym ext)) sdL)
    c = proj₁ ch
    ec : Chain.chainSemL imm32-bound (TwoAddr.litsOf arch rs) (SigOpInfo.sem si) ≡ just c
    ec = proj₁ (proj₂ ch)
    sf : safeL (Chain.rest c) ≡ true
    sf = proj₂ (proj₂ ch)
    reD : Realised (role-of d)
    reD = rr d dT
    -- the code: the chain's
    cd-eq : compile-abstract i ≡ TwoAddr.chainCode arch rs d′ c
    cd-eq = cong (TwoAddr.codeOr arch rs d′) ec
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract i ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    atpc : AtPC cp (pc s) (TwoAddr.chainCode arch rs d′ c)
    atpc = subst (AtPC cp (pc s)) cd-eq (at-code cp (pc s) (compile-abstract i) _ code-at)
    -- the kill (decision b): exactly where the chain divides
    module K = RR.x86-32-chain cp
    os = Chain.rest (TwoAddr.swap arch rs d′ c)
    t = K.tgt rs d′ (Chain.first (TwoAddr.swap arch rs d′ c)) os
    kq : k ≡ divL os
    kq = trans (rkill-eq si ls) (trans (cong divides ext) (trans (cong divides ec) (sym (K.swap-div rs d′ c))))
    kd : divL os ≡ true → (offIO as ≡ true) × (isIn1 d ≡ false)
    kd dv = rk-true k as d kT (trans kq dv)
    -- the operands: word `j`'s literal, read off its operand
    lv : ℕ → ℕ
    lv j = Once.CCC.Machine.RSigopChain.litOf (wordAt ws j)
    leaves : ChainOK (LitAt ws) c
    leaves = rsig-leavesL si imm32-bound (TwoAddr.litsOf arch rs) ws ec ed
    -- (decision 3) the operands' words are words: the run's store invariant (D397)
    lvB : ∀ j → LitAt ws j → lv j < X.W.modulus
    lvB j L =
      let w = words-at (floc fs) as j ew L
      in subst (λ B′ → lv j < 2 ^ B′) (cong (8 *_) word-eq)
           (subst (svm-below (AllocState.next-heap-ref (falloc fs))) (proj₂ (proj₂ w))
                  (opnd-below (floc fs) (proj₁ w) (Once.Adequacy.ArchCorrectness.FlatCore.RunLow.run-flat-wf o FS slot-size word-eq prog fs rl)))
    lvOK : ∀ j → LitAt ws j → K.LV s rs lv j
    lvOK j L =
      let w = words-at (floc fs) as j ew L
          op = subst (λ q → Stable q × (X.readOperand s q ≡ just (lv j))) (sym (nth-map as j (proj₁ (proj₂ w))))
                 (opnd-lv s (proj₁ w) (lv j) (RC.opnd-at dc rr (C.FlatCorrespondence.regs-off dc (Once.Adequacy.ArchCorrectness.FlatCore.RunLow.run-ptr-bounds o FS slot-size word-eq prog fs rl)) as j (proj₁ w) _ gT (proj₁ (proj₂ w)) (proj₂ (proj₂ w))))
      in proj₁ op , proj₂ op , lvB j L
    nsOK : ∀ j → LitAt ws j → K.NoSpare rs j
    nsOK j L =
      let w = words-at (floc fs) as j ew L
      in trans (cong (λ q → readsO q edx) (nth-map as j (proj₁ (proj₂ w)))) (reads-edx (proj₁ w) (opnd-re rr (floc fs) (proj₁ w) (proj₂ (proj₂ w))))
    ncOK : ∀ j → LitAt ws j → K.NoClob rs (K.clobC rs d′ c) j
    ncOK j L =
      let w = words-at (floc fs) as j ew L
      in trans (cong (λ q → readsK q (K.clobC rs d′ c)) (nth-map as j (proj₁ (proj₂ w))))
           (nc-op (proj₁ w) (K.clobC rs d′ c)
             (op-free cp (proj₁ w) t os (opnd-re rr (floc fs) (proj₁ w) (proj₂ (proj₂ w)))
               (λ dv → offIO-at as j (proj₁ (kd dv)) (proj₁ (proj₂ w)))))
    run = K.chain-run rs lv s d′ c (chainOK-map lvOK c leaves) (chainOK-map nsOK c leaves) (chainOK-map ncOK c leaves) sf
            (Once.Arith.Machine.ChainSem.chainSemL-below imm32-bound (TwoAddr.litsOf arch rs) (SigOpInfo.sem si) ec)
    s′ = proj₁ run
    got : X.readReg (xregs s′) d′ ≡ chainW 32 lv c
    got = proj₁ (proj₂ (proj₂ run))
    kept = proj₁ (proj₂ (proj₂ (proj₂ run)))
    same : memory s′ ≡ memory s
    same = proj₂ (proj₂ (proj₂ (proj₂ run)))
    st = proj₁ (proj₁ (proj₂ run)) halt-s atpc
    -- the answer
    v = rSigopVal si (effect si) (fits-in-reg? B) (decodeM (SigOpInfo.baseA si) (opndWords (floc fs) as))
    vEq : v ≡ SV-Lit fits-int (chainW (8 * frame-word FS) lv c)
    vEq = trans (cong (rSigopVal si (effect si) (fits-in-reg? B)) dm)
                (rsig-chainL si imm32-bound (TwoAddr.litsOf arch rs) ws lv ec ed (λ j e → cong Once.CCC.Machine.RSigopChain.litOf e)
                   (λ j n e → lits-words (floc fs) as ew j n (trans (sym (lits-agree as j)) e)))
    eW : chainW 32 lv c ≡ enc-sv hv v
    eW = sym (trans (cong (enc-sv hv) vEq) (cong (λ q → chainW q lv c) (cong (8 *_) word-eq)))
    -- a role the kill spares keeps its register
    off : ∀ ρ′ → Realised ρ′ → ¬ (ρ′ ≡ role-of d) → RC.FC.Spared k ρ′ → X.readReg (xregs s′) (reg-of ρ′) ≡ X.readReg (xregs s) (reg-of ρ′)
    off ρ′ re′ ne sp =
      kept (reg-of ρ′) (subst (λ q → eqR (reg-of ρ′) q ≡ false) (sym (C.reg-for-areg d)) (off-eqR ρ′ (role-of d) re′ reD ne))
           (role-edx ρ′ re′)
           (clobs-free cp (reg-of ρ′) t os (role-edx ρ′ re′)
              (λ dv → let io = spared-io ρ′ (subst (λ q → RC.FC.Spared q ρ′) (trans kq dv) sp) in out3-role ρ′ re′ (proj₁ io) (proj₂ io)))
    sr : RC.FC.SetsRoleK k s s′ (role-of d) (chainW 32 lv c)
    sr = record
      { k-at = trans (cong (X.readReg (xregs s′)) (sym (C.reg-for-areg d))) got
      ; k-off = λ ρ′ {re′} ne sp → off ρ′ re′ ne sp
      ; k-mem = same
      ; k-halt = trans (proj₂ (proj₂ st)) (sym halt-s) }
    len-eq : length (compile-abstract i) ≡ length (TwoAddr.chainCode arch rs d′ c)
    len-eq = cong length cd-eq
    exe : X.exec (length (compile-abstract i)) cp s ≡ just s′
    exe = trans (cong (λ q → X.exec q cp s) (trans len-eq (sym (+-identityʳ _)))) (SL.exec-steps 0 (proj₁ st))
    pco : pc s′ ≡ blk-off prog (suc (fpc fs))
    pco = trans (proj₁ (proj₂ st))
            (trans (cong (_+ length (TwoAddr.chainCode arch rs d′ c)) po)
              (trans (cong (blk-off prog (fpc fs) +_) (sym len-eq)) (sym (blk-off-suc prog (fpc fs) i ft))))
    cc′ : CompiledCorr hv prog (straight-go i fs) s′
    cc′ = record
      { dataCorr = RC.FC.sim-set-k fs s s′ (suc (fpc fs)) d v k dc sr eW
      ; pc-off = pco
      ; ret-eq = subst (λ m → RetAddrs (blk-off prog) m (λ a w → m a ≡ just w) (flink fs) (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                   (sym same) (CompiledCorr.ret-eq cc)
      ; code-eq = CompiledCorr.code-eq cc }
    go = s′ , exe , subst (λ f → CompiledCorr hv prog f s′) (sym (straight-pass i fs gk)) cc′
    zero-at : zfRoot (SigOpInfo.sem si) ls ≡ true → RR.ZeroOf s′ d′
    zero-at z =
      subst (λ m → RR.ZeroM m s′)
            (RR.chain-zero cp rs d′ c (Once.Arith.Machine.ZeroWalk.root-last imm32-bound ls (SigOpInfo.sem si) z (trans ext ec) sf))
            (proj₂ (proj₁ (proj₂ run)) nothing tt)

block-step-r-sigop : RSigopStep
block-step-r-sigop prog fs s si as d cc h ft rl rr gk = proj₁ (block-step-zero prog fs s si as d cc h ft rl rr gk)

-- ★ what the engine's flags fact asks (`CompiledCorrespondence.RSigopZf`)
block-step-r-sigop-zf : CompiledCorrespondence.RSigopZf ZeroFlag
block-step-r-sigop-zf prog fs s w r (zw si as g z) cc h ft rl rr gk s′ ex =
  subst (ZeroFlag s′) (C.reg-for-areg (Gp g))
    (subst (λ q → RR.ZeroOf q (reg-for (Gp g))) (just-inj (trans (sym (proj₁ (proj₂ (proj₁ b)))) ex)) (proj₂ b z))
  where
    b = block-step-zero prog fs s si as (Gp g) cc h ft rl rr gk
    just-inj : ∀ {a c : X.State} → just a ≡ just c → a ≡ c
    just-inj refl = refl
