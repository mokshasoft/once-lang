-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RSigopStep — D643/D644/D645 (plan 0.159): ★ the block step
-- of a register SigOp on x86-32 (`RSigopStep`, the field `x86-32-block-steps` takes).
--
-- Past the gate the operand words are there (through the frame gate), decode as the argument, the
-- destination is a register the target has, and the body is a chain the target computes inline
-- (`rsig-eq`: the frame semantics' `fs-rsig` is this arch's `inline?`). So the code is the chain's
-- (`chainCode`); each operand holds its word's literal (`RSigopCorr.opnd-at`) and reads no `edx`, the
-- spare; `TwoAddrRun.chain-run` runs it to `chainW` in the destination, the other registers but the
-- spare and memory kept; that is the SigOp's answer (`rsig-chain-lit`), and no role is `edx`, so the
-- write is the destination role's alone (`sim-set`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-32.Syntax using (slot-size)
open import Once.Spec.Float.Dyadic using (binary32)
open import Once.Spec.Name using (CanonicalName)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)
open import Once.SigOp.Info using (SigOpInfo; effect)
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
open import Once.CCC.Target.X86-32.RegSigop using (arch; imm32-bound; eqR; readsO)

module Once.Adequacy.ArchCorrectness.X86-32.RSigopStep
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary32)
  (rsig-eq : ∀ {A B} (si : SigOpInfo A B) → FrameSemantics.fs-rsig FS si ≡ TwoAddr.inline? arch si)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-identityʳ; +-assoc; 1+n≢n)
open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; drop; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Type using (fits-int; fits-in-reg?)
open import Once.Target.X86-32.PhysReg using (Reg; edx; gp-order)
open import Once.Target.GpOrder using (at-all; kept-by)
open import Data.List.Relation.Unary.All using ([]; _∷_)
import Once.CCC.Target.X86-32.Semantics as X
open X.State using (memory; pc) renaming (regs to xregs; halted to xhalted)
open import Once.CCC.Target.X86-32.Syntax using (Program)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-trace; compile-abstract; reg-for; ropnd-of; slot-to-disp)
open import Once.CCC.Machine.SMCore
open LocState using (regs)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (floc; falloc; fpc; flink; fret)
open import Once.Arith.Machine.Chain using (Chain; chainSem)
open import Once.Arith.Machine.ChainSem using (chainW; ChainOK; chainOK-map)
open import Once.CCC.Machine.RSigopChain using (litOf; LitAt; rsig-leaves; rsig-chain-lit; opAt; words-at; wordAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
open import Once.Adequacy.ArchCorrectness.X86-32.RegRoles using (x86-32-roles)
open RegRoles x86-32-roles using (reg-of; Realised)
open import Once.Adequacy.ArchCorrectness.X86-32.RegFacts using (module OR; module RX; no-role-edx; no-role-≢)
import Once.Adequacy.ArchCorrectness.X86-32.RSigopRun as RR
open RR using (AtPC; rw; Stable)
import Once.Adequacy.ArchCorrectness.X86-32.StepLemmas as SL
open import Once.Adequacy.ArchCorrectness.X86-32.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-off-suc; fetch-block-nth)
import Once.Adequacy.ArchCorrectness.X86-32.FlatSimulation as FSim
open FSim o FS word-eq fmt-eq using (xrreg; module C; module CompiledCorrespondence)
open CompiledCorrespondence using (RSigopStep; CompiledCorr; module CompiledCorr)
open C.FlatCorrespondence using (HeapView; FlatCorr; SetsRole; enc-sv; RetAddrs; frames-of; module FlatCorr)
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

  -- no register of the flat machine's, and no role's, is `edx` (the spare)
  no-edx : ∀ r → eqR (reg-for r) edx ≡ false
  no-edx Input1         = refl
  no-edx Output         = refl
  no-edx (Gp i)         = at-all {P = λ q → eqR q edx ≡ false} gp-order [] (kept-by refl (refl ∷ [])) i

  reads-edx : ∀ q → readsO (ropnd-of q) edx ≡ false
  reads-edx (ro-reg r)  = no-edx r
  reads-edx (ro-at r k) = no-edx r

  -- two registers apart are `eqR`-apart: a write to one would show in the other (`RegFacts.write-miss`)
  ne-eqR-go : ∀ a b → ¬ (a ≡ b) → ∀ c → eqR a b ≡ c → eqR a b ≡ false
  ne-eqR-go a b ne false e = e
  ne-eqR-go a b ne true  e =
    ⊥-elim (1+n≢n (subst (λ c → (if c then suc (X.readReg X.emptyRegFile a) else X.readReg X.emptyRegFile a) ≡ X.readReg X.emptyRegFile a) e
      (trans (sym (rw X.emptyRegFile b (suc (X.readReg X.emptyRegFile a)) a))
             (RX.write-miss X.emptyRegFile b a (suc (X.readReg X.emptyRegFile a)) ne))))

  ne-eqR : ∀ a b → ¬ (a ≡ b) → eqR a b ≡ false
  ne-eqR a b ne = ne-eqR-go a b ne (eqR a b) refl

  -- no realised role is `edx` (`RegFacts.no-role-edx`)
  role-edx : ∀ ρ → Realised ρ → eqR (reg-of ρ) edx ≡ false
  role-edx ρ re = ne-eqR (reg-of ρ) edx (no-role-≢ edx no-role-edx ρ re)

  -- two realised roles apart are two registers apart (`RegFacts.OnRoles.reg-of-inj`)
  off-eqR : ∀ ρ′ ρ → Realised ρ′ → Realised ρ → ¬ (ρ′ ≡ ρ) → eqR (reg-of ρ′) (reg-of ρ) ≡ false
  off-eqR ρ′ ρ re′ re ne = ne-eqR (reg-of ρ′) (reg-of ρ) (λ e → ne (OR.reg-of-inj ρ′ ρ re′ re e))

  -- an operand's literal word, as x86-32 reads the operand
  opnd-lv : ∀ {hv} s q x → RC.OpndAt hv s q (SV-Lit fits-int x) → Stable (ropnd-of q) × (X.readOperand s (ropnd-of q) ≡ just x)
  opnd-lv s (ro-reg r)  x e = tt , cong just (trans (cong (X.readReg (xregs s)) (C.reg-for-areg r)) e)
  opnd-lv s (ro-at r k) x e =
    tt , trans (cong (λ a → X.readMem (memory s) (a + slot-to-disp k)) (cong (X.readReg (xregs s)) (C.reg-for-areg r))) e

  -- the block's code, at the pc
  at-code : ∀ cp p (is R : Program) → (∀ n → X.fetch cp (p + n) ≡ X.fetch (drop n (is ++ R)) zero) → AtPC cp p is
  at-code cp p []       R h = tt
  at-code cp p (i ∷ is) R h =
    trans (cong (X.fetch cp) (sym (+-identityʳ p))) (h zero)
    , at-code cp (p + 1) is R (λ n → trans (cong (X.fetch cp) (+-assoc p 1 n)) (h (suc n)))

-- ★ the block step
block-step-r-sigop : RSigopStep
block-step-r-sigop {hv} prog fs s {A} {B} si as d cc h ft rr gk = go
  where
    i = instr-reg-op (r-sigop si as d)
    b = SigOpInfo.baseA si
    cp = compile-trace prog
    rs = map ropnd-of as
    d′ = reg-for d
    dc = CompiledCorr.dataCorr cc
    po = CompiledCorr.pc-off cc
    halt-s : xhalted s ≡ false
    halt-s = trans (FlatCorr.halt-eq dc) h
    -- the gate, in its parts
    gT : opnds-gated (falloc fs) (floc fs) as ≡ true
    g₁ = ∧-tt (opnds-gated (falloc fs) (floc fs) as) gk
    g₂ = ∧-tt (present (decodeM b (opndWords (floc fs) as))) (proj₂ g₁)
    g₃ = ∧-tt (regIn FS d) (proj₂ g₂)
    gT = proj₁ g₁
    xT : present (decodeM b (opndWords (floc fs) as)) ≡ true
    xT = proj₁ g₂
    dT : regIn FS d ≡ true
    dT = proj₁ g₃
    iT : FrameSemantics.fs-rsig FS si ≡ true
    iT = proj₁ (∧-tt (FrameSemantics.fs-rsig FS si) (proj₂ g₃))
    dec = present-just (decodeM b (opndWords (floc fs) as)) xT
    dm : decodeM b (opndWords (floc fs) as) ≡ just (proj₁ dec)
    dm = proj₂ dec
    wd = decodeM-just b (opndWords (floc fs) as) dm
    ws = proj₁ wd
    ew : opndWords (floc fs) as ≡ just ws
    ew = proj₁ (proj₂ wd)
    ed : decodeWs b ws ≡ just (proj₁ dec)
    ed = proj₂ (proj₂ wd)
    ch = isChain-just (chainSem imm32-bound (SigOpInfo.sem si)) (trans (sym (rsig-eq si)) iT)
    c = proj₁ ch
    ec : chainSem imm32-bound (SigOpInfo.sem si) ≡ just c
    ec = proj₂ ch
    reD : Realised (role-of d)
    reD = rr d dT
    -- the code: the chain's
    cd-eq : compile-abstract i ≡ TwoAddr.chainCode arch rs d′ c
    cd-eq = cong (TwoAddr.codeOr arch rs d′) ec
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract i ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    atpc : AtPC cp (pc s) (TwoAddr.chainCode arch rs d′ c)
    atpc = subst (AtPC cp (pc s)) cd-eq (at-code cp (pc s) (compile-abstract i) _ code-at)
    -- the operands: word `i`'s literal, read off its operand
    module K = RR.x86-32-chain cp
    lv : ℕ → ℕ
    lv j = litOf (wordAt ws j)
    leaves : ChainOK (LitAt ws) c
    leaves = rsig-leaves si imm32-bound ws ec ed
    lvOK : ∀ j → LitAt ws j → K.LV s rs lv j
    lvOK j L =
      subst (λ q → Stable q × (X.readOperand s q ≡ just (lv j))) (sym (nth-map as j (proj₁ (proj₂ w))))
        (opnd-lv s (proj₁ w) (lv j) (RC.opnd-at dc rr as j (proj₁ w) _ gT (proj₁ (proj₂ w)) (proj₂ (proj₂ w))))
      where w = words-at (floc fs) as j ew L
    nsOK : ∀ j → LitAt ws j → K.NoSpare rs j
    nsOK j L = trans (cong (λ q → readsO q edx) (nth-map as j (proj₁ (proj₂ w)))) (reads-edx (proj₁ w))
      where w = words-at (floc fs) as j ew L
    run = K.chain-run rs lv s d′ c (chainOK-map lvOK c leaves) (chainOK-map nsOK c leaves)
    s′ = proj₁ run
    got : X.readReg (xregs s′) d′ ≡ chainW 32 lv c
    got = proj₁ (proj₂ (proj₂ run))
    kept = proj₁ (proj₂ (proj₂ (proj₂ run)))
    same : memory s′ ≡ memory s
    same = proj₂ (proj₂ (proj₂ (proj₂ run)))
    st = proj₁ (proj₂ run) halt-s atpc
    -- the answer
    v = rSigopVal si (effect si) (fits-in-reg? B) (decodeM b (opndWords (floc fs) as))
    vEq : v ≡ SV-Lit fits-int (chainW (8 * frame-word FS) lv c)
    vEq = trans (cong (rSigopVal si (effect si) (fits-in-reg? B)) dm) (rsig-chain-lit si imm32-bound ws ec ed)
    eW : chainW 32 lv c ≡ enc-sv hv v
    eW = sym (trans (cong (enc-sv hv) vEq) (cong (λ k → chainW k lv c) (cong (8 *_) word-eq)))
    sr : SetsRole s s′ (role-of d) (chainW 32 lv c)
    sr = record
      { at-role = trans (cong (X.readReg (xregs s′)) (sym (C.reg-for-areg d))) got
      ; off-role = λ ρ′ {re′} ne → kept (reg-of ρ′)
          (subst (λ q → eqR (reg-of ρ′) q ≡ false) (sym (C.reg-for-areg d)) (off-eqR ρ′ (role-of d) re′ reD ne))
          (role-edx ρ′ re′)
      ; keeps-mem = same
      ; keeps-halt = trans (proj₂ (proj₂ st)) (sym halt-s) }
    len-eq : length (compile-abstract i) ≡ length (TwoAddr.chainCode arch rs d′ c)
    len-eq = cong length cd-eq
    exe : X.exec (length (compile-abstract i)) cp s ≡ just s′
    exe = trans (cong (λ k → X.exec k cp s) (trans len-eq (sym (+-identityʳ _)))) (SL.exec-steps 0 (proj₁ st))
    pco : pc s′ ≡ blk-off prog (suc (fpc fs))
    pco = trans (proj₁ (proj₂ st))
            (trans (cong (_+ length (TwoAddr.chainCode arch rs d′ c)) po)
              (trans (cong (blk-off prog (fpc fs) +_) (sym len-eq)) (sym (blk-off-suc prog (fpc fs) i ft))))
    cc′ : CompiledCorr hv prog (straight-go i fs) s′
    cc′ = record
      { dataCorr = RC.FC.sim-set fs s s′ (suc (fpc fs)) d v dc sr eW
      ; pc-off = pco
      ; ret-eq = subst (λ m → RetAddrs (blk-off prog) m (λ a w → m a ≡ just w) (flink fs) (frames-of (falloc fs)) (fret fs))
                   (sym same) (CompiledCorr.ret-eq cc)
      ; code-eq = CompiledCorr.code-eq cc }
    go = s′ , exe , subst (λ f → CompiledCorr hv prog f s′) (sym (straight-pass i fs gk)) cc′
