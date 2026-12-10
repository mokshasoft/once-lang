-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep — D643/D644/D646 (plan 0.159): ★ the block step
-- of a register SigOp on riscv64 (`RSigopStep`, the field `riscv64-block-steps` takes).
--
-- As x86-64's (`X86-64.RSigopStep`), on the three-address machine. Past the gate the operands are
-- registers (D646: `fs-memop` is false here, `memop-eq`), so the lowering is the chain's over their
-- registers (`regs-of`); each holds its word's literal (`RSigopCorr.opnd-at`) and none is `t2`, the
-- spare; `ThreeAddrRun.chain-run` runs the chain to `chainW` in the destination, which is never
-- `zero`. No role is `t2`, and `ra`, where the head return row lives, is neither the destination nor
-- the spare. D762: nor is any of them `t3`, where a `*`'s literal is formed.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Name using (CanonicalName)
open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Once.SigOp.Info using (SigOpInfo; effect)
open import Once.Arith.Machine.ThreeAddr using (module ThreeAddr)
open import Once.CCC.Target.RiscV64.RegSigop using (arch; imm12-bound; eqR)

module Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  (rsig-eq : ∀ {A B} (si : SigOpInfo A B) → FrameSemantics.fs-rsig FS si ≡ ThreeAddr.inline? arch si)
  (memop-eq : FrameSemantics.fs-memop FS ≡ false)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-identityʳ; +-assoc; 1+n≢n)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; drop; length)
import Data.Maybe
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Type using (fits-int; fits-in-reg?)
open import Once.Target.RiscV64.PhysReg using (Reg; t2; t3; ra)
import Once.Target.RiscV64.PhysReg as PR
import Once.CCC.Target.RiscV64.Semantics as R
open R.State using (memory; pc) renaming (regs to rregs; halted to rhalted)
open import Once.CCC.Target.RiscV64.Syntax using (Program)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (compile-trace; compile-abstract; reg-for; regs-of; rsigop-or)
open import Once.CCC.Machine.SMCore
open LocState using (regs)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (floc; falloc; fpc; flink; fret)
open import Once.Arith.Machine.Chain using (Chain; chainSem)
open import Once.Arith.Machine.ChainSem using (chainW; ChainOK; chainOK-map)
open import Once.CCC.Machine.RSigopChain using (litOf; LitAt; rsig-leaves; rsig-chain-lit; opAt; words-at; wordAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open RegRoles riscv64-roles using (reg-of; Realised)
import Once.Adequacy.ArchCorrectness.RiscV64.RSigopRun as RR
open RR using (AtPC; rw; Steps; []; _∷_)
import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas as SL
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-off-suc; fetch-block-nth)
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation as FSim
open FSim o FS word-eq fmt-eq using (rreg'; module C; module CompiledCorrespondence)
open CompiledCorrespondence using (RSigopStep; CompiledCorr; module CompiledCorr)
open C.FlatCorrespondence using (HeapView; FlatCorr; SetsRole; enc-sv; RetAddrs; frames-of; module FlatCorr)
import Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
module RC = Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
  FS slot-size word-eq Reg riscv64-roles R.State rreg' R.State.memory R.State.halted R.heap-base

private
  ∧-tt : ∀ x {y} → (x ∧ y) ≡ true → (x ≡ true) × (y ≡ true)
  ∧-tt true  e = refl , e
  ∧-tt false ()

  present-just : ∀ {Y : Set} (m : Maybe Y) → present m ≡ true → Σ Y (λ y → m ≡ just y)
  present-just (just y) _ = y , refl
  present-just nothing  ()

  isChain-just : ∀ (m : Maybe Chain) → ThreeAddr.isChain arch m ≡ true → Σ Chain (λ c → m ≡ just c)
  isChain-just (just c) _ = c , refl
  isChain-just nothing  ()

  decodeM-just : ∀ {A} b (m : Maybe (List (StoredValue FS))) {y} → decodeM {FS} {A} b m ≡ just y
               → Σ (List (StoredValue FS)) (λ ws → (m ≡ just ws) × (decodeWs b ws ≡ just y))
  decodeM-just b (just ws) e = ws , refl , e
  decodeM-just b nothing   ()

  -- the operands' registers (on operands that are registers, D646)
  rlist : List ROpnd → List Reg
  rlist []               = []
  rlist (ro-reg r ∷ os)  = reg-for r ∷ rlist os
  rlist (ro-at r k ∷ os) = rlist os

  regs-fit : ∀ as → opnds-fit false as ≡ true → regs-of as ≡ just (rlist as)
  regs-fit []               _ = refl
  regs-fit (ro-reg r ∷ os)  e = cong (Data.Maybe.map (reg-for r ∷_)) (regs-fit os e)
  regs-fit (ro-at r k ∷ os) ()

  -- operand `i` of the lowering is the operand's register
  nth-rlist : ∀ as i {q} → opnds-fit false as ≡ true → opAt as i ≡ just q
            → Σ AbstractReg (λ r → (q ≡ ro-reg r) × (ThreeAddr.nth arch (rlist as) i ≡ reg-for r))
  nth-rlist []               i       f ()
  nth-rlist (ro-reg r ∷ os)  zero    f refl = r , refl , refl
  nth-rlist (ro-reg r ∷ os)  (suc i) f e    = nth-rlist os i f e
  nth-rlist (ro-at r k ∷ os) i       () e

  -- no register of the flat machine's, and no role's, is `t2` (the spare), `zero` or `ra`
  no-t2 : ∀ r → eqR (reg-for r) t2 ≡ false
  no-t2 Input1       = refl
  no-t2 Output       = refl
  no-t2 (Gp zero)    = refl
  no-t2 (Gp (suc _)) = refl

  -- D762: nor `t3`, the literal register
  no-t3 : ∀ r → eqR (reg-for r) t3 ≡ false
  no-t3 Input1       = refl
  no-t3 Output       = refl
  no-t3 (Gp zero)    = refl
  no-t3 (Gp (suc _)) = refl

  no-zero : ∀ r → eqR (reg-for r) PR.zero ≡ false
  no-zero Input1       = refl
  no-zero Output       = refl
  no-zero (Gp zero)    = refl
  no-zero (Gp (suc _)) = refl

  no-ra : ∀ r → eqR ra (reg-for r) ≡ false
  no-ra Input1       = refl
  no-ra Output       = refl
  no-ra (Gp zero)    = refl
  no-ra (Gp (suc _)) = refl

  role-t2 : ∀ ρ → eqR (reg-of ρ) t2 ≡ false
  role-t2 role-sp            = refl
  role-t2 role-clos          = refl
  role-t2 role-heap          = refl
  role-t2 role-out           = refl
  role-t2 role-in1           = refl
  role-t2 (role-gp zero)     = refl
  role-t2 (role-gp (suc _))  = refl

  role-t3 : ∀ ρ → eqR (reg-of ρ) t3 ≡ false
  role-t3 role-sp            = refl
  role-t3 role-clos          = refl
  role-t3 role-heap          = refl
  role-t3 role-out           = refl
  role-t3 role-in1           = refl
  role-t3 (role-gp zero)     = refl
  role-t3 (role-gp (suc _))  = refl

  role-zero : ∀ ρ → eqR (reg-of ρ) PR.zero ≡ false
  role-zero role-sp            = refl
  role-zero role-clos          = refl
  role-zero role-heap          = refl
  role-zero role-out           = refl
  role-zero role-in1           = refl
  role-zero (role-gp zero)     = refl
  role-zero (role-gp (suc _))  = refl

  -- two realised roles apart are two registers apart: a write to one would show in the other
  off-eqR : ∀ (s : R.State) ρ′ ρ → Realised ρ′ → Realised ρ → ¬ (ρ′ ≡ ρ) → eqR (reg-of ρ′) (reg-of ρ) ≡ false
  off-eqR s ρ′ ρ re′ re ne = go (eqR (reg-of ρ′) (reg-of ρ)) refl
    where
      x = R.readReg (rregs s) (reg-of ρ′)
      E : (if eqR (reg-of ρ′) (reg-of ρ) then suc x else x) ≡ x
      E = trans (sym (rw (rregs s) (reg-of ρ) (suc x) (reg-of ρ′) (role-zero ρ)))
                (SetsRole.off-role (C.sets-role-riscv64 s ρ (suc x) 0 {re}) ρ′ {re′} ne)
      go : ∀ b → eqR (reg-of ρ′) (reg-of ρ) ≡ b → eqR (reg-of ρ′) (reg-of ρ) ≡ false
      go false e = e
      go true  e = ⊥-elim (1+n≢n (subst (λ b → (if b then suc x else x) ≡ x) e E))

  -- an operand register's literal word
  lv-reg : ∀ {hv} s q x → RC.OpndAt hv s q (SV-Lit fits-int x) → ∀ r → q ≡ ro-reg r → R.readReg (rregs s) (reg-for r) ≡ x
  lv-reg s (ro-reg r)   x e .r refl = trans (cong (R.readReg (rregs s)) (C.reg-for-areg r)) e
  lv-reg s (ro-at r′ k) x e r  ()

  -- the block's code, at the pc
  at-code : ∀ cp p (is Rs : Program) → (∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (is ++ Rs)) zero) → AtPC cp p is
  at-code cp p []       Rs h = tt
  at-code cp p (i ∷ is) Rs h =
    trans (cong (R.fetch cp) (sym (+-identityʳ p))) (h zero)
    , at-code cp (p + 1) is Rs (λ n → trans (cong (R.fetch cp) (+-assoc p 1 n)) (h (suc n)))

  -- a run of steps, as `exec`
  exec-steps : ∀ {cp k s s′} → Steps cp k s s′ → R.exec k cp s ≡ just s′
  exec-steps []                    = refl
  exec-steps {cp} (_∷_ {k = k} {s′ = s₁} (hs , snh , hs′) st) =
    trans (SL.exec-1 {cp} {k} {_} {s₁} hs snh hs′) (exec-steps st)

-- ★ the block step
block-step-r-sigop : RSigopStep
block-step-r-sigop {hv} prog fs s {A} {B} si as d cc h ft rr gk = go
  where
    i = instr-reg-op (r-sigop si as d)
    b = SigOpInfo.baseA si
    cp = compile-trace prog
    rs = rlist as
    d′ = reg-for d
    dc = CompiledCorr.dataCorr cc
    po = CompiledCorr.pc-off cc
    halt-s : rhalted s ≡ false
    halt-s = trans (FlatCorr.halt-eq dc) h
    -- the gate, in its parts
    g₁ = ∧-tt (opnds-gated (falloc fs) (floc fs) as) gk
    g₂ = ∧-tt (present (decodeM b (opndWords (floc fs) as))) (proj₂ g₁)
    g₃ = ∧-tt (regIn FS d) (proj₂ g₂)
    g₄ = ∧-tt (FrameSemantics.fs-rsig FS si) (proj₂ g₃)
    gT : opnds-gated (falloc fs) (floc fs) as ≡ true
    gT = proj₁ g₁
    xT : present (decodeM b (opndWords (floc fs) as)) ≡ true
    xT = proj₁ g₂
    dT : regIn FS d ≡ true
    dT = proj₁ g₃
    iT : FrameSemantics.fs-rsig FS si ≡ true
    iT = proj₁ g₄
    fT : opnds-fit false as ≡ true
    fT = subst (λ m → opnds-fit m as ≡ true) memop-eq (proj₂ g₄)
    dec = present-just (decodeM b (opndWords (floc fs) as)) xT
    dm : decodeM b (opndWords (floc fs) as) ≡ just (proj₁ dec)
    dm = proj₂ dec
    wd = decodeM-just b (opndWords (floc fs) as) dm
    ws = proj₁ wd
    ew : opndWords (floc fs) as ≡ just ws
    ew = proj₁ (proj₂ wd)
    ed : decodeWs b ws ≡ just (proj₁ dec)
    ed = proj₂ (proj₂ wd)
    ch = isChain-just (chainSem imm12-bound (SigOpInfo.sem si)) (trans (sym (rsig-eq si)) iT)
    c = proj₁ ch
    ec : chainSem imm12-bound (SigOpInfo.sem si) ≡ just c
    ec = proj₂ ch
    reD : Realised (role-of d)
    reD = rr d dT
    -- the code: the chain's, over the operands' registers
    cd-eq : compile-abstract i ≡ ThreeAddr.chainCode arch rs d′ c
    cd-eq = trans (cong (rsigop-or si d′) (regs-fit as fT)) (cong (ThreeAddr.codeOr arch rs d′) ec)
    code-at : ∀ n → R.fetch cp (pc s + n) ≡ R.fetch (drop n (compile-abstract i ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (R.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    atpc : AtPC cp (pc s) (ThreeAddr.chainCode arch rs d′ c)
    atpc = subst (AtPC cp (pc s)) cd-eq (at-code cp (pc s) (compile-abstract i) _ code-at)
    -- the operands: word `j`'s literal, in its register
    module K = RR.riscv64-chain cp
    lv : ℕ → ℕ
    lv j = litOf (wordAt ws j)
    leaves : ChainOK (LitAt ws) c
    leaves = rsig-leaves si imm12-bound ws ec ed
    lvOK : ∀ j → LitAt ws j → K.LV s rs lv j
    lvOK j L = trans (cong (R.readReg (rregs s)) (proj₂ (proj₂ n)))
                     (lv-reg s q (lv j) (RC.opnd-at dc rr as j q _ gT (proj₁ (proj₂ w)) (proj₂ (proj₂ w))) (proj₁ n) (proj₁ (proj₂ n)))
      where
        w = words-at (floc fs) as j ew L
        q = proj₁ w
        n = nth-rlist as j fT (proj₁ (proj₂ w))
    nsOK : ∀ j → LitAt ws j → K.NoSpare rs j
    nsOK j L = trans (cong (λ x → eqR x t2) (proj₂ (proj₂ n))) (no-t2 (proj₁ n))
      where
        w = words-at (floc fs) as j ew L
        n = nth-rlist as j fT (proj₁ (proj₂ w))
    nlOK : ∀ j → LitAt ws j → K.NoSpL rs j
    nlOK j L = trans (cong (λ x → eqR x t3) (proj₂ (proj₂ n))) (no-t3 (proj₁ n))
      where
        w = words-at (floc fs) as j ew L
        n = nth-rlist as j fT (proj₁ (proj₂ w))
    run = K.chain-run rs lv s d′ c (no-zero d) refl (no-t3 d) (chainOK-map lvOK c leaves) (chainOK-map nsOK c leaves)
            (chainOK-map nlOK c leaves)
    s′ = proj₁ run
    got : R.readReg (rregs s′) d′ ≡ chainW 64 lv c
    got = proj₁ (proj₂ (proj₂ run))
    kept = proj₁ (proj₂ (proj₂ (proj₂ run)))
    same : memory s′ ≡ memory s
    same = proj₂ (proj₂ (proj₂ (proj₂ run)))
    st = proj₁ (proj₂ run) halt-s atpc
    -- the answer
    v = rSigopVal si (effect si) (fits-in-reg? B) (decodeM b (opndWords (floc fs) as))
    vEq : v ≡ SV-Lit fits-int (chainW (8 * frame-word FS) lv c)
    vEq = trans (cong (rSigopVal si (effect si) (fits-in-reg? B)) dm) (rsig-chain-lit si imm12-bound ws ec ed)
    eW : chainW 64 lv c ≡ enc-sv hv v
    eW = sym (trans (cong (enc-sv hv) vEq) (cong (λ k → chainW k lv c) (cong (8 *_) word-eq)))
    sr : SetsRole s s′ (role-of d) (chainW 64 lv c)
    sr = record
      { at-role = trans (cong (R.readReg (rregs s′)) (sym (C.reg-for-areg d))) got
      ; off-role = λ ρ′ {re′} ne → kept (reg-of ρ′)
          (subst (λ q → eqR (reg-of ρ′) q ≡ false) (sym (C.reg-for-areg d)) (off-eqR s ρ′ (role-of d) re′ reD ne))
          (role-t2 ρ′) (role-t3 ρ′)
      ; keeps-mem = same
      ; keeps-halt = trans (proj₂ (proj₂ st)) (sym halt-s) }
    len-eq : length (compile-abstract i) ≡ length (ThreeAddr.chainCode arch rs d′ c)
    len-eq = cong length cd-eq
    exe : R.exec (length (compile-abstract i)) cp s ≡ just s′
    exe = trans (cong (λ k → R.exec k cp s) len-eq) (exec-steps (proj₁ st))
    pco : pc s′ ≡ blk-off prog (suc (fpc fs))
    pco = trans (proj₁ (proj₂ st))
            (trans (cong (_+ length (ThreeAddr.chainCode arch rs d′ c)) po)
              (trans (cong (blk-off prog (fpc fs) +_) (sym len-eq)) (sym (blk-off-suc prog (fpc fs) i ft))))
    -- the head return row is `ra`'s, which the chain keeps
    raK : rreg' s′ ra ≡ rreg' s ra
    raK = kept ra (no-ra d) refl refl
    cc′ : CompiledCorr hv prog (straight-go i fs) s′
    cc′ = record
      { dataCorr = RC.FC.sim-set fs s s′ (suc (fpc fs)) d v dc sr eW
      ; pc-off = pco
      ; ret-eq = subst₂ (λ m x → RetAddrs (blk-off prog) m (λ _ w → x ≡ w) (flink fs) (frames-of (falloc fs)) (fret fs))
                   (sym same) (sym raK) (CompiledCorr.ret-eq cc)
      ; code-eq = CompiledCorr.code-eq cc }
    go = s′ , exe , subst (λ f → CompiledCorr hv prog f s′) (sym (straight-pass i fs gk)) cc′
