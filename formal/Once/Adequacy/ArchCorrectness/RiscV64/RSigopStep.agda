-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep — D643/D644/D646 (plan 0.159): ★ the block step
-- of a register SigOp on riscv64 (`RSigopStep`, the field `riscv64-block-steps` takes).
--
-- As x86-64's (`X86-64.RSigopStep`), on the three-address machine. Past the gate the operands are
-- registers and immediates (D646: `fs-memop` is false here, `memop-eq`; D917: an immediate where `fs-immop`
-- says), so the lowering is the chain at the operands' literals (`regs-of`, `ropnd-of`); each register
-- holds its word's literal (`RSigopCorr.opnd-at`) and none is `t2`, the spare; `ThreeAddrRun.chain-run` runs the chain to `chainW` in the destination, which is never
-- `zero`. No role is `t2`, and `ra`, where the head return row lives, is neither the destination nor
-- the spare. D762: nor is any of them `t3`, where a `*`'s literal is formed.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Name using (CanonicalName)
open import Data.Bool using (true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Once.SigOp.Info using (SigOpInfo; effect)
open import Once.Arith.Machine.ThreeAddr using (module ThreeAddr)
open import Once.CCC.Target.RiscV64.RegSigop using (arch; imm12-bound; eqR)

import Data.Bool
module Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  (rsig-eq : ∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rsig FS si ls ≡ Data.Bool._∨_ (ThreeAddr.inline? arch si) (ThreeAddr.inlineL arch si ls))
  (memop-eq : FrameSemantics.fs-memop FS ≡ false)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _^_)
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow
open import Once.CCC.Machine.FlatStoreWF FS using (opnd-below; svm-below)
open import Data.Nat.Properties using (+-identityʳ; +-assoc)
open import Data.List.Base using (List; []; _∷_; _++_; drop; length; map)
import Once.Spec.Word as OnceWord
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
open import Once.Arith.Machine.Chain using (Chain; chainSemL)
open import Once.Arith.Machine.ChainSem using (chainW; ChainOK; chainOK-map)
import Once.Arith.Machine.ChainLits
open import Once.CCC.Machine.RSigopChain using (LitAt; rsig-leavesL; rsig-chainL; lits-words; opAt; words-at; wordAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open RegRoles riscv64-roles using (reg-of; Realised)
import Once.Adequacy.ArchCorrectness.RiscV64.RSigopRun as RR
open RR using (AtPC; Steps; []; _∷_)
import Once.Adequacy.ArchCorrectness.RiscV64.RegFacts as RF
import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas as SL
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-off-suc; fetch-block-nth)
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation as FSim
open FSim o FS word-eq fmt-eq using (rreg'; module C; module CompiledCorrespondence)
open CompiledCorrespondence using (RSigopStep; CompiledCorr; module CompiledCorr)
open C.FlatCorrespondence using (HeapView; FlatCorr; enc-sv; RetAddrs; frames-of; module FlatCorr)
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

  -- (D917) the gate's chain, at no literals or at the operands': there at the operands' (`ChainLits.chain-mono`)
  or-chain : ∀ (m₀ m : Maybe Chain) → (∀ {c} → m₀ ≡ just c → Σ Chain (λ c′ → m ≡ just c′))
           → (ThreeAddr.isChain arch m₀ Data.Bool.∨ ThreeAddr.isChain arch m) ≡ true → Σ Chain (λ c → m ≡ just c)
  or-chain (just c₀) m        up _ = up refl
  or-chain nothing   (just c) up _ = c , refl
  or-chain nothing   nothing  up ()

  decodeM-just : ∀ {A} b (m : Maybe (List (StoredValue FS))) {y} → decodeM {FS} {A} b m ≡ just y
               → Σ (List (StoredValue FS)) (λ ws → (m ≡ just ws) × (decodeWs b ws ≡ just y))
  decodeM-just b (just ws) e = ws , refl , e
  decodeM-just b nothing   ()

  -- (D917) the lowering's operand: a register's register, an immediate's literal (a word in memory fits no gate here)
  ropnd-of : ROpnd → ThreeAddr.Opnd arch
  ropnd-of (ro-reg r)  = ThreeAddr.rg (reg-for r)
  ropnd-of (ro-at r k) = ThreeAddr.rg t2
  ropnd-of (ro-lit n)  = ThreeAddr.li n

  regs-fit : ∀ im as → opnds-fit false im as ≡ true → regs-of as ≡ just (map ropnd-of as)
  regs-fit im    []               _ = refl
  regs-fit im    (ro-reg r ∷ os)  e = cong (Data.Maybe.map (ThreeAddr.rg (reg-for r) ∷_)) (regs-fit im os e)
  regs-fit im    (ro-at r k ∷ os) ()
  regs-fit true  (ro-lit n ∷ os)  e = cong (Data.Maybe.map (ThreeAddr.li n ∷_)) (regs-fit true os e)
  regs-fit false (ro-lit n ∷ os)  ()

  -- operand `i` of the lowering is the operand's
  nth-map : ∀ as i {q} → opAt as i ≡ just q → ThreeAddr.nth arch (map ropnd-of as) i ≡ ropnd-of q
  nth-map []       i       ()
  nth-map (q ∷ qs) zero    refl = refl
  nth-map (q ∷ qs) (suc i) e    = nth-map qs i e

  -- …and fits the gate
  at-fit : ∀ im as i {q} → opnds-fit false im as ≡ true → opAt as i ≡ just q → ropnds-fit false im (q ∷ []) ≡ true
  at-fit im    []               i       f ()
  at-fit im    (ro-reg r ∷ os)  zero    f refl = refl
  at-fit im    (ro-reg r ∷ os)  (suc i) f e    = at-fit im os i f e
  at-fit im    (ro-at r k ∷ os) i       () e
  at-fit true  (ro-lit n ∷ os)  zero    f refl = refl
  at-fit true  (ro-lit n ∷ os)  (suc i) f e    = at-fit true os i f e
  at-fit false (ro-lit n ∷ os)  i       () e

  -- the lowering's literal map is the flat machine's (`ropnd-of` keeps a literal an immediate)
  lits-agree : ∀ as i → ThreeAddr.litsOf arch (map ropnd-of as) i ≡ litsOf as i
  lits-agree []                 i       = refl
  lits-agree (ro-reg r ∷ as)    zero    = refl
  lits-agree (ro-at r k ∷ as)   zero    = refl
  lits-agree (ro-lit n ∷ as)    zero    = refl
  lits-agree (ro-reg r ∷ as)    (suc i) = lits-agree as i
  lits-agree (ro-at r k ∷ as)   (suc i) = lits-agree as i
  lits-agree (ro-lit n ∷ as)    (suc i) = lits-agree as i

  -- no register of the flat machine's, and no role's, is `t2` (the spare), `zero` or `ra`
  -- (plan 0.166 step 5: `RegFacts`'s computed facts, not one clause per `Gp`)
  for-apart : ∀ s → RF.RF.Roles.NoRole riscv64-roles RF.regIx s → ∀ r → ¬ (reg-for r ≡ s)
  for-apart s nr r e = RF.apart s nr (role-of r) (trans (sym (C.reg-for-areg r)) e)

  no-t2 : ∀ r → eqR (reg-for r) t2 ≡ false
  no-t2 r = RR.eqR-false (for-apart t2 RF.no-t2 r)

  -- D762: nor `t3`, the literal register
  no-t3 : ∀ r → eqR (reg-for r) t3 ≡ false
  no-t3 r = RR.eqR-false (for-apart t3 RF.no-t3 r)

  no-zero : ∀ r → eqR (reg-for r) PR.zero ≡ false
  no-zero r = RR.eqR-false (for-apart PR.zero RF.no-zero r)

  no-ra : ∀ r → eqR ra (reg-for r) ≡ false
  no-ra r = RR.eqR-false (λ e → for-apart ra RF.no-ra r (sym e))

  role-t2 : ∀ ρ → eqR (reg-of ρ) t2 ≡ false
  role-t2 ρ = RR.eqR-false (RF.apart t2 RF.no-t2 ρ)

  role-t3 : ∀ ρ → eqR (reg-of ρ) t3 ≡ false
  role-t3 ρ = RR.eqR-false (RF.apart t3 RF.no-t3 ρ)

  -- two realised roles apart are two registers apart
  off-eqR : ∀ ρ′ ρ → Realised ρ′ → Realised ρ → ¬ (ρ′ ≡ ρ) → eqR (reg-of ρ′) (reg-of ρ) ≡ false
  off-eqR ρ′ ρ re′ re ne = RR.eqR-false (λ e → ne (RF.reg-of-inj ρ′ ρ re′ re e))

  -- an operand register's literal word
  lv-op : ∀ {hv} cp im s q x → ropnds-fit false im (q ∷ []) ≡ true → RC.OpndAt hv s q (SV-Lit fits-int x)
        → RR.riscv64-chain.valO cp s (ropnd-of q) ≡ x
  lv-op cp im s (ro-reg r)  x f e = trans (cong (R.readReg (rregs s)) (C.reg-for-areg r)) e
  lv-op cp im s (ro-at r k) x () e
  lv-op cp im s (ro-lit n)  x f e = trans (cong (λ B → OnceWord.Width.norm B n) (cong (8 *_) (sym word-eq))) e

  -- an operand is no role's scratch: not `t2`, not `t3`
  op-t2 : ∀ im q → ropnds-fit false im (q ∷ []) ≡ true → ThreeAddr.readsO arch (ropnd-of q) t2 ≡ false
  op-t2 im (ro-reg r)  f = no-t2 r
  op-t2 im (ro-at r k) ()
  op-t2 im (ro-lit n)  f = refl

  op-t3 : ∀ im q → ropnds-fit false im (q ∷ []) ≡ true → ThreeAddr.readsO arch (ropnd-of q) t3 ≡ false
  op-t3 im (ro-reg r)  f = no-t3 r
  op-t3 im (ro-at r k) ()
  op-t3 im (ro-lit n)  f = refl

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
block-step-r-sigop {hv} prog fs s {A} {B} si as d cc h ft rl rr gk = go
  where
    i = instr-reg-op (r-sigop si as d)
    b = SigOpInfo.baseA si
    cp = compile-trace prog
    rs = map ropnd-of as
    I = FrameSemantics.fs-immop FS
    ls = litsOf as
    d′ = reg-for d
    dc = CompiledCorr.dataCorr cc
    po = CompiledCorr.pc-off cc
    halt-s : rhalted s ≡ false
    halt-s = trans (FlatCorr.halt-eq dc) h
    -- the gate, in its parts
    g₁ = ∧-tt (opnds-gated (falloc fs) (floc fs) as) gk
    g₂ = ∧-tt (present (decodeM b (opndWords (floc fs) as))) (proj₂ g₁)
    g₃ = ∧-tt (regIn FS d) (proj₂ g₂)
    g₄ = ∧-tt (FrameSemantics.fs-rsig FS si (litsOf as)) (proj₂ g₃)
    gT : opnds-gated (falloc fs) (floc fs) as ≡ true
    gT = proj₁ g₁
    xT : present (decodeM b (opndWords (floc fs) as)) ≡ true
    xT = proj₁ g₂
    dT : regIn FS d ≡ true
    dT = proj₁ g₃
    iT : FrameSemantics.fs-rsig FS si (litsOf as) ≡ true
    iT = proj₁ g₄
    fT : opnds-fit false I as ≡ true
    fT = subst (λ m → opnds-fit m I as ≡ true) memop-eq (proj₁ (∧-tt (opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as) (proj₂ g₄)))
    dec = present-just (decodeM b (opndWords (floc fs) as)) xT
    dm : decodeM b (opndWords (floc fs) as) ≡ just (proj₁ dec)
    dm = proj₂ dec
    wd = decodeM-just b (opndWords (floc fs) as) dm
    ws = proj₁ wd
    ew : opndWords (floc fs) as ≡ just ws
    ew = proj₁ (proj₂ wd)
    ed : decodeWs b ws ≡ just (proj₁ dec)
    ed = proj₂ (proj₂ wd)
    -- the chain the lowering emits (at its literals, the flat machine's: `lits-agree`)
    ext : chainSemL imm12-bound ls (SigOpInfo.sem si) ≡ chainSemL imm12-bound (ThreeAddr.litsOf arch rs) (SigOpInfo.sem si)
    ext = Once.Arith.Machine.ChainLits.chainSemL-ext imm12-bound ls (ThreeAddr.litsOf arch rs) (λ j → sym (lits-agree as j)) (SigOpInfo.sem si)
    ch = or-chain (chainSemL imm12-bound (λ _ → nothing) (SigOpInfo.sem si)) (chainSemL imm12-bound ls (SigOpInfo.sem si))
           (Once.Arith.Machine.ChainLits.chain-mono imm12-bound ls (SigOpInfo.sem si)) (trans (sym (rsig-eq si ls)) iT)
    c = proj₁ ch
    ec : chainSemL imm12-bound (ThreeAddr.litsOf arch rs) (SigOpInfo.sem si) ≡ just c
    ec = trans (sym ext) (proj₂ ch)
    reD : Realised (role-of d)
    reD = rr d dT
    -- the code: the chain's, over the operands' registers
    cd-eq : compile-abstract i ≡ ThreeAddr.chainCode arch rs d′ c
    cd-eq = trans (cong (rsigop-or si d′) (regs-fit I as fT)) (cong (ThreeAddr.codeOr arch rs d′) ec)
    code-at : ∀ n → R.fetch cp (pc s + n) ≡ R.fetch (drop n (compile-abstract i ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (R.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    atpc : AtPC cp (pc s) (ThreeAddr.chainCode arch rs d′ c)
    atpc = subst (AtPC cp (pc s)) cd-eq (at-code cp (pc s) (compile-abstract i) _ code-at)
    -- the operands: word `j`'s literal, in its register
    module K = RR.riscv64-chain cp
    ro = C.FlatCorrespondence.regs-off dc (Once.Adequacy.ArchCorrectness.FlatCore.RunLow.run-ptr-bounds o FS slot-size word-eq prog fs rl)
    lv : ℕ → ℕ
    lv j = Once.CCC.Machine.RSigopChain.litOf (wordAt ws j)
    leaves : ChainOK (LitAt ws) c
    leaves = rsig-leavesL si imm12-bound (ThreeAddr.litsOf arch rs) ws ec ed
    -- (decision 3) the operands' words are words: the run's store invariant (D397)
    lvB : ∀ j → LitAt ws j → lv j < R.W.modulus
    lvB j L =
      let w = words-at (floc fs) as j ew L
      in subst (λ B′ → lv j < 2 ^ B′) (cong (8 *_) word-eq)
           (subst (svm-below (AllocState.next-heap-ref (falloc fs))) (proj₂ (proj₂ w))
                  (opnd-below (floc fs) (proj₁ w) (Once.Adequacy.ArchCorrectness.FlatCore.RunLow.run-flat-wf o FS slot-size word-eq prog fs rl)))
    lvOK : ∀ j → LitAt ws j → K.LV s rs lv j
    lvOK j L = trans (cong (K.valO s) (nth-map as j (proj₁ (proj₂ w))))
                     (lv-op cp I s q (lv j) (at-fit I as j fT (proj₁ (proj₂ w))) (RC.opnd-at dc rr ro as j q _ gT (proj₁ (proj₂ w)) (proj₂ (proj₂ w))))
               , lvB j L
      where
        w = words-at (floc fs) as j ew L
        q = proj₁ w
    nsOK : ∀ j → LitAt ws j → K.NoSpare rs j
    nsOK j L = trans (cong (λ x → ThreeAddr.readsO arch x t2) (nth-map as j (proj₁ (proj₂ w)))) (op-t2 I (proj₁ w) (at-fit I as j fT (proj₁ (proj₂ w))))
      where
        w = words-at (floc fs) as j ew L
    nlOK : ∀ j → LitAt ws j → K.NoSpL rs j
    nlOK j L = trans (cong (λ x → ThreeAddr.readsO arch x t3) (nth-map as j (proj₁ (proj₂ w)))) (op-t3 I (proj₁ w) (at-fit I as j fT (proj₁ (proj₂ w))))
      where
        w = words-at (floc fs) as j ew L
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
    vEq = trans (cong (rSigopVal si (effect si) (fits-in-reg? B)) dm)
                (rsig-chainL si imm12-bound (ThreeAddr.litsOf arch rs) ws lv ec ed (λ j e → cong Once.CCC.Machine.RSigopChain.litOf e)
                   (λ j n e → lits-words (floc fs) as ew j n (trans (sym (lits-agree as j)) e)))
    eW : chainW 64 lv c ≡ enc-sv hv v
    eW = sym (trans (cong (enc-sv hv) vEq) (cong (λ k → chainW k lv c) (cong (8 *_) word-eq)))
    -- the chain keeps every register but the destination and the scratch, so it holds at any kill (`fs-rkill`)
    k = FrameSemantics.fs-rkill FS si (litsOf as)
    sr : RC.FC.SetsRoleK k s s′ (role-of d) (chainW 64 lv c)
    sr = record
      { k-at = trans (cong (R.readReg (rregs s′)) (sym (C.reg-for-areg d))) got
      ; k-off = λ ρ′ {re′} ne sp → kept (reg-of ρ′)
          (subst (λ q → eqR (reg-of ρ′) q ≡ false) (sym (C.reg-for-areg d)) (off-eqR ρ′ (role-of d) re′ reD ne))
          (role-t2 ρ′) (role-t3 ρ′)
      ; k-mem = same
      ; k-halt = trans (proj₂ (proj₂ st)) (sym halt-s) }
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
      { dataCorr = RC.FC.sim-set-k fs s s′ (suc (fpc fs)) d v k dc sr eW
      ; pc-off = pco
      ; ret-eq = subst₂ (λ m x → RetAddrs (blk-off prog) m (λ _ w → x ≡ w) (flink fs) (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                   (sym same) (sym raK) (CompiledCorr.ret-eq cc)
      ; code-eq = CompiledCorr.code-eq cc }
    go = s′ , exe , subst (λ f → CompiledCorr hv prog f s′) (sym (straight-pass i fs gk)) cc′
