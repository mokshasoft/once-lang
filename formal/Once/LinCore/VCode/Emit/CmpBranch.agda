-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CmpBranch — plan 0.159 (plan 0.165 C1): a comparison cased at once, in the joint.
--
-- `VCode.Compile.Emit.seqC`'s `vop s as (a ∷ []) ⨾ vnz t a ⨾ brt t l₀ a₀ l₁ a₁`, the
-- SigOp one comparison `o` of its two words (`cmpOfE`), `a` and `t` used once:
-- `cmpM` emits the operands' loads (`opRegs`) and one compare-and-branch
-- (`brc o r x`, the flat machine's `c-branch-reg (cd-cmp o r x)`), then the arms
-- (`brtK`). Three VCode steps (the SigOp, its flag, the branch) against that
-- stretch: `BranchAny.BrK` at the loads, the test's answer `cmpTest`'s,
-- `not (cmp-word …)` — the VCode side's 0/1 word (`CmpShape.cmp-val`), its
-- tag (`sv-nz`), the tag's test. Neither `a` nor `t` is written: no name the
-- arms read (`dead`, `VCode.Check.UsedOnce`).
--
-- The segment is stated over what it reads of the state (`CmpIn`): the operands' words where the emission
-- reads them, the arms' names, the definedness, the emitted stretch at the pc. Two states give it: the run
-- at the SigOp (`ofRun`), and the run at a literal folded into the comparison as its immediate
-- (`VCode.Emit.CmpLit`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_; _^_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not; T)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Type using (fits-int)
open import Once.Arith.CmpOp using (CmpOp; cmp-word; cmp-bit)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Compile.Slot using (slot)
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Compile.Emit
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.VCode.Emit.CmpBranch (fmt : TargetNum) {FS : FrameSemantics} where
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; st-load; Straight)

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; module Step; module Machine; VFun; VBlock; module VBlock; vop; vnz; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd; subN)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; none; module Walk)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; mem-unionˡ; mem-unionʳ; ≡ᵇ⇒≡′; live-def; ∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; mem-union)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RSigStep; module RegAns)
open import Once.LinCore.VCode.Emit.CmpShape fmt {FS} using (cmp-val; module CmpInv)
open import Once.LinCore.VCode.Emit.Nz fmt {FS} using (module NzStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-tag; ns-lit; HeapNS)

open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState; tag-test; fetch; find-label; flat-exec-instr; do-branch-test; polar; reg-test; opnds-fit)
open FlatState using (floc; falloc; fpc)

private
  bits = TargetNum.int-bits (fs-numerics FS)

  -- the tag of the 0/1 word, tested: the comparison negated (0, the first arm, when it fails)
  bit-tag : ∀ b → tag-test (just (sv-nz {FS} (SV-Lit fits-int (if b then 1 else 0)))) ≡ just (not b)
  bit-tag true  = refl
  bit-tag false = refl

  or-f : ∀ b → (b Data.Bool.∨ false) ≡ true → b ≡ true
  or-f true  _ = refl
  or-f false ()

  -- two operands' words
  words2 : ∀ (p q : Maybe (StoredValue FS)) {w₁ w₂ rest} → consW p (consW q (just [])) ≡ just (w₁ ∷ w₂ ∷ rest) → p ≡ just w₁ × q ≡ just w₂
  words2 (just w₁) (just w₂) refl = refl , refl

  fit-tail : ∀ b i r os → opnds-fit b i (ro-reg r ∷ os) ≡ true → opnds-fit b i os ≡ true
  fit-tail true  i r os q = refl
  fit-tail false i r os q = q

module JointCmpJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets; set; stepI; faultM; withO; nzRun; outOf; pureW)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; step-eq; vm-runs; Ends; FallAt; Defined; set-same; set-other; SlotsOK)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit using (jump-eq)
  open JointBrK ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (Arm; module Arm; Kept; tgtOf; armOfB; brIn; module BrK)
  open Rel ldConst using (MemRel; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (rel-regs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open RSigStep ldConst k ro B owner fb col us using (st-reg; ld-go; Loaded; module Loaded; LdOK; f2; fsW; RdM; rd-noMem; AllM; ld-allM)
  open RegAns ldConst using (RegD; rAns)
  open OpStep ldConst k ro B owner fb col us using (gets-rd; op-hns)
  open NzStep ldConst k ro B owner fb col us using (nz-hns)
  open CmpInv ldConst k ro owner B fb col us using (cmp-inv)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; once; Mem′; noMem; spillRegs; opRegs; cmpOfE; movesTo; brtK; lab)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (brI; cmpOk; semOf)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)

  -- the arms: their labels and arguments by the test's answer, their names live before the SigOp
  module ArmNames (as : List ℕ) (a t a′ t′ l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) where
    lB : Bool → ℕ
    lB b = if b then l₀ else l₁
    aB : Bool → List ℕ
    aB b = if b then a₀ else a₁
    armL : Bool → List ℕ
    armL b = jlive (lB b) (aB b)
    W₂ = unionN (t′ ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁))
    W₁ = unionN (a′ ∷ []) (minusN W₂ (t ∷ []))
    -- the names live before the SigOp
    Lσ = unionN as (minusN W₁ (a ∷ []))
    side : ∀ b n → memN n (armL b) ≡ true → memN n (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ true
    side true  n q = mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) q
    side false n q = mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) q
    lσ : ∀ b n → memN n (armL b) ≡ true → n ≢ t → n ≢ a → memN n Lσ ≡ true
    lσ b n mn nt na = live-def as W₁ a n (live-def (a′ ∷ []) W₂ t n (mem-unionʳ n (t′ ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (side b n mn)) nt) na

  -- ★ what the segment reads of the state at the SigOp, its operands found by `mf`
  record CmpIn (mf : ℕ → Mem′) (s : Sig) (as : List ℕ) (a t a′ t′ l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ)
               (e : Env) (m : Mem) (fs : FlatState) (ws : List (StoredValue FS))
               (o : CmpOp) (pre : AbstractTrace) (r : AbstractReg) (x : ROpnd) : Set where
    field
      vruns : LocState.halted (Mem.loc m) ≡ false
      rel   : MemRel B m fs
      runs  : LocState.halted (floc fs) ≡ false
      slots : SlotsOK fs
      rd    : RdM mf fs as ws
      names : ∀ b n → memN n (ArmNames.armL as a t a′ t′ l₀ a₀ l₁ a₁ b) ≡ true → n ≢ t → n ≢ a → ∀ w → e n ≡ just w → rdC fs (col n) ≡ just w
      D     : List ℕ
      defd  : codeD D (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) ≡ true
      dfn   : Defined e D
      ns    : ∀ n w → e n ≡ just w → NS w
      hns   : HeapNS (Mem.loc m)
      nx lb : ℕ
      at    : At image (fpc fs) (proj₁ (brtK nx lb pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)))
      bel   : All Bl (proj₁ (brtK nx lb pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)))
      fall  : FallAt (fpc fs) nx (proj₁ (brtK nx lb pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)))

  -- the emission folded the comparison and its branch (`Emit.View`'s `v-brk`)
  Cmp : VIns ℕ → VCode ℕ → CmpOp → AbstractTrace → AbstractReg → ROpnd → ℕ → List ℕ → ℕ → List ℕ → Set
  Cmp i c o pre r x l₀ a₀ l₁ a₁ =
    ∀ ps′ nx lb → codeC ps′ nx lb (i ⨾ c) ≡ brtK nx lb pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps′ l₀ a₀) (movesTo ps′ l₁ a₁)

  -- ★ the run at the SigOp gives it: the operands at their locations, the code `cmpM`'s (the emission's choice)
  ofRun : ∀ {s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs}
        → (Rn : Run (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs)
        → ∀ {o pre r x ws} → Cmp (vop s as (a ∷ [])) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) o pre r x l₀ a₀ l₁ a₁ → gets e as ≡ just ws
        → CmpIn noMem s as a t a′ t′ l₀ a₀ l₁ a₁ e m fs ws o pre r x
  ofRun {s} {as} {a} {t} {a′} {t′} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} Rn {o} {pre} {r} {x} {ws} E g = record
    { vruns = vm-runs Rn ; rel = Run.rel Rn ; runs = Run.runs Rn ; slots = Run.slots Rn
    ; rd    = rd-noMem fs as ws (gets-rd e as {ws} {fs} {AN.Lσ} g (λ n mn → mem-unionˡ n as (minusN AN.W₁ (a ∷ [])) mn) (Run.names Rn))
    ; names = λ b n mn nt na → Run.names Rn n (AN.lσ b n mn nt na)
    ; D = Run.D Rn ; defd = Run.defd Rn ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn
    ; nx = Run.nx Rn ; lb = Run.lab Rn
    ; at   = subst (At image (fpc fs)) code-eq (Run.at Rn)
    ; bel  = subst (All Bl) code-eq (Run.bel Rn)
    ; fall = subst (FallAt (fpc fs) (Run.nx Rn)) code-eq (Run.fall Rn) }
    where
      module AN = ArmNames as a t a′ t′ l₀ a₀ l₁ a₁
      code-eq = cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))

  -- ★ the three steps, the loads, the compare-and-branch, an arm
  module CmpAt (s : Sig) (as : List ℕ) (a t a′ t′ l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ)
               (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp) (fs : FlatState)
               (mf : ℕ → Mem′) {ws : List (StoredValue FS)} (o : CmpOp) (pre : AbstractTrace) (r : AbstractReg) (x : ROpnd)
               (Rn : CmpIn mf s as a t a′ t′ l₀ a₀ l₁ a₁ e m fs ws o pre r x)
               (oq : cmpOk a t a′ t′ ≡ true)
               (co : semOf s ≡ just o)
               (oe : opRegs mf spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ []))
               (g : gets e as ≡ just ws) (pw : pureW s ≡ true) (X : RegD s ws)
               (deadA : ∀ b → memN a (jlive (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false)
               (deadT : ∀ b → memN t (jlive (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false) where
    si = Sig.info s
    c₂ = brt t′ l₀ a₀ l₁ a₁
    c₁ = vnz t a′ ⨾ c₂
    σ  = vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st
    nx = CmpIn.nx Rn
    mL = CmpIn.lb Rn
    D  = CmpIn.D Rn
    open ArmNames as a t a′ t′ l₀ a₀ l₁ a₁
    aq : a ≡ a′
    aq = ≡ᵇ⇒≡′ (∧-l (a ≡ᵇ a′) oq)
    tq : t ≡ t′
    tq = ≡ᵇ⇒≡′ (∧-l (t ≡ᵇ t′) (∧-r (a ≡ᵇ a′) oq))

    -- the SigOp's answer: the comparison's 0/1 word
    CV = cmp-val (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) o (cmp-inv (SigOpInfo.sem si) o co) ws X
    n₁ = proj₁ CV
    n₂ = proj₁ (proj₂ CV)
    rest = proj₁ (proj₂ (proj₂ CV))
    wsq : ws ≡ SV-Lit fits-int n₁ ∷ SV-Lit fits-int n₂ ∷ rest
    wsq = proj₁ (proj₂ (proj₂ (proj₂ CV)))
    cw = cmp-word bits o n₁ n₂
    z  = SV-Lit {FS} fits-int (cmp-bit bits o n₁ n₂)
    v  = rAns s ws
    vq : v ≡ z
    vq = proj₂ (proj₂ (proj₂ (proj₂ CV)))

    -- the VCode machine: the SigOp, its flag, the branch
    e₁ = set e a v
    m₁ = m
    m₂ = nzRun v m₁
    tg = outOf m₂
    e₂ = set e₁ t tg
    σ₁ = vstate frm bl c₁ e₁ m₁ st
    σ₂ = vstate frm bl c₂ e₂ m₂ st
    h₁ : LocState.halted (Mem.loc m₁) ≡ false
    h₁ = CmpIn.vruns Rn
    s₁ : stepS VP σ ≡ σ₁
    s₁ = trans (step-eq {σ} {vstate frm bl c₁ (proj₁ (stepI (vop s as (a ∷ [])) e m)) (proj₂ (stepI (vop s as (a ∷ [])) e m)) st} refl (CmpIn.vruns Rn))
               (cong (λ q → vstate frm bl c₁ (proj₁ q) (proj₂ q) st) (st-reg s as a e m pw g X))
    e₁a : e₁ a′ ≡ just v
    e₁a = subst (λ y → e₁ y ≡ just v) aq (set-same e a v)
    s₂ : stepS VP σ₁ ≡ σ₂
    s₂ = trans (step-eq {σ₁} {vstate frm bl c₂ (proj₁ (stepI (vnz t a′) e₁ m₁)) (proj₂ (stepI (vnz t a′) e₁ m₁)) st} refl h₁)
               (cong (λ q → vstate frm bl c₂ (proj₁ q) (proj₂ q) st)
                     (cong (Data.Maybe.maybe′ (λ y → set e₁ t (outOf (nzRun y m₁)) , nzRun y m₁) (e₁ , faultM m₁)) e₁a))

    -- the flag on the 0/1 word: its tag, no fault
    M₂ : Mem
    M₂ = mem (record (Mem.loc m₁) { regs = writeReg (writeReg (LocState.regs (Mem.loc m₁)) Output z) Output (sv-nz z) }) (Mem.alloc m₁)
    m₂q : m₂ ≡ M₂
    m₂q = trans (cong (λ y → nzRun y m₁) vq) (cong (λ b → if b then M₂ else faultM (withO z m₁)) (bit-word {FS} cw))
    tgq : tg ≡ sv-nz z
    tgq = cong outOf m₂q
    h₂ : LocState.halted (Mem.loc m₂) ≡ false
    h₂ = trans (cong (λ q → LocState.halted (Mem.loc q)) m₂q) h₁
    e₂t : e₂ t′ ≡ just tg
    e₂t = subst (λ y → e₂ y ≡ just tg) tq (set-same e₁ t tg)

    K₂ : Bool → VState
    K₂ b = if b then jumpS σ₂ l₀ a₀ else jumpS σ₂ l₁ a₁
    s₃ : stepS VP σ₂ ≡ K₂ (not cw)
    s₃ = trans (step-eq refl h₂)
           (trans (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ K₂ (faultS σ₂) (tag-test (just x′))) (record σ₂ { vmem = faultM m₂ })) e₂t)
                  (trans (cong (λ x′ → Data.Maybe.maybe′ K₂ (faultS σ₂) (tag-test (just x′))) tgq)
                         (cong (Data.Maybe.maybe′ K₂ (faultS σ₂)) (bit-tag cw))))

    -- the flat machine: the loads
    Ld : Loaded f2 fs pre (ro-reg r ∷ x ∷ []) ws
    Ld = subst (LdOK f2 fs ws) oe (ld-go f2 mf as ws fs (CmpIn.runs Rn) (fits fs (CmpIn.slots Rn)) (CmpIn.rd Rn))
    fsL = fsW fs (Loaded.i₁ Ld) (Loaded.bi Ld) (Loaded.o₁ Ld) (Loaded.bo Ld) (Loaded.pc Ld)
    fsP = runS pre fs
    pq : fsP ≡ fsL
    pq = Loaded.run-eq Ld

    -- the compare-and-branch's test: the comparison of the two words, negated
    W2 : opndWord {FS} (floc fsL) (ro-reg r) ≡ just (SV-Lit fits-int n₁) × opndWord {FS} (floc fsL) x ≡ just (SV-Lit fits-int n₂)
    W2 = words2 (opndWord (floc fsL) (ro-reg r)) (opndWord (floc fsL) x)
                (trans (Loaded.words Ld) (cong just wsq))
    RT : reg-test (falloc fsL) (floc fsL) (cd-cmp o r x) ≡ just (not cw)
    RT = trans (cong (λ b → ifRd b (cmpTest o (opndWord (floc fsL) (ro-reg r)) (opndWord (floc fsL) x)))
                     (cong₂ _∧_ (Loaded.gated Ld) (fit-tail (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) r (x ∷ []) (Loaded.fit Ld))))
               (cong₂ (cmpTest o) (proj₁ W2) (proj₂ W2))
    tst : ∀ z′ ℓ → flat-exec-instr (instr-ctrl (c-branch-reg (cd-cmp o r x) z′ ℓ)) image fsP ≡ do-branch-test (polar z′ (just (not cw))) ℓ image fsP
    tst z′ ℓ = subst (λ f → flat-exec-instr (instr-ctrl (c-branch-reg (cd-cmp o r x) z′ ℓ)) image f ≡ do-branch-test (polar z′ (just (not cw))) ℓ image f)
                     (sym pq) (cong (λ v′ → do-branch-test (polar z′ v′) ℓ image fsL) RT)

    -- the facts after the loads: the relation (the SigOp's answer and the flag in no location), the frame
    rl : MemRel B m₂ fsP
    rl = subst (MemRel B m₂) (sym pq)
           (subst (λ q → MemRel B q fsL) (sym m₂q)
                  (rel-regs _ (rel-flat (CmpIn.rel Rn) _ (Loaded.pc Ld))))
    hT : LocState.halted (floc fsP) ≡ false
    hT = trans (cong (λ f → LocState.halted (floc f)) pq) (CmpIn.runs Rn)
    al : falloc fsP ≡ falloc fs
    al = cong falloc pq
    allP : ∀ {Q : AbstractInstr → Set} → (∀ src r′ → Q (instr-load src r′)) → All Q pre
    allP {Q} ql = subst (AllM Q) oe (ld-allM ql mf spillRegs as)

    -- the arms' names: neither `a` nor `t`, live before the SigOp, their words where they were
    t≢f : true ≡ false → ⊥
    t≢f ()
    nA : ∀ b n → memN n (jlive (lB b) (aB b)) ≡ true → n ≢ a
    nA b n mn p = t≢f (trans (sym (subst (λ y → memN y (jlive (lB b) (aB b)) ≡ true) p mn)) (deadA b))
    nT : ∀ b n → memN n (jlive (lB b) (aB b)) ≡ true → n ≢ t
    nT b n mn p = t≢f (trans (sym (subst (λ y → memN y (jlive (lB b) (aB b)) ≡ true) p mn)) (deadT b))
    env₂ : ∀ n → n ≢ t → n ≢ a → e₂ n ≡ e n
    env₂ n nt na = trans (set-other e₁ t tg n nt) (set-other e a v n na)
    nms : ∀ b → NamesAt e₂ fsP (jlive (lB b) (aB b))
    nms b n mn w en = trans (cong (λ f → rdC f (col n)) pq)
                            (CmpIn.names Rn b n mn (nT b n mn) (nA b n mn) w (trans (sym (env₂ n (nT b n mn) (nA b n mn))) en))

    -- definedness past the flag
    D₂ = unionN (t ∷ []) (unionN (a ∷ []) D)
    dd₂ : codeD D₂ c₂ ≡ true
    dd₂ = ∧-r (subN (a′ ∷ []) (unionN (a ∷ []) D)) (∧-r (subN as D) (CmpIn.defd Rn))
    jd₀ : jumpD D₂ l₀ a₀ ≡ true
    jd₀ = ∧-l (jumpD D₂ l₀ a₀) (∧-r (memN t′ D₂) dd₂)
    jd₁ : jumpD D₂ l₁ a₁ ≡ true
    jd₁ = ∧-r (jumpD D₂ l₀ a₀) (∧-r (memN t′ D₂) dd₂)
    one-ne : ∀ n y → n ≢ y → memN n (y ∷ []) ≡ true → ⊥
    one-ne n y ne q = ne (≡ᵇ⇒≡′ (or-f (n ≡ᵇ y) q))

    dfnR′ : ∀ n → n ≢ t → n ≢ a → (memN n (a ∷ []) ≡ true) ⊎ (memN n D ≡ true) → Σ _ λ w → e₂ n ≡ just w
    dfnR′ n nt na (inj₁ q′) = ⊥-elim (one-ne n a na q′)
    dfnR′ n nt na (inj₂ q′) = proj₁ (CmpIn.dfn Rn n q′) , trans (env₂ n nt na) (proj₂ (CmpIn.dfn Rn n q′))
    dfnR : ∀ n → n ≢ t → n ≢ a → (memN n (t ∷ []) ≡ true) ⊎ (memN n (unionN (a ∷ []) D) ≡ true) → Σ _ λ w → e₂ n ≡ just w
    dfnR n nt na (inj₁ q) = ⊥-elim (one-ne n t nt q)
    dfnR n nt na (inj₂ q) = dfnR′ n nt na (mem-union n (a ∷ []) D q)
    dfnD : ∀ n → memN n D₂ ≡ true → Dec (n ≡ t) → Dec (n ≡ a) → Σ _ λ w → e₂ n ≡ just w
    dfnD n mn (yes p) _       = tg , subst (λ y → e₂ y ≡ just tg) (sym p) (set-same e₁ t tg)
    dfnD n mn (no nt) (yes p) = v , trans (set-other e₁ t tg n nt) (subst (λ y → e₁ y ≡ just v) (sym p) (set-same e a v))
    dfnD n mn (no nt) (no na) = dfnR n nt na (mem-union n (t ∷ []) (unionN (a ∷ []) D) mn)
    dfn : Defined e₂ D₂
    dfn n mn = dfnD n mn (n Data.Nat.≟ t) (n Data.Nat.≟ a)

    nsD : ∀ n w → e₂ n ≡ just w → Dec (n ≡ t) → Dec (n ≡ a) → NS w
    nsD n w en (yes p) _       = subst NS (just-injective (trans (sym (subst (λ y → e₂ y ≡ just tg) (sym p) (set-same e₁ t tg))) en))
                                   (subst NS (sym tgq) ns-tag)
    nsD n w en (no nt) (yes p) = subst NS (just-injective (trans (sym (trans (set-other e₁ t tg n nt) (subst (λ y → e₁ y ≡ just v) (sym p) (set-same e a v)))) en))
                                   (subst NS (sym vq) ns-lit)
    nsD n w en (no nt) (no na) = CmpIn.ns Rn n w (trans (sym (env₂ n nt na)) en)
    ns : ∀ n w → e₂ n ≡ just w → NS w
    ns n w en = nsD n w en (n Data.Nat.≟ t) (n Data.Nat.≟ a)
    hns : HeapNS (Mem.loc m₂)
    hns = nz-hns v m₁ (CmpIn.hns Rn)

    J₀ = movesTo ps l₀ a₀
    J₁ = movesTo ps l₁ a₁

    -- ★ the arms, the segment
    module Arms (A₀ : Arm bl e₂ l₀ a₀) (A₁ : Arm bl e₂ l₁ a₁) where
      jumpArm : ∀ b → K₂ b ≡ tgtOf frm st m₂ A₀ A₁ b
      jumpArm true  = jump-eq σ₂ l₀ a₀ (Arm.bq A₀) (Arm.g A₀)
      jumpArm false = jump-eq σ₂ l₁ a₁ (Arm.bq A₁) (Arm.g A₁)
      vJ : ∀ b → just (not cw) ≡ just b → stepS VP σ₂ ≡ tgtOf frm st m₂ A₀ A₁ b
      vJ b q = trans s₃ (trans (cong K₂ (just-injective q)) (jumpArm b))

      Goal : (Q : FlatState → Set) → Set
      Goal Q = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP σ₂) fs′ × 1 ≤ chain-ctrls ch × Q fs′

      seg : (flU : ∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab mL))) → find-label image (lab mL) ≡ just p)
          → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
      seg flU {Q} KQ q₀ bp =
        BrK.shape (brIn pre (cd-cmp o r x) (just (not cw)) l₀ a₀ l₁ a₁ frm bl e₂ m₂ st fs (stepS VP σ₂) nx mL D₂ jd₀ jd₁ dfn ns hns (CmpIn.slots Rn)
          (allP st-load) (allP kp-load) (allP (λ _ _ _ _ → tt)) (allP (λ _ _ _ _ → tt)) (allP (λ _ _ → tt)) (CmpIn.bel Rn) rl hT al A₀ A₁ nms tst vJ (λ ()) flU KQ q₀ bp)
          J₀ J₁ refl refl (CmpIn.at Rn) (CmpIn.bel Rn) (CmpIn.fall Rn) (just (not cw)) refl
