{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.LoadBranch:
-- Plan 0.159: a load and the branch on its word, as one branch on the word in memory.
--
-- The emission's `v-mem` (`VCode.Emit.View`): `vld h p j ⨾ brt t l₀ a₀ l₁ a₁`, `h` used by the branch
-- alone, is `cmp [p + j], 0` and a jump. Two VCode steps (the load, the branch) against the register
-- branch of `VCode.Emit.BranchAny` with nothing before it. The word may be no tag, or not there: the
-- VCode machine then faults at the branch, or at the load already; the flat machine at its branch.
-- Both are the test's answer `nothing` (`tv`), so the word read stays a `Maybe` throughout.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using (All; [])
import Data.Nat
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.LoadBranch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Emit.Straight
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; vld; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd; subN)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; none; module Walk)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; mem-unionˡ; mem-unionʳ; ≡ᵇ⇒≡′; live-def; ∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; heapOf; ldOut; heap-same; ld-ns; HeapNS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState; tag-test; reg-test; polar; do-branch-test; present; find-label; fetch)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

private
  W = StoredValue FS

-- ★ the test on a word in memory is the test of the word the load reads
mem-test : ∀ {x} → NS x → ∀ al s j
         → ifRd (present (ExecFinal.frame-gate {FS} al j (sv-as-loc x)) ∧ true) (tag-test (atWord s j x)) ≡ tag-test (ldOut j (heapOf x) s)
mem-test ns-lit  al s j = refl
mem-test ns-tag  al s j = refl
mem-test ns-code al s j = refl
mem-test ns-heap al s j = refl

-- the word read, or any when there is none
orTag : Maybe W → W
orTag (just w) = w
orTag nothing  = SV-Tag 0

orTag-ns : ∀ mw → (∀ w → mw ≡ just w → NS w) → NS (orTag mw)
orTag-ns (just w) f = f w refl
orTag-ns nothing  f = ns-tag

module JointLdBr (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; set; run; outOf; stepI; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; step-eq; vm-runs; Ends; FallAt; Defined; set-same; set-other; one-in)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit using (jump-eq)
  open JointBrK ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (Arm; module Arm; Kept; tgtOf; brIn; module BrK)
  open JointFuse ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit using (def-set; ns-set)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (rel-regs; rd-regs)
  open LoadStep ldConst k ro B owner fb col us using (vldM; vld-eq)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; brtK; movesTo; lab; inReg; gp; once)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (memOk; brI)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)

  -- the emission made the load and the branch one branch (`Emit.View`'s `v-mem`)
  MemBr : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → Set
  MemBr h p j t l₀ a₀ l₁ a₁ =
    ∀ ps′ nx lb → codeC ps′ nx lb (vld h p j ⨾ brt t l₀ a₀ l₁ a₁)
                  ≡ brtK nx lb [] (brI (cd-mem (gp p) j)) l₀ l₁ (movesTo ps′ l₀ a₀) (movesTo ps′ l₁ a₁)

  module LdBrAt (h p j t l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp)
                (fs : FlatState) (Rn : Run (vstate frm bl (vld h p j ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
                {x : W} (ep : e p ≡ just x) (ok : memOk h t p ≡ true)
                (E : MemBr h p j t l₀ a₀ l₁ a₁)
                (dead : ∀ b → memN h (jlive (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false) where
    c₁ = brt t l₀ a₀ l₁ a₁
    i₀ = vld h p j
    σ  = vstate frm bl (i₀ ⨾ c₁) e m st
    nx = Run.nx Rn
    mL = Run.lab Rn
    D  = Run.D Rn
    D₂ = unionN (h ∷ []) D
    lm = Mem.loc m
    alm = Mem.alloc m
    rg₀ = LocState.regs lm
    s′ = record lm { regs = writeReg rg₀ Input1 x }
    ns-x : NS x
    ns-x = Run.ns Rn p x ep
    hq : h ≡ t
    hq = ≡ᵇ⇒≡′ (∧-l (h ≡ᵇ t) ok)
    inR : inReg p ≡ true
    inR = ∧-l (inReg p) (∧-r (once h) (∧-r (h ≡ᵇ t) ok))

    -- the word the load reads, if any
    mw : Maybe W
    mw = ldOut j (heapOf x) s′

    -- ★ the states by the word: the registers alone changed
    ρ : Maybe W → Registers FS
    ρ (just w) = writeReg (writeReg rg₀ Input1 x) Output w
    ρ nothing  = writeReg rg₀ Input1 x
    m₂ : Maybe W → Mem
    m₂ y = mem (record lm { regs = ρ y }) alm
    e₂ : Maybe W → Env
    e₂ y = set e h (orTag y)
    -- … the machine's own: no word, a fault
    V : Maybe W → Mem
    V y = mem (ExecFinal.exec-load-with-value {FS} Output y s′) alm
    S₁ : Maybe W → VState
    S₁ y = vstate frm bl c₁ (set e h (outOf (V y))) (V y) st
    s₁ : stepS VP σ ≡ S₁ mw
    s₁ = trans (step-eq {X = vstate frm bl c₁ (proj₁ (stepI i₀ e m)) (proj₂ (stepI i₀ e m)) st} refl (vm-runs Rn))
               (cong (λ z → vstate frm bl c₁ (proj₁ z) (proj₂ z) st)
                 (trans (cong (Data.Maybe.maybe′ (λ y → set e h (outOf (vldM y j m)) , vldM y j m) (e , faultM m)) ep)
                        (cong (λ z → set e h (outOf z) , z) (vld-eq x j m ns-x))))

    -- ★ the branch's step: the arm the word picks, or the fault
    K : VState → Bool → VState
    K τ z = if z then jumpS τ l₀ a₀ else jumpS τ l₁ a₁
    runs₂ : LocState.halted lm ≡ false
    runs₂ = vm-runs Rn
    s₂ : ∀ w → stepS VP (S₁ (just w)) ≡ Data.Maybe.maybe′ (K (S₁ (just w))) (faultS (S₁ (just w))) (tag-test (just w))
    s₂ w = trans (step-eq {S₁ (just w)} refl runs₂)
             (cong (Data.Maybe.maybe′ (λ y → Data.Maybe.maybe′ (K (S₁ (just w))) (faultS (S₁ (just w))) (tag-test (just y))) (record (S₁ (just w)) { vmem = faultM (V (just w)) }))
                   (subst (λ y → set e h w y ≡ just w) hq (set-same e h w)))
    jB : ∀ y (A₀ : Arm bl (e₂ (just y)) l₀ a₀) (A₁ : Arm bl (e₂ (just y)) l₁ a₁) b → K (S₁ (just y)) b ≡ tgtOf frm st (m₂ (just y)) A₀ A₁ b
    jB y A₀ A₁ true  = jump-eq (S₁ (just y)) l₀ a₀ (Arm.bq A₀) (Arm.g A₀)
    jB y A₀ A₁ false = jump-eq (S₁ (just y)) l₁ a₁ (Arm.bq A₁) (Arm.g A₁)
    vJ : ∀ y (A₀ : Arm bl (e₂ y) l₀ a₀) (A₁ : Arm bl (e₂ y) l₁ a₁) b → tag-test y ≡ just b → stepS VP (S₁ y) ≡ tgtOf frm st (m₂ y) A₀ A₁ b
    vJ (just w) A₀ A₁ b q = trans (s₂ w) (trans (cong (Data.Maybe.maybe′ (K (S₁ (just w))) (faultS (S₁ (just w)))) q) (jB w A₀ A₁ b))
    vJ nothing  A₀ A₁ b ()
    vF : ∀ y → tag-test y ≡ nothing → VState.vmem (stepS VP (S₁ y)) ≡ faultM (m₂ y)
    vF (just w) q = cong VState.vmem (trans (s₂ w) (cong (Data.Maybe.maybe′ (K (S₁ (just w))) (faultS (S₁ (just w)))) q))
    vF nothing  q = refl

    -- ★ the flat machine's test: that word's, through `p`'s register
    cp = col p
    s₀ = floc fs
    rg = LocState.regs s₀
    Lb = proj₁ (walk c₁)
    rp : rdC fs cp ≡ just x
    rp = Run.names Rn p (mem-unionˡ p (p ∷ []) (minusN Lb (h ∷ [])) (one-in p)) x ep
    ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x
           (subst (λ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                          else readLoc s₀ (AtStack (cur (falloc fs)) (slot k B cp))) ≡ just x) inR rp)
    rd : regRd s₀ (Gp cp) ≡ true
    rd = ∧-t (proj₁ (fits fs (Run.slots Rn) p) inR) (proj₁ ov)
    same : ldOut j (heapOf x) s₀ ≡ mw
    same = heap-same ns-x j s₀ s′ (λ l pl → sym (trans (rd-regs lm _ l) (MemRel.pub (Run.rel Rn) l pl)))
    RT : reg-test (falloc fs) s₀ (cd-mem (gp p) j) ≡ tag-test mw
    RT = trans (cong₂ (λ y b → ifRd (present (ExecFinal.frame-gate {FS} (falloc fs) j (sv-as-loc y)) ∧ true) (tag-test (ifRd b (atWord s₀ j y)))) (proj₂ ov) rd)
               (trans (mem-test ns-x (falloc fs) s₀ j) (cong tag-test same))

    -- ★ the names past the load: the arms' are not `h`
    lB : Bool → ℕ
    lB b = if b then l₀ else l₁
    aB : Bool → List ℕ
    aB b = if b then a₀ else a₁
    side : ∀ b n → memN n (jlive (lB b) (aB b)) ≡ true → memN n Lb ≡ true
    side true  n q = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) q)
    side false n q = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) q)
    t≢f : true ≡ false → ⊥
    t≢f ()
    nH : ∀ b n → memN n (jlive (lB b) (aB b)) ≡ true → n ≢ h
    nH b n mn q = t≢f (trans (sym (subst (λ z → memN z (jlive (lB b) (aB b)) ≡ true) q mn)) (dead b))
    nms : ∀ y b → NamesAt (e₂ y) fs (jlive (lB b) (aB b))
    nms y b n mn w en =
      Run.names Rn n (live-def (p ∷ []) Lb h n (side b n mn) (nH b n mn)) w (trans (sym (set-other e h (orTag y) n (nH b n mn))) en)

    -- definedness, and no stack pointers, past the load
    dd : codeD D₂ c₁ ≡ true
    dd = ∧-r (subN (p ∷ []) D) (Run.defd Rn)
    jd₀ : jumpD D₂ l₀ a₀ ≡ true
    jd₀ = ∧-l (jumpD D₂ l₀ a₀) (∧-r (memN t D₂) dd)
    jd₁ : jumpD D₂ l₁ a₁ ≡ true
    jd₁ = ∧-r (jumpD D₂ l₀ a₀) (∧-r (memN t D₂) dd)
    dfn : ∀ y → Defined (e₂ y) D₂
    dfn y = def-set e h (orTag y) D (Run.dfn Rn)
    ns : ∀ n w → e₂ mw n ≡ just w → NS w
    ns = ns-set e h (orTag mw) (Run.ns Rn) (orTag-ns mw (ld-ns ns-x j s′ (Run.hns Rn)))

    code-eq = cong proj₁ (E ps nx mL)

    Goal : (Q : FlatState → Set) → Set
    Goal Q = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP (S₁ mw)) fs′ × 1 ≤ chain-ctrls ch × Q fs′

    -- ★ the segment
    seg : (flU : ∀ p′ → fetch image p′ ≡ just (instr-ctrl (c-label (lab mL))) → find-label image (lab mL) ≡ just p′)
        → Arm bl (e₂ mw) l₀ a₀ → Arm bl (e₂ mw) l₁ a₁ → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
    seg flU A₀ A₁ {Q} KQ q₀ bp =
      BrK.shape (brIn [] (cd-mem (gp p) j) (tag-test mw) l₀ a₀ l₁ a₁ frm bl (e₂ mw) (m₂ mw) st fs (stepS VP (S₁ mw)) nx mL D₂ jd₀ jd₁ (dfn mw) ns (Run.hns Rn) (Run.slots Rn)
                   [] [] [] [] [] (subst (All Bl) code-eq (Run.bel Rn)) (rel-regs (ρ mw) (Run.rel Rn)) (Run.runs Rn) refl A₀ A₁ (nms mw)
                   (λ z ℓ → cong (λ v → do-branch-test (polar z v) ℓ image fs) RT) (vJ mw A₀ A₁) (vF mw) flU KQ q₀ bp)
        (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) refl refl
        (subst (Once.LinCore.VCode.Emit.Straight.At {FS} image (fpc fs)) code-eq (Run.at Rn)) (subst (All Bl) code-eq (Run.bel Rn)) (subst (FallAt (fpc fs) nx) code-eq (Run.fall Rn))
        (tag-test mw) refl
