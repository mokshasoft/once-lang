{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Branch (was `EmitBranch`, T4b):
-- Plan 0.159 R4 (g) (D567): a branch on a tag word, in the joint.
--
-- `VCode.Compile.Emit.codeC`'s `brt t l₀ a₀ l₁ a₁`: the tag word's address into
-- `Input1` (a register's word through the buffer's first slot, a slot's in
-- place: `pre t`, then `mov-to-input`), the flat machine's
-- `c-branch-tag-zero` to the branch's own label, then each arm a jump
-- (`VCode.Emit.Jump.jump-tail`). The VCode machine tests the name's word
-- (`tag-test`): a zero tag the first arm, another tag or a heap pointer
-- the second, anything else a fault — as the flat machine does, reading
-- the same word (`TagIn`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
import Data.List.Properties
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Machine.Locations using (AtStack)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Branch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; module VBlock; brt; leave)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; none; module Walk)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P; okval)
open import Once.LinCore.VCode.Emit.ParallelMove fmt {FS} using (module PMove)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; mem-unionˡ; mem-unionʳ; ∧-r; refl-ᵇ; ≡ᵇ⇒≡′)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp; module JumpBlock; module Differ)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module FromBufFrames)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; st-load; Straight)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; NS; HeapNS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open import Once.LinCore.VCode.Emit.Steady {FS} using (Turn; Back)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump; do-branch-test; tag-test;
                             flat-step-straight; flat-fault; reg-test; polar; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)

module JointBrt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets; use; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends; FallAt; Defined)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (JumpAt; JumpSt; jump-tail; jump-eq; LS; LK; Moved; module Moved; moves; land; seq-notB)
  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image Bl using (BlockAt)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; movesL; pmSeq; pmOK; ls)
  open InFun owner B fb col us using (toBuf; fromBuf; differ; jumpTo; codeC; lab; gp; sl; movesTo; bufMoves; pairsA; pairsL; testC; br; inReg; goto; brtC; brtK)
  private
    module PM = PMove ldConst k ro B
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (BufW; module BufW; toBuf-core)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; lea-eqF; toBuf-all; fromBuf-all)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB)
  open Differ ldConst k ro B owner fb col us using (differ-len)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)
  open Stopped ldConst using (Stop)

  open JointBrK ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (rel-pc; Arm; module Arm; Kept; module Kept; moves-kept; armOfB; tgtOf; brIn; module BrK)

  W = StoredValue FS

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    ∧-l : ∀ b {c} → b ∧ c ≡ true → b ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  ----------------------------------------------------------------------
  -- ★ (D629) the tag word where the branch tests it: its register, or `Output` loaded from its slot
  ----------------------------------------------------------------------

  rOf : ℕ → AbstractReg
  rOf t = if inReg t then gp t else Output

  record TagR (m : Mem) (fs fs′ : FlatState) (x : W) (r : AbstractReg) : Set where
    field
      rel    : MemRel B m fs′
      runs   : LocState.halted (floc fs′) ≡ false
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      alloc  : falloc fs′ ≡ falloc fs
      test   : reg-test (falloc fs′) (floc fs′) (cd-tag r) ≡ tag-test (just x)

  testC-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ t → All Q (testC t)
  testC-all {Q} L t = go (inReg t)
    where
      go : ∀ b → All Q (if b then [] else instr-load (s-word (p-slot (sl t))) Output ∷ [])
      go true  = []
      go false = L _ _ ∷ []

  -- ★ the test's load: the tag word in the register the branch reads
  test-in : ∀ t x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
          → rdC fs (col t) ≡ just x → TagR m fs (runS (testC t) fs) x (rOf t)
  test-in t x m fs R h F rx = go (col t <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      c = col t
      jn = slot k B c
      iS = instr-load (s-word (p-slot jn)) Output
      rd : ∀ b → (c <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg c then just (Registers.gp rg c) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just x
      rd b en = subst (λ b′ → (if b′ then (if Registers.gp-ok rg c then just (Registers.gp rg c) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just x) en rx
      fsO = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }
      oth : ∀ c′ → rdC fsO c′ ≡ rdC fs c′
      oth c′ = cong (λ v → if c′ <ᵇ k then (if Registers.gp-ok rg c′ then just (Registers.gp rg c′) else nothing) else v)
                    (rd-regs s₀ (writeReg rg Output x) (AtStack (cur al) (slot k B c′)))
      TO : TagR m fs fsO x Output
      TO = record { rel = rel-flat R (writeReg rg Output x) (suc (fpc fs)) ; runs = h ; others = oth ; alloc = refl ; test = refl }
      go : ∀ b → (c <ᵇ k) ≡ b → TagR m fs (runS (if b then [] else iS ∷ []) fs) x (if b then Gp c else Output)
      go true en = record { rel = R ; runs = h ; others = λ _ → refl ; alloc = refl
                          ; test = trans (cong₂ (λ b₁ b₂ → ifRd (b₁ ∧ b₂) (tag-test (just (Registers.gp rg c)))) (proj₁ (F t) en) (proj₁ ov))
                                         (cong (λ v → tag-test (just v)) (proj₂ ov)) }
        where ov = okval (Registers.gp-ok rg c) (Registers.gp rg c) x (rd true en)
      go false en = subst (λ b′ → TagR m fs (if b′ then fs else flat-step-straight iS fs) x Output) (sym h)
                      (subst (λ G → TagR m fs (straight-at G iS fs) x Output) (sym (proj₂ (F t) en))
                        (subst (λ mv → TagR m fs (record fs { floc = ExecFinal.exec-load-with-value {FS} Output mv s₀ ; fpc = suc (fpc fs) }) x Output)
                               (sym (rd false en)) TO))

  module BrtAt (t l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp)
               (fs : FlatState) (Rn : Run (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
               (flU : ∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.lab Rn)))) → find-label image (lab (Run.lab Rn)) ≡ just p)
               (A₀ : Arm bl e l₀ a₀) (A₁ : Arm bl e l₁ a₁) {Q : FlatState → Set} (KQ : Kept Q) (q₀ : Q fs) (bp : 0 < B) where
    σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st
    a = fpc fs
    nx = Run.nx Rn
    mL = Run.lab Rn
    D = Run.D Rn
    dd = Run.defd Rn
    tD : memN t D ≡ true
    tD = ∧-l (memN t D) dd
    xw = Run.dfn Rn t tD
    x = proj₁ xw
    et : e t ≡ just x
    et = proj₂ xw
    Lb = proj₁ (walk (brt t l₀ a₀ l₁ a₁))
    tL : memN t Lb ≡ true
    tL = mem-unionˡ t (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (cong (Data.Bool._∨ false) (refl-ᵇ t))
    rx : rdC fs (col t) ≡ just x
    rx = Run.names Rn t tL x et
    T₀ = testC t
    TR : TagR m fs (runS T₀ fs) x (rOf t)
    TR = test-in t x m fs (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) rx
    fsT = runS T₀ fs
    hT = TagR.runs TR

    lB : Bool → ℕ
    lB b = if b then l₀ else l₁
    aB : Bool → List ℕ
    aB b = if b then a₀ else a₁
    armOf : ∀ b → Arm bl e (lB b) (aB b)
    armOf = armOfB A₀ A₁
    sbB : ∀ b n → memN n (jlive (lB b) (aB b)) ≡ true → memN n Lb ≡ true
    sbB true  n mn = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) mn)
    sbB false n mn = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) mn)

    -- ★ the VCode step
    K : Bool → VState
    K z = if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁
    kB : ∀ b → K b ≡ jumpS σ (lB b) (aB b)
    kB true  = refl
    kB false = refl
    s-eq : stepS VP σ ≡ Data.Maybe.maybe′ K (faultS σ) (tag-test (just x))
    s-eq = trans (step-eq {σ} {use e t m (λ x′ → Data.Maybe.maybe′ K (faultS σ) (tag-test (just x′))) (λ m′ → record σ { vmem = m′ })} refl (vm-runs Rn))
                 (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ K (faultS σ) (tag-test (just x′))) (record σ { vmem = faultM m })) et)
    Tgt : Bool → VState
    Tgt = tgtOf frm st m A₀ A₁
    v-eq : ∀ b → tag-test (just x) ≡ just b → stepS VP σ ≡ Tgt b
    v-eq b q = trans s-eq (trans (cong (Data.Maybe.maybe′ K (faultS σ)) q)
                 (trans (kB b) (jump-eq σ (lB b) (aB b) (Arm.bq (armOf b)) (Arm.g (armOf b)))))

    -- ★ the branch over the tag's test (`BrK`)
    shape : ∀ J₀ J₁ → movesTo ps l₀ a₀ ≡ J₀ → movesTo ps l₁ a₁ ≡ J₁
          → At image a (proj₁ (brtC nx mL t l₀ l₁ J₀ J₁)) → All Bl (proj₁ (brtC nx mL t l₀ l₁ J₀ J₁)) → FallAt a nx (proj₁ (brtC nx mL t l₀ l₁ J₀ J₁))
          → ∀ r → tag-test (just x) ≡ r
          → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP σ) fs′ × Turn ch × Q fs′
    shape = BrK.shape (brIn (testC t) (cd-tag (if inReg t then gp t else Output)) (tag-test (just x)) l₀ a₀ l₁ a₁ frm bl e m st fs (stepS VP σ) nx mL D
              (∧-l (jumpD D l₀ a₀) (∧-r (memN t D) dd)) (∧-r (jumpD D l₀ a₀) (∧-r (memN t D) dd)) (Run.dfn Rn) (Run.ns Rn) (Run.hns Rn) (Run.slots Rn)
              (testC-all st-load t) (testC-all kp-load t) (testC-all (λ _ _ _ _ → tt) t) (testC-all (λ _ _ _ _ → tt) t) (testC-all (λ _ _ → tt) t) (Run.bel Rn)
              (TagR.rel TR) hT (TagR.alloc TR) A₀ A₁
              (λ b → keep-step {e} {fs} {fsT} {Lin = Lb} {out = jlive (lB b) (aB b)} (Run.names Rn) (TagR.others TR) (sbB b))
              (λ z ℓ → cong (λ v → do-branch-test (polar z v) ℓ image fsT) (TagR.test TR))
              v-eq (λ q → cong VState.vmem (trans s-eq (cong (Data.Maybe.maybe′ K (faultS σ)) q))) flU KQ q₀ bp)

  joint-brt : ∀ t l₀ a₀ l₁ a₁ frm bl e m st fs (Rn : Run (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
            → (∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.lab Rn)))) → find-label image (lab (Run.lab Rn)) ≡ just p)
            → Arm bl e l₀ a₀ → Arm bl e l₁ a₁ → ∀ {Q} → Kept Q → Q fs → 0 < B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Ends (stepS VP (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)) fs′ × Turn ch × Q fs′
  joint-brt t l₀ a₀ l₁ a₁ frm bl e m st fs Rn flU A₀ A₁ {Q} KQ q₀ bp =
    BrtAt.shape t l₀ a₀ l₁ a₁ frm bl e m st fs Rn flU A₀ A₁ KQ q₀ bp _ _ refl refl (Run.at Rn) (Run.bel Rn) (Run.fall Rn) _ refl

  ----------------------------------------------------------------------
  -- ★★★ (D567) `leave` IN THE JOINT: both machines halt, having left
  ----------------------------------------------------------------------

  joint-leave : ∀ frm bl e m st fs → Run (vstate frm bl leave e m st) fs
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Ends (stepS VP (vstate frm bl leave e m st)) fs′ × Back ch
  joint-leave frm bl e m st fs Rn =
    1 , fs′ , ((Run.runs Rn , fetch-lv) ∷ []) , inj₂ (subst (λ σ₀ → Stop (VState.vmem σ₀) fs′) (sym v-eq) stp) , ((Data.Nat.s≤s Data.Nat.z≤n , refl) , refl)
    where
      σ = vstate frm bl leave e m st
      R = Run.rel Rn
      fs′ = record fs { floc = record (floc fs) { halted = true ; left = true } }
      fetch-lv : fetch image (fpc fs) ≡ just (instr-ctrl c-leave)
      fetch-lv = subst (λ p → fetch image p ≡ just (instr-ctrl c-leave)) (Data.Nat.Properties.+-identityʳ (fpc fs)) (Run.at Rn 0 (instr-ctrl c-leave) refl)
      m′ : Mem
      m′ = record m { loc = record (Mem.loc m) { halted = true ; left = true } }
      v-eq : stepS VP σ ≡ record σ { vmem = m′ }
      v-eq = step-eq {σ} {record σ { vmem = m′ }} refl (vm-runs Rn)
      stp : Stop m′ fs′
      stp = record { v-halted = refl ; f-halted = refl
                   ; end-eq = cong (λ f → true , f) (MemRel.flt-eq R) ; log-eq = MemRel.log-eq R }
