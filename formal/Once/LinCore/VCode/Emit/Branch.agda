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
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Machine.Locations using (AtStack)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Branch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; module VBlock; brt; leave)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; module Walk)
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
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; st-load)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump; do-branch-test; tag-test;
                             flat-step-straight; flat-fault; reg-test; polar; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

module JointBrt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets; use; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends; FallAt)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit bufit
    using (JumpAt; JumpSt; jump-tail; jump-eq; LS; LK; Moved; module Moved; moves; land; seq-notB)
  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image using (BlockAt)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; movesL; pmSeq; pmOK; ls)
  open InFun owner B fb col us using (toBuf; fromBuf; differ; jumpTo; codeC; lab; gp; sl; movesTo; bufMoves; pairsA; pairsL; testC; br; inReg; goto; brtC)
  module PM = PMove ldConst k ro B
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (BufW; module BufW; toBuf-core)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; lea-eqF; toBuf-all; fromBuf-all)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB)
  open Differ ldConst k ro B owner fb col us using (differ-len)
  open Defd LI Pm using (codeD; jumpD)
  open Walk LI Pm using (walk; jlive)
  open Stopped ldConst using (Stop)

  W = StoredValue FS

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    ∧-l : ∀ b {c} → b ∧ c ≡ true → b ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  -- the relation reads no pc and no role register
  rel-pc : ∀ {m fs} → MemRel B m fs → ∀ n → MemRel B m (record fs { fpc = n })
  rel-pc R n = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                      ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }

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

  ----------------------------------------------------------------------
  -- ★★★ (D567, D627, D629) `brt` IN THE JOINT
  ----------------------------------------------------------------------

  -- an arm's target, as `joint-jmp` asks it
  record Arm (bl : List (VBlock ℕ)) (e : Env) (l : ℕ) (as : List ℕ) : Set where
    field
      blk : VBlock ℕ
      wds : List W
      bq  : blockAt bl l ≡ just blk
      g   : gets e as ≡ just wds
      BA  : BlockAt l blk
      lp  : length as ≡ length (VBlock.params blk)
      lb  : length as ≤ B

  -- ★ (D580) what a branch keeps, whatever it is (the frames below, `VCode.Emit.SuspendedCallers.Frames`): kept by a straight run
  -- that keeps the frame and writes only the current frame below slot `B`, a pc's move, a fault
  record Kept (Q : FlatState → Set) : Set₁ where
    field
      k-run : ∀ t fs₀ → All Keeps t → All Free t → All (FreeB B) t → Q fs₀ → Q (runS t fs₀)
      k-pc  : ∀ fs₀ n → Q fs₀ → Q (record fs₀ { fpc = n })
      k-flt : ∀ fs₀ → Q fs₀ → Q (flat-fault fs₀)

  -- ★ a jump's moves keep it: the checked sequence (its targets the parameters' places, the breaker), or the buffer
  moves-kept : ∀ {Q} → Kept Q → 0 < B → ∀ l as fs₀ → length as ≤ B → Q fs₀ → Q (runS (movesTo ps l as) fs₀)
  moves-kept {Q} KQ bp l as fs₀ lb q₀ = go (pmOK (pairsA as (ps l)) qq) refl
    where
      qq = pmSeq (pairsL as (ps l))
      as′ = proj₁ (differ as (ps l))
      ps′ = proj₂ (differ as (ps l))
      go : ∀ c → pmOK (pairsA as (ps l)) qq ≡ c → Q (runS (if c then movesL qq else bufMoves as (ps l)) fs₀)
      go true ok = Kept.k-run KQ (movesL qq) fs₀ (PM.movesL-all kp-load kp-store qq)
                     (PM.movesL-to (λ _ → ⊤) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) qq (PM.allT⊤ qq))
                     (PM.movesL-to (λ d → d ≢ ls B) (λ _ _ _ _ → tt) (λ _ j ne _ _ e′ → ne (cong ls e′)) qq (seq-notB bp l as qq ok)) q₀
      go false _ = Kept.k-run KQ (bufMoves as (ps l)) fs₀ (++⁺ (toBuf-all LK 0 as′) (fromBuf-all LK 0 ps′))
                     (++⁺ (toBuf-free 0 as′) (fromBuf-free 0 ps′))
                     (++⁺ (toBuf-freeB 0 as′ (Data.Nat.Properties.≤-trans (differ-len as (ps l)) lb)) (fromBuf-freeB 0 ps′)) q₀

  one-≤ : ∀ c₁ X → 1 ≤ X → 1 ≤ c₁ + X
  one-≤ c₁ X p = Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m X c₁)

  private
    -- a code's tail ends where the code does
    endEq : ∀ a (pre suf : AbstractTrace) → a + length pre + length suf ≡ a + length (pre ++ suf)
    endEq a pre suf = trans (Data.Nat.Properties.+-assoc a (length pre) (length suf)) (cong (a +_) (sym (Data.List.Properties.length-++ pre)))

    nsuc : ∀ l → (l ≡ᵇ suc l) ≡ false
    nsuc zero    = refl
    nsuc (suc l) = nsuc l

    polar-no : ∀ z → polar z nothing ≡ nothing
    polar-no true  = refl
    polar-no false = refl

  ----------------------------------------------------------------------
  -- ★ the branch, at its code: the test, the register branch, an arm (D627: its moves, its jump or none)
  ----------------------------------------------------------------------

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
    Goal = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP σ) fs′ × 1 ≤ chain-ctrls ch × Q fs′

    -- the arms, by the test's answer
    lB : Bool → ℕ
    lB b = if b then l₀ else l₁
    aB : Bool → List ℕ
    aB b = if b then a₀ else a₁
    armOf : ∀ b → Arm bl e (lB b) (aB b)
    armOf true  = A₀
    armOf false = A₁
    jdB : ∀ b → jumpD D (lB b) (aB b) ≡ true
    jdB true  = ∧-l (jumpD D l₀ a₀) (∧-r (memN t D) dd)
    jdB false = ∧-r (jumpD D l₀ a₀) (∧-r (memN t D) dd)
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
    Tgt b = vstate frm bl (VBlock.body (Arm.blk (armOf b))) (sets e (VBlock.params (Arm.blk (armOf b))) (Arm.wds (armOf b))) m st
    v-eq : ∀ b → tag-test (just x) ≡ just b → stepS VP σ ≡ Tgt b
    v-eq b q = trans s-eq (trans (cong (Data.Maybe.maybe′ K (faultS σ)) q)
                 (trans (kB b) (jump-eq σ (lB b) (aB b) (Arm.bq (armOf b)) (Arm.g (armOf b)))))

    -- ★ the flat machine at the branch, its pc moved: the arm's state
    JS : ∀ b p → JumpSt e m (record fsT { fpc = p }) (lB b) (aB b)
    JS b p = record
      { rel = rel-pc (TagR.rel TR) p ; runs = hT ; slots = trans (cong AllocState.frame-slots (TagR.alloc TR)) (Run.slots Rn)
      ; names = keep-step {e} {fs} {record fsT { fpc = p }} {Lin = Lb} {out = jlive (lB b) (aB b)} (Run.names Rn) (TagR.others TR) (sbB b)
      ; D = D ; jd = jdB b ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn }

    -- ★ (D580) kept to the branch, then through an arm's moves
    qT : Q fsT
    qT = Kept.k-run KQ T₀ fs (testC-all kp-load t) (testC-all (λ _ _ _ _ → tt) t) (testC-all (λ _ _ _ _ → tt) t) q₀
    qL : ∀ b p {pc′ fs′} → fs′ ≡ record (runS (movesTo ps (lB b) (aB b)) (record fsT { fpc = p })) { fpc = pc′ } → Q fs′
    qL b p {pc′} e′ = subst Q (sym e′) (Kept.k-pc KQ _ pc′ (moves-kept KQ bp (lB b) (aB b) (record fsT { fpc = p }) (Arm.lb (armOf b)) (Kept.k-pc KQ fsT p qT)))

    -- ★ an arm: the prefix to its state, then the arm
    fin : ∀ b → tag-test (just x) ≡ just b → ∀ {M₁ M₂ fsA fs′} (c₁ : FlatSteps image M₁ fs fsA) (c₂ : FlatSteps image M₂ fsA fs′)
        → Run (Tgt b) fs′ → 1 ≤ chain-ctrls c₂ → Q fs′ → Goal
    fin b q {M₁} {M₂} {fsA} {fs′} c₁ c₂ R ct qq =
      M₁ + M₂ , fs′ , FlatSteps-++ c₁ c₂ , inj₁ (subst (λ σ₀ → Run σ₀ fs′) (sym (v-eq b q)) R)
      , subst (1 ≤_) (sym (chain-ctrls-++ c₁ c₂)) (one-≤ (chain-ctrls c₁) _ ct) , qq

    ----------------------------------------------------------------------
    -- ★ at a code `T₀ ++ br t z ℓ ∷ rest`
    ----------------------------------------------------------------------

    module AtBr (z : Bool) (ℓ : LabelId) (rest : AbstractTrace) (at₀ : At image a (T₀ ++ br t z ℓ ∷ rest)) where
      bi = br t z ℓ
      FT : Flat fs fsT (length T₀)
      FT = straight-flat T₀ fs (λ _ → At-++ˡ image a T₀ (bi ∷ rest) at₀) (testC-all st-load t) (testC-all kp-load t)
      chT = Flat.e-chain FT
      pcT : fpc fsT ≡ a + length T₀
      pcT = Flat.e-pc FT hT
      fetch-br : fetch image (fpc fsT) ≡ just bi
      fetch-br = subst (λ p → fetch image p ≡ just bi) (trans (Data.Nat.Properties.+-identityʳ _) (sym pcT))
                       (At-++ʳ image a T₀ (bi ∷ rest) at₀ 0 bi refl)
      exec-br : ∀ {r} → tag-test (just x) ≡ r → flat-exec-instr bi image fsT ≡ do-branch-test (polar z r) ℓ image fsT
      exec-br q = cong (λ v → do-branch-test (polar z v) ℓ image fsT) (trans (TagR.test TR) q)
      -- past the branch, not taken: the code after it
      pcN : suc (fpc fsT) ≡ a + length (T₀ ++ bi ∷ [])
      pcN = trans (cong suc pcT) (trans (Data.Nat.Properties.+-comm 1 (a + length T₀)) (endEq a T₀ (bi ∷ [])))
      -- a step onto a pc
      step-to : ∀ p → flat-exec-instr bi image fsT ≡ record fsT { fpc = p } → FlatSteps image 1 fsT (record fsT { fpc = p })
      step-to p af = (hT , fetch-br) ∷ subst (λ y → FlatSteps image 0 y (record fsT { fpc = p })) (sym af) []
      -- ★ the fault: no tag
      fault : tag-test (just x) ≡ nothing → Goal
      fault q =
        Flat.e-M FT + 1 , flat-fault fsT , FlatSteps-++ chT ch-br
        , inj₂ (subst (λ σ₀ → Stop (VState.vmem σ₀) (flat-fault fsT)) (sym v-f) stp) , ctl , Kept.k-flt KQ fsT qT
        where
          af : flat-exec-instr bi image fsT ≡ flat-fault fsT
          af = trans (exec-br q) (cong (λ v → do-branch-test v ℓ image fsT) (polar-no z))
          ch-br : FlatSteps image 1 fsT (flat-fault fsT)
          ch-br = (hT , fetch-br) ∷ subst (λ y → FlatSteps image 0 y (flat-fault fsT)) (sym af) []
          v-f : stepS VP σ ≡ faultS σ
          v-f = trans s-eq (cong (Data.Maybe.maybe′ K (faultS σ)) q)
          R₂ = TagR.rel TR
          stp : Stop (faultM m) (flat-fault fsT)
          stp = record { v-halted = refl ; f-halted = refl
                       ; end-eq = cong (λ l′ → l′ , true) (MemRel.lft-eq R₂) ; log-eq = MemRel.log-eq R₂ }
          ctl : 1 ≤ chain-ctrls (FlatSteps-++ chT ch-br)
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ chT ch-br)) (one-≤ (chain-ctrls chT) _ (Data.Nat.s≤s Data.Nat.z≤n))

      -- ★ an arm with no moves: the branch onto its block's label (`pcB`), then past it
      direct : ∀ b → tag-test (just x) ≡ just b → movesTo ps (lB b) (aB b) ≡ []
             → FlatSteps image 1 fsT (record fsT { fpc = BlockAt.pcB (Arm.BA (armOf b)) }) → Goal
      direct b q tn br-ch = fin b q chT (proj₁ (proj₂ (proj₂ L))) (proj₁ (proj₂ (proj₂ (proj₂ L)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ L)))))
                                 (qL b (fpc fsT) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ L))))))
        where
          Ar = armOf b
          BA = Arm.BA Ar
          pcB = BlockAt.pcB BA
          at-nil : At image (fpc fsT) []
          at-nil j i ()
          MV = moves (lB b) (aB b) e m fsT {Arm.blk Ar} {Arm.wds Ar} (Arm.g Ar) BA (JS b (fpc fsT)) (Arm.lp Ar)
                     (Data.Nat.Properties.m≤n⇒m≤1+n (Arm.lb Ar)) (subst (At image (fpc fsT)) (sym tn) at-nil)
          e₂ : Moved.fs₂ MV ≡ fsT
          e₂ = trans (Moved.eq MV) (cong (λ t′ → runS t′ fsT) tn)
          fetch-lab : fetch image pcB ≡ just (instr-ctrl (c-label (lab (lB b))))
          fetch-lab = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (lB b))))) (Data.Nat.Properties.+-identityʳ pcB) (BlockAt.atB BA 0 _ refl)
          lab-ch : FlatSteps image 1 (record fsT { fpc = pcB }) (record fsT { fpc = suc pcB })
          lab-ch = (hT , fetch-lab) ∷ []
          ch₀ = FlatSteps-++ br-ch lab-ch
          ct₀ : 1 ≤ chain-ctrls ch₀
          ct₀ = subst (1 ≤_) (sym (chain-ctrls-++ br-ch lab-ch)) (one-≤ (chain-ctrls br-ch) _ (Data.Nat.s≤s Data.Nat.z≤n))
          CH : Σ (FlatSteps image 2 (Moved.fs₂ MV) (record (Moved.fs₂ MV) { fpc = suc pcB })) λ ch → 1 ≤ chain-ctrls ch
          CH = subst (λ y → Σ (FlatSteps image 2 y (record y { fpc = suc pcB })) λ ch → 1 ≤ chain-ctrls ch) (sym e₂) (ch₀ , ct₀)
          L = land (lB b) (aB b) frm bl e m st fsT {Arm.blk Ar} {Arm.wds Ar} (Arm.g Ar) BA (JS b (fpc fsT)) (Arm.lp Ar) MV 2 (proj₁ CH) (proj₂ CH)

      -- ★ an arm through its jump (`VCode.Emit.Jump.jump-tail`), from a pc after a prefix
      viaTail : ∀ b → tag-test (just x) ≡ just b → ∀ p nx′ → At image p (jumpTo ps nx′ (lB b) (aB b))
              → (lB b ≡ nx′ → FallAt p nx′ (jumpTo ps nx′ (lB b) (aB b)))
              → ∀ {M₁} → FlatSteps image M₁ fs (record fsT { fpc = p }) → Goal
      viaTail b q p nx′ at fl c₁ =
        fin b q c₁ (proj₁ (proj₂ (proj₂ T))) (proj₁ (proj₂ (proj₂ (proj₂ T)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T)))))
            (qL b p (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
        where
          Ar = armOf b
          T = jump-tail (lB b) (aB b) frm bl e m st (record fsT { fpc = p }) {Arm.blk Ar} {Arm.wds Ar} (Arm.g Ar) (Arm.BA Ar)
                (record { js = JS b p ; nx = nx′ ; at = at ; fall = fl }) (Arm.lp Ar) (Data.Nat.Properties.m≤n⇒m≤1+n (Arm.lb Ar))

      -- the branch not taken: on to the code after it
      untaken : ∀ {r} → tag-test (just x) ≡ r → polar z r ≡ just false → FlatSteps image 1 fsT (record fsT { fpc = a + length (T₀ ++ bi ∷ []) })
      untaken q pz = step-to _ (trans (exec-br q) (trans (cong (λ v → do-branch-test v ℓ image fsT) pz) (cong (λ p → record fsT { fpc = p }) pcN)))

      -- the branch taken: to its label's place
      taken : ∀ {r} p → tag-test (just x) ≡ r → polar z r ≡ just true → find-label image ℓ ≡ just p → FlatSteps image 1 fsT (record fsT { fpc = p })
      taken p q pz fl = step-to p (trans (exec-br q) (trans (cong (λ v → do-branch-test v ℓ image fsT) pz) (cong (λ y → do-jump y fsT) fl)))

    ----------------------------------------------------------------------
    -- ★ the code's tails, against the branch's code
    ----------------------------------------------------------------------

    module Code (code : AbstractTrace) (at : At image a code) (fall : FallAt a nx code) where
      tailAt : ∀ pre suf → code ≡ pre ++ suf → At image (a + length pre) suf
      tailAt pre suf ce = At-++ʳ image a pre suf (subst (At image a) ce at)
      tailFall : ∀ pre suf → code ≡ pre ++ suf → FallAt (a + length pre) nx suf
      tailFall pre suf ce lt = subst (λ P → fetch image P ≡ just (instr-ctrl (c-label (lab nx))))
                                     (sym (trans (endEq a pre suf) (cong (λ c′ → a + length c′) (sym ce)))) (fall lt)
      -- a tail that is a jump's: moves, then the jump to it (or none)
      tailJ : ∀ b pre → code ≡ pre ++ jumpTo ps nx (lB b) (aB b) → At image (a + length pre) (jumpTo ps nx (lB b) (aB b))
      tailJ b pre ce = tailAt pre _ ce
      fallJ : ∀ b pre → code ≡ pre ++ jumpTo ps nx (lB b) (aB b) → lB b ≡ nx → FallAt (a + length pre) nx (jumpTo ps nx (lB b) (aB b))
      fallJ b pre ce _ = tailFall pre _ ce

    -- ★ by the code's shape (D627: `brtC`), then the test's answer
    shape : ∀ J₀ J₁ → movesTo ps l₀ a₀ ≡ J₀ → movesTo ps l₁ a₁ ≡ J₁
          → At image a (proj₁ (brtC nx mL t l₀ l₁ J₀ J₁)) → FallAt a nx (proj₁ (brtC nx mL t l₀ l₁ J₀ J₁))
          → ∀ r → tag-test (just x) ≡ r → Goal
    shape [] [] e₀ e₁ at fl = s12 (l₀ ≡ᵇ nx) refl at fl
      where
        s12 : ∀ c → (l₀ ≡ᵇ nx) ≡ c
            → At image a (T₀ ++ (if c then br t false (lab l₁) ∷ [] else br t true (lab l₀) ∷ goto nx l₁))
            → FallAt a nx (T₀ ++ (if c then br t false (lab l₁) ∷ [] else br t true (lab l₀) ∷ goto nx l₁))
            → ∀ r → tag-test (just x) ≡ r → Goal
        -- the zero side falls into the next block; the other a branch to its block
        s12 true c at′ fl′ nothing q = AtBr.fault false (lab l₁) [] at′ q
        s12 true c at′ fl′ (just false) q = AtBr.direct false (lab l₁) [] at′ false q e₁
                                              (AtBr.taken false (lab l₁) [] at′ _ q refl (BlockAt.found (Arm.BA A₁)))
        s12 true c at′ fl′ (just true) q = AtBr.direct false (lab l₁) [] at′ true q e₀
                                             (subst (λ p → FlatSteps image 1 fsT (record fsT { fpc = p })) pn
                                                    (AtBr.untaken false (lab l₁) [] at′ q refl))
          where
            BA₀ = Arm.BA A₀
            le : l₀ ≡ nx
            le = ≡ᵇ⇒≡′ c
            bi = br t false (lab l₁)
            pn : a + length (T₀ ++ bi ∷ []) ≡ BlockAt.pcB BA₀
            pn = BlockAt.onlyB BA₀ _ (subst (λ L → fetch image (a + length (T₀ ++ bi ∷ [])) ≡ just (instr-ctrl (c-label (lab L)))) (sym le)
                                            (fl′ (subst (_< nb) le (BlockAt.ltB BA₀))))
        -- the zero side a branch to its block; the other its jump
        s12 false c at′ fl′ nothing q = AtBr.fault true (lab l₀) (goto nx l₁) at′ q
        s12 false c at′ fl′ (just true) q = AtBr.direct true (lab l₀) (goto nx l₁) at′ true q e₀
                                              (AtBr.taken true (lab l₀) (goto nx l₁) at′ _ q refl (BlockAt.found (Arm.BA A₀)))
        s12 false c at′ fl′ (just false) q =
          AtBr.viaTail true (lab l₀) (goto nx l₁) at′ false q _ nx (C.tailJ false pre ce) (C.fallJ false pre ce)
                       (FlatSteps-++ (AtBr.chT true (lab l₀) (goto nx l₁) at′) (AtBr.untaken true (lab l₀) (goto nx l₁) at′ q refl))
          where
            bi = br t true (lab l₀)
            module C = Code (T₀ ++ bi ∷ goto nx l₁) at′ fl′
            pre = T₀ ++ bi ∷ []
            ce : T₀ ++ bi ∷ goto nx l₁ ≡ pre ++ jumpTo ps nx l₁ a₁
            ce = trans (sym (Data.List.Properties.++-assoc T₀ (bi ∷ []) (goto nx l₁))) (cong (λ J → pre ++ (J ++ goto nx l₁)) (sym e₁))
    shape [] (j ∷ js) e₀ e₁ at fl nothing q = AtBr.fault true (lab l₀) ((j ∷ js) ++ goto nx l₁) at q
    shape [] (j ∷ js) e₀ e₁ at fl (just true) q =
      AtBr.direct true (lab l₀) ((j ∷ js) ++ goto nx l₁) at true q e₀
                  (AtBr.taken true (lab l₀) ((j ∷ js) ++ goto nx l₁) at _ q refl (BlockAt.found (Arm.BA A₀)))
    shape [] (j ∷ js) e₀ e₁ at fl (just false) q =
      AtBr.viaTail true (lab l₀) R at false q _ nx (C.tailJ false pre ce) (C.fallJ false pre ce)
                   (FlatSteps-++ (AtBr.chT true (lab l₀) R at) (AtBr.untaken true (lab l₀) R at q refl))
      where
        R = (j ∷ js) ++ goto nx l₁
        bi = br t true (lab l₀)
        module C = Code (T₀ ++ bi ∷ R) at fl
        pre = T₀ ++ bi ∷ []
        ce : T₀ ++ bi ∷ R ≡ pre ++ jumpTo ps nx l₁ a₁
        ce = trans (sym (Data.List.Properties.++-assoc T₀ (bi ∷ []) R)) (cong (λ J → pre ++ (J ++ goto nx l₁)) (sym e₁))
    shape (i ∷ is) [] e₀ e₁ at fl nothing q = AtBr.fault false (lab l₁) ((i ∷ is) ++ goto nx l₀) at q
    shape (i ∷ is) [] e₀ e₁ at fl (just false) q =
      AtBr.direct false (lab l₁) ((i ∷ is) ++ goto nx l₀) at false q e₁
                  (AtBr.taken false (lab l₁) ((i ∷ is) ++ goto nx l₀) at _ q refl (BlockAt.found (Arm.BA A₁)))
    shape (i ∷ is) [] e₀ e₁ at fl (just true) q =
      AtBr.viaTail false (lab l₁) R at true q _ nx (C.tailJ true pre ce) (C.fallJ true pre ce)
                   (FlatSteps-++ (AtBr.chT false (lab l₁) R at) (AtBr.untaken false (lab l₁) R at q refl))
      where
        R = (i ∷ is) ++ goto nx l₀
        bi = br t false (lab l₁)
        module C = Code (T₀ ++ bi ∷ R) at fl
        pre = T₀ ++ bi ∷ []
        ce : T₀ ++ bi ∷ R ≡ pre ++ jumpTo ps nx l₀ a₀
        ce = trans (sym (Data.List.Properties.++-assoc T₀ (bi ∷ []) R)) (cong (λ J → pre ++ (J ++ goto nx l₀)) (sym e₀))
    shape (i ∷ is) (j ∷ js) e₀ e₁ at fl nothing q = AtBr.fault true (lab mL) R at q
      where R = (j ∷ js) ++ instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab mL)) ∷ (i ∷ is) ++ goto nx l₀
    -- the one side through its jump past the stub
    shape (i ∷ is) (j ∷ js) e₀ e₁ at fl (just false) q =
      AtBr.viaTail true (lab mL) R at false q _ (suc l₁) atJ (λ e′ → ⊥-elim (Data.Nat.Properties.<-irrefl e′ (Data.Nat.Properties.n<1+n l₁)))
                   (FlatSteps-++ (AtBr.chT true (lab mL) R at) (AtBr.untaken true (lab mL) R at q refl))
      where
        jI = instr-ctrl (c-jmp (lab l₁))
        lI = instr-ctrl (c-label (lab mL))
        R′ = lI ∷ (i ∷ is) ++ goto nx l₀
        R = (j ∷ js) ++ jI ∷ R′
        bi = br t true (lab mL)
        pre = T₀ ++ bi ∷ []
        gj : goto (suc l₁) l₁ ≡ jI ∷ []
        gj = cong (λ c → if c then [] else jI ∷ []) (nsuc l₁)
        ce : T₀ ++ bi ∷ R ≡ pre ++ (jumpTo ps (suc l₁) l₁ a₁ ++ R′)
        ce = trans (sym (Data.List.Properties.++-assoc T₀ (bi ∷ []) R))
               (cong (pre ++_) (trans (sym (Data.List.Properties.++-assoc (j ∷ js) (jI ∷ []) R′))
                                      (cong (λ J → J ++ R′) (sym (trans (cong (λ J → J ++ goto (suc l₁) l₁) e₁) (cong ((j ∷ js) ++_) gj))))))
        atJ : At image (a + length pre) (jumpTo ps (suc l₁) l₁ a₁)
        atJ = At-++ˡ image (a + length pre) (jumpTo ps (suc l₁) l₁ a₁) R′ (Code.tailAt (T₀ ++ bi ∷ R) at fl pre _ ce)
    -- the zero side: to the stub, past its label, through its jump
    shape (i ∷ is) (j ∷ js) e₀ e₁ at fl (just true) q =
      AtBr.viaTail true (lab mL) R at true q _ nx (C.tailJ true pre₂ ce₂) (C.fallJ true pre₂ ce₂)
                   (FlatSteps-++ (AtBr.chT true (lab mL) R at) (FlatSteps-++ br-ch lab-ch))
      where
        jI = instr-ctrl (c-jmp (lab l₁))
        lI = instr-ctrl (c-label (lab mL))
        S₀ = (i ∷ is) ++ goto nx l₀
        R = (j ∷ js) ++ jI ∷ lI ∷ S₀
        bi = br t true (lab mL)
        module C = Code (T₀ ++ bi ∷ R) at fl
        pre₁ = T₀ ++ bi ∷ ((j ∷ js) ++ jI ∷ [])
        pre₂ = pre₁ ++ lI ∷ []
        posL = a + length pre₁
        ce₁ : T₀ ++ bi ∷ R ≡ pre₁ ++ lI ∷ S₀
        ce₁ = sym (trans (Data.List.Properties.++-assoc T₀ (bi ∷ ((j ∷ js) ++ jI ∷ [])) (lI ∷ S₀))
                         (cong (λ Y → T₀ ++ bi ∷ Y) (Data.List.Properties.++-assoc (j ∷ js) (jI ∷ []) (lI ∷ S₀))))
        ce₂ : T₀ ++ bi ∷ R ≡ pre₂ ++ jumpTo ps nx l₀ a₀
        ce₂ = trans ce₁ (trans (cong (λ J → pre₁ ++ lI ∷ (J ++ goto nx l₀)) (sym e₀))
                               (sym (Data.List.Properties.++-assoc pre₁ (lI ∷ []) (movesTo ps l₀ a₀ ++ goto nx l₀))))
        fetchL : fetch image posL ≡ just lI
        fetchL = subst (λ p → fetch image p ≡ just lI) (Data.Nat.Properties.+-identityʳ posL) (C.tailAt pre₁ (lI ∷ S₀) ce₁ 0 lI refl)
        br-ch : FlatSteps image 1 fsT (record fsT { fpc = posL })
        br-ch = AtBr.taken true (lab mL) R at posL q refl (flU posL fetchL)
        pL : suc posL ≡ a + length pre₂
        pL = trans (Data.Nat.Properties.+-comm 1 posL) (endEq a pre₁ (lI ∷ []))
        lab-ch : FlatSteps image 1 (record fsT { fpc = posL }) (record fsT { fpc = a + length pre₂ })
        lab-ch = subst (λ p → FlatSteps image 1 (record fsT { fpc = posL }) (record fsT { fpc = p })) pL ((hT , fetchL) ∷ [])

  joint-brt : ∀ t l₀ a₀ l₁ a₁ frm bl e m st fs (Rn : Run (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
            → (∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.lab Rn)))) → find-label image (lab (Run.lab Rn)) ≡ just p)
            → Arm bl e l₀ a₀ → Arm bl e l₁ a₁ → ∀ {Q} → Kept Q → Q fs → 0 < B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Ends (stepS VP (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)) fs′ × 1 ≤ chain-ctrls ch × Q fs′
  joint-brt t l₀ a₀ l₁ a₁ frm bl e m st fs Rn flU A₀ A₁ {Q} KQ q₀ bp =
    BrtAt.shape t l₀ a₀ l₁ a₁ frm bl e m st fs Rn flU A₀ A₁ KQ q₀ bp _ _ refl refl (Run.at Rn) (Run.fall Rn) _ refl

  ----------------------------------------------------------------------
  -- ★★★ (D567) `leave` IN THE JOINT: both machines halt, having left
  ----------------------------------------------------------------------

  joint-leave : ∀ frm bl e m st fs → Run (vstate frm bl leave e m st) fs
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Ends (stepS VP (vstate frm bl leave e m st)) fs′ × 1 ≤ chain-ctrls ch
  joint-leave frm bl e m st fs Rn =
    1 , fs′ , ((Run.runs Rn , fetch-lv) ∷ []) , inj₂ (subst (λ σ₀ → Stop (VState.vmem σ₀) fs′) (sym v-eq) stp) , Data.Nat.s≤s Data.Nat.z≤n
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
