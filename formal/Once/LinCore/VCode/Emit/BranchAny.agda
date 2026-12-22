{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.BranchAny: plan 0.159, a branch over any test, in the joint.
--
-- A straight prefix (the test's loads), the flat machine's register branch
-- `c-branch-reg cd` on its answer, then an arm (D627: its moves, its jump or
-- none) — `VCode.Compile.Emit.brtK`. `BrK` takes the facts after the prefix
-- (the relation, the arms' names, the test's answer) and the VCode steps' end
-- (the arm the answer picks, or a fault where it has none). Its instances:
-- the tag branch (`VCode.Emit.Branch`, D627/D629) and the compare and branch
-- (`cmpM`). Split from `Branch` for the module time cap.
------------------------------------------------------------------------
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tail)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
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

module Once.LinCore.VCode.Emit.BranchAny (fmt : TargetNum) {FS : FrameSemantics} where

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
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB; NoPtrStore)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; st-load; Straight)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; NS; HeapNS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump; do-branch-test; tag-test;
                             flat-step-straight; flat-fault; reg-test; polar; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

module JointBrK (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets; use; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends; FallAt; Defined; SlotsOK; slots-al)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (JumpAt; JumpSt; jump-tail; jump-eq; LS; LK; Moved; module Moved; moves; land; seq-notB)
  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image Bl using (BlockAt)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; movesL; pmSeq; pmOK; ls)
  open InFun owner B fb col us using (toBuf; fromBuf; differ; jumpTo; codeC; lab; gp; sl; movesTo; bufMoves; pairsA; pairsL; testC; br; inReg; goto; brtK)
  private
    module PM = PMove ldConst k ro B
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (BufW; module BufW; toBuf-core)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; lea-eqF; toBuf-all; fromBuf-all)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB; toBuf-nps)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB; fromBuf-nps)
  open Differ ldConst k ro B owner fb col us using (differ-len)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)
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
  -- that keeps the frame and writes only the current frame below slot `B` and the function's registers, a pc's move,
  -- a fault
  record Kept (Q : FlatState → Set) : Set₁ where
    field
      k-run : ∀ t fs₀ → All Keeps t → All Free t → All (FreeB B) t → All NoPtrStore t → All Bl t → Q fs₀ → Q (runS t fs₀)
      k-pc  : ∀ fs₀ n → Q fs₀ → Q (record fs₀ { fpc = n })
      k-flt : ∀ fs₀ → Q fs₀ → Q (flat-fault fs₀)

  -- ★ a jump's moves keep it: the checked sequence (its targets the parameters' places, the breaker), or the buffer
  moves-kept : ∀ {Q} → Kept Q → 0 < B → ∀ l as fs₀ → length as ≤ B → All Bl (movesTo ps l as) → Q fs₀ → Q (runS (movesTo ps l as) fs₀)
  moves-kept {Q} KQ bp l as fs₀ lb bl₀ q₀ = go (pmOK (pairsA as (ps l)) qq) refl bl₀
    where
      qq = pmSeq (pairsL as (ps l))
      as′ = proj₁ (differ as (ps l))
      ps′ = proj₂ (differ as (ps l))
      go : ∀ c → pmOK (pairsA as (ps l)) qq ≡ c → All Bl (if c then movesL qq else bufMoves as (ps l)) → Q (runS (if c then movesL qq else bufMoves as (ps l)) fs₀)
      go true ok bl = Kept.k-run KQ (movesL qq) fs₀ (PM.movesL-all kp-load kp-store qq)
                     (PM.movesL-to (λ _ → ⊤) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) qq (PM.allT⊤ qq))
                     (PM.movesL-to (λ d → d ≢ ls B) (λ _ _ _ _ → tt) (λ _ j ne _ _ e′ → ne (cong ls e′)) qq (seq-notB bp l as qq ok))
                     (PM.movesL-to (λ _ → ⊤) (λ _ _ → tt) (λ _ _ _ → tt) qq (PM.allT⊤ qq)) bl q₀
      go false _ bl = Kept.k-run KQ (bufMoves as (ps l)) fs₀ (++⁺ (toBuf-all LK 0 as′) (fromBuf-all LK 0 ps′))
                     (++⁺ (toBuf-free 0 as′) (fromBuf-free 0 ps′))
                     (++⁺ (toBuf-freeB 0 as′ (Data.Nat.Properties.≤-trans (differ-len as (ps l)) lb)) (fromBuf-freeB 0 ps′))
                     (++⁺ (toBuf-nps 0 as′) (fromBuf-nps 0 ps′)) bl q₀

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

  -- the arm a test's answer picks, and the state there
  armOfB : ∀ {bl e l₀ a₀ l₁ a₁} → Arm bl e l₀ a₀ → Arm bl e l₁ a₁ → ∀ b → Arm bl e (if b then l₀ else l₁) (if b then a₀ else a₁)
  armOfB A₀ A₁ true  = A₀
  armOfB A₀ A₁ false = A₁

  tgtOf : ∀ {bl e l₀ a₀ l₁ a₁} → ℕ → List Susp → Mem → Arm bl e l₀ a₀ → Arm bl e l₁ a₁ → Bool → VState
  tgtOf {bl} {e} frm st m A₀ A₁ b =
    vstate frm bl (VBlock.body (Arm.blk (armOfB A₀ A₁ b))) (sets e (VBlock.params (Arm.blk (armOfB A₀ A₁ b))) (Arm.wds (armOfB A₀ A₁ b))) m st

  ----------------------------------------------------------------------
  -- ★ (plan 0.159) A BRANCH OVER ANY TEST: a straight prefix `pre`, then the register branch `bj` on its
  -- answer `tv` (the tag's, D627; a compare's, `cmpM`), then an arm. What it asks: the facts after the
  -- prefix (the relation, the arms' names, the test's answer) and that the VCode steps of the segment end
  -- at the arm the answer picks (`vJ`), or fault where it has none (`vF`)
  ----------------------------------------------------------------------

  -- what holds of a branch's code holds of its test's and of its sides' moves
  brt-all : ∀ {P : AbstractInstr → Set} nx m pre bj l₀ l₁ J₀ J₁ → All P (proj₁ (brtK nx m pre bj l₀ l₁ J₀ J₁)) → All P pre × All P J₀ × All P J₁
  brt-all nx m pre bj l₀ l₁ []       []       b = ++⁻ˡ pre b , [] , []
  brt-all nx m pre bj l₀ l₁ []       (j ∷ js) b = ++⁻ˡ pre b , [] , ++⁻ˡ (j ∷ js) (tail (++⁻ʳ pre b))
  brt-all nx m pre bj l₀ l₁ (i ∷ is) []       b = ++⁻ˡ pre b , ++⁻ˡ (i ∷ is) (tail (++⁻ʳ pre b)) , []
  brt-all nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) b =
    let c = tail (++⁻ʳ pre b) in ++⁻ˡ pre b , ++⁻ˡ (i ∷ is) (tail (tail (++⁻ʳ (j ∷ js) c))) , ++⁻ˡ (j ∷ js) c

  record BrIn (Q : FlatState → Set) : Set₁ where
    constructor brIn
    field
      T₀ : AbstractTrace
      cd : Cond
      tv : Maybe Bool
      l₀ : ℕ
      a₀ : List ℕ
      l₁ : ℕ
      a₁ : List ℕ
      frm : ℕ
      bl : List (VBlock ℕ)
      e : Env
      m : Mem
      st : List Susp
      fs : FlatState
      σ′ : VState
      nx mL : ℕ
      D : List ℕ
      jd₀ : jumpD D l₀ a₀ ≡ true
      jd₁ : jumpD D l₁ a₁ ≡ true
      dfn : Defined e D
      ns  : ∀ n w → e n ≡ just w → NS w
      hns : HeapNS (Mem.loc m)
      slt : SlotsOK fs
      pS  : All Straight T₀
      pK  : All Keeps T₀
      pF  : All Free T₀
      pB  : All (FreeB B) T₀
      pN  : All NoPtrStore T₀
      bl₀ : All Bl (proj₁ (brtK nx mL T₀ (λ z ℓ → instr-ctrl (c-branch-reg cd z ℓ)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)))
      rl  : MemRel B m (runS T₀ fs)
      hT  : LocState.halted (floc (runS T₀ fs)) ≡ false
      al  : falloc (runS T₀ fs) ≡ falloc fs
      A₀  : Arm bl e l₀ a₀
      A₁  : Arm bl e l₁ a₁
      nms : ∀ b → NamesAt e (runS T₀ fs) (jlive (if b then l₀ else l₁) (if b then a₀ else a₁))
      tst : ∀ z ℓ → flat-exec-instr (instr-ctrl (c-branch-reg cd z ℓ)) image (runS T₀ fs) ≡ do-branch-test (polar z tv) ℓ image (runS T₀ fs)
      vJ  : ∀ b → tv ≡ just b → σ′ ≡ tgtOf frm st m A₀ A₁ b
      vF  : tv ≡ nothing → VState.vmem σ′ ≡ faultM m
      flU : ∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab mL))) → find-label image (lab mL) ≡ just p
      KQ  : Kept Q
      q₀  : Q fs
      bp  : 0 < B

  module BrK {Q : FlatState → Set} (I : BrIn Q) where
    open BrIn I
    a = fpc fs
    bj : Bool → LabelId → AbstractInstr
    bj z ℓ = instr-ctrl (c-branch-reg cd z ℓ)
    fsT = runS T₀ fs
    Goal = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends σ′ fs′ × 1 ≤ chain-ctrls ch × Q fs′

    -- the arms, by the test's answer
    lB : Bool → ℕ
    lB b = if b then l₀ else l₁
    aB : Bool → List ℕ
    aB b = if b then a₀ else a₁
    armOf : ∀ b → Arm bl e (lB b) (aB b)
    armOf = armOfB A₀ A₁
    jdB : ∀ b → jumpD D (lB b) (aB b) ≡ true
    jdB true  = jd₀
    jdB false = jd₁
    Tgt : Bool → VState
    Tgt = tgtOf frm st m A₀ A₁

    -- ★ the flat machine at the branch, its pc moved: the arm's state
    JS : ∀ b p → JumpSt e m (record fsT { fpc = p }) (lB b) (aB b)
    JS b p = record
      { rel = rel-pc rl p ; runs = hT ; slots = slots-al al slt
      ; names = nms b ; D = D ; jd = jdB b ; dfn = dfn ; ns = ns ; hns = hns }

    -- ★ (D580) kept to the branch, then through an arm's moves
    parts = brt-all nx mL T₀ bj l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) bl₀
    mvB : ∀ b → All Bl (movesTo ps (lB b) (aB b))
    mvB true  = proj₁ (proj₂ parts)
    mvB false = proj₂ (proj₂ parts)
    qT : Q fsT
    qT = Kept.k-run KQ T₀ fs pK pF pB pN (proj₁ parts) q₀
    qL : ∀ b p {pc′ fs′} → fs′ ≡ record (runS (movesTo ps (lB b) (aB b)) (record fsT { fpc = p })) { fpc = pc′ } → Q fs′
    qL b p {pc′} e′ = subst Q (sym e′) (Kept.k-pc KQ _ pc′ (moves-kept KQ bp (lB b) (aB b) (record fsT { fpc = p }) (Arm.lb (armOf b)) (mvB b) (Kept.k-pc KQ fsT p qT)))

    -- ★ an arm: the prefix to its state, then the arm
    fin : ∀ b → tv ≡ just b → ∀ {M₁ M₂ fsA fs′} (c₁ : FlatSteps image M₁ fs fsA) (c₂ : FlatSteps image M₂ fsA fs′)
        → Run (Tgt b) fs′ → 1 ≤ chain-ctrls c₂ → Q fs′ → Goal
    fin b q {M₁} {M₂} {fsA} {fs′} c₁ c₂ R ct qq =
      M₁ + M₂ , fs′ , FlatSteps-++ c₁ c₂ , inj₁ (subst (λ σ₀ → Run σ₀ fs′) (sym (vJ b q)) R)
      , subst (1 ≤_) (sym (chain-ctrls-++ c₁ c₂)) (one-≤ (chain-ctrls c₁) _ ct) , qq

    ----------------------------------------------------------------------
    -- ★ at a code `T₀ ++ bj z ℓ ∷ rest`
    ----------------------------------------------------------------------

    module AtBr (z : Bool) (ℓ : LabelId) (rest : AbstractTrace) (at₀ : At image a (T₀ ++ bj z ℓ ∷ rest)) where
      bi = bj z ℓ
      FT : Flat fs fsT (length T₀)
      FT = straight-flat T₀ fs (λ _ → At-++ˡ image a T₀ (bi ∷ rest) at₀) pS pK
      chT = Flat.e-chain FT
      pcT : fpc fsT ≡ a + length T₀
      pcT = Flat.e-pc FT hT
      fetch-br : fetch image (fpc fsT) ≡ just bi
      fetch-br = subst (λ p → fetch image p ≡ just bi) (trans (Data.Nat.Properties.+-identityʳ _) (sym pcT))
                       (At-++ʳ image a T₀ (bi ∷ rest) at₀ 0 bi refl)
      exec-br : ∀ {r} → tv ≡ r → flat-exec-instr bi image fsT ≡ do-branch-test (polar z r) ℓ image fsT
      exec-br q = trans (tst z ℓ) (cong (λ v → do-branch-test (polar z v) ℓ image fsT) q)
      -- past the branch, not taken: the code after it
      pcN : suc (fpc fsT) ≡ a + length (T₀ ++ bi ∷ [])
      pcN = trans (cong suc pcT) (trans (Data.Nat.Properties.+-comm 1 (a + length T₀)) (endEq a T₀ (bi ∷ [])))
      -- a step onto a pc
      step-to : ∀ p → flat-exec-instr bi image fsT ≡ record fsT { fpc = p } → FlatSteps image 1 fsT (record fsT { fpc = p })
      step-to p af = (hT , fetch-br) ∷ subst (λ y → FlatSteps image 0 y (record fsT { fpc = p })) (sym af) []
      -- ★ the fault: no tag
      fault : tv ≡ nothing → Goal
      fault q =
        Flat.e-M FT + 1 , flat-fault fsT , FlatSteps-++ chT ch-br
        , inj₂ (subst (λ m₀ → Stop m₀ (flat-fault fsT)) (sym (vF q)) stp) , ctl , Kept.k-flt KQ fsT qT
        where
          af : flat-exec-instr bi image fsT ≡ flat-fault fsT
          af = trans (exec-br q) (cong (λ v → do-branch-test v ℓ image fsT) (polar-no z))
          ch-br : FlatSteps image 1 fsT (flat-fault fsT)
          ch-br = (hT , fetch-br) ∷ subst (λ y → FlatSteps image 0 y (flat-fault fsT)) (sym af) []
          R₂ = rl
          stp : Stop (faultM m) (flat-fault fsT)
          stp = record { v-halted = refl ; f-halted = refl
                       ; end-eq = cong (λ l′ → l′ , true) (MemRel.lft-eq R₂) ; log-eq = MemRel.log-eq R₂ }
          ctl : 1 ≤ chain-ctrls (FlatSteps-++ chT ch-br)
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ chT ch-br)) (one-≤ (chain-ctrls chT) _ (Data.Nat.s≤s Data.Nat.z≤n))

      -- ★ an arm with no moves: the branch onto its block's label (`pcB`), then past it
      direct : ∀ b → tv ≡ just b → movesTo ps (lB b) (aB b) ≡ []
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
                     (Data.Nat.Properties.m≤n⇒m≤1+n (Arm.lb Ar)) (subst (At image (fpc fsT)) (sym tn) at-nil) (subst (All Bl) (sym tn) [])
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
      viaTail : ∀ b → tv ≡ just b → ∀ p nx′ → At image p (jumpTo ps nx′ (lB b) (aB b)) → All Bl (jumpTo ps nx′ (lB b) (aB b))
              → (lB b ≡ nx′ → FallAt p nx′ (jumpTo ps nx′ (lB b) (aB b)))
              → ∀ {M₁} → FlatSteps image M₁ fs (record fsT { fpc = p }) → Goal
      viaTail b q p nx′ at bl′ fl c₁ =
        fin b q c₁ (proj₁ (proj₂ (proj₂ T))) (proj₁ (proj₂ (proj₂ (proj₂ T)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T)))))
            (qL b p (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
        where
          Ar = armOf b
          T = jump-tail (lB b) (aB b) frm bl e m st (record fsT { fpc = p }) {Arm.blk Ar} {Arm.wds Ar} (Arm.g Ar) (Arm.BA Ar)
                (record { js = JS b p ; nx = nx′ ; at = at ; fall = fl ; bel = bl′ }) (Arm.lp Ar) (Data.Nat.Properties.m≤n⇒m≤1+n (Arm.lb Ar))

      -- the branch not taken: on to the code after it
      untaken : ∀ {r} → tv ≡ r → polar z r ≡ just false → FlatSteps image 1 fsT (record fsT { fpc = a + length (T₀ ++ bi ∷ []) })
      untaken q pz = step-to _ (trans (exec-br q) (trans (cong (λ v → do-branch-test v ℓ image fsT) pz) (cong (λ p → record fsT { fpc = p }) pcN)))

      -- the branch taken: to its label's place
      taken : ∀ {r} p → tv ≡ r → polar z r ≡ just true → find-label image ℓ ≡ just p → FlatSteps image 1 fsT (record fsT { fpc = p })
      taken p q pz fl = step-to p (trans (exec-br q) (trans (cong (λ v → do-branch-test v ℓ image fsT) pz) (cong (λ y → do-jump y fsT) fl)))

    ----------------------------------------------------------------------
    -- ★ the code's tails, against the branch's code
    ----------------------------------------------------------------------

    module Code (code : AbstractTrace) (at : At image a code) (bl : All Bl code) (fall : FallAt a nx code) where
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
      belJ : ∀ b pre → code ≡ pre ++ jumpTo ps nx (lB b) (aB b) → All Bl (jumpTo ps nx (lB b) (aB b))
      belJ b pre ce = ++⁻ʳ pre (subst (All Bl) ce bl)

    -- ★ the branch not taken: on through this side's moves and its jump
    onward : ∀ z ℓ b J → movesTo ps (lB b) (aB b) ≡ J → tv ≡ just b → polar z (just b) ≡ just false
           → At image a (T₀ ++ bj z ℓ ∷ J ++ goto nx (lB b)) → All Bl (T₀ ++ bj z ℓ ∷ J ++ goto nx (lB b))
           → FallAt a nx (T₀ ++ bj z ℓ ∷ J ++ goto nx (lB b)) → Goal
    onward z ℓ b J eJ q pz at bl fl =
      AtBr.viaTail z ℓ R at b q _ nx (C.tailJ b pre ce) (C.belJ b pre ce) (C.fallJ b pre ce) (FlatSteps-++ (AtBr.chT z ℓ R at) (AtBr.untaken z ℓ R at q pz))
      where
        R = J ++ goto nx (lB b)
        pre = T₀ ++ bj z ℓ ∷ []
        module C = Code (T₀ ++ bj z ℓ ∷ R) at bl fl
        ce : T₀ ++ bj z ℓ ∷ R ≡ pre ++ jumpTo ps nx (lB b) (aB b)
        ce = trans (sym (Data.List.Properties.++-assoc T₀ (bj z ℓ ∷ []) R)) (cong (λ X → pre ++ (X ++ goto nx (lB b))) (sym eJ))

    -- ★ both sides with moves: the zero side's through the stub past the other's
    jI lI : AbstractInstr
    jI = instr-ctrl (c-jmp (lab l₁))
    lI = instr-ctrl (c-label (lab mL))

    stubR : AbstractTrace → AbstractTrace → AbstractTrace
    stubR J₀ J₁ = J₁ ++ jI ∷ lI ∷ J₀ ++ goto nx l₀

    -- the other side, through its jump past the stub
    past : ∀ J₀ J₁ → movesTo ps l₁ a₁ ≡ J₁ → tv ≡ just false → At image a (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁)
         → All Bl (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁) → Goal
    past J₀ J₁ e₁ q at bl =
      AtBr.viaTail true (lab mL) (stubR J₀ J₁) at false q _ (suc l₁) atJ blJ (λ e′ → ⊥-elim (Data.Nat.Properties.<-irrefl e′ (Data.Nat.Properties.n<1+n l₁)))
                   (FlatSteps-++ (AtBr.chT true (lab mL) (stubR J₀ J₁) at) (AtBr.untaken true (lab mL) (stubR J₀ J₁) at q refl))
      where
        R′ = lI ∷ J₀ ++ goto nx l₀
        pre = T₀ ++ bj true (lab mL) ∷ []
        gj : goto (suc l₁) l₁ ≡ jI ∷ []
        gj = cong (λ c → if c then [] else jI ∷ []) (nsuc l₁)
        ce : T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁ ≡ pre ++ (jumpTo ps (suc l₁) l₁ a₁ ++ R′)
        ce = trans (sym (Data.List.Properties.++-assoc T₀ (bj true (lab mL) ∷ []) (stubR J₀ J₁)))
               (cong (pre ++_) (trans (sym (Data.List.Properties.++-assoc J₁ (jI ∷ []) R′))
                                      (cong (_++ R′) (sym (cong₂ _++_ e₁ gj)))))
        blJ : All Bl (jumpTo ps (suc l₁) l₁ a₁)
        blJ = ++⁻ˡ (jumpTo ps (suc l₁) l₁ a₁) (++⁻ʳ pre (subst (All Bl) ce bl))
        atJ : At image (a + length pre) (jumpTo ps (suc l₁) l₁ a₁)
        atJ = At-++ˡ image (a + length pre) (jumpTo ps (suc l₁) l₁ a₁) R′
                (At-++ʳ image a pre (jumpTo ps (suc l₁) l₁ a₁ ++ R′) (subst (At image a) ce at))

    -- the zero side: to the stub, past its label, through its jump
    stub : ∀ J₀ J₁ → movesTo ps l₀ a₀ ≡ J₀ → tv ≡ just true → At image a (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁)
         → All Bl (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁) → FallAt a nx (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁) → Goal
    stub J₀ J₁ e₀ q at bl fl =
      AtBr.viaTail true (lab mL) (stubR J₀ J₁) at true q _ nx (C.tailJ true pre₂ ce₂) (C.belJ true pre₂ ce₂) (C.fallJ true pre₂ ce₂)
                   (FlatSteps-++ (AtBr.chT true (lab mL) (stubR J₀ J₁) at) (FlatSteps-++ br-ch lab-ch))
      where
        S₀ = J₀ ++ goto nx l₀
        module C = Code (T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁) at bl fl
        pre₁ = T₀ ++ bj true (lab mL) ∷ (J₁ ++ jI ∷ [])
        pre₂ = pre₁ ++ lI ∷ []
        posL = a + length pre₁
        ce₁ : T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁ ≡ pre₁ ++ lI ∷ S₀
        ce₁ = sym (trans (Data.List.Properties.++-assoc T₀ (bj true (lab mL) ∷ (J₁ ++ jI ∷ [])) (lI ∷ S₀))
                         (cong (λ Y → T₀ ++ bj true (lab mL) ∷ Y) (Data.List.Properties.++-assoc J₁ (jI ∷ []) (lI ∷ S₀))))
        ce₂ : T₀ ++ bj true (lab mL) ∷ stubR J₀ J₁ ≡ pre₂ ++ jumpTo ps nx l₀ a₀
        ce₂ = trans ce₁ (trans (cong (λ J → pre₁ ++ lI ∷ (J ++ goto nx l₀)) (sym e₀))
                               (sym (Data.List.Properties.++-assoc pre₁ (lI ∷ []) (movesTo ps l₀ a₀ ++ goto nx l₀))))
        fetchL : fetch image posL ≡ just lI
        fetchL = subst (λ p → fetch image p ≡ just lI) (Data.Nat.Properties.+-identityʳ posL) (C.tailAt pre₁ (lI ∷ S₀) ce₁ 0 lI refl)
        br-ch : FlatSteps image 1 fsT (record fsT { fpc = posL })
        br-ch = AtBr.taken true (lab mL) (stubR J₀ J₁) at posL q refl (flU posL fetchL)
        pL : suc posL ≡ a + length pre₂
        pL = trans (Data.Nat.Properties.+-comm 1 posL) (endEq a pre₁ (lI ∷ []))
        lab-ch : FlatSteps image 1 (record fsT { fpc = posL }) (record fsT { fpc = a + length pre₂ })
        lab-ch = subst (λ p → FlatSteps image 1 (record fsT { fpc = posL }) (record fsT { fpc = p })) pL ((hT , fetchL) ∷ [])

    -- ★ by the code's shape (D627: `brtC`), then the test's answer
    shape : ∀ J₀ J₁ → movesTo ps l₀ a₀ ≡ J₀ → movesTo ps l₁ a₁ ≡ J₁
          → At image a (proj₁ (brtK nx mL T₀ bj l₀ l₁ J₀ J₁)) → All Bl (proj₁ (brtK nx mL T₀ bj l₀ l₁ J₀ J₁))
          → FallAt a nx (proj₁ (brtK nx mL T₀ bj l₀ l₁ J₀ J₁))
          → ∀ r → tv ≡ r → Goal
    shape [] [] e₀ e₁ at bl fl = s12 (l₀ ≡ᵇ nx) refl at bl fl
      where
        s12 : ∀ c → (l₀ ≡ᵇ nx) ≡ c
            → At image a (T₀ ++ (if c then bj false (lab l₁) ∷ [] else bj true (lab l₀) ∷ goto nx l₁))
            → All Bl (T₀ ++ (if c then bj false (lab l₁) ∷ [] else bj true (lab l₀) ∷ goto nx l₁))
            → FallAt a nx (T₀ ++ (if c then bj false (lab l₁) ∷ [] else bj true (lab l₀) ∷ goto nx l₁))
            → ∀ r → tv ≡ r → Goal
        -- the zero side falls into the next block; the other a branch to its block
        s12 true c at′ bl′ fl′ nothing q = AtBr.fault false (lab l₁) [] at′ q
        s12 true c at′ bl′ fl′ (just false) q = AtBr.direct false (lab l₁) [] at′ false q e₁
                                              (AtBr.taken false (lab l₁) [] at′ _ q refl (BlockAt.found (Arm.BA A₁)))
        s12 true c at′ bl′ fl′ (just true) q = AtBr.direct false (lab l₁) [] at′ true q e₀
                                             (subst (λ p → FlatSteps image 1 fsT (record fsT { fpc = p })) pn
                                                    (AtBr.untaken false (lab l₁) [] at′ q refl))
          where
            BA₀ = Arm.BA A₀
            le : l₀ ≡ nx
            le = ≡ᵇ⇒≡′ c
            bi = bj false (lab l₁)
            pn : a + length (T₀ ++ bi ∷ []) ≡ BlockAt.pcB BA₀
            pn = BlockAt.onlyB BA₀ _ (subst (λ L → fetch image (a + length (T₀ ++ bi ∷ [])) ≡ just (instr-ctrl (c-label (lab L)))) (sym le)
                                            (fl′ (subst (_< nb) le (BlockAt.ltB BA₀))))
        -- the zero side a branch to its block; the other its jump
        s12 false c at′ bl′ fl′ nothing q = AtBr.fault true (lab l₀) (goto nx l₁) at′ q
        s12 false c at′ bl′ fl′ (just true) q = AtBr.direct true (lab l₀) (goto nx l₁) at′ true q e₀
                                              (AtBr.taken true (lab l₀) (goto nx l₁) at′ _ q refl (BlockAt.found (Arm.BA A₀)))
        s12 false c at′ bl′ fl′ (just false) q = onward true (lab l₀) false [] e₁ q refl at′ bl′ fl′
    shape [] (j ∷ js) e₀ e₁ at bl fl nothing q = AtBr.fault true (lab l₀) ((j ∷ js) ++ goto nx l₁) at q
    shape [] (j ∷ js) e₀ e₁ at bl fl (just true) q =
      AtBr.direct true (lab l₀) ((j ∷ js) ++ goto nx l₁) at true q e₀
                  (AtBr.taken true (lab l₀) ((j ∷ js) ++ goto nx l₁) at _ q refl (BlockAt.found (Arm.BA A₀)))
    shape [] (j ∷ js) e₀ e₁ at bl fl (just false) q = onward true (lab l₀) false (j ∷ js) e₁ q refl at bl fl
    shape (i ∷ is) [] e₀ e₁ at bl fl nothing q = AtBr.fault false (lab l₁) ((i ∷ is) ++ goto nx l₀) at q
    shape (i ∷ is) [] e₀ e₁ at bl fl (just false) q =
      AtBr.direct false (lab l₁) ((i ∷ is) ++ goto nx l₀) at false q e₁
                  (AtBr.taken false (lab l₁) ((i ∷ is) ++ goto nx l₀) at _ q refl (BlockAt.found (Arm.BA A₁)))
    shape (i ∷ is) [] e₀ e₁ at bl fl (just true) q = onward false (lab l₁) true (i ∷ is) e₀ q refl at bl fl
    shape (i ∷ is) (j ∷ js) e₀ e₁ at bl fl nothing q = AtBr.fault true (lab mL) (stubR (i ∷ is) (j ∷ js)) at q
    shape (i ∷ is) (j ∷ js) e₀ e₁ at bl fl (just false) q = past (i ∷ is) (j ∷ js) e₁ q at bl
    shape (i ∷ is) (j ∷ js) e₀ e₁ at bl fl (just true) q = stub (i ∷ is) (j ∷ js) e₀ q at bl fl
