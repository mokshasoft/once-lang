-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Relation (was `VRel`, T4b) — plan 0.159 R2b (D612): ★ THE RELATION BETWEEN THE
-- IMAGE AND THE VCODE MACHINE (VLower's simulation's `R`; the slot path's
-- `Relate.Related`, one layer up).
--
--   * names (`EnvN`/`StkN`/`CfgN`): each environment entry's and operand's
--     names hold its value's words (`VCode.Sim.Words.VV`, over the machine's heap);
--   * roots: main and each key's block, with their final builder states;
--   * points (`VPnt`): a lowered point of a root (`VCode.Lowering.PointLowering.VLow`), a loop's
--     dispatch after a round (the image at `case k (loop {cnt = cnt} b ⨾ k)`, the
--     machine at the round's end `brt`), or `halted`;
--   * the continuation and the return stack (`KR`): main's `leave` at `[]ʳ`;
--     a round's dispatch at the loop's `∷ⁱ` frame, the loop's own
--     continuation below; a block's `ret` at a call's `frm`, the caller
--     suspended at its next point (its blocks, its frame, its names holding
--     the frame's configuration, the results' names).
--
-- Trampolines (a cell's code word calls a `tfun`, which calls the block:
-- two VCode frames for the image's one) are the next form (D612, open).
--
-- `moved` (D728) moves a relation back along a machine equation as a bound
-- variable, so it stays a stuck name: with it `VCode.Sim.Step.LoopDispatch`'s
-- `land-disp₁` went 69 s → 3 s (found by probe bisection), `land-disp₂` likewise.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Bool.Base using (false)
import Data.Bool.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; subst₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Memory.HeapAddress using (HeapLocation)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
import Data.Bool

module Once.LinCore.VCode.Sim.Relation
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; _⊕t_)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; Slots; Cfg)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz; Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VCode; leave; ret; jmp; vblock; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (idx)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Names
open import Once.LinCore.VCode.Compile.While fmt bw using (uniqN)
module VNames = Once.LinCore.VCode.Sim.Names fmt ans bw

module R {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-in; start-in)
  open ProgramV ds f (univ ds f) refl using (mainV)
  open Lowering U ncty
  open In U using (CIn)
  open G U ncty using (KG)
  open At U ncty using (VLow; vlow; module VLow; codeOf; exitK; exitK-g; bodyEv)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm; dispM; IsK; IsT)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; Rd)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; Susp; module Susp; susp)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem)


  ----------------------------------------------------------------------
  -- 1. ★ NAMES: each entry's and operand's names hold its value's words
  ----------------------------------------------------------------------

  -- a value at names (`VCode.Sim.Names.V.ValN`)
  open VNames.V {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; BelowN)


  ----------------------------------------------------------------------
  -- 2. ROOTS: main and each key's block, with their final builder states
  ----------------------------------------------------------------------

  -- main's way out; a block's return of its result
  mainK : Kont (One ∷ [] ∣ One ∷ [])
  mainK _ σ = leave , σ

  retK : ∀ {Es B S} → Kont (Es ∣ B ∷ S)
  retK nT σ = ret (topO nT) , σ

  -- (B2) their walks: the function's, ending in them
  mainM : Mode (One ∷ [] ∣ One ∷ [])
  mainM = mK mainK (λ _ _ → grows-refl)

  retM : ∀ {Es B S} → Mode (Es ∣ B ∷ S)
  retM = mK retK (λ _ _ → grows-refl)

  private
    mainQ : VCode ℕ × St
    mainQ = lowC (([] ∷ []) ∥ₙ ([] ∷ [])) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) mainK st₀

  mainF : St
  mainF = proj₂ mainQ

  mainL : VLow mainF (compᴵ ds f {[]} {[]} end)
  mainL = vlow _ (start-in {[]} {[]} tt) mainM (refl , tt) st₀ fin-root

  -- a block's root: its final state, its point, its function's blocks those
  record BlkRoot {σ} (j : ℕ) (κ : Key σ) (ev : CIn (blockᴵ κ)) : Set where
    field
      F    : St
      L    : VLow F (blockᴵ κ)
      blks : VFun.blocks (lowBlock j κ ev) ≡ St.blks F
      entry : VFun.entry (lowBlock j κ ev) ≡ codeOf _ L

  blkRoot : ∀ {σ} (j : ℕ) (κ : Key σ) (ev : CIn (blockᴵ κ)) → BlkRoot j κ ev
  blkRoot {bsig nothing A B} j κ ev =
    let r = freshN (wsz A) st₀ ; q = lowC ([] ∥ₙ (proj₁ r ∷ [])) (blockᴵ κ) ev retK (proj₂ r)
    in record { F = proj₂ q ; L = vlow _ ev retM (refl , tt) (proj₂ r) fin-root ; blks = refl ; entry = refl }
  blkRoot {bsig (just E) A B} j κ ev =
    let r = freshN (wsz E) st₀ ; s = freshN (wsz A) (proj₂ r)
        q = lowC ((proj₁ r ∷ []) ∥ₙ (proj₁ s ∷ [])) (blockᴵ κ) ev retK (proj₂ s)
    in record { F = proj₂ q ; L = vlow _ ev retM (refl , tt) (proj₂ s) fin-root ; blks = refl ; entry = refl }

  blkF : ∀ {σ} {κ : Key σ} → (σ , κ) ∈ allK U → St
  blkF {κ = κ} p = BlkRoot.F (blkRoot (idx p) κ (blocks-in p))

  data Root : St → Set where
    r-main : Root mainF
    r-blk  : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → Root (blkF p)
    -- (D740) a cell's trampoline (`VCode.Compile.Lower.tramp`'s function) past its cell part: its function, the
    -- state its point's lowering ends in (its blocks the function's: a null-tested call's, else none)
    r-tr   : (g : VFun ℕ) (F : St) → Root F

  rootFun : ∀ {F} → Root F → VFun ℕ
  rootFun r-main = mainV
  rootFun (r-blk {κ = κ} p) = lowBlock (idx p) κ (blocks-in p)
  rootFun (r-tr g F) = g

  ----------------------------------------------------------------------
  -- 3. ★ POINTS
  ----------------------------------------------------------------------

  -- (D719) names sized by their types: what a fresh copy of them (a loop's head and exit
  -- blocks' parameters) must match
  SizedA : ∀ {Ts : List LTy} → All (λ _ → Nm) Ts → Set
  SizedA {[]}     []       = ⊤
  SizedA {T ∷ Ts} (n ∷ ns) = length n ≡ wsz T × SizedA ns

  SizedN : ∀ {sh} → Nms sh → Set
  SizedN (en ∥ₙ on) = SizedA en × SizedA on

  data VPnt : ∀ {sh U′} → Codeᴵ sh U′ → Set where
    -- a lowered point of a root
    vp-low  : ∀ {F sh U′} {c : Codeᴵ sh U′} → Root F → VLow F c → VPnt c
    -- a loop's dispatch after a round: the round's end names `nT`
    vp-disp : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
            → Root F → VLow F (loop {cnt = cnt} b ⨾ k′) → (cnt Data.Bool.Base.∧ canWhile b) ≡ false
            → Nms (E ∷ Es ∣ (B ⊕t A) ∷ S) → VPnt (case k′ (loop {cnt = cnt} b ⨾ k′))
    vp-halt : ∀ {sh U′} → VPnt (halted {sh} {U′})

  -- (plan 0.159, ana Part B, G1) a point whose instruction is lowered as itself, then the rest
  PlainP : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → VPnt (i ⨾ c) → Set
  PlainP (vp-low {F} ρ L) = At.PlainAt U ncty F L

  -- (B2) a lowered point in the function's walk (`Md.IsK`): where an injection is fused with what follows
  InK : ∀ {sh T} {c : Codeᴵ sh T} → VPnt c → Set
  InK (vp-low ρ L) = IsK (VLow.m L)
  InK (vp-disp ρ L pl nT) = ⊥
  InK vp-halt = ⊥

  -- …in a while's round (`Md.IsT`)
  InT : ∀ {sh T} {c : Codeᴵ sh T} → VPnt c → Set
  InT (vp-low ρ L) = IsT (VLow.m L)
  InT (vp-disp ρ L pl nT) = ⊥
  InT vp-halt = ⊥

  ----------------------------------------------------------------------
  -- 4. ★ THE CONTINUATION AND THE RETURN STACK
  ----------------------------------------------------------------------

  T₀ : Sh
  T₀ = One ∷ [] ∣ One ∷ []

  -- (D716: indexed by the current frame's root: a loop's dispatch is in its own function)
  -- (plan 0.159 tree T4) where a suspended caller resumes, the call's results at `rs`: at its next point, `rs`
  -- its top's names; or (a null-tested call's cell side, `Lowering.nullC`) at the jump to the join, whose block over
  -- the point's top names (fresh at `c′`, the point's others below) holds the point
  data Rsm {F Ts B S V} {k′ : Codeᴵ (Ts ∣ B ∷ S) V} (L : VLow F k′) (rs : Nm) : VCode ℕ → Set where
    rsm-at  : rs ≡ topO (VLow.nm L) → Rsm L rs (codeOf F L)
    rsm-jmp : ∀ J c′ → bAt (St.blks F) J ≡ just (vblock (topO (VLow.nm L)) (codeOf F L))
            → topO (VLow.nm L) ≡ proj₁ (freshV (wsz B) c′)
            → BelowA c′ (Nms.envN (VLow.nm L)) → BelowA c′ (tlA (Nms.opdN (VLow.nm L)))
            → Rsm L rs (jmp J rs)

  -- ★ (plan 0.159, ana Part B, B3) a while's arms' blocks: at the case its body ends in (its one case-suffix), each
  -- arm's block holds the arm lowered in the arm's mode, its parameters its names (sized, distinct, below the arm's
  -- builder's counter)
  record ArmAt {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
               (L : VLow F (loop {cnt = cnt} b ⨾ k′)) (l₁ l₂ : ℕ) {Ea X Y Sa}
               (c₁ : Codeᴵ (Ea ∣ X ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (c₂ : Codeᴵ (Ea ∣ Y ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)) : Set where
    field
      L₁   : VLow F c₁
      L₂   : VLow F c₂
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock (flatN (VLow.nm L₁)) (codeOf F L₁))
      blk₂ : bAt (St.blks F) l₂ ≡ just (vblock (flatN (VLow.nm L₂)) (codeOf F L₂))
      md₁  : VLow.m L₁ ≡ mArm l₁ l₂ (exitK F L) (exitK-g F L) b (bodyEv F L) (VLow.nm L)
      md₂  : VLow.m L₂ ≡ mArm l₁ l₂ (exitK F L) (exitK-g F L) b (bodyEv F L) (VLow.nm L)
      sz₁  : SizedN (VLow.nm L₁)
      sz₂  : SizedN (VLow.nm L₂)
      uq₁  : uniqN (flatN (VLow.nm L₁)) ≡ Data.Bool.Base.true
      uq₂  : uniqN (flatN (VLow.nm L₂)) ≡ Data.Bool.Base.true
      bl₁  : BelowN (St.fresh (VLow.σ L₁)) (VLow.nm L₁)
      bl₂  : BelowN (St.fresh (VLow.σ L₂)) (VLow.nm L₂)

  ArmBlocks : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
              → VLow F (loop {cnt = cnt} b ⨾ k′) → ℕ → ℕ → Set
  ArmBlocks {E = E} {Es} {A} {B} {S} {b = b} L l₁ l₂ =
    ∀ {Ea X Y Sa} {c₁ : Codeᴵ (Ea ∣ X ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {c₂ : Codeᴵ (Ea ∣ Y ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
    → Suffix b (case c₁ c₂) → ArmAt L l₁ l₂ c₁ c₂

  -- ★ (B3) the modes of a while's round, over the loop's point `L`: the entry's test; an arm, and the rotated test,
  -- over the arms' blocks
  data WhileM {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
              (L : VLow F (loop {cnt = cnt} b ⨾ k′)) : Mode (E ∷ Es ∣ (B ⊕t A) ∷ S) → Set where
    wm-t₁  : WhileM L (mT₁ (exitK F L) (exitK-g F L) b (bodyEv F L) (VLow.nm L))
    wm-arm : ∀ {l₁ l₂} → ArmBlocks L l₁ l₂ → WhileM L (mArm l₁ l₂ (exitK F L) (exitK-g F L) b (bodyEv F L) (VLow.nm L))
    wm-t₂  : ∀ {l₁ l₂} → ArmBlocks L l₁ l₂ → WhileM L (mT₂ l₁ l₂ b)

  data KR (rd : Rd) : Σ St Root → ∀ {U′} → Mode U′ → Ret U′ T₀ → List Susp → Set where
    kr-main : KR rd (mainF , r-main) mainM []ʳ []
    -- a round's end: the dispatch, the loop's frame; below it, what the loop continues with
    kr-loop : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                {r : Ret T T₀} {st}
            → (ρ : Root F) → (L : VLow F (loop {cnt = cnt} b ⨾ k′)) → (cnt Data.Bool.Base.∧ canWhile b) ≡ false
            → SizedN (VLow.nm L) → KR rd (F , ρ) (VLow.m L) r st
            → KR rd (F , ρ) (dispM {A = A} {B = B} (length (St.blks (VLow.σ L))) (suc (length (St.blks (VLow.σ L)))))
                    (case k′ (loop {cnt = cnt} b ⨾ k′) ∷ⁱ r) st
    -- (plan 0.159, ana Part B, B3) a while's round, at any of its modes (`WhileM`): the loop's frame; below it, what
    -- the loop continues with
    kr-while : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                 {r : Ret T T₀} {st} {m}
             → (ρ : Root F) → (L : VLow F (loop {cnt = cnt} b ⨾ k′)) → (cnt Data.Bool.Base.∧ canWhile b) ≡ Data.Bool.Base.true
             → SizedN (VLow.nm L) → WhileM L m → KR rd (F , ρ) (VLow.m L) r st
             → KR rd (F , ρ) m (case k′ (loop {cnt = cnt} b ⨾ k′) ∷ⁱ r) st
    -- a block's end: the return to the caller, suspended at its next point
    kr-call : ∀ {F t Es B S V} {k′ : Codeᴵ (t ⊳ Es ∣ B ∷ S) V} {es : Slots (t ⊳ Es)} {os : Stk S} {r : Ret V T₀}
                {fb bl e rs cs st}
            → (ρ : Root F) (L : VLow F k′)
            → fb ≡ fr (rootFun ρ) → bl ≡ St.blks F → Rsm L rs cs
            → EnvN rd e (Nms.envN (VLow.nm L)) es → StkN rd e (tlA (Nms.opdN (VLow.nm L))) os
            -- (D723) the results' names fresh at `c`, the caller's others below it; the point's names below its counter
            → ∀ c → rs ≡ proj₁ (freshV (wsz B) c) → BelowA c (Nms.envN (VLow.nm L)) → BelowA c (tlA (Nms.opdN (VLow.nm L)))
            → BelowN (St.fresh (VLow.σ L)) (VLow.nm L)
            → KR rd (F , ρ) (VLow.m L) r st
            → ∀ {ρ′ : Σ St Root} → KR rd ρ′ (retM {Es = t ⊳ []} {B = B} {S = []}) (frm k′ es os r) (susp fb bl e cs rs ∷ st)

  ----------------------------------------------------------------------
  -- 5. ★★ THE RELATION
  ----------------------------------------------------------------------

  -- the machine's heap; with a placement, what values are read against (D672)
  heapOf : VState → HeapLocation → Maybe W
  heapOf σ = LocState.heapMem (Mem.loc (VState.vmem σ))

  rdOf : (Id → ℕ) → VState → Rd
  rdOf θ σ = θ , heapOf σ , Mem.alloc (VState.vmem σ)

  -- the machine at a point: its code, its function's blocks and frame, the point's names holding the configuration
  HereV : ∀ {sh U′} {c : Codeᴵ sh U′} → (Id → ℕ) → VPnt c → Cfg sh → VState → Set
  HereV {sh} θ (vp-low {F} ρ L) m σ =
    (VState.code σ ≡ codeOf _ L) × (VState.blocks σ ≡ St.blks F) × (VState.frame σ ≡ fr (rootFun ρ))
    × CfgN (rdOf θ σ) (VState.env σ) (VLow.nm L) m × BelowN (St.fresh (VLow.σ L)) (VLow.nm L)
  HereV θ (vp-disp {F} {A = A} {B} ρ L _ nT) m σ =
    (VState.code σ ≡ proj₁ (dispK {A = A} {B = B} (length (St.blks (VLow.σ L))) (suc (length (St.blks (VLow.σ L)))) nT st₀))
    × (VState.blocks σ ≡ St.blks F) × (VState.frame σ ≡ fr (rootFun ρ))
    × CfgN (rdOf θ σ) (VState.env σ) nT m × SizedN (VLow.nm L)
  HereV θ vp-halt m σ = Data.Empty.⊥

  -- the root a point is in
  ptF : ∀ {sh U′} {c : Codeᴵ sh U′} → VPnt c → Σ St Root
  ptF (vp-low {F} ρ L)     = F , ρ
  ptF (vp-disp {F} ρ L _ nT) = F , ρ
  ptF vp-halt              = mainF , r-main

  -- the continuation a point's code ends in
  ptK : ∀ {sh U′} {c : Codeᴵ sh U′} → VPnt c → Mode U′
  ptK (vp-low ρ L)       = VLow.m L
  ptK (vp-disp ρ L _ nT) = VLow.m L
  ptK vp-halt            = mK (λ _ σ → leave , σ) (λ _ _ → grows-refl)

  ----------------------------------------------------------------------
  -- ★ (D722) THE FRAMES: the reservation in force is the current function's (a `ret`'s gate,
  -- `leaveM`), the saved ones the suspensions' (what each return restores)
  ----------------------------------------------------------------------

  -- (each entered by a call: a return finds its address)
  SavedOK : ∀ {X : Set} → List (X × ℕ) × List Data.Bool.Bool → List Susp → Set
  SavedOK fs                                     []       = ⊤
  SavedOK ([] , _)                               (_ ∷ _)  = Data.Empty.⊥
  SavedOK (_ ∷ _ , [])                           (_ ∷ _)  = Data.Empty.⊥
  SavedOK (_ ∷ _ , Data.Bool.false ∷ _)          (_ ∷ _)  = Data.Empty.⊥
  SavedOK ((f , b) ∷ fs , Data.Bool.true ∷ ms)   (s ∷ ss) = b ≡ Susp.sframe s × SavedOK (fs , ms) ss

  -- (D728) the allocation counter past block 0 (the allocator's record): a fresh cell's block is ≥ 1;
  -- (D729) no block from the counter on freed: a fresh cell's block is live
  Ctr : AllocState {FS} → Set
  Ctr al = (1 ≤ AllocState.next-heap-ref al) × (∀ x → AllocState.next-heap-ref al ≤ x → AllocState.freed al x ≡ Data.Bool.false)

  FrameOK : VState → Set
  FrameOK σ = Ctr (Mem.alloc (VState.vmem σ))
            × AllocState.frame-slots (Mem.alloc (VState.vmem σ)) ≡ VState.frame σ
            × SavedOK (savedOf (Mem.alloc (VState.vmem σ))) (VState.stack σ)

  -- what a step that enters and leaves no frame keeps (plan 0.159 arm 4: it may allocate — the counter grown, every
  -- block past the new counter as it was)
  record FrameKeep (σ τ : VState) : Set where
    constructor fkG
    field
      k-slots : AllocState.frame-slots (Mem.alloc (VState.vmem τ)) ≡ AllocState.frame-slots (Mem.alloc (VState.vmem σ))
      k-saved : savedOf (Mem.alloc (VState.vmem τ)) ≡ savedOf (Mem.alloc (VState.vmem σ))
      k-frame : VState.frame τ ≡ VState.frame σ
      k-stack : VState.stack τ ≡ VState.stack σ
      k-next  : AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) ≤ AllocState.next-heap-ref (Mem.alloc (VState.vmem τ))
      k-free  : ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem τ)) ≤ x
              → AllocState.freed (Mem.alloc (VState.vmem τ)) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x

  -- …a step that allocates nothing: the counter kept
  fk : ∀ {σ τ}
     → AllocState.frame-slots (Mem.alloc (VState.vmem τ)) ≡ AllocState.frame-slots (Mem.alloc (VState.vmem σ))
     → savedOf (Mem.alloc (VState.vmem τ)) ≡ savedOf (Mem.alloc (VState.vmem σ))
     → VState.frame τ ≡ VState.frame σ → VState.stack τ ≡ VState.stack σ
     → AllocState.next-heap-ref (Mem.alloc (VState.vmem τ)) ≡ AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))
     → (∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) ≤ x
          → AllocState.freed (Mem.alloc (VState.vmem τ)) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x)
     → FrameKeep σ τ
  fk a b c d e g = fkG a b c d (Data.Nat.Properties.≤-reflexive (sym e)) (λ x le → g x (subst (_≤ x) e le))

  keep-refl : ∀ {σ} → FrameKeep σ σ
  keep-refl = fk refl refl refl refl refl (λ _ _ → refl)

  keep-by : ∀ {σ τ τ′} → τ ≡ τ′ → FrameKeep σ τ′ → FrameKeep σ τ
  keep-by refl k = k

  keep-trans : ∀ {σ τ υ} → FrameKeep σ τ → FrameKeep τ υ → FrameKeep σ υ
  keep-trans (fkG a b c d e g) (fkG a′ b′ c′ d′ e′ g′) =
    fkG (trans a′ a) (trans b′ b) (trans c′ c) (trans d′ d) (Data.Nat.Properties.≤-trans e e′)
        (λ x le → trans (g′ x le) (g x (Data.Nat.Properties.≤-trans e′ le)))

  frame-keep : ∀ {σ τ} → FrameKeep σ τ → FrameOK σ → FrameOK τ
  frame-keep (fkG a b c d e g) ((o , z) , p , q) =
      (Data.Nat.Properties.≤-trans o e , λ x le → trans (g x le) (z x (Data.Nat.Properties.≤-trans e le)))
    , trans a (trans p (sym c)) , subst₂ SavedOK (sym b) (sym d) q

  record VRelated {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) : Set where
    field
      -- (D672: each node's cell's block; the machine's allocation counter is its own, below every cell to come)
      v-θ    : Id → ℕ
      v-pt   : VPnt c
      v-here : HereV v-θ v-pt m σ
      v-kr   : KR (rdOf v-θ σ) (ptF v-pt) (ptK v-pt) r (VState.stack σ)
      v-run  : LocState.halted (Mem.loc (VState.vmem σ)) ≡ Data.Bool.false

  -- (D728) a relation moved back along a machine equation, its placement kept. Bound as a pattern
  -- variable (`case moved Eq W of λ where (W′ , θW) → …`), the moved relation stays a stuck name: a
  -- `subst` over a concrete `Eq` in a field's type makes Agda whnf the machine run behind `Eq`.
  moved : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState}
        → σ₁ ≡ σ₂ → (V : VRelated c r m n σ₂) → Σ (VRelated c r m n σ₁) λ W → VRelated.v-θ W ≡ VRelated.v-θ V
  moved refl V = V , refl
