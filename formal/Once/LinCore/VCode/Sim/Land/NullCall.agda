-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.NullCall — plan 0.159 tree T4: ★ A CALL TESTED AT THE CALL. A null-nil list's copy
-- or free (`Lowering.nullK`) is lowered as a branch on the list's word (`Lowering.nullC`, `brt`) to two blocks
-- and a join (`At.callJNull`/`callNNull`, `JoinAt`):
--
--   * the null list: the image runs the copy (free) block whole (`Image.Simulation.copyS`/`freeS`; the path
--     after the call, `Land.FlatCall.path-of`); the machine jumps to the join with the null word (a free: no
--     word). The copy is a fresh id placed at 0 (`ListCopy.Placement.extC`, landed by
--     `Land.ListCopyRebuild.rebuildBy`); the free keeps every name and the placement;
--   * a cell: the branch, then the call (`Step.BlockCall.enterJ`/`enterN`), the caller suspended at the jump to
--     the join (`Relation.Rsm.rsm-jmp`; its return is `Step.BlockReturn`'s second case).
--
-- `land-callT` dispatches: a call tested here, else `Step.BlockCall.land-callB`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <⇒≢; m≤n+m; n≤1+n; +-monoˡ-≤; +-monoʳ-≤; +-identityʳ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
import Data.List.Properties
import Data.Empty
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Land.NullCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; LF; LF∙; μt; Kone; _⊕f_; Zero; _⊗t_; _⊕t_; Bt; Ct; Fn; Nu)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mmu; copy; Id; serial; freeAll; alloc; szμ)
open import Once.LinCore.Image.Machine fmt bw
  using (Codeᴵ; _⨾_; call; Key; BSig; module BSig; bsig; _⊳_; kbody1; kbodyω; kobs; kfold; kbfold; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; blockᴵ)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; StepsI; OutI; module OutI; loops; copyS; freeS)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; vw; []ᵉ; []ˢ; Cfg)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; OwnR)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ios; ios-weave; ios-freeAll; ios-copy; δ; play)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; vctrls)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh; inj-less; NotTr; HFree; HFreeR)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.BlockCode fmt ans bw using (hf-block)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (null-inv)
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (extC; extC-yes; extC-no; extC-inj0)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; jmp; brt; vcall; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
  using (Nm; Nms; module Nms; _∥ₙ_; St; module St; hd; freshV; freshN; flatK?; nullL; muLay; lay-null; lay-cell; Kont; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; bAt; module G)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.BlockCall
import Once.LinCore.VCode.Sim.Land.FlatCall
import Once.LinCore.VCode.Sim.Land.ListCopyRebuild
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Trace.Residue

module LN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Lowering U ncty using (callJ; callN; lowC; nullK; withTop; topO; topE; nullZ; nullNZ)
  open G U ncty using (KG)
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; callNNull; callJNull; bjJ; bjS₃; if-true)
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; vone; vv-len; θR; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; findFn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; set-hit; set-miss; freshV-below; freshV-ge; freshV-end; Below)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (EnvN; StkN; CfgN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at; jump0)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Step.BlockCall.SB fmt ans bw {FS} ds f ldConst fr wordOf P
    using (Entered; module Entered; enterJ; enterN; enteredBase; land-callB)
  open Once.LinCore.VCode.Sim.Land.FlatCall.LF fmt ans bw {FS} ds f ldConst fr wordOf P using (Rest; module Rest; path-of)
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuildBy)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; tr-step; res-code)

  ----------------------------------------------------------------------
  -- 1. THE KEYS TESTED AT THE CALL: a null-nil list's copy or free
  ----------------------------------------------------------------------

  data NullV : ∀ {σ} → Key σ → Set where
    nv-copy : ∀ G → NullV (kcopy (μt (Kone ⊕f G)))
    nv-free : ∀ G → NullV (kfree (μt (Kone ⊕f G)))

  private
    nl : ∀ x → nullL x ≡ true → x ≡ lay-null
    nl lay-null _ = refl
    nl lay-cell ()

    nvC : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kcopy (μt F))
    nvC _ (G , refl) = nv-copy G

    nvF : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kfree (μt F))
    nvF _ (G , refl) = nv-free G

  nullV : ∀ {σ} (κ : Key σ) → nullK κ ≡ true → NullV κ
  nullV (kcopy (μt F)) e = nvC F (null-inv F (nl (muLay F) e))
  nullV (kfree (μt F)) e = nvF F (null-inv F (nl (muLay F) e))
  nullV (kbody1 _ _ _) ()
  nullV (kbodyω _ _ _) ()
  nullV (kobs _ _ _) ()
  nullV (kfold _ _ _) ()
  nullV (kbfold _ _ _ _) ()
  nullV (ktr1 _ _ _) ()
  nullV (ktrω _ _ _) ()
  nullV (ktro _ _ _) ()
  nullV (ktrc _ _) ()
  nullV (ktrf _ _) ()
  nullV (kcopy One) ()
  nullV (kcopy Zero) ()
  nullV (kcopy (_ ⊗t _)) ()
  nullV (kcopy (_ ⊕t _)) ()
  nullV (kcopy (Bt _)) ()
  nullV (kcopy (Ct _ _)) ()
  nullV (kcopy (Fn _ _ _ _)) ()
  nullV (kcopy (Nu _)) ()
  nullV (kfree One) ()
  nullV (kfree Zero) ()
  nullV (kfree (_ ⊗t _)) ()
  nullV (kfree (_ ⊕t _)) ()
  nullV (kfree (Bt _)) ()
  nullV (kfree (Ct _ _)) ()
  nullV (kfree (Fn _ _ _ _)) ()
  nullV (kfree (Nu _)) ()

  ----------------------------------------------------------------------
  -- 2. MACHINE FACTS
  ----------------------------------------------------------------------

  private
    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

    -- a nil's words: its tag 0, its placement 0
    nil-w : ∀ {R G i ws} → VV R (mmu {F = Kone ⊕f G} i (minl mone)) ws → (ws ≡ SV-Tag 0 ∷ []) × (θR R i ≡ 0)
    nil-w (vnil z) = refl , z
    nil-w (vmuC () _ _ _)

    blk : ∀ {F} bl → bl ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt bl l ≡ just b
    blk {F} bl hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    -- (the held counts: a free of a null node holds less; a copy of one holds the fresh node more)
    le-free : ∀ a d b c → a + (0 + b) + c ≤ a + ((d + 0) + b) + c
    le-free a d b c = +-monoˡ-≤ c (+-monoʳ-≤ a (+-monoˡ-≤ b z≤n))

    eq-copy : ∀ a d b c → a + ((d + 0) + b) + c ≡ (a + (0 + b) + c) + d
    eq-copy = solve-∀

    -- a held id's serial is below the counter
    held-ser : ∀ {sh U′} {m : Cfg sh} {r : Ret U′ T₀} {n h} → InvH m r n h → ∀ i → 1 ≤ h i → serial i < n
    held-ser inv i p = Data.Nat.Properties.≰⇒> (λ le → zpos (InvH.i-above inv i le) p)
      where
        zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → Data.Empty.⊥
        zpos refl ()

    -- a cons node's word: its cell's pointer
    cons-w : ∀ {R G i ws} {q : MV (LF∙ G (μt (Kone ⊕f G)))} → VV R (mmu {F = Kone ⊕f G} i (minr q)) ws
           → ws ≡ cellPtr (place (θR R) i) ∷ []
    cons-w (vcons _ _ _) = refl
    cons-w (vmuC () _ _ _)

    -- the branch on a pointer: the cell side's block
    cellStep : ∀ fb bl cd (e : Env) m sk {t l₀ l₁ c₁ q}
             → cd ≡ brt t l₀ [] l₁ [] → e t ≡ just (cellPtr q) → blockAt bl l₁ ≡ just (vblock [] c₁)
             → LocState.halted (Mem.loc m) ≡ false → stepS P (vstate fb bl cd e m sk) ≡ vstate fb bl c₁ e m sk
    cellStep fb bl cd e m sk {l₁ = l₁} hc et b₁ ru = trans (brt-at (vstate fb bl cd e m sk) {z = false} hc et refl ru) (jump0 _ l₁ b₁)

    -- the join's sides start past the branch's names
    frZ : ∀ {F t w z nz kk σ} (JA : JoinAt F t w z nz kk σ) → St.fresh σ ≤ St.fresh (JoinAt.σz JA)
    frZ {w = w} {σ = σ} JA = subst (St.fresh σ ≤_) (sym (trans (cong St.fresh (JoinAt.σz≡ JA)) (freshV-end w (St.fresh σ))))
                                   (m≤n+m (St.fresh σ) w)


  -- ★ the null side's run: the branch on the tag 0 to the null block, its jump to the join with the words `as`
  nullRun : ∀ fb bl cd (e : Env) m sk {t l₀ l₁ J as js c ws}
          → cd ≡ brt t l₀ [] l₁ [] → e t ≡ just (SV-Tag 0)
          → blockAt bl l₀ ≡ just (vblock [] (jmp J as)) → blockAt bl J ≡ just (vblock js c) → gets e as ≡ just ws
          → LocState.halted (Mem.loc m) ≡ false
          → (stepsS P 2 (vstate fb bl cd e m sk) ≡ vstate fb bl c (sets e js ws) m sk) × Tr 2 (vstate fb bl cd e m sk)
  nullRun fb bl cd e m sk {t} {l₀} {l₁} {J} {as} hc et b₀ bJ ga ru =
    trans (cong (stepsS P 1) E₁) (trans (jmp-at σ₁ refl ru) (jump-at σ₁ J as bJ ga))
    , tr-step (λ _ → res-code σ hc tt) (subst (Tr 1) (sym E₁) (tr-1 (λ _ → tt)))
    where
      σ = vstate fb bl cd e m sk
      σ₁ = vstate fb bl (jmp J as) e m sk
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ {z = true} hc et refl ru) (jump0 σ l₀ b₀)


  ----------------------------------------------------------------------
  -- 3. ★ THE FOUR SIDES, over the join's fields as variables (D700: a core never sees the lowering's join
  -- whole, only its blocks by their equations; `js≡` matched, the join's names are the core's own)
  ----------------------------------------------------------------------

  -- ★ a null list's free: the image frees it whole (`freeS`); the machine takes the null side, then the join
  -- with no word; every name kept, the placement kept
  nilN : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n h k₀} {i : Id}
           {F} {kk : Kont U′} {fb₀ bl₀ cd} {e : Env} {m sk} {wsV}
       → (θ : Id → ℕ) (ρ : Root F) (ec : CIn k) (kg : KG kk)
       → (en : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
       → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ []
       → cd ≡ brt (hd nV) l₀ [] l₁ []
       → bAt (St.blks F) l₀ ≡ just (vblock [] (jmp J []))
       → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)))
       → Fin σJ (proj₂ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
       → St.fresh σL ≤ St.fresh σJ
       → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
       → EnvN (rdOf θ (vstate fb₀ bl₀ cd e m sk)) e en es → gets e nV ≡ just wsV
       → VV (rdOf θ (vstate fb₀ bl₀ cd e m sk)) (mmu {F = Kone ⊕f G} i (minl mone)) wsV
       → StkN (rdOf θ (vstate fb₀ bl₀ cd e m sk)) e nOs os
       → BelowA (St.fresh σL) en → BelowA (St.fresh σL) nOs
       → KR (rdOf θ (vstate fb₀ bl₀ cd e m sk)) (F , ρ) kk r sk → LocState.halted (Mem.loc m) ≡ false
       → InvI (es ∥ mmu {F = Kone ⊕f G} i (minl mone) ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k) → HFree k
       → (∀ {h′} → InvH (es ∥ mmu {F = Kone ⊕f G} i (minl mone) ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r → FrameOK (vstate fb₀ bl₀ cd e m sk)
       → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minl mone)} {os = os} {n = n})
              (vstate fb₀ bl₀ cd e m sk) k₀
  nilN {G} {Es} {S} {U′} {k} {r} {es} {os} {n} {h} {k₀} {i} {F} {kk} {fb₀} {bl₀} {cd} {e} {m} {sk}
       θ ρ ec kg en nV nOs σL l₀ l₁ J σJ _ refl hcode b₀ bJ finJ upJ hb hf pe gV vvV pOs be bOs kr ru inv C hfk inj hfr fok =
    land 2 (loops (Rest.path R) + k₀) (Rest.path R) (Rest.nio R) BASE refl LOG BOUND (proj₂ NR)
    where
      σ₀ = vstate fb₀ bl₀ cd e m sk
      L′ = vlow (en ∥ₙ ([] ∷ nOs)) ec kk kg σJ finJ
      NR = nullRun fb₀ bl₀ cd e m sk hcode (hd-get e nV (trans gV (cong just (proj₁ (nil-w vvV)))))
                   (blk {F} bl₀ hb l₀ b₀) (blk {F} bl₀ hb J bJ) refl ru
      V′ : VRelated k r (es ∥ mone ∷ˢ os) n (vstate fb₀ bl₀ (codeOf F L′) e m sk)
      V′ = record
        { v-θ = θ ; v-pt = vp-low ρ L′
        ; v-here = refl , hb , hf , (pe , (([] , refl , vone) , pOs)) , (belowA-up en be upJ , ([] , belowA-up nOs bOs upJ))
        ; v-kr = kr ; v-run = ru }
      P₀ = freeS (mmu {F = Kone ⊕f G} i (minl mone)) os {k = k} {r = r} n
      R = path-of C (hf-nh hfk) (OutI.steps P₀)
                  (trans (ios-weave (OutI.woven P₀)) (trans (ios-erase (freeAll (mmu {F = Kone ⊕f G} i (minl mone)))) (ios-freeAll (mmu {F = Kone ⊕f G} i (minl mone))))) (OutI.lp P₀)
                  (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minl mone)} {os = os} {n = n})
      inj′ : ∀ {h′} → InvH (es ∥ mone ∷ˢ os) r n h′ → Inj θ h′
      inj′ inv′ = inj-less (inj (InvI.i-h inv)) (λ i′ →
        subst₂ _≤_ (sym (InvH.i-exact inv′ i′)) (sym (InvH.i-exact (InvI.i-h inv) i′))
               (le-free (own es i′) (δ i i′) (held os i′) (OwnR r i′)))
      Eq : stepsS P 2 σ₀ ≡ vstate fb₀ bl₀ (codeOf F L′) e m sk
      Eq = proj₁ NR
      BASE : BaseR k r (es ∥ mone ∷ˢ os) n (stepsS P 2 σ₀) k₀
      BASE = case moved Eq V′ of λ where
        (W′ , θW′) → base W′ hfk (λ {h′} inv′ → subst (λ z → Inj z h′) (sym θW′) (inj′ inv′)) hfr (subst FrameOK (sym Eq) fok)
      LOG : LocState.ev-log (locOf {FS} ldConst fr (stepsS P 2 σ₀)) ≡ LocState.ev-log (locOf {FS} ldConst fr σ₀) ++ evsOf []
      LOG = trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _))
      BOUND : 0 + (loops (Rest.path R) + k₀) ≤ vctrls {FS} ldConst fr P 2 σ₀ + k₀
      BOUND = subst (λ z → z + k₀ ≤ vctrls {FS} ldConst fr P 2 σ₀ + k₀) (sym (Rest.zl R)) (m≤n+m k₀ _)

  -- ★ a null list's copy: the image copies it whole (a fresh nil, `copyS`); the machine takes the null side, then
  -- the join with the list's own word (the null word); the copy placed at 0, its word the tag 0 (`rebuildBy`)
  nilJ : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
           {os : Stk S} {n h k₀} {i : Id} {F} {kk : Kont U′} {fb₀ bl₀ cd} {e : Env} {m sk}
       → (θ : Id → ℕ) (ρ : Root F) (ec : CIn k) (kg : KG kk)
       → (nE : Nm) (nEs : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
       → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ St.fresh σL ∷ []
       → cd ≡ brt (hd nE) l₀ [] l₁ []
       → bAt (St.blks F) l₀ ≡ just (vblock [] (jmp J nE))
       → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowC ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)))
       → Fin σJ (proj₂ (lowC ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
       → St.fresh σL < St.fresh σJ
       → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
       → CfgN (rdOf θ (vstate fb₀ bl₀ cd e m sk)) e ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os)
       → Below (St.fresh σL) nE → BelowA (St.fresh σL) nEs → BelowA (St.fresh σL) nOs
       → KR (rdOf θ (vstate fb₀ bl₀ cd e m sk)) (F , ρ) kk r sk → LocState.halted (Mem.loc m) ≡ false
       → InvI (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k) → HFree k
       → (∀ {h′} → InvH (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r
       → FrameOK (vstate fb₀ bl₀ cd e m sk)
       → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minl mone)) es′} {a = mone}
                            {os = os} {n = n}) (vstate fb₀ bl₀ cd e m sk) k₀
  nilJ {G} {Es} {S} {U′} {k} {r} {es′} {os} {n} {h} {k₀} {i} {F} {kk} {fb₀} {bl₀} {cd} {e} {m} {sk}
       θ ρ ec kg nE nEs nV nOs σL l₀ l₁ J σJ _ refl hcode b₀ bJ finJ xlt hb hf cfg bE bEs bOs kr ru inv C hfk inj hfr fok =
    rebuildBy {tr = alloc j ∷ []} stI (Rest.path R) refl (Rest.nio R) refl (Rest.zl R) hfin
              ρ nE nEs nV nOs ec kg x x σJ finJ (Data.Nat.Properties.<⇒≤ xlt) xlt hb hf cfg bE bEs bOs kr inv (inj invh) fok hfk hfr E
    where
      t = mmu {F = Kone ⊕f G} i (minl mone)
      j = (szμ (Kone ⊕f G) , n)
      x = St.fresh σL
      invh = InvI.i-h inv
      gE : gets e nE ≡ just (SV-Tag 0 ∷ [])
      gE = trans (proj₁ (proj₂ (proj₁ (proj₁ cfg)))) (cong just (proj₁ (nil-w (proj₂ (proj₂ (proj₁ (proj₁ cfg)))))))
      cX = proj₁ (lowC ((nE ∷ nEs) ∥ₙ ((x ∷ []) ∷ nOs)) k ec kk σJ)
      NR : (stepsS P 2 (vstate fb₀ bl₀ cd e m sk) ≡ vstate fb₀ bl₀ cX (set e x (SV-Tag 0)) m sk) × Tr 2 (vstate fb₀ bl₀ cd e m sk)
      NR = nullRun fb₀ bl₀ cd e m sk hcode (hd-get e nE gE) (blk {F} bl₀ hb l₀ b₀) (blk {F} bl₀ hb J bJ) gE ru
      stI = StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw t es′} {a = mone} {os = os} {n = n}
      P₀ = copyS t {es = vw t es′} refl os {k = k} {r = r} n
      R = path-of C (hf-nh hfk) (OutI.steps P₀)
                  (trans (ios-weave (OutI.woven P₀)) (trans (ios-erase (alloc j ∷ [])) (ios-copy t n))) (OutI.lp P₀) stI
      hfin : ∀ {h′} → InvH (vw t es′ ∥ mmu j (minl mone) ∷ˢ os) r (suc n) h′ → ∀ i′ → h′ i′ ≤ h i′ + δ j i′
      hfin inv′ i′ = ≤-reflexive (trans (InvH.i-exact inv′ i′)
                       (trans (eq-copy (own es′ i′) (δ j i′) (held os i′) (OwnR r i′))
                              (cong (_+ δ j i′) (sym (InvH.i-exact invh i′)))))
      E : End (vstate fb₀ bl₀ cd e m sk) θ h (mmu j (minl mone)) (alloc j ∷ []) x x cX
      E = record
        { N = 2 ; e′ = set e x (SV-Tag 0) ; m′ = m ; eq = proj₁ NR
        ; keep = λ k′ lt → set-miss e x (SV-Tag 0) k′ (<⇒≢ lt)
        ; θ′ = extC θ j 0 ; wt′ = SV-Tag 0 ; ex = set-hit e x (SV-Tag 0) ; vvc = vnil (extC-yes θ j 0)
        ; K′ = 0 ; nx′ = refl ; lo = λ _ _ → refl ; hi = λ _ _ → refl
        ; gr = record { g-next = ≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }
        ; sl = refl ; sv = refl ; ctr = proj₁ fok ; hal = ru ; lg = refl
        ; agθ = λ i′ hi′ → extC-no θ j 0 i′ (λ q → <⇒≢ (held-ser invh i′ hi′) (cong serial q))
        ; ij = extC-inj0 j (inj invh)
        ; trc = proj₂ NR }

  -- ★ a cons list's copy: the branch to the cell side, the call (`enterJ`), the caller suspended at the jump to
  -- the join with the call's word (`rsm-jmp`)
  cellJ : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
            {os : Stk S} {n h k₀} {i : Id} {q : MV (LF∙ G (μt (Kone ⊕f G)))} {F} {kk : Kont U′} {fb₀ bl₀ cd} {e : Env}
            {s al sk} {wsV}
        → (θ : Id → ℕ) (ρ : Root F)
          (p : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
          (ec : CIn k) (kg : KG kk)
        → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
        → (nE : Nm) (nEs : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
        → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ St.fresh σL ∷ [] → ∀ c₀
        → cd ≡ brt (hd nE) l₀ [] l₁ []
        → bAt (St.blks F) l₁ ≡ just (vblock [] (vcall (nameOf (idx p)) (nE ++ nV) (proj₁ (freshV 1 c₀)) ⨾ jmp J (proj₁ (freshV 1 c₀))))
        → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowC ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)))
        → Fin σJ (proj₂ (lowC ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
        → St.fresh σL ≤ c₀ → St.fresh σL < St.fresh σJ
        → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
        → EnvN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e (nE ∷ nEs) (vw (mmu {F = Kone ⊕f G} i (minr q)) es′)
        → gets e nV ≡ just wsV → VV (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) mone wsV
        → StkN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e nOs os
        → Below (St.fresh σL) nE → BelowA (St.fresh σL) nEs → BelowA (St.fresh σL) nOs
        → KR (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (F , ρ) kk r sk → LocState.halted s ≡ false
        → NotTr (kcopy (μt (Kone ⊕f G))) → HFree k
        → (∀ {h′} → InvH (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r
        → FrameOK (vstate fb₀ bl₀ cd e (mem s al) sk) → InvI (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h
        → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr q)) es′} {a = mone}
                             {os = os} {n = n}) (vstate fb₀ bl₀ cd e (mem s al) sk) k₀
  cellJ {G} {Es} {S} {U′} {k} {r} {es′} {os} {n} {h} {k₀} {i} {q} {F} {kk} {fb₀} {bl₀} {cd} {e} {s} {al} {sk}
        θ ρ p ec kg fF nE nEs nV nOs σL l₀ l₁ J σJ _ refl c₀ hcode b₁ bJ finJ upN xlt hb hf pe gV vvV pOs bE bEs bOs kr ru
        ntr hfk inj hfr (nx , fsl , so) inv =
    land 2 k₀ done refl (enteredBase stI (tt ∷ []) EN Eq (hf-block κ ntr) (hfk , hfr) inv inj) refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) (tr-step (λ _ → res-code σ hcode tt) (subst (Tr 1) (sym E₁) (tr-1 (λ _ → tt))))
    where
      κ = kcopy (μt (Kone ⊕f G))
      σ = vstate fb₀ bl₀ cd e (mem s al) sk
      x = St.fresh σL
      rs = proj₁ (freshV 1 c₀)
      stI = StepI.i-call {κ = κ} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr q)) es′} {a = mone} {os = os} {n = n}
      et = hd-get e nE (trans (proj₁ (proj₂ (proj₁ pe))) (cong just (cons-w (proj₂ (proj₂ (proj₁ pe))))))
      E₁ : stepS P σ ≡ vstate fb₀ bl₀ (vcall (nameOf (idx p)) (nE ++ nV) rs ⨾ jmp J rs) e (mem s al) sk
      E₁ = cellStep fb₀ bl₀ cd e (mem s al) sk {q = place θ i} hcode et (blk {F} bl₀ hb l₁ b₁) ru
      L′ = vlow ((nE ∷ nEs) ∥ₙ ((x ∷ []) ∷ nOs)) ec kk kg σJ finJ
      upJ = Data.Nat.Properties.<⇒≤ xlt
      EN = enterJ θ ρ p fF fb₀ bl₀ e s al sk hf hb ru nx fsl so nE nEs nV pe gV vvV L′ rs (jmp J rs)
                  (rsm-jmp J x bJ refl (bE , bEs) bOs) pe pOs
                  c₀ refl (belowA-up {c = x} {Ts = μt (Kone ⊕f G) ∷ Es} (nE ∷ nEs) (bE , bEs) upN) (belowA-up {c = x} nOs bOs upN)
                  ( belowA-up {c = x} {Ts = μt (Kone ⊕f G) ∷ Es} (nE ∷ nEs) (bE , bEs) upJ
                  , ((xlt ∷ []) , belowA-up {c = x} nOs bOs upJ) )
                  kr
      Eq : stepsS P 2 σ ≡ Entered.σ′ EN
      Eq = trans (cong (stepsS P 1) E₁) (Entered.eq EN)

  -- ★ a cons list's free: the branch to the cell side, the call (`enterN`), the caller suspended at the jump to
  -- the join with no word
  cellN : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n h k₀} {i : Id}
            {q : MV (LF∙ G (μt (Kone ⊕f G)))} {F} {kk : Kont U′} {fb₀ bl₀ cd} {e : Env} {s al sk} {wsV}
        → (θ : Id → ℕ) (ρ : Root F)
          (p : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
          (ec : CIn k) (kg : KG kk)
        → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
        → (en : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
        → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ []
        → cd ≡ brt (hd nV) l₀ [] l₁ []
        → bAt (St.blks F) l₁ ≡ just (vblock [] (vcall (nameOf (idx p)) nV [] ⨾ jmp J []))
        → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)))
        → Fin σJ (proj₂ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
        → St.fresh σL ≤ St.fresh σJ
        → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
        → EnvN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e en es → gets e nV ≡ just wsV
        → VV (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (mmu {F = Kone ⊕f G} i (minr q)) wsV
        → StkN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e nOs os
        → BelowA (St.fresh σL) en → BelowA (St.fresh σL) nOs
        → KR (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (F , ρ) kk r sk → LocState.halted s ≡ false
        → NotTr (kfree (μt (Kone ⊕f G))) → HFree k
        → (∀ {h′} → InvH (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r
        → FrameOK (vstate fb₀ bl₀ cd e (mem s al) sk) → InvI (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h
        → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minr q)} {os = os} {n = n})
               (vstate fb₀ bl₀ cd e (mem s al) sk) k₀
  cellN {G} {Es} {S} {U′} {k} {r} {es} {os} {n} {h} {k₀} {i} {q} {F} {kk} {fb₀} {bl₀} {cd} {e} {s} {al} {sk}
        θ ρ p ec kg fF en nV nOs σL l₀ l₁ J σJ _ refl hcode b₁ bJ finJ upJ hb hf pe gV vvV pOs be bOs kr ru
        ntr hfk inj hfr (nx , fsl , so) inv =
    land 2 k₀ done refl (enteredBase stI (tt ∷ []) EN Eq (hf-block κ ntr) (hfk , hfr) inv inj) refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) (tr-step (λ _ → res-code σ hcode tt) (subst (Tr 1) (sym E₁) (tr-1 (λ _ → tt))))
    where
      κ = kfree (μt (Kone ⊕f G))
      σ = vstate fb₀ bl₀ cd e (mem s al) sk
      x = St.fresh σL
      stI = StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minr q)} {os = os} {n = n}
      et = hd-get e nV (trans gV (cong just (cons-w vvV)))
      E₁ : stepS P σ ≡ vstate fb₀ bl₀ (vcall (nameOf (idx p)) nV [] ⨾ jmp J []) e (mem s al) sk
      E₁ = cellStep fb₀ bl₀ cd e (mem s al) sk {q = place θ i} hcode et (blk {F} bl₀ hb l₁ b₁) ru
      L′ = vlow (en ∥ₙ ([] ∷ nOs)) ec kk kg σJ finJ
      EN = enterN θ ρ p fF fb₀ bl₀ e s al sk hf hb ru nx fsl so nV gV vvV L′ [] (jmp J [])
                  (rsm-jmp J x bJ refl be bOs) pe pOs x refl be bOs
                  (belowA-up {c = x} {Ts = Es} en be upJ , ([] , belowA-up {c = x} nOs bOs upJ))
                  kr
      Eq : stepsS P 2 σ ≡ Entered.σ′ EN
      Eq = trans (cong (stepsS P 1) E₁) (Entered.eq EN)

  ----------------------------------------------------------------------
  -- 4. ★ THE LANDS: the relation read, the join read off the lowering (`callJNull`/`callNNull`), a core
  ----------------------------------------------------------------------

  land-nfree0 : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n σ h k₀} {i : Id}
              → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
              → InvI (es ∥ mmu {F = Kone ⊕f G} i (minl mone) ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k)
              → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ mmu {F = Kone ⊕f G} i (minl mone) ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minl mone)} {os = os} {n = n}) σ k₀
  land-nfree0 {G} {k = k} {σ = vstate fb₀ bl₀ cd e m sk} nf inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    nilN θ ρ ec kg en nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
         (trans hc (trans (cong (λ q′ → proj₁ (callN nm κ (idx p) K σL q′)) nf) (JoinAt.at JA)))
         (JoinAt.blk₀ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA) (≤-trans (frZ JA) (JoinAt.frJ JA))
         hb hf pe gV vvV pOs be bOs kr ru inv C hfk inj hfr fok
    where
      κ = kfree (μt (Kone ⊕f G))
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callNNull F {c = k} nm κ (idx p) ec {kk} kg σL refl (subst (λ q′ → Fin σL (proj₂ (callN nm κ (idx p) K σL q′)) F) nf fi)

  land-ncopy0 : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
                  {os : Stk S} {n σ h k₀} {i : Id}
              → flatK? (kcopy (μt (Kone ⊕f G))) ≡ nothing
              → InvI (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k)
              → BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ k) r (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minl mone)) es′} {a = mone}
                                   {os = os} {n = n}) σ k₀
  land-ncopy0 {G} {k = k} {σ = vstate fb₀ bl₀ cd e m sk} nf inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , cfg , ((bE , bEs) , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    nilJ θ ρ ec kg nE nEs nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
         (trans hc (trans (cong (λ q′ → proj₁ (callJ nm κ (idx p) K σL q′)) nf) (JoinAt.at JA)))
         (JoinAt.blk₀ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA) (≤-trans (≤-reflexive (cong St.fresh (sym (JoinAt.σz≡ JA)))) (JoinAt.frJ JA))
         hb hf cfg bE bEs bOs kr ru inv C hfk inj hfr fok
    where
      κ = kcopy (μt (Kone ⊕f G))
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callJNull F {c = k} nm κ (idx p) ec {kk} kg σL refl (subst (λ q′ → Fin σL (proj₂ (callJ nm κ (idx p) K σL q′)) F) nf fi)

  land-ncopy1 : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
                  {os : Stk S} {n σ h k₀} {i : Id} {q : MV (LF∙ G (μt (Kone ⊕f G)))}
              → flatK? (kcopy (μt (Kone ⊕f G))) ≡ nothing
              → (∀ (p : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
                   → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
              → InvI (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h
              → BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ k) r (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr q)) es′} {a = mone}
                                   {os = os} {n = n}) σ k₀
  land-ncopy1 {G} {k = k} {σ = vstate fb₀ bl₀ cd e (mem s al) sk} nf fF inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , ((bE , bEs) , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (ntr , hfk) inj hfr fok) =
    cellJ θ ρ p ec kg (fF p) nE nEs nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
          (St.fresh (JoinAt.σn JA))
          (trans hc (trans (cong (λ q′ → proj₁ (callJ nm κ (idx p) K σL q′)) nf) (JoinAt.at JA)))
          (JoinAt.blk₁ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA)
          (Data.Nat.Properties.<⇒≤ (≤-trans lz (JoinAt.frN JA))) (≤-trans lz (JoinAt.frJ JA))
          hb hf pe gV vvV pOs bE bEs bOs kr ru ntr hfk inj hfr fok inv
    where
      κ = kcopy (μt (Kone ⊕f G))
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callJNull F {c = k} nm κ (idx p) ec {kk} kg σL refl (subst (λ q′ → Fin σL (proj₂ (callJ nm κ (idx p) K σL q′)) F) nf fi)
      lz : St.fresh σL < St.fresh (JoinAt.σz JA)
      lz = ≤-reflexive (cong St.fresh (sym (JoinAt.σz≡ JA)))

  land-nfree1 : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n σ h k₀} {i : Id}
                  {q : MV (LF∙ G (μt (Kone ⊕f G)))}
              → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
              → (∀ (p : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
                   → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
              → InvI (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h
              → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minr q)} {os = os} {n = n}) σ k₀
  land-nfree1 {G} {k = k} {σ = vstate fb₀ bl₀ cd e (mem s al) sk} nf fF inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (ntr , hfk) inj hfr fok) =
    cellN θ ρ p ec kg (fF p) en nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
          (trans hc (trans (cong (λ q′ → proj₁ (callN nm κ (idx p) K σL q′)) nf) (JoinAt.at JA)))
          (JoinAt.blk₁ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA) (≤-trans (frZ JA) (JoinAt.frJ JA))
          hb hf pe gV vvV pOs be bOs kr ru ntr hfk inj hfr fok inv
    where
      κ = kfree (μt (Kone ⊕f G))
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callNNull F {c = k} nm κ (idx p) ec {kk} kg σL refl (subst (λ q′ → Fin σL (proj₂ (callN nm κ (idx p) K σL q′)) F) nf fi)

  ----------------------------------------------------------------------
  -- 5. ★ THE DISPATCH: a call tested at the call by the list's value (nil or cons), else `land-callB`
  ----------------------------------------------------------------------

  private
    copyBy : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (μt (Kone ⊕f G) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
           → flatK? (kcopy (μt (Kone ⊕f G))) ≡ nothing
           → (∀ (p : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
                → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
           → InvI (es ∥ a ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k)
           → BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
           → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    copyBy {es = vw (mmu i (minl mone)) es′} {a = mone} nf fF inv C b = land-ncopy0 nf inv C b
    copyBy {es = vw (mmu i (minr q)) es′}    {a = mone} nf fF inv C b = land-ncopy1 nf fF inv b

    freeBy : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV (μt (Kone ⊕f G))}
               {os : Stk S} {n σ h k₀}
           → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
           → (∀ (p : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
                → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
           → InvI (es ∥ a ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k)
           → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
           → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    freeBy {a = mmu i (minl mone)} nf fF inv C b = land-nfree0 nf inv C b
    freeBy {a = mmu i (minr q)}    nf fF inv C b = land-nfree1 nf fF inv b

    byNull : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
           → NullV κ → flatK? κ ≡ nothing
           → (∀ (p : (σ′ , κ) ∈ allK U) → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
           → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
           → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    byNull (nv-copy G) = copyBy
    byNull (nv-free G) = freeBy

    byKey : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
          → (t : Bool) → nullK κ ≡ t → flatK? κ ≡ nothing
          → (∀ (p : (σ′ , κ) ∈ allK U) → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
          → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
          → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    byKey false e nf fF inv C b = land-callB nf e fF inv b
    byKey {κ = κ} true e nf fF inv C b = byNull (nullV κ e) nf fF inv C b

  -- ★ the call step lands, whatever the key: a null-nil list's copy or free tested at the call, else the plain call
  land-callT : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
             → flatK? κ ≡ nothing
             → (∀ (p : (σ′ , κ) ∈ allK U) → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
             → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
             → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-callT {κ = κ} = byKey (nullK κ) refl
