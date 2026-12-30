-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.NodeInNullNil (was `VStepInN`, T4b) — plan 0.159 R2b (D621, D730): ★ A NODE BUILT AT
-- A NULL-NIL LAYOUT (`lIn`, `muLay F ≡ lay-null`: a `Kone ⊕f G` node,
-- `VCode.Compile.Lower.muIn lay-null`, a join). The layer's tag word branches (`brt`):
--   * the nil layer (the tag 0): the node is the word of the tag 0, no cell
--     (`vnil`): the image's fresh id `j` placed at 0 (`ext θ j 0`: no cell,
--     so nothing to keep one-to-one);
--   * a cons layer (the tag 1): a cell of the payload's words alone, in the
--     cell's order (`valloc`, `stN` over `cellOrd`), as `VCode.Sim.Step.NodeIn`'s tagged
--     cell: `j` placed at the counter's block.
-- Then the join, its one name the node's word, fresh past the point's counter.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _∸_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.NodeInNullNil
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; LF∙; lIn; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; inv-stepH; InvH; module InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; mone; minl; minr; wsz; Id; szμ; alloc; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (δ; δ-≢; Run; gives; ios; play)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; brt; jmp; vtag; valloc; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Compile.NullKeys fmt bw using (null-inv)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt; grows-same; freshN-≤)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; invH-unique)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; in-inv)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; ext-inj; size-self; size-miss)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight
open import Data.Unit.Base using (tt)

-- ★ a placement grown at `j` with no cell (0) stays one-to-one on the held ids and `j`
ext-inj0 : ∀ {θ : Id → ℕ} {h} j → Inj θ h → Inj (ext θ j 0) (λ i → h i + δ j i)
ext-inj0 {θ} {h} j inj a b ha hb pa e = go (a ≟ᵢ j) (b ≟ᵢ j)
  where
    held : ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → 1 ≤ h c
    held c ne p = subst (1 ≤_) (trans (cong (h c +_) (δ-≢ (λ q → ne (sym q)))) (Data.Nat.Properties.+-identityʳ (h c))) p
    zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → ⊥
    zpos refl ()
    go : Dec (a ≡ j) → Dec (b ≡ j) → a ≡ b
    go (yes p) _       = ⊥-elim (zpos (trans (cong (ext θ j 0) p) (ext-yes θ j 0)) pa)
    go (no p)  (yes q) = ⊥-elim (zpos (trans e (trans (cong (ext θ j 0) q) (ext-yes θ j 0))) pa)
    go (no p)  (no q)  = inj a b (held a p ha) (held b q hb) (subst (1 ≤_) (ext-no θ j 0 a p) pa)
                             (trans (sym (ext-no θ j 0 a p)) (trans e (ext-no θ j 0 b q)))

module SIN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; bjJ; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (Mode; lowM; lowM-g; okM)
  open Lowering U ncty using (seqI; muIn; branchJ)
  open G U ncty using (KGN)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vnil; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss;
           gets-∷; gets-∷⁺; gets-len; gets-take; gets-sets-below; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-+; tag-step; tagM; stN-run; alloc-step; allocM)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; allR-map)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (all-held; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; tr-1; tr-step; res-code)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-smp; all-stN; len-stN)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  nextOf : VState → ℕ
  nextOf σ = AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))

  -- the prim's continuation: what follows, the result on the stack's top
  pK : ∀ {Es B S T} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (c : Codeᴵ (Es ∣ B ∷ S) T) → CIn c → Mode T
     → Nm → St → VCode ℕ × St
  pK en ns₀ c ec kk r σ′ = lowM (en ∥ₙ (r ∷ ns₀)) c ec kk σ′

  -- the branch's sides (`muIn lay-null`'s, at top level)
  inZ : ℕ → St → VCode ℕ × St
  inZ J σ₁ = vtag (hd (proj₁ (freshN 1 σ₁))) nullTag ⨾ jmp J (proj₁ (freshN 1 σ₁)) , proj₂ (freshN 1 σ₁)

  inNZ : ℕ → Nm → ℕ → St → VCode ℕ × St
  inNZ w ns J σ₁ =
    seqI (valloc (hd (proj₁ (freshN 1 σ₁))) (cellW lay-null w)
          ∷ stN (hd (proj₁ (freshN 1 σ₁))) 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 ns)))) (jmp J (proj₁ (freshN 1 σ₁)))
    , proj₂ (freshN 1 σ₁)

  muIn-null : ∀ w ns (kk : Nm → St → VCode ℕ × St) σ → muIn lay-null w ns kk σ ≡ branchJ (hd ns) 1 inZ (inNZ w ns) kk σ
  muIn-null w ns kk σ = refl

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (Data.Nat.Properties.m≤n+m c w)

    blk-at : ∀ (σ : VState) {F} → VState.blocks σ ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt (VState.blocks σ) l ≡ just b
    blk-at σ {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    -- the head name's word
    hd-word : ∀ {e x xs} ns → gets e ns ≡ just (x ∷ xs) → e (hd ns) ≡ just x × gets e (Data.List.drop 1 ns) ≡ just xs
    hd-word {e} []       ()
    hd-word {e} (p ∷ ns) g =
      let (w , ws′ , eq , ep , gr) = gets-∷ e p ns g
      in trans ep (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))
       , trans gr (cong just (sym (Data.List.Properties.∷-injectiveʳ eq)))

    -- names in the cell order read the words in the cell order
    mutual
      lastinit : ∀ e n ns w {ws} → e n ≡ just w → gets e ns ≡ just ws
               → (e (lastW n ns) ≡ just (lastW w ws)) × (gets e (initW n ns) ≡ just (initW w ws))
      lastinit e n []       w en refl = en , refl
      lastinit e n (m ∷ ms) w en g    = li-step e n m ms w (gets-∷ e m ms g) en

      li-step : ∀ e n m ms w {ws} → (Σ W λ v → Σ (List W) λ vs → ws ≡ v ∷ vs × e m ≡ just v × gets e ms ≡ just vs) → e n ≡ just w
              → (e (lastW m ms) ≡ just (lastW w ws)) × (gets e (n ∷ initW m ms) ≡ just (initW w ws))
      li-step e n m ms w (v , vs , refl , em , gr) en =
        proj₁ (lastinit e m ms v em gr) , gets-∷⁺ e n (initW m ms) en (proj₂ (lastinit e m ms v em gr))

    gets-ordS : ∀ e n ns {ws} → (Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e n ≡ just w × gets e ns ≡ just ws′)
              → gets e (ordW (n ∷ ns)) ≡ just (ordW ws)
    gets-ordS e n ns (w , ws′ , refl , en , g) =
      gets-∷⁺ e (lastW n ns) (initW n ns) (proj₁ (lastinit e n ns w en g)) (proj₂ (lastinit e n ns w en g))


    take-app : ∀ {X : Set} (xs ys : List X) n → length xs ≡ n → Data.List.take n (xs ++ ys) ≡ xs
    take-app []       ys zero    _ = refl
    take-app (x ∷ xs) ys (suc n) e = cong (x ∷_) (take-app xs ys n (Data.Nat.Properties.suc-injective e))

  -- names in the cell order read the words in the cell order
  gets-ord : ∀ e ns {ws} → gets e ns ≡ just ws → gets e (cellOrd ns) ≡ just (ordW ws)
  gets-ord e []       refl = refl
  gets-ord e (n ∷ ns) g    = trans (cong (gets e) (cellOrd-ord (n ∷ ns))) (gets-ordS e n ns (gets-∷ e n ns g))

  len-ord : ∀ {X : Set} (xs : List X) → length (ordW xs) ≡ length xs
  len-ord []       = refl
  len-ord (x ∷ xs) = cong suc (len-init x xs)

  -- the join of a null-nil node's construction, at the prim's continuation
  joinOf : ∀ {G Es S T} {F} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S)
             (c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) T) (ec : CIn c) (kk : Mode T) (ok : okM kk c ≡ true) (σL : St) (na : Nm)
         → Fin σL (proj₂ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)) F
         → JoinAt F (hd na) 1 inZ (inNZ (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na) (pK en ns₀ c ec kk) σL
  joinOf {G} {F = F} en ns₀ c ec kk ok σL na fi =
    joinAt F (hd na) 1 inZ (inNZ w na) (pK en ns₀ c ec kk) σL
           (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁))
           (λ r σ′ → lowM-g (en ∥ₙ (r ∷ ns₀)) c ec kk σ′) fi
    where w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))

  -- what a construction's step gives: the relation at the image's next point, the grown placement
  -- one-to-one on what the image holds after
  Res : ∀ {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) (h : Id → ℕ) (j : Id) → Set
  Res c r m n σ h j = Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                        × Σ (VRelated c r m (suc n) σ′) (λ W → Inj (VRelated.v-θ W) (λ i → h i + δ j i))
                        × logOf σ′ ≡ logOf σ × FrameOK σ′ × Tr N σ

  ----------------------------------------------------------------------
  -- 0. ★ (plan 0.159, ana Part B, G1) A NIL NODE'S NAMES WRITTEN: the relation after the node's word, the tag 0, is
  -- written at `js` over an environment `e₀` that keeps what the point's names held (`etr`, `str`). Shared by the
  -- branch's nil side (`in-nil`: `e₀` the tag's own name written, then the join) and an injection's roll
  -- (`VCode.Sim.Step.InjRoll`: `e₀` the point's own, the tag written at the node's name)
  ----------------------------------------------------------------------

  nil-rel : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} {h} (ρ : Root F)
              (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true)
              (cL : ℕ) (σJ : St) (fiJ : Fin σJ (proj₂ (lowM (en ∥ₙ (proj₁ (freshV 1 cL) ∷ ns₀)) c ec kk σJ)) F)
              (e₀ : Env)
          → (∀ {rd} → EnvN rd (VState.env σ) en es → EnvN rd e₀ en es) → (∀ {rd} → StkN rd (VState.env σ) ns₀ os → StkN rd e₀ ns₀ os)
          → cL ≤ St.fresh σJ → Below (St.fresh σJ) (proj₁ (freshV 1 cL))
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
          → BelowA cL en → BelowA cL ns₀
          → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → InvH (es ∥ (minl {B = LF∙ G (μt (Kone ⊕f G))} mone ∷ˢ os)) r n h → Inj θ h
          → Σ (VRelated c r (es ∥ mmu (szμ (Kone ⊕f G) , n) (minl mone) ∷ˢ os) (suc n)
                 (vstate (VState.frame σ) (VState.blocks σ) (codeOf F (vlow (en ∥ₙ (proj₁ (freshV 1 cL) ∷ ns₀)) ec kk ok σJ fiJ))
                         (sets e₀ (proj₁ (freshV 1 cL)) (SV-Tag nullTag ∷ [])) (tagM (VState.vmem σ) nullTag) (VState.stack σ)))
              (λ W → Inj (VRelated.v-θ W) (λ i → h i + δ (szμ (Kone ⊕f G) , n) i))
  nil-rel {G} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ en ns₀ ec kk ok cL σJ fiJ e₀ etr str cJ bJ hb hf pe po be bo kr ru inv inj =
    W₃ , ext-inj0 j inj
    where
      j  = (szμ (Kone ⊕f G) , n)
      θ′ = ext θ j 0
      js = proj₁ (freshV 1 cL)
      al = Mem.alloc (VState.vmem σ)
      tw : List W
      tw = SV-Tag nullTag ∷ []
      L′ : VLow F c
      L′ = vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ fiJ
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) (sets e₀ js tw) (tagM (VState.vmem σ) nullTag) (VState.stack σ)
      gr : Grow al al
      gr = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }
      hj : h j ≡ 0
      hj = InvH.i-above inv j Data.Nat.Properties.≤-refl
      nj : ∀ i → 1 ≤ h i → ¬ i ≡ j
      nj i p q = Data.Nat.Properties.<⇒≢ (subst (1 ≤_) (cong h q) p) (sym hj)
      AGw : ∀ {A} (w : MV A) → Wi.WithinV h w → Agree θ θ′ w
      AGw w wi i p = ext-no θ j 0 i (nj i (wi i p))
      HD = all-held es (minl mone ∷ˢ os) r inv
      HE = proj₁ HD
      HS = proj₂ (proj₁ (proj₂ HD))
      HR = proj₂ (proj₂ HD)
      gej = freshV-ge 1 cL
      rd₃ = rdOf θ′ σ₃
      cfgR : CfgN rd₃ (sets e₀ js tw) (en ∥ₙ (js ∷ ns₀)) (es ∥ mmu j (minl mone) ∷ˢ os)
      cfgR = envN-sets cL js tw en es be gej (etr (envN-grow gr en es (allE-map AGw es HE) pe))
           , ( (tw , gets-sets-fresh e₀ 1 cL tw refl , vnil (ext-yes θ j 0))
             , stkN-sets cL js tw ns₀ os bo gej (str (stkN-grow gr ns₀ os (allS-map AGw os HS) po)) )
      W₃ : VRelated c r (es ∥ mmu j (minl mone) ∷ˢ os) (suc n) σ₃
      W₃ = record
        { v-θ    = θ′
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR , ( belowA-up en be cJ , (bJ , belowA-up ns₀ bo cJ) )
        ; v-kr   = kr-grow gr (allR-map AGw r HR) kr
        ; v-run  = ru }

  ----------------------------------------------------------------------
  -- 1. ★ the nil layer: the tag 0, then the join
  ----------------------------------------------------------------------

  in-nil : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} {h} (ρ : Root F)
             (na : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
         → Fin σL (proj₂ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)) F
         → VState.code σ ≡ proj₁ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)
         → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
         → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
         → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
         → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
         → InvH (es ∥ (minl {B = LF∙ G (μt (Kone ⊕f G))} mone ∷ˢ os)) r n h → Inj θ h → FrameOK σ
         → VState.env σ (hd na) ≡ just (SV-Tag 0)
         → Res c r (es ∥ mmu (szμ (Kone ⊕f G) , n) (minl mone) ∷ˢ os) n σ h (szμ (Kone ⊕f G) , n)
  in-nil {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ na en ns₀ ec kk ok σL fi hc hb hf pe po be bo kr ru inv inj fok gn =
    3 , σ₃ , EQ , NR , refl , fok
      , tr-step (λ _ → res-code σ at0 tt) (subst (Tr 2) (sym E₁) (tr-step (λ _ → tt) (subst (Tr 1) (sym E₂) (tr-1 (λ _ → tt)))))
    where
      cL = St.fresh σL
      JA = joinOf en ns₀ c ec kk ok σL na fi
      J  = bjJ F σL
      σz = JoinAt.σz JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV 1 cL)
      cz = St.fresh σz
      e  = VState.env σ
      m  = VState.vmem σ
      tw : List W
      tw = SV-Tag nullTag ∷ []
      at0 : VState.code σ ≡ brt (hd na) (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) (vtag cz nullTag ⨾ jmp J (cz ∷ [])) e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₀ JA) [] (blk-at σ {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      e₁ = set e cz (SV-Tag nullTag)
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (jmp J (cz ∷ [])) e₁ (tagM m nullTag) (VState.stack σ)
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = tag-step (VState.frame σ) (VState.blocks σ) (jmp J (cz ∷ [])) (VState.stack σ) cz nullTag e m ru
      cz≥ : cL ≤ cz
      cz≥ = Data.Nat.Properties.n≤1+n cL
      gez : All (cL ≤_) (cz ∷ [])
      gez = cz≥ ∷ []
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      NR = nil-rel {G} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ en ns₀ ec kk ok cL σJ (JoinAt.finJ JA) e₁
             (envN-sets cL (cz ∷ []) tw en es be gez) (stkN-sets cL (cz ∷ []) tw ns₀ os bo gez)
             cJ (below-up js (freshV-below 1 cL) (JoinAt.frJ JA)) hb hf pe po be bo kr ru inv inj
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F (vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ (JoinAt.finJ JA)))
                  (sets e₁ js tw) (tagM m nullTag) (VState.stack σ)
      E₃ : stepS P σ₂ ≡ σ₃
      E₃ = trans (jmp-at σ₂ refl ru)
                 (jump-at σ₂ J (cz ∷ []) (blk-at σ₂ {F} hb J (JoinAt.blkJ JA)) (gets-∷⁺ e₁ cz [] (set-hit e cz (SV-Tag nullTag)) refl))
      EQ : stepsS P 3 σ ≡ σ₃
      EQ = trans (cong (stepsS P 2) E₁) (trans (cong (stepsS P 1) E₂) E₃)

  ----------------------------------------------------------------------
  -- 2. ★ a cons layer: a cell of the payload's words in its order, then the join
  ----------------------------------------------------------------------

  -- ★ (plan 0.159, ana Part B, G1) A CONS NODE'S CELL WRITTEN: from the cell allocated at `cn` (its pointer there),
  -- the payload's words stored in the cell's order (`stN`), then `kc`; the relation once the node's pointer is at
  -- `js` over an environment `e₀` that keeps what the point's names held. Shared by the branch's cons side
  -- (`in-cons`: `kc` the join, `e₀` the cell's name written) and an injection's roll (`VCode.Sim.Step.InjRoll`: `kc`
  -- the rest, the cell's name the node's)
  record ConsOut {G Es S U′} (c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′) (r : Ret U′ T₀) (es : Slots Es) (os : Stk S) (n : ℕ)
                 (σ : VState) (h : Id → ℕ) (pl : MV (LF∙ G (μt (Kone ⊕f G)))) (F : St) (ρ : Root F) (L′ : VLow F c)
                 (cn : ℕ) (nc : Nm) (kc : VCode ℕ) (e₀ : Env) (js : Nm) : Set where
    field
      m₂  : Mem
      run : stepsS P (length nc) (vstate (VState.frame σ) (VState.blocks σ) (seqI (stN cn 0 nc) kc)
                                         (set (VState.env σ) cn (cellPtr (0 , nextOf σ)))
                                         (allocM (VState.vmem σ) (cellW lay-null (suc (wsz (LF∙ G (μt (Kone ⊕f G))))))) (VState.stack σ))
            ≡ vstate (VState.frame σ) (VState.blocks σ) kc (set (VState.env σ) cn (cellPtr (0 , nextOf σ))) m₂ (VState.stack σ)
      hlt : LocState.halted (Mem.loc m₂) ≡ false
      lg  : LocState.ev-log (Mem.loc m₂) ≡ logOf σ
      rel : Σ (VRelated c r (es ∥ mmu (szμ (Kone ⊕f G) , n) (minr pl) ∷ˢ os) (suc n)
                (vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) (sets e₀ js (cellPtr (0 , nextOf σ) ∷ [])) m₂ (VState.stack σ)))
              (λ W → Inj (VRelated.v-θ W) (λ i → h i + δ (szμ (Kone ⊕f G) , n) i))
      fo  : Ctr (Mem.alloc m₂) × AllocState.frame-slots (Mem.alloc m₂) ≡ VState.frame σ × SavedOK (savedOf (Mem.alloc m₂)) (VState.stack σ)

  cons-rel : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} {h} (ρ : Root F)
               (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true)
               (cL : ℕ) (σJ : St) (fiJ : Fin σJ (proj₂ (lowM (en ∥ₙ (proj₁ (freshV 1 cL) ∷ ns₀)) c ec kk σJ)) F)
               {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {wp} (cn : ℕ) (nc : Nm) (kc : VCode ℕ) (e₀ : Env)
           → cL ≤ cn → gets (set (VState.env σ) cn (cellPtr (0 , nextOf σ))) nc ≡ just (ordW wp) → length nc ≡ wsz (LF∙ G (μt (Kone ⊕f G)))
           → (∀ {rd} → EnvN rd (VState.env σ) en es → EnvN rd e₀ en es) → (∀ {rd} → StkN rd (VState.env σ) ns₀ os → StkN rd e₀ ns₀ os)
           → cL ≤ St.fresh σJ → Below (St.fresh σJ) (proj₁ (freshV 1 cL))
           → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
           → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
           → BelowA cL en → BelowA cL ns₀
           → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → InvH (es ∥ (minr {A = One} pl ∷ˢ os)) r n h → Inj θ h → FrameOK σ → Fresh θ (nextOf σ) h
           → VV (rdOf θ σ) pl wp
           → ConsOut c r es os n σ h pl F ρ (vlow (en ∥ₙ (proj₁ (freshV 1 cL) ∷ ns₀)) ec kk ok σJ fiJ) cn nc kc e₀ (proj₁ (freshV 1 cL))
  cons-rel {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ en ns₀ ec kk ok cL σJ fiJ {pl} {wp} cn nc kc e₀
           cn≥ gc lnc etr str cJ bJ hb hf pe po be bo kr ru inv inj fok FH vvp =
    record { m₂ = m₂ ; run = proj₁ (proj₂ R2) ; hlt = h₂ ; lg = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
           ; rel = W₄ , ext-inj j nx inj FH ; fo = FO }
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      K  = cellW lay-null w
      j  = (szμ (Kone ⊕f G) , n)
      js = proj₁ (freshV 1 cL)
      e  = VState.env σ
      m  = VState.vmem σ
      H  = LocState.heapMem (Mem.loc m)
      al = Mem.alloc m
      nx = AllocState.next-heap-ref al
      θ′ = ext θ j nx
      ptr = cellPtr (0 , nx)
      e₁ = set e cn ptr
      m₁ = allocM m K
      R2  = stN-run (VState.frame σ) (VState.blocks σ) kc (VState.stack σ) cn (0 , nx) 0 nc (ordW wp) e₁ m₁
                    (set-hit e cn ptr) gc
                    (proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl)
                    (subst (length nc ≤_) (sym (size-self K nx (AllocState.block-size al)))
                           (subst (_≤ K) (sym lnc) (Data.Nat.Properties.m≤n⊔m 1 w′)))
                    ru
      m₂  = proj₁ R2
      h₂  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R2))))
      ALL : Mem.alloc m₂ ≡ Mem.alloc m₁
      ALL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
      H₂  = LocState.heapMem (Mem.loc m₂)
      L′ : VLow F c
      L′ = vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ fiJ
      e₄ = sets e₀ js (ptr ∷ [])
      σ₄ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) e₄ m₂ (VState.stack σ)
      -- the allocator grown; the heap written at the new block only
      gr : Grow al (Mem.alloc m₁)
      gr = record { g-next = Data.Nat.Properties.n≤1+n nx
                  ; g-size = λ x lt → size-miss K nx (AllocState.block-size al) x (Data.Nat.Properties.<⇒≢ lt)
                  ; g-free = λ x _ → refl }
      fm : Frm H H₂ (Mem.alloc m₁) (Mem.alloc m₂) (nx ∷ [])
      fm = record
        { h-miss = λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R2))) hl (inj₁ (Data.List.Relation.Unary.All.head q))
        ; a-size = λ x → cong (λ a → AllocState.block-size a x) ALL
        ; a-next = cong AllocState.next-heap-ref ALL
        ; a-free = λ x _ → cong (λ a → AllocState.freed a x) ALL }
      -- every value held, below the counter, off the fresh id
      v  = minr {A = One} pl
      HD  = all-held es (v ∷ˢ os) r inv
      hj : h j ≡ 0
      hj  = InvH.i-above inv j Data.Nat.Properties.≤-refl
      nj : ∀ i → 1 ≤ h i → ¬ i ≡ j
      nj i p q = Data.Nat.Properties.<⇒≢ (subst (1 ≤_) (cong h q) p) (sym hj)
      ag : ∀ i → 1 ≤ h i → θ′ i ≡ θ i
      ag i p = ext-no θ j nx i (nj i p)
      AGw : ∀ {A} (u : MV A) → Wi.WithinV h u → Agree θ θ′ u
      AGw u wi i p = ag i (wi i p)
      OFw : ∀ {A} (u : MV A) → Wi.WithinV h u → Off θ′ u (nx ∷ [])
      OFw u wi i p pos =
        (λ q → Data.Nat.Properties.<-irrefl (trans (sym (ag i (wi i p))) q) (FH i (wi i p) (subst (1 ≤_) (ag i (wi i p)) pos))) ∷ []
      HE  = proj₁ HD
      Wv  = proj₁ (proj₁ (proj₂ HD))
      HS  = proj₂ (proj₁ (proj₂ HD))
      HR  = proj₂ (proj₂ HD)
      θ′j = ext-yes θ j nx
      pv₂ : VV (θ′ , H₂ , Mem.alloc m₂) pl wp
      pv₂ = vv-frame fm (OFw pl Wv) (vv-grow gr (AGw pl Wv) vvp)
      at₂ : At H₂ (place θ′ j) 0 (ordW wp)
      at₂ = subst (λ y → At H₂ (0 , y) 0 (ordW wp)) (sym θ′j) (proj₁ (proj₂ (proj₂ R2)))
      lb₁ : LiveB (Mem.alloc m₁) nx K
      lb₁ = proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl , size-self K nx (AllocState.block-size al)
          , Data.Nat.Properties.n<1+n nx , proj₁ (proj₁ fok)
      lb₂ : LiveB (Mem.alloc m₂) (θ′ j) K
      lb₂ = subst (λ y → LiveB (Mem.alloc m₂) y K) (sym θ′j) (subst (λ a → LiveB a nx K) (sym ALL) lb₁)
      gej = freshV-ge 1 cL
      rd₄ = rdOf θ′ σ₄
      top : ValN rd₄ e₄ js (mmu j v)
      top = cellPtr (place θ′ j) ∷ []
          , subst (λ y → gets e₄ js ≡ just (cellPtr (0 , y) ∷ [])) (sym θ′j) (gets-sets-fresh e₀ 1 cL (ptr ∷ []) refl)
          , vcons pv₂ at₂ lb₂
      cfgR : CfgN rd₄ e₄ (en ∥ₙ (js ∷ ns₀)) (es ∥ mmu j v ∷ˢ os)
      cfgR = envN-sets cL js (ptr ∷ []) en es be gej
               (etr (envN-frame fm en es (allE-map OFw es HE) (envN-grow gr en es (allE-map AGw es HE) pe)))
           , ( top
             , stkN-sets cL js (ptr ∷ []) ns₀ os bo gej
                 (str (stkN-frame fm ns₀ os (allS-map OFw os HS) (stkN-grow gr ns₀ os (allS-map AGw os HS) po))) )
      W₄ : VRelated c r (es ∥ mmu j v ∷ˢ os) (suc n) σ₄
      W₄ = record
        { v-θ    = θ′
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR , ( belowA-up en be cJ , (bJ , belowA-up ns₀ bo cJ) )
        ; v-kr   = kr-frame fm (allR-map OFw r HR) (kr-grow gr (allR-map AGw r HR) kr)
        ; v-run  = h₂ }
      FO : Ctr (Mem.alloc m₂) × AllocState.frame-slots (Mem.alloc m₂) ≡ VState.frame σ × SavedOK (savedOf (Mem.alloc m₂)) (VState.stack σ)
      FO = subst (λ a → Ctr a × AllocState.frame-slots a ≡ VState.frame σ × SavedOK (savedOf a) (VState.stack σ)) (sym ALL)
             ( (s≤s z≤n , λ x le → proj₂ (proj₁ fok) x (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le))
             , proj₁ (proj₂ fok) , proj₂ (proj₂ fok))

  in-cons : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} {h} (ρ : Root F)
              (na : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
              {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {wp pad}
          → Fin σL (proj₂ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)) F
          → VState.code σ ≡ proj₁ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
          → Below (St.fresh σL) na → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
          → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → InvH (es ∥ (minr {A = One} pl ∷ˢ os)) r n h → Inj θ h → FrameOK σ
          → gets (VState.env σ) na ≡ just (SV-Tag consTag ∷ wp ++ pad) → VV (rdOf θ σ) pl wp
          → length (wp ++ pad) ≡ wsz (LF∙ G (μt (Kone ⊕f G)))
          → Res c r (es ∥ mmu (szμ (Kone ⊕f G) , n) (minr pl) ∷ˢ os) n σ h (szμ (Kone ⊕f G) , n)
  in-cons {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ na en ns₀ ec kk ok σL {pl} {wp} {pad}
          fi hc hb hf pe po bn be bo kr ru inv inj fok ga vvp lpad =
    N , σ₄ , EQ , ConsOut.rel CO , LOG , ConsOut.fo CO
      , tr-step (λ _ → res-code σ at0 tt)
          (subst (Tr (suc (length nc + 1))) (sym E₁)
             (tr-step (λ _ → tt)
                (subst (Tr (length nc + 1)) (sym E₂)
                   (tr-+ {length nc} {1} {σ₂}
                      (tr-smp (stN cn 0 nc) (jmp J r1) σ₂ refl (all-stN cn 0 nc) (len-stN cn 0 nc))
                      (subst (Tr 1) (sym (ConsOut.run CO)) (tr-1 (λ _ → tt)))))))
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      K  = cellW lay-null w
      cL = St.fresh σL
      JA = joinOf en ns₀ c ec kk ok σL na fi
      J  = bjJ F σL
      σn = JoinAt.σn JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV 1 cL)
      cn = St.fresh σn
      r1 = cn ∷ []
      e  = VState.env σ
      m  = VState.vmem σ
      nx = AllocState.next-heap-ref (Mem.alloc m)
      ptr = cellPtr (0 , nx)
      cn≥ : cL ≤ cn
      cn≥ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n cL) (JoinAt.frN JA)
      nt′ = Data.List.take w′ (Data.List.drop 1 na)
      nc  = cellOrd nt′
      gn : e (hd na) ≡ just (SV-Tag consTag)
      gn = proj₁ (hd-word na ga)
      at0 : VState.code σ ≡ brt (hd na) (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      -- 1: the branch, to the cons side
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) (valloc cn K ⨾ seqI (stN cn 0 nc) (jmp J r1)) e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₁ JA) [] (blk-at σ {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
      -- 2: the cell
      e₁ = set e cn ptr
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (seqI (stN cn 0 nc) (jmp J r1)) e₁ (allocM m K) (VState.stack σ)
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = alloc-step (VState.frame σ) (VState.blocks σ) (seqI (stN cn 0 nc) (jmp J r1)) (VState.stack σ) cn K e m ru
      -- 3: the payload's words into it, in the cell's order
      ga₁ : gets e₁ na ≡ just (SV-Tag consTag ∷ wp ++ pad)
      ga₁ = trans (gets-sets-below e cn (cn ∷ []) (ptr ∷ []) na (below-up na bn cn≥) (Data.Nat.Properties.≤-refl ∷ [])) ga
      gt : gets e₁ nt′ ≡ just wp
      gt = trans (gets-take e₁ w′ (Data.List.drop 1 na) (proj₂ (hd-word na ga₁))) (cong just (take-app wp pad w′ (vv-len vvp)))
      gc : gets e₁ nc ≡ just (ordW wp)
      gc = gets-ord e₁ nt′ gt
      lnc : length nc ≡ w′
      lnc = trans (sym (gets-len e₁ nc gc)) (trans (len-ord wp) (vv-len vvp))
      gen : All (cL ≤_) (cn ∷ [])
      gen = cn≥ ∷ []
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n cL) (JoinAt.frJ JA)
      v  = minr {A = One} pl
      px : ValN (rdOf θ σ) e na v
      px = SV-Tag consTag ∷ wp ++ pad , ga , vinr vvp lpad
      CO = cons-rel {G} {c = c} {r} {es} {os} {n} {σ} {θ} {F} {h} ρ en ns₀ ec kk ok cL σJ (JoinAt.finJ JA) {pl} {wp} cn nc (jmp J r1) e₁
             cn≥ gc lnc (envN-sets cL (cn ∷ []) (ptr ∷ []) en es be gen) (stkN-sets cL (cn ∷ []) (ptr ∷ []) ns₀ os bo gen)
             cJ (below-up js (freshV-below 1 cL) (JoinAt.frJ JA)) hb hf pe po be bo kr ru inv inj fok
             (fresh-held {nm = en ∥ₙ (na ∷ ns₀)} (pe , (px , po)) kr inv) vvp
      m₂ = ConsOut.m₂ CO
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (jmp J r1) e₁ m₂ (VState.stack σ)
      -- 4: the join
      L′ : VLow F c
      L′ = vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ (JoinAt.finJ JA)
      σ₄ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) (sets e₁ js (ptr ∷ [])) m₂ (VState.stack σ)
      E₄ : stepS P σ₃ ≡ σ₄
      E₄ = trans (jmp-at σ₃ refl (ConsOut.hlt CO))
                 (jump-at σ₃ J r1 (blk-at σ₃ {F} hb J (JoinAt.blkJ JA)) (gets-∷⁺ e₁ cn [] (set-hit e cn ptr) refl))
      N = suc (suc (length nc + 1))
      EQ : stepsS P N σ ≡ σ₄
      EQ = trans (cong (stepsS P (suc (length nc + 1))) E₁)
             (trans (cong (stepsS P (length nc + 1)) E₂)
               (trans (steps-+ (length nc) 1 σ₂) (trans (cong (stepsS P 1) (ConsOut.run CO)) E₄)))
      LOG : logOf σ₄ ≡ logOf σ
      LOG = ConsOut.lg CO

  ----------------------------------------------------------------------
  -- 3. ★ the layer's tag decides the side
  ----------------------------------------------------------------------

  in-any : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} {h} (ρ : Root F)
             (na : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
             {v : MV (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))} {ws}
         → Fin σL (proj₂ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)) F
         → VState.code σ ≡ proj₁ (muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) na (pK en ns₀ c ec kk) σL)
         → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
         → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
         → Below (St.fresh σL) na → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
         → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
         → InvH (es ∥ (v ∷ˢ os)) r n h → Inj θ h → FrameOK σ
         → gets (VState.env σ) na ≡ just ws → VV (rdOf θ σ) v ws
         → Res c r (es ∥ mmu (szμ (Kone ⊕f G) , n) v ∷ˢ os) n σ h (szμ (Kone ⊕f G) , n)
  in-any ρ na en ns₀ ec kk ok σL fi hc hb hf pe po bn be bo kr ru inv inj fok ga (vinl vone _) =
    in-nil ρ na en ns₀ ec kk ok σL fi hc hb hf pe po be bo kr ru inv inj fok (proj₁ (hd-word na ga))
  in-any ρ na en ns₀ ec kk ok σL fi hc hb hf pe po bn be bo kr ru inv inj fok ga (vinr vvp le) =
    in-cons ρ na en ns₀ ec kk ok σL fi hc hb hf pe po bn be bo kr ru inv inj fok ga vvp le

  ----------------------------------------------------------------------
  -- 4. ★ the step, and step₀'s case
  ----------------------------------------------------------------------

  step-in-null : ∀ {Δ} {ds′ : Defs Δ} {G Es S U′} {k : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {v : MV (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))} {n σ h}
               → (V : VRelated (prim ds′ (lIn {F = Kone ⊕f G}) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
               → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → FrameOK σ
               → Res k r (es ∥ mmu (szμ (Kone ⊕f G) , n) v ∷ˢ os) n σ h (szμ (Kone ⊕f G) , n)
  step-in-null record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
                      ; v-here = (hc , hb , hf , (pe , (px , po)) , (be , (bn , bo))) ; v-kr = kr ; v-run = ru } inv inj fok =
    let pp = plainAt F L refl refl refl
    in in-any ρ na en ns₀ ec kk (plainOk F L pp) σL (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bn be bo kr ru inv inj fok
              (proj₁ (proj₂ px)) (proj₂ (proj₂ px))

  -- ★ step₀'s case: a node built at a null-nil layout (the run's view: `VCode.Sim.PrimRunView.in-inv`)
  land-in-null : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {v : MV (LF∙ F₁ (μt F₁))} {w n n′ t σ h k₀}
               → muLay F₁ ≡ lay-null → (R : Run ds′ (lIn {F = F₁}) mone v n (gives w n′) t)
               → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ (lIn {F = F₁}) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
               → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-in-null {F₁ = F₁} ln R = in-land (null-inv F₁ ln) R (in-inv (prun R))
    where
      in-land : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {os : Stk S} {v : MV (LF∙ F₁ (μt F₁))} {w n n′ t σ h k₀}
              → (Σ LF λ G → F₁ ≡ Kone ⊕f G) → (R : Run ds′ (lIn {F = F₁}) mone v n (gives w n′) t)
              → (w ≡ mmu (szμ F₁ , n) v) × (n′ ≡ suc n)
                × (∀ h → play t h ≡ play (alloc (szμ F₁ , n) ∷ []) h) × (ios t ≡ ios (alloc (szμ F₁ , n) ∷ []))
              → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ (lIn {F = F₁}) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
              → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
      in-land {k = k} {r} {es} {os} {σ = σ} {h = h} {k₀ = k₀} (G , refl) R (refl , refl , pl , io) inv (base V (_ , hfk) inj hfr fok) =
        case step-in-null V (InvI.i-h inv) (inj (InvI.i-h inv)) fok of λ where
          (N , σ′ , Eq , (W , IJ) , LOG , FO , T) → case moved Eq W of λ where
            (W′ , θW′) →
              land N k₀ done refl
                (base W′ hfk
                   (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW′)
                      (inj-less IJ
                         (λ i → Data.Nat.Properties.≤-reflexive
                                  (trans (invH-unique inv′ (proj₂ (inv-stepH (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (InvI.i-h inv))) i)
                                         (cong (λ g → g i) (pl h))))))
                   hfr (subst FrameOK (sym Eq) FO))
                refl
                (trans (cong logOf Eq) (trans LOG (sym (trans (cong (λ z → logOf σ ++ Data.List.map ioEvent z) io)
                                                              (Data.List.Properties.++-identityʳ _)))))
                (Data.Nat.Properties.m≤n+m k₀ _) T
