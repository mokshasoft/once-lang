-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.SitePoint — plan 0.159 arm 3 (foldl) B: ★ AN ACCUMULATOR SITE, THE CALLER'S SIDE
-- (`Sim.Step.CallPoint`'s form). At a related site (`unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c`, `Lowering.SiteView`)
-- whose key has an entry, the machine is at `vcall (nameA j) as (c ∷ []) ⨾ cK` (`PointLowering.siteNext`): the
-- arguments' names hold the viewed entry's words, then the pair's (the structure's and the accumulator's); and whatever
-- the callee does to the memory, if it only frees blocks no other value of the caller holds, the caller is related at
-- the site's end with the result's word at the fresh name `c`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; cong)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Sim.Step.SitePoint
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Bt; LTy; _⊕t_; Fn; many; μt)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.Lower fmt bw using (nameOf; nameA; idx)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.Step.CallPoint

module SS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; siteNext; codeOf)
  open Md U ncty using (mK; mT₁; mT₂; mArm; isK; isj-map)
  open Lowering U ncty using (lowC; lowI; siteK; accFn₀; accFn; accNamed)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; freshV-ge; freshV-below; gets-sets-fresh)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; envN-sets; stkN-sets; envN-see; belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame; AllR)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (AllE; AllS)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)

  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (OneW; ow-int; ow-bool)

  -- a site's result of one word: `OneW`'s, or a node's (plan 0.159 arm 4: a list accumulator, its cell's pointer)
  data SiteW : LTy → Set where
    sw-one : ∀ {R} → OneW R → SiteW R
    sw-mu  : ∀ {F} → SiteW (μt F)

  -- ★ a related site point, the caller's side
  record AtSite {E Es S U′ X g B R} (κ : Key (bsig (just E) X (Fn many g B R))) (k : Codeᴵ (E ∷ Es ∣ R ∷ S) U′) (r : Ret U′ T₀)
                (es : Slots (E ∷ Es)) (v : MV X) (a : MV B) (os : Stk S) (σ : VState) (θ : Id → ℕ) : Set where
    field
      κ∈   : (bsig (just E) X (Fn many g B R) , κ) ∈ allK U
      aE aV : Nm
      c    : ℕ
      cK   : VCode ℕ
      at-code : VState.code σ ≡ vcall (nameA (idx κ∈)) (aE ++ aV) (c ∷ []) ⨾ cK
      argE : ValN (rdOf θ σ) (VState.env σ) aE (see es)
      argV : ValN (rdOf θ σ) (VState.env σ) aV (mpair v a)
      after : ∀ (x : MV R) (w : W) → (∀ {R} → VV R x (w ∷ [])) → (m′ : Mem) → ∀ {L} n′
            → Frm (heapOf σ) (LocState.heapMem (Mem.loc m′)) (Mem.alloc (VState.vmem σ)) (Mem.alloc m′) L
            → OffE θ L es → OffS θ L os → OffR θ L r → LocState.halted (Mem.loc m′) ≡ false
            → VRelated k r (es ∥ x ∷ˢ os) n′
                (vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) c w) m′ (VState.stack σ))
      after-θ : ∀ (x : MV R) w (vv : ∀ {R} → VV R x (w ∷ [])) (m′ : Mem) {L} n′ fm oe os′ or hm′ → VRelated.v-θ (after x w vv m′ {L} n′ fm oe os′ or hm′) ≡ θ
      -- ★ (plan 0.159 arm 4) a value of cells: its words at a new placement θ′, which puts every held id where θ did,
      -- the allocator grown (`Grow`), then the heap written off the held values (`Frm`)
      afterL : ∀ (θ′ : Id → ℕ) {al₁} → Grow (Mem.alloc (VState.vmem σ)) al₁
             → AllE (Agree θ θ′) es → AllS (Agree θ θ′) os → AllR (Agree θ θ′) r
             → ∀ (x : MV R) (w : W) (m′ : Mem) {L} n′
             → VV (θ′ , LocState.heapMem (Mem.loc m′) , Mem.alloc m′) x (w ∷ [])
             → Frm (heapOf σ) (LocState.heapMem (Mem.loc m′)) al₁ (Mem.alloc m′) L
             → OffE θ′ L es → OffS θ′ L os → OffR θ′ L r → LocState.halted (Mem.loc m′) ≡ false
             → VRelated k r (es ∥ x ∷ˢ os) n′
                 (vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) c w) m′ (VState.stack σ))
      afterL-θ : ∀ θ′ {al₁} gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → VRelated.v-θ (afterL θ′ {al₁} gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′) ≡ θ′

  at-site : ∀ {E Es S U′ X g B R} {κ : Key (bsig (just E) X (Fn many g B R))} {k : Codeᴵ (E ∷ Es ∣ R ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots (E ∷ Es)} {v : MV X} {a : MV B} {os : Stk S} {n σ}
          → SiteW R → Data.Maybe.Base.is-just (accFn₀ κ) ≡ true
          → (V : VRelated (unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ k) r (es ∥ mpair v a ∷ˢ os) n σ) → InK (VRelated.v-pt V)
          → AtSite κ k r es v a os σ (VRelated.v-θ V)
  at-site {E = E} {Es = Es} {X = X} {B = B} {R = R} {κ = κ} {k = k} {es = es} {os = os} {σ = σ} ow ej
    V@record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (e₀ , (ei , ec)) (mK kk kg) ok σL fi)
             ; v-here = (hc , hb , hf , (pe , (pV , pOs)) , ((bE , bEs) , (bV , bOs))) ; v-kr = kr ; v-run = ru } isK =
    atJ ow (accFn (idx ei) κ) refl (trans (isj-map (accNamed (idx ei)) (accFn₀ κ)) ej)
    where
      c₀ = St.fresh σL
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      ecc = proj₂ (proj₂ (proj₂ ec))
      dflt = lowI nm unpair e₀ (λ nm′ σ′ → lowC nm′ (call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ k) (ei , ec) kk σ′) σL
      up : c₀ ≤ suc c₀
      up = Data.Nat.Properties.n≤1+n c₀
      -- the key's entry, as a value: the site's code its call
      atJ : SiteW R → ∀ m → accFn (idx ei) κ ≡ m → Data.Maybe.Base.is-just m ≡ true → AtSite κ k _ es _ _ os σ θ
      atJ (sw-one ow-int) (just g₀) eq _ =
        record
          { κ∈ = ei ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
          ; at-code = trans hc′ (Next.at Nx)
          ; argE = envN-see nE nEs es pe
          ; argV = pV
          ; after = λ x w vv m′ {L} n′ fm oe os′ or hm′ → record
              { v-θ    = θ
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe pe)
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ pOs) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or kr
              ; v-run  = hm′ }
          ; after-θ = λ x w vv m′ {L} n′ fm oe os′ or hm′ → refl
          ; afterL = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → record
              { v-θ    = θ′
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe (envN-grow gr (nE ∷ nEs) es ae pe))
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ (stkN-grow gr nOs os as pOs)) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or (kr-grow gr ar kr)
              ; v-run  = hm′ }
          ; afterL-θ = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → refl }
        where
          hc′ : VState.code σ ≡ proj₁ (siteK nm nE (idx ei) k ecc kk σL (just g₀) dflt)
          hc′ = trans hc (cong (λ q → proj₁ (siteK nm nE (idx ei) k ecc kk σL q dflt)) eq)
          Nx = siteNext F nm nE (idx ei) ecc kg σL (just g₀) dflt refl (subst (λ q → Fin σL (proj₂ (siteK nm nE (idx ei) k ecc kk σL q dflt)) F) eq fi)
      atJ (sw-one ow-bool) (just g₀) eq _ =
        record
          { κ∈ = ei ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
          ; at-code = trans hc′ (Next.at Nx)
          ; argE = envN-see nE nEs es pe
          ; argV = pV
          ; after = λ x w vv m′ {L} n′ fm oe os′ or hm′ → record
              { v-θ    = θ
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe pe)
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ pOs) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or kr
              ; v-run  = hm′ }
          ; after-θ = λ x w vv m′ {L} n′ fm oe os′ or hm′ → refl
          ; afterL = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → record
              { v-θ    = θ′
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe (envN-grow gr (nE ∷ nEs) es ae pe))
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ (stkN-grow gr nOs os as pOs)) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or (kr-grow gr ar kr)
              ; v-run  = hm′ }
          ; afterL-θ = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → refl }
        where
          hc′ : VState.code σ ≡ proj₁ (siteK nm nE (idx ei) k ecc kk σL (just g₀) dflt)
          hc′ = trans hc (cong (λ q → proj₁ (siteK nm nE (idx ei) k ecc kk σL q dflt)) eq)
          Nx = siteNext F nm nE (idx ei) ecc kg σL (just g₀) dflt refl (subst (λ q → Fin σL (proj₂ (siteK nm nE (idx ei) k ecc kk σL q dflt)) F) eq fi)
      atJ sw-mu (just g₀) eq _ =
        record
          { κ∈ = ei ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
          ; at-code = trans hc′ (Next.at Nx)
          ; argE = envN-see nE nEs es pe
          ; argV = pV
          ; after = λ x w vv m′ {L} n′ fm oe os′ or hm′ → record
              { v-θ    = θ
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe pe)
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ pOs) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or kr
              ; v-run  = hm′ }
          ; after-θ = λ x w vv m′ {L} n′ fm oe os′ or hm′ → refl
          ; afterL = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → record
              { v-θ    = θ′
              ; v-pt   = vp-low ρ (Next.L′ Nx)
              ; v-here = refl , hb , hf
                       , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                             (envN-frame fm (nE ∷ nEs) es oe (envN-grow gr (nE ∷ nEs) es ae pe))
                         , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                           , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ (stkN-grow gr nOs os as pOs)) ) )
                       , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                         , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
              ; v-kr   = kr-frame fm or (kr-grow gr ar kr)
              ; v-run  = hm′ }
          ; afterL-θ = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → refl }
        where
          hc′ : VState.code σ ≡ proj₁ (siteK nm nE (idx ei) k ecc kk σL (just g₀) dflt)
          hc′ = trans hc (cong (λ q → proj₁ (siteK nm nE (idx ei) k ecc kk σL q dflt)) eq)
          Nx = siteNext F nm nE (idx ei) ecc kg σL (just g₀) dflt refl (subst (λ q → Fin σL (proj₂ (siteK nm nE (idx ei) k ecc kk σL q dflt)) F) eq fi)
  at-site ow ej record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } ()
  at-site ow ej record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } ()
  at-site ow ej record { v-pt = vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _) } ()
