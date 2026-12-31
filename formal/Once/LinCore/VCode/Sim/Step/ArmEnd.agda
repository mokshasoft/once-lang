-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ArmEnd — plan 0.159, ana Part B, B3: ★ A WHILE'S ARM ENDS. The arm's last injection is
-- lowered as nothing (`Lower.lowArmI`): its payload stays at the sum's names, the pops are names only, then the exit
-- (`inl`) or the next round's moves and test (`inr`). The image's way there: the injection, the pops (views, as their
-- types show: `While.Pops`), the round's return (`i-reti`) and its case, and for `inr` the loop again.
-- 1. the image passes an arm's pops; 2. the names do.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat
open import Data.Nat.Properties using (≤-refl; ≤-reflexive)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
import Data.List.Base
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.ArmEnd
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (LTy; _⊗t_; _⊕t_; One; Defs; LTm; linl)
open import Once.LinCore.Core.TypeEquality fmt using (eqT-refl)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; end; epop; _⨾_; prim; loop; case)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; sh-epop; _∷ⁱ_)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops; stepsI-++; loops-++)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; vw; ln; Stk; _∥_; _∣_; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; InvH; inv-stepH; module InvI)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; ios)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (NoAlloc; inj-keep; inj-less; invH-unique; Mute; mute-na; mute-nio)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inl-inv)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.VCode.Compile.While fmt bw using (Pops; p0; p1; popsC; lentShape; PopsV; pv; pvn; popsV; popsOK; consP; FinS; fin-l; fin-r; fin-o; finS)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; Nm; _∥ₙ_; Kont; module Lowering; St)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.InjFuse
import Once.LinCore.VCode.Trace.Residue
import Once.IR.Semantics.Event

------------------------------------------------------------------------
-- 1. ★ THE IMAGE PASSES AN ARM'S POPS: each a view's (no lent slot has the type `Pops` pops)
------------------------------------------------------------------------

private
  t≢f : true ≡ false → ⊥
  t≢f ()

lent-no : ∀ {E X Es} → lentShape (E ⊗t X) (E ∷ Es) ≡ false → ⊥
lent-no {E} e = t≢f (trans (sym (eqT-refl E)) e)

popSl : ∀ {Es Es′} → Pops Es Es′ → Slots Es → Slots Es′
popSl p0       es          = es
popSl (p1 e q) (vw x es)   = popSl q es
popSl (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

popsI : ∀ {T Es Es′ O} (q : Pops Es Es′) {r : Ret (Es′ ∣ O) T} (es : Slots Es) {os : Stk O} {n}
      → StepsI (popsC {O = O} q) r (es ∥ os) n [] end r (popSl q es ∥ os) n
popsI p0       es          = done
popsI (p1 e q) (vw x es)   = StepI.i-shuffle sh-epop ⟫ popsI q es
popsI (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

popsI-loops : ∀ {T Es Es′ O} (q : Pops Es Es′) {r : Ret (Es′ ∣ O) T} (es : Slots Es) {os : Stk O} {n}
            → loops (popsI q {r = r} es {os = os} {n = n}) ≡ 0
popsI-loops p0       es          = refl
popsI-loops (p1 e q) (vw x es)   = popsI-loops q es
popsI-loops (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

-- the lowering reads an arm's pops as pops (`Lower.isPops`)
private
  consP-ok : ∀ {E Es O T} {c : Codeᴵ (Es ∣ O) T} (b : Bool) (e′ : lentShape E Es ≡ b) → lentShape E Es ≡ false
           → (v : PopsV c) → popsOK v ≡ true → popsOK (consP {E} {Es} b e′ v) ≡ true
  consP-ok false e′ e (pv q) o = refl
  consP-ok false e′ e pvn    ()
  consP-ok true  e′ e v      o = ⊥-elim (t≢f (trans (sym e′) e))

pops-ok : ∀ {Es Es′ O} (q : Pops Es Es′) → popsOK (popsV (popsC {O = O} q)) ≡ true
pops-ok p0       = refl
pops-ok (p1 {E} {Es} e q) = consP-ok (lentShape E Es) refl e (popsV (popsC q)) (pops-ok q)

-- ★ a run allocating nothing keeps the placement one-to-one
inj-steps : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h θ}
          → StepsI c r m n t c′ r′ m′ n′ → InvH m r n h → NoAlloc t → Inj θ h
          → ∀ {h′} → InvH m′ r′ n′ h′ → Inj θ h′
inj-steps done inv na inj inv′ = inj-less inj (λ i → ≤-reflexive (invH-unique inv′ inv i))
inj-steps (_⟫_ {t₁ = t₁} x rest) inv na inj inv′ =
  inj-steps rest (proj₂ (inv-stepH x inv)) (++⁻ʳ t₁ na) (inj-keep x inv (++⁻ˡ t₁ na) inj (proj₂ (inv-stepH x inv))) inv′

------------------------------------------------------------------------
-- 2. ★ THE NAMES PASS THEM: the pops are names only (`Lower.lowI`'s `epop`)
------------------------------------------------------------------------

module AE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Lowering U ncty using (tlA; lowC; lowArm; isPops; withTop; topO; outsC)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (SizedN; SizedA; VRelated; module VRelated; T₀; vp-low; vp-disp; vp-halt; kr-while; wm-arm)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; land)
  open At U ncty using (vlow; exitW)
  open Md U ncty using (mK; mT₁; mT₂; mArm; lowM; plain-ok; plainNI; armPlain; if-true)
  open Once.LinCore.VCode.Sim.Step.InjFuse.IF fmt ans bw {FS} ds f ldConst fr wordOf P using (InA)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-0)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; EnvN; BelowN; BelowA)

  -- the environment's names past the pops (by `tlA`, as `Lower.lowI`'s `epop` reads them)
  popE : ∀ {Es Es′} → Pops Es Es′ → All (λ _ → Nm) Es → All (λ _ → Nm) Es′
  popE p0       en = en
  popE (p1 _ q) en = popE q (tlA en)

  popN : ∀ {Es Es′ O} → Pops Es Es′ → Nms (Es ∣ O) → Nms (Es′ ∣ O)
  popN q nm = popE q (Nms.envN nm) ∥ₙ Nms.opdN nm

  lowC-pops : ∀ {Es Es′ O} (q : Pops Es Es′) (nm : Nms (Es ∣ O)) (ec : CIn (popsC {O = O} q)) (K : Kont (Es′ ∣ O)) σ
            → lowC nm (popsC q) ec K σ ≡ K (popN q nm) σ
  lowC-pops p0       nm ec        K σ = refl
  lowC-pops (p1 _ q) nm (ei , ec) K σ = lowC-pops q (tlA (Nms.envN nm) ∥ₙ Nms.opdN nm) ec K σ

  envN-pops : ∀ {rd e Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) (es : Slots Es)
            → EnvN rd e en es → EnvN rd e (popE q en) (popSl q es)
  envN-pops p0       en       es          c       = c
  envN-pops (p1 _ q) (n ∷ en) (vw x es)   (_ , c) = envN-pops q en es c
  envN-pops (p1 e q) (n ∷ en) (ln {E₁} {X₁} {Es₁} v x es) _       = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

  belowE-pops : ∀ {c Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) → BelowA c en → BelowA c (popE q en)
  belowE-pops p0       en       b       = b
  belowE-pops (p1 _ q) (n ∷ en) (_ , b) = belowE-pops q en b

  sizedE-pops : ∀ {Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) → SizedA en → SizedA (popE q en)
  sizedE-pops p0       en       z       = z
  sizedE-pops (p1 _ q) (n ∷ en) (_ , z) = sizedE-pops q en z

  ------------------------------------------------------------------------
  -- 3. ★ inl, THE EXIT INLINE: the machine still; the image pops, returns from the round, takes its exit
  ------------------------------------------------------------------------

  private
    log-mute : ∀ (lg : List Once.IR.Semantics.Event.SigOpEvent) {t} → All Mute t → lg ≡ lg Data.List.Base.++ map ioEvent (ios t)
    log-mute lg mt = sym (trans (cong (λ z → lg Data.List.Base.++ map ioEvent z) (mute-nio mt)) (++-identityʳ lg))

    exitW-in : ∀ {E Es B S T} (F : _) (k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T) ek m x o → o ≡ true → ∀ nT σ
             → exitW F k′ ek m x o nT σ ≡ lowM nT k′ ek m σ
    exitW-in F k′ ek m x true refl nT σ = refl

    bsplitT : ∀ {ℓ} {P : Set ℓ} (b : Bool) → (b ≡ true → P) → (b ≡ false → P) → P
    bsplitT true  t f = t refl
    bsplitT false t f = f refl

  -- the arm's last `inl`, then only pops: the exit, at the payload's names past the pops
  armEnd-eq : ∀ {Δ} {ds′ : Defs Δ} {Es E Es₀ A B S} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es₀ ∣ B ∷ S))
                (cR : Codeᴵ (E ∷ Es₀ ∣ A ∷ S) (E ∷ Es₀ ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es₀ ∣ A ∷ S))
                (en : All (λ _ → Nm) Es) (na : Nm) (on : All (λ _ → Nm) S) (q : Pops Es (E ∷ Es₀)) ei ek σ
            → lowArm l₁ l₂ x cR evR nC (en ∥ₙ (na ∷ on)) (prim ds′ (linl {A = B} {B = A}) ⨾ popsC q) (ei , ek) σ
              ≡ x (popE q en ∥ₙ (na ∷ on)) σ
  armEnd-eq {B = B} l₁ l₂ x cR evR nC en na on q ei ek σ =
    trans (if-true (isPops (popsC q)) (pops-ok q)) (lowC-pops q (en ∥ₙ (na ∷ on)) ek (λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′) σ)

  private
    exit-core : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV B} {w : MV (B ⊕t A)}
                  {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
              → (q : Pops Es Es′) → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t)
              → (w ≡ minl a) × (n′ ≡ n) × All Mute t → InvI (es ∥ a ∷ˢ os) r n h
              → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
              → InA (VRelated.v-pt (BaseR.rel b))
              → (Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ k₀ → X) → X → X
    exit-core {ds′ = ds′} {es = es} {a = a} {os = os} {σ = σ} {k₀ = k₀} q R (refl , refl , mt) inv
      (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (na ∷ on)) (ei , ek) (mArm l₁ l₂ x xg cR evR nC) ok σA fi)
                   ; v-here = (hc , hb , hfm , (ce , co) , (be , bo))
                   ; v-kr = kr-while {cnt = cnt} {k′ = k′} _ (vlow nmL (eb , ekL) mL okL σL fiL) wl sz (wm-arm AB) krL
                   ; v-run = ru }
            hf inj ((hfk , hfl) , hfr₀) fok) ia toL jmp =
      bsplitT (outsC cR Data.Nat.≡ᵇ 1) (λ eo →
        let nT  = popE q en ∥ₙ (na ∷ on)
            eqL = trans (armEnd-eq l₁ l₂ x cR evR nC en na on q ei ek σA)
                        (exitW-in F k′ ekL mL (Data.List.Base.length (St.blks σL)) (outsC cR Data.Nat.≡ᵇ 1) eo nT σA)
            ok′ = plain-ok mL (loop {cnt = cnt} cR) k′ ekL (plainNI mL {i = loop {cnt = cnt} cR} {c = k′} {ec = ekL} refl refl refl) okL
            fi′ = subst (λ z → Fin σA (proj₂ z) F) eqL fi
            path = stepsI-++ (popsI q es) (StepI.i-reti ⟫ (StepI.i-case₁ ⟫ done))
            ih  = InvI.i-h inv
            inj′ = λ {h′} inv′ → inj-steps (StepI.i-prim R ⟫ path) ih (Data.List.Relation.Unary.All.Properties.++⁺ (mute-na mt) Data.List.Relation.Unary.All.[])
                                            (inj ih) {h′} inv′
        in toL (land 0 k₀ path refl
                 (base (record { v-θ = θ ; v-pt = vp-low ρ (vlow nT ekL mL ok′ σA fi′)
                               ; v-here = (trans hc (cong proj₁ eqL) , hb , hfm , (envN-pops q en es ce , co) , (belowE-pops q en be , bo))
                               ; v-kr = krL ; v-run = ru })
                       hfk inj′ hfr₀ fok)
                 (sym (cong (_+ k₀) (trans (loops-++ (popsI q es) (StepI.i-reti ⟫ (StepI.i-case₁ ⟫ done))) (cong (_+ 0) (popsI-loops q es)))))
                 (log-mute _ mt) ≤-refl (tr-0 {σ})))
        (λ _ → jmp)
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) () toL jmp
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) () toL jmp
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) () toL jmp

  -- ★ inl then only pops, the exit inline: a landing at the loop's continuation (`jmp`: the exit a jump, owed)
  arm-exit : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV B} {w : MV (B ⊕t A)}
               {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
           → (q : Pops Es Es′) → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
           → InA (VRelated.v-pt (BaseR.rel b))
           → (Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ k₀ → X) → X → X
  arm-exit q R inv b ia toL jmp = exit-core q R (inl-inv (prun R)) inv b ia toL jmp

  ------------------------------------------------------------------------
  -- 4. ★ AN ARM'S END, BY ITS CODE (`Md.armPlain` false): the last `inl` then only pops (§3, the exit inline); else
  -- given back (`rest`: the exit a jump, the last `inr`, an injection rolled into a node)
  ------------------------------------------------------------------------

  private
    endP : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {k : Codeᴵ (Es ∣ (B ⊕t A) ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV B}
             {w : MV (B ⊕t A)} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
         → (v : PopsV k) → popsOK v ≡ true
         → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
         → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
         → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X) → X → X
    endP (pv q) e R inv b ia toL rest = arm-exit q R inv b ia toL rest
    endP pvn    () R inv b ia toL rest

    endF : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {v : MV A}
             {w : MV B} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
         → (fs : FinS (prim ds′ g)) → armPlain (prim ds′ g) k fs ≡ false
         → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
         → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
         → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X) → X → X
    endF {k = k} fin-l ap R inv b ia toL rest = bsplitT (isPops k) (λ e → endP (popsV k) e R inv b ia toL rest) (λ _ → rest)
    endF fin-r ap R inv b ia toL rest = rest
    endF fin-o () R inv b ia toL rest

  arm-end : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {v : MV A}
              {w : MV B} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
          → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
          → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
          → armPlain (prim ds′ g) k (finS (prim ds′ g)) ≡ false
          → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X) → X → X
  arm-end {ds′ = ds′} {g = g} R inv b ia ap toL rest = endF (finS (prim ds′ g)) ap R inv b ia toL rest

