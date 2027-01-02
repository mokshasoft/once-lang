-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.FnRunMap — plan 0.159 arm 5 (list-map) B2(c): ★★ THE OWNED MAP'S RUN AT ITS NAME
-- (`Sim.Step.ListCall.LC.ListFnRun`), `Arm.Walk.FnRunRev`'s form. Where the cover read the map (`Arm.ListMap.Cover.CovM`)
-- and its name finds the in-place loop (`Cover.CM.arm-map`): the call runs the loop (`Arm.ListMap.Call.MC.Call.callRun`,
-- its step `Arm.ListMap.StepRun.MS.Word.stepM`) over the pairs the core's fold computes (`Arm.ListMap.Pairs.mapR-pairs`);
-- the answer is the list's own word, its cells the walked ones, their heads rewritten (`Loop.ML.lseg-map`), placed at a
-- placement of its own (`Arm.Walk.Assign.assign`: the answer's ids at the walked cells' blocks in order, its nil at 0).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.ListMap.FnRunMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; owns)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; serial; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; vld; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-δ; occ; assign-map; assign-off; assign-in; assign-inj;
  nilId; occ-le1; nil-off; held-nil; off-held; ids-held; ids-length)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
open import Once.LinCore.VCode.Arm.ListMap.CoreRun fmt ans bw using (module Induction)
open import Once.LinCore.VCode.Arm.ListMap.Pairs fmt ans bw using (mapR-pairs)
open import Once.LinCore.VCode.Arm.ListMap.Cover fmt bw using (MapRead; module MapRead)
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.Call
import Once.LinCore.VCode.Arm.ListMap.Loop
import Once.LinCore.VCode.Arm.ListMap.StepRun
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Walk.ChainVV
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Step.ListCall
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords

module FM {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (named; seqI)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-last)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg; Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; vv-live)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; LiveB)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.Step.ListCall.LC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListFnRun)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.Walk.ChainVV.CV fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (wCell; lseg-vv; lseg-ext; ser-in; all-at; place-ser; place-map)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (heads-elems)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (dist; lift; x0)
  open Once.LinCore.VCode.Arm.ListMap.Cover.CM fmt bw U ncty using (CovM; module CovM; inPlace; stepM)
  open Once.LinCore.VCode.Arm.ListMap.Loop.ML fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (mapH; mapH-miss; lseg-map)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; seqI-++; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)

  -- ★ the owned map's core run: the fold's (`Induction.foldM`)
  orunM : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b₂ E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
        → MapRead ds′ alg → ∀ e v n → RecOutW ds′ pa owns alg e v n
  orunM {ds′ = ds′} {pa = pa} {alg = alg} R e v n =
    Induction.MOut.ro (Induction.foldM ds′ pa alg tt (MapRead.nilA R) (MapRead.consA R) e v n)

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    one≰0 : 1 ≤ 0 → ⊥
    one≰0 ()

    map-∘ : ∀ {A B C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ a → g (h a)) xs
    map-∘ g h []       = refl
    map-∘ g h (x ∷ xs) = cong (g (h x) ∷_) (map-∘ g h xs)

    len-map : ∀ {A B : Set} (h : A → B) (xs : List A) → length (map h xs) ≡ length xs
    len-map h []       = refl
    len-map h (x ∷ xs) = cong suc (len-map h xs)

  -- ★★ THE OWNED MAP'S RUN at its name
  module Owned (lok : LitOK) (oV : OpC) where

    fnRunMap : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b₂ E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
                 (j : ℕ) (C : CovM ds′ alg) (pl : plainE (MapRead.h (CovM.R C)) ≡ true)
             → findFn Pv (e-fn (nameOf j))
               ≡ just (named j (inPlace j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (stepM (wsz E) (CovM.is C) (CovM.v C)) (CovM.fr′ C)))
             → ListFnRun ds′ pa alg (orunM (CovM.R C)) (nameOf j)
    fnRunMap {ds′ = ds′} {b₁} {b₂} {E} {pa} {alg} j C pl fF frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ e v n eg vE vX CLv U1 hm =
      N , mF , xw , RUN , LE , TR
      where
        R = CovM.R C
        isC = CovM.is C
        vC = CovM.v C
        frC = CovM.fr′ C
        hC = CovM.hC C
        h = MapRead.h R
        xN = wsz E
        fl = 6 + xN
        ps = upTo xN ++ xN ∷ []
        MO = Induction.foldM ds′ pa alg tt (MapRead.nilA R) (MapRead.consA R) e v n
        w = RecOutW.w (Induction.MOut.ro MO)
        PR = mapR-pairs (MapRead.hOwn R) (Induction.MOut.mr MO)
        prs = proj₁ PR
        P1 : map proj₁ prs ≡ elems v
        P1 = proj₁ (proj₂ PR)
        P2 : elems w ≡ map proj₂ prs
        P2 = proj₁ (proj₂ (proj₂ PR))

        -- the step: `h`'s code between the element's load and its store
        drx : ¬ suc xN ≡ xN
        drx e′ = Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.n<1+n xN) (sym e′)
        module WD = Once.LinCore.VCode.Arm.ListMap.StepRun.MS.Word fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Ok; gw; hw; stepC; stepM)
        F = named j (inPlace j xN ps (stepM xN isC vC) frC)
        flc : fl + 0 < fl + 2
        flc = Data.Nat.Properties.+-monoʳ-< fl (s≤s z≤n)
        xlt : xN < fl + 2
        xlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (suc xN) 5) (Data.Nat.Properties.m≤m+n fl 2)
        rlt : suc xN < fl + 2
        rlt = Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (suc xN) 4) (Data.Nat.Properties.≤-reflexive refl))) (Data.Nat.Properties.m≤m+n fl 2)
        xnf : ¬ xN ≡ fl + 0
        xnf = dist xN (x0 xN) (lift 6 xN 0) (λ ())
        rnf : ¬ suc xN ≡ fl + 0
        rnf = dist xN (sym (Data.Nat.Properties.+-comm xN 1)) (lift 6 xN 0) (λ ())
        stepW : ∀ frm bl st → _
        stepW frm bl st = WD.stepM lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st xN (suc xN) fl (fl + 2) drx {b₁} {b₂} h isC vC frC hC pl flc xlt rlt xnf rnf
        module CL = Once.LinCore.VCode.Arm.ListMap.Call.MC.Call fmt ans bw {FS} U ncty wordOf ldConst fr Pv
                      F (nameOf j) xN (suc xN) drx (WD.stepC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) 0 [] [] xN (suc xN) fl (fl + 2) drx {b₁} {b₂} h isC vC frC hC pl flc xlt rlt xnf rnf)
                      (WD.hw lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) 0 [] [] xN (suc xN) fl (fl + 2) drx {b₁} {b₂} h isC vC frC hC pl flc xlt rlt xnf rnf)
                      (WD.gw lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) 0 [] [] xN (suc xN) fl (fl + 2) drx {b₁} {b₂} h isC vC frC hC pl flc xlt rlt xnf rnf)
                      (WD.Ok lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) 0 [] [] xN (suc xN) fl (fl + 2) drx {b₁} {b₂} h isC vC frC hC pl flc xlt rlt xnf rnf)
                      stepW fF refl refl
                      (cong (λ cd → just (vblock [] (vld (fl + 0) xN 1 ⨾ cd)))
                            (seqI-++ (isC ++ vst xN 1 vC ∷ []) _ _))
                      refl refl using (callRun; module Res)

        -- the call's words: the list's the parameter `xN`'s
        EX : sets ∅ ps (wsE ++ xw ∷ []) xN ≡ just xw
        EX = sets-last ∅ (upTo xN) wsE xN xw (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))

        -- the list's segment, its heads the pairs' old words
        rdm = LocState.heapMem (Mem.loc m₀)
        isV = map (place θ) (ids v)
        LSv = vv-lseg vX
        SGv : LSeg rdm xw (heads v) isV
        SGv = subst (λ y → LSeg rdm y (heads v) isV) (sym (∷-inj (proj₁ (proj₂ LSv)))) (proj₂ (proj₂ LSv))
        HV : heads v ≡ map (λ p → wordOf (proj₁ p)) prs
        HV = trans (heads-elems v) (trans (cong (map wordOf) (sym P1)) (map-∘ wordOf proj₁ prs))
        SGp : LSeg rdm xw (map (λ p → wordOf (proj₁ p)) prs) isV
        SGp = subst (λ hs → LSeg rdm xw hs isV) HV SGv

        CALL = CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c (wsE ++ xw ∷ []) prs isV {xw} eg EX SGp CLv (proj₂ (proj₂ (proj₂ PR))) hm
        N = CL.Res.N CALL
        mF = CL.Res.m′ CALL
        RUN = CL.Res.run CALL
        HP = CL.Res.hp CALL
        AL : Mem.alloc mF ≡ Mem.alloc m₀
        AL = CL.Res.al CALL
        TR = CL.Res.tr CALL

        -- ★ the answer's placement: its cells at the walked cells' blocks, in order; its nil at 0
        Bv = serials isV
        dθ : Id → ℕ
        dθ i = sel (nilId w ≟ᵢ i) 0 (θ i)
        θ′ = assign (ids w) Bv dθ

        lenP : ∀ l → length (serials (map (place θ) l)) ≡ length l
        lenP []      = refl
        lenP (k ∷ l) = cong suc (lenP l)
        LEN : length (ids w) ≡ length Bv
        LEN = trans (ids-length w) (trans (cong length P2) (trans (len-map proj₂ prs)
                (trans (sym (len-map proj₁ prs)) (trans (cong length P1) (trans (sym (ids-length v)) (sym (lenP (ids v))))))))
        MAP : map θ′ (ids w) ≡ Bv
        MAP = assign-map (ids w) Bv dθ (occ-le1 w U1) LEN

        z0 : θ′ (nilId w) ≡ 0
        z0 = trans (assign-off (ids w) Bv dθ (nilId w) (nil-off w U1)) (sel-yes refl (nilId w ≟ᵢ nilId w) 0 (θ (nilId w)))
        occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (ids w)
        occ-pos i hh q = by (occ i (ids w)) refl
          where
            by : ∀ k → occ i (ids w) ≡ k → 1 ≤ occ i (ids w)
            by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) (trans (assign-off (ids w) Bv dθ i o) (sel-yes (held-nil w i hh o) (nilId w ≟ᵢ i) 0 (θ i))) q))
            by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)

        keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
        keep i z = trans (assign-off (ids w) Bv dθ i (proj₁ (off-held w i z))) (sel-δ (nilId w ≟ᵢ i) (proj₂ (off-held w i z)) 0 (θ i))
        injW : ∀ i j′ → 1 ≤ cnt w i → 1 ≤ cnt w j′ → 1 ≤ θ′ i → θ′ i ≡ θ′ j′ → i ≡ j′
        injW i j′ hi hj q e′ = assign-inj (ids w) Bv dθ LEN (Cells.c-uniq CLv) i j′ (occ-pos i hi q) (occ-pos j′ hj (subst (1 ≤_) e′ q)) e′
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ v (nxt m₀) (θ′ i)
        plc i hh q = let (k , mk , ek) = ser-in θ (ids v) (assign-in (ids w) Bv dθ i LEN (occ-pos i hh q))
                     in inj₁ (k , ids-held v mk , ek)

        -- ★ the answer's words: the walked cells, their heads the images
        HW : heads w ≡ map (λ p → wordOf (proj₂ p)) prs
        HW = trans (heads-elems w) (trans (cong (map wordOf) P2) (map-∘ wordOf proj₂ prs))
        PW : map (place θ′) (ids w) ≡ isV
        PW = trans (place-map θ′ (ids w)) (trans (cong (map (λ b′ → (0 , b′))) MAP) (place-ser θ (ids v)))
        H′ = LocState.heapMem (Mem.loc mF)
        RS = lseg-map (λ p → wordOf (proj₁ p)) (λ p → wordOf (proj₂ p)) rdm prs isV (Cells.c-uniq CLv) SGp
        LS′ : LSeg H′ xw (heads w) (map (place θ′) (ids w))
        LS′ = subst (λ hs → LSeg H′ xw hs (map (place θ′) (ids w))) (sym HW)
                (subst (LSeg H′ xw (map (λ p → wordOf (proj₂ p)) prs)) (sym PW)
                  (lseg-ext HP (map (λ p → wordOf (proj₂ p)) prs) isV RS))
        live : ∀ {x} → LiveB (Mem.alloc m₀) x (wCell b₁) → LiveB (Mem.alloc mF) x (wCell b₂)
        live {x} = subst (λ al → LiveB al x (wCell b₂)) (sym AL)
        LVall : All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b₂)) Bv
        LVall = all-at θ (ids v) (Data.List.Relation.Unary.All.map live (vv-live vX))
        LVw : All (λ i → LiveB (Mem.alloc mF) (θ′ i) (wCell b₂)) (ids w)
        LVw = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b₂))) (sym MAP) LVall)

        -- the frame: the walked cells' heads written, the allocator as it was
        FMr : Frm rdm H′ (Mem.alloc m₀) (Mem.alloc mF) Bv
        FMr = record { h-miss = λ hl d → trans (HP hl) (mapH-miss rdm isV (map (λ p → wordOf (proj₂ p)) prs) hl d)
                     ; a-size = λ x → cong (λ al → AllocState.block-size al x) AL
                     ; a-next = cong AllocState.next-heap-ref AL
                     ; a-free = λ x _ → cong (λ al → AllocState.freed al x) AL }
        WRT : All (OldOrNew θ v (nxt m₀)) Bv
        WRT = all-at θ (ids v) (Data.List.Relation.Unary.All.tabulate λ {k} mk → inj₁ (k , ids-held v mk , refl))

        LE : ListEnd m₀ mF θ v n w xw
        LE = record { θ′ = θ′ ; al₁ = Mem.alloc m₀ ; L = Bv ; vv = lseg-vv w LS′ z0 LVw
                    ; keepθ = keep ; injW = injW ; plc = plc
                    ; gr = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }
                    ; fm = FMr ; wrt = WRT ; hlt = CL.Res.hlt CALL ; log = CL.Res.log CALL
                    ; slots = cong AllocState.frame-slots AL ; saved = cong savedOf AL
                    ; kfree′ = λ x _ → cong (λ al → AllocState.freed al x) AL }
