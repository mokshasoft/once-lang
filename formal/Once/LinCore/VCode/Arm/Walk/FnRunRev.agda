-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.FnRunRev — plan 0.159 arm 4 (rev) B2(d): ★★ THE OWNED REVERSING WALK'S RUN AT ITS NAME
-- (`Sim.Step.WalkSiteL.WalkFnRunL`), for a list's owned fold the push reader read (`Arm.Walk.CoverRev.PushRead`): the
-- entry is `AccWalkCode.listReuse` (`CoverRev.accR`), its call runs by `Arm.Walk.CallReuse.callRun`, the walked cells
-- relinked one by one onto the accumulator's chain (`Arm.Walk.LoopReuse.relinkH`); the core's run
-- (`Arm.Walk.CoreRun.Induction.siteRun`) leaves the heads reversed onto the accumulator's (`Arm.Walk.CorePush.walk-push`).
-- The answer's words: its cells' ids placed at the walked cells' blocks, reversed, then the accumulator's
-- (`Arm.Walk.Assign.assign`), its nil at 0 — the relinked chain (`Arm.Walk.ChainVV.relink-seg`, `lseg-vv`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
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

module Once.LinCore.VCode.Arm.Walk.FnRunRev (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mone; Id; wsz; serial; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (module Induction; module InductionB)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (walk-push; elems-er; elemsE; revOnto; revOnto-map; revOnto-length; ∈-revOnto; all-revOnto; uniq-revOnto)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-δ; occ; assign-map; assign-off; assign-in; assign-inj;
  nilId; occ-le1; nil-off; held-nil; off-held; ids-held; ids-length)
open import Once.LinCore.VCode.Arm.Walk.CoverRev fmt bw using (PushRead; module PushReadAt)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
import Once.LinCore.VCode.Arm.Walk.CoverRev
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Arm.Walk.LoopReuse
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.ChainVV
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords

module FR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-++; sets-miss; sets-last; sets-snoc)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg; Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; vv-live)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; LiveB; vpair)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkFnRunL; WalkFnRunBL; ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (pushH; lastF; freshs; alK; push-seg; push-off; fresh-length; fresh-place; fresh-above; fresh-below; fresh-uniq;
           alK-next; alK-freed; alK-size; alK-fresh; alK-slots; alK-savedOf)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.Walk.ChainVV.CV fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (wCell; lseg-vv; relink-seg; lseg-ext; relink-miss; ser-in; all-at; place-ser; place-map)
  open Once.LinCore.VCode.Arm.Walk.LoopReuse.WR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (relinkH; lastP)
  open Once.LinCore.VCode.Arm.Walk.CoverRev.CR fmt bw U ncty using (CovR; module CovR; module CodeR; accR; accRB)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (heads-elems)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (dist; lift; x0)

  -- ★ the owned reversing walk's core run: the site's (`Induction.siteRun`)
  orunR : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath}
            {alg : Tm Γ′ E (LF∙ (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
        → PushRead ds′ alg → ∀ e v a n → WalkOut ds′ pa owns alg e v a n
  orunR {ds′ = ds′} {pa = pa} {alg = alg} R e v a n =
    Induction.SiteOut.wo (Induction.siteRun ds′ pa alg nilA nilL nilO consA consL consO refl tt e v a n)
    where open PushReadAt R

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    one≰0 : 1 ≤ 0 → ⊥
    one≰0 ()

  -- what holds of the blocks holds of the cells at them
  unser : ∀ {P : ℕ → Set} l → All P (serials l) → All (λ j → P (serial j)) l
  unser []      _                                   = Data.List.Relation.Unary.All.[]
  unser (k ∷ l) (p Data.List.Relation.Unary.All.∷ ps) = p Data.List.Relation.Unary.All.∷ unser l ps

  -- ★★ THE OWNED REVERSING WALK'S RUN at its name
  module Owned (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                    → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRunR : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath}
                   {alg : Tm Γ′ E (LF∙ (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
                   (p : (bsig (just E) (μt (LIST b)) (Fn many g (μt (LIST b)) (μt (LIST b))) , kfold {at = pa} ds′ (LIST b) alg) ∈ allK U)
                   (C : CovR ds′ alg)
               → WalkFnRunL ds′ pa alg (orunR (CovR.R C)) (nameA (idx p))
    walkFnRunR {ds′ = ds′} {b = b} {E = E} {g = g} {pa = pa} {alg = alg} p C
               frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw wa θ e v a n eg vE vX vA CLv CLa OFF IA _ U1 hm =
      N , mF , wR , RUN , LE , TR
      where
        open PushReadAt (CovR.R C)
        xN = wsz E
        module K = CodeR b true xN using (psA; walkR; module AW)
        acc = K.AW.acc
        pac : acc ≡ xN + 5
        pac = lift 3 xN 2
        SO = Induction.siteRun ds′ pa alg nilA nilL nilO consA consL consO refl tt e v a n
        w = WalkOut.w (Induction.SiteOut.wo SO)
        EP = walk-push (Induction.SiteOut.wr SO)

        -- the parameters' words: the view's, then the list's and the accumulator's
        WS3 = sets-++ ∅ (upTo xN) (xN ∷ acc ∷ []) wsE (xw ∷ wa ∷ []) (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        PS : (K.psA ++ acc ∷ []) ≡ upTo xN ++ xN ∷ acc ∷ []
        PS = Data.List.Properties.++-assoc (upTo xN) (xN ∷ []) (acc ∷ [])
        e₁ = sets ∅ (upTo xN) wsE
        SETS : sets ∅ (K.psA ++ acc ∷ []) (wsE ++ xw ∷ wa ∷ []) ≡ set (set e₁ xN xw) acc wa
        SETS = trans (cong (λ qs → sets ∅ qs (wsE ++ xw ∷ wa ∷ [])) PS) WS3
        EX = trans (cong (λ en → en xN) SETS) (trans (set-miss (set e₁ xN xw) acc wa xN (dist xN (x0 xN) pac (λ ()))) (set-hit e₁ xN xw))
        EA = trans (cong (λ en → en acc) SETS) (set-hit (set e₁ xN xw) acc wa)

        -- the list's and the accumulator's segments
        rdm = LocState.heapMem (Mem.loc m₀)
        isV = map (place θ) (ids v)
        isA = map (place θ) (ids a)
        LSv = vv-lseg vX
        LSa = vv-lseg vA
        SGv : LSeg rdm xw (heads v) isV
        SGv = subst (λ y → LSeg rdm y (heads v) isV) (sym (∷-inj (proj₁ (proj₂ LSv)))) (proj₂ (proj₂ LSv))
        SGa : LSeg rdm wa (heads a) isA
        SGa = subst (λ y → LSeg rdm y (heads a) isA) (sym (∷-inj (proj₁ (proj₂ LSa)))) (proj₂ (proj₂ LSa))

        -- ★ the call
        F = accNamed (idx p) K.walkR
        module CRm = Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call)
        module CL = CRm.Call F (nameA (idx p)) xN (suc xN) acc
                      (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.n<1+n xN)) (dist xN pac (x0 xN) (λ ())) (dist xN pac (sym (Data.Nat.Properties.+-comm xN 1)) (λ ()))
                      (fPa p (accR {pa = pa} C)) refl refl refl using (callRun)
        CALL = CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c (wsE ++ xw ∷ wa ∷ []) (heads v) isV {xw} {wa} eg EX EA SGv CLv hm
        N = proj₁ CALL
        mF = proj₁ (proj₂ CALL)
        RUN = proj₁ (proj₂ (proj₂ CALL))
        HP = proj₁ (proj₂ (proj₂ (proj₂ CALL)))
        AL : Mem.alloc mF ≡ Mem.alloc m₀
        AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))
        HL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL)))))
        LG = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        wR = lastP wa isV

        -- ★ the answer's placement: its cells at the walked cells' blocks reversed, then the accumulator's; its nil at 0
        Bv = serials isV
        Ba = serials isA
        Bs = revOnto Bv Ba
        dθ : Id → ℕ
        dθ i = sel (nilId w ≟ᵢ i) 0 (θ i)
        θ′ = assign (ids w) Bs dθ

        lenP : ∀ l → length (serials (map (place θ) l)) ≡ length l
        lenP []      = refl
        lenP (k ∷ l) = cong suc (lenP l)
        lenS : ∀ u → length (serials (map (place θ) (ids u))) ≡ length (ids u)
        lenS u = lenP (ids u)
        LEN : length (ids w) ≡ length Bs
        LEN = trans (ids-length w) (trans (cong length (elems-er w)) (trans (cong length EP)
                (trans (revOnto-length (elems v) (elemsE (er a))) (trans (cong₂ _+_ LV LA) (sym (revOnto-length Bv Ba))))))
          where
            LV = trans (sym (ids-length v)) (sym (lenS v))
            LA = trans (cong length (sym (elems-er a))) (trans (sym (ids-length a)) (sym (lenS a)))
        MAP : map θ′ (ids w) ≡ Bs
        MAP = assign-map (ids w) Bs dθ (occ-le1 w U1) LEN

        -- the accumulator's cells off block 0, the list's apart from them
        POSa : ∀ {k} → k ∈ ids a → 1 ≤ θ k
        POSa mk = proj₂ (proj₂ (proj₂ (Data.List.Relation.Unary.All.lookup (vv-live vA) mk)))
        APs : All (λ x → All (λ y → ¬ x ≡ y) Ba) Bv
        APs = Data.List.Relation.Unary.All.tabulate λ {x} mx → Data.List.Relation.Unary.All.tabulate λ {y} my e →
                by (ser-in θ (ids v) mx) (ser-in θ (ids a) my) e
          where
            by : ∀ {x y} → Σ Id (λ i → i ∈ ids v × x ≡ θ i) → Σ Id (λ k → k ∈ ids a × y ≡ θ k) → x ≡ y → ⊥
            by (i , mi , ex) (k , mk , ey) e =
              Data.List.Relation.Unary.All.lookup (OFF k (ids-held a mk) (POSa mk)) (Data.List.Membership.Propositional.Properties.∈-map⁺ θ mi)
                (trans (sym ey) (trans (sym e) ex))
        UBs = uniq-revOnto (Cells.c-uniq CLv) (Cells.c-uniq CLa) APs

        z0 : θ′ (nilId w) ≡ 0
        z0 = trans (assign-off (ids w) Bs dθ (nilId w) (nil-off w U1)) (sel-yes refl (nilId w ≟ᵢ nilId w) 0 (θ (nilId w)))
        occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (ids w)
        occ-pos i h q = by (occ i (ids w)) refl
          where
            by : ∀ k → occ i (ids w) ≡ k → 1 ≤ occ i (ids w)
            by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) (trans (assign-off (ids w) Bs dθ i o) (sel-yes (held-nil w i h o) (nilId w ≟ᵢ i) 0 (θ i))) q))
            by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)

        keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
        keep i z = trans (assign-off (ids w) Bs dθ i (proj₁ (off-held w i z))) (sel-δ (nilId w ≟ᵢ i) (proj₂ (off-held w i z)) 0 (θ i))
        injW : ∀ i j → 1 ≤ cnt w i → 1 ≤ cnt w j → 1 ≤ θ′ i → θ′ i ≡ θ′ j → i ≡ j
        injW i j hi hj q e = assign-inj (ids w) Bs dθ LEN UBs i j (occ-pos i hi q) (occ-pos j hj (subst (1 ≤_) e q)) e
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ (mpair v a) (nxt m₀) (θ′ i)
        plc i h q = by (∈-revOnto Bv Ba (assign-in (ids w) Bs dθ i LEN (occ-pos i h q)))
          where
            by : θ′ i ∈ Bv ⊎ θ′ i ∈ Ba → OldOrNew θ (mpair v a) (nxt m₀) (θ′ i)
            by (inj₁ m) = let (k , mk , ek) = ser-in θ (ids v) m
                          in inj₁ (k , Data.Nat.Properties.≤-trans (ids-held v mk) (Data.Nat.Properties.m≤m+n (cnt v k) (cnt a k)) , ek)
            by (inj₂ m) = let (k , mk , ek) = ser-in θ (ids a) m
                          in inj₁ (k , Data.Nat.Properties.≤-trans (ids-held a mk) (Data.Nat.Properties.m≤n+m (cnt a k) (cnt v k)) , ek)

        -- ★ the answer's words: the relinked chain
        HW : heads w ≡ revOnto (heads v) (heads a)
        HW = trans (heads-elems w) (trans (cong (map wordOf) (trans (elems-er w) EP))
               (trans (revOnto-map wordOf (elems v) (elemsE (er a)))
                 (cong₂ revOnto (sym (heads-elems v)) (trans (cong (map wordOf) (sym (elems-er a))) (sym (heads-elems a))))))
        PW : map (place θ′) (ids w) ≡ revOnto isV isA
        PW = trans (place-map θ′ (ids w)) (trans (cong (map (λ b′ → (0 , b′))) MAP)
               (trans (revOnto-map (λ b′ → (0 , b′)) Bv Ba) (cong₂ revOnto (place-ser θ (ids v)) (place-ser θ (ids a)))))
        APi : All (λ j → All (λ k → ¬ serial j ≡ serial k) isA) isV
        APi = Data.List.Relation.Unary.All.map (unser isA) (unser isV APs)
        RS = relink-seg rdm (heads v) isV wa SGv (Cells.c-uniq CLv) SGa APi
        H′ = LocState.heapMem (Mem.loc mF)
        LS′ : LSeg H′ wR (heads w) (map (place θ′) (ids w))
        LS′ = subst (λ hs → LSeg H′ wR hs (map (place θ′) (ids w))) (sym HW)
                (subst (LSeg H′ wR (revOnto (heads v) (heads a))) (sym PW) (lseg-ext HP (revOnto (heads v) (heads a)) (revOnto isV isA) RS))
        live : ∀ {x} → LiveB (Mem.alloc m₀) x (wCell b) → LiveB (Mem.alloc mF) x (wCell b)
        live {x} = subst (λ al → LiveB al x (wCell b)) (sym AL)
        LVall : All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b)) Bs
        LVall = all-revOnto (all-at θ (ids v) (Data.List.Relation.Unary.All.map live (vv-live vX)))
                            (all-at θ (ids a) (Data.List.Relation.Unary.All.map live (vv-live vA)))
        LVw : All (λ i → LiveB (Mem.alloc mF) (θ′ i) (wCell b)) (ids w)
        LVw = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b))) (sym MAP) LVall)

        -- the frame: the walked cells' links written, the allocator as it was
        FM : Frm rdm H′ (Mem.alloc m₀) (Mem.alloc mF) Bv
        FM = record { h-miss = λ hl d → trans (HP hl) (relink-miss rdm isV wa hl d)
                    ; a-size = λ x → cong (λ al → AllocState.block-size al x) AL
                    ; a-next = cong AllocState.next-heap-ref AL
                    ; a-free = λ x _ → cong (λ al → AllocState.freed al x) AL }
        WRT : All (OldOrNew θ (mpair v a) (nxt m₀)) Bv
        WRT = all-at θ (ids v) (Data.List.Relation.Unary.All.tabulate λ {k} mk →
                inj₁ (k , Data.Nat.Properties.≤-trans (ids-held v mk) (Data.Nat.Properties.m≤m+n (cnt v k) (cnt a k)) , refl))

        LE : ListEnd m₀ mF θ (mpair v a) n w wR
        LE = record { θ′ = θ′ ; al₁ = Mem.alloc m₀ ; L = Bv ; vv = lseg-vv w LS′ z0 LVw
                    ; keepθ = keep ; injW = injW ; plc = plc
                    ; gr = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }
                    ; fm = FM ; wrt = WRT ; hlt = HL ; log = LG
                    ; slots = cong AllocState.frame-slots AL ; saved = cong savedOf AL
                    ; kfree′ = λ x _ → cong (λ al → AllocState.freed al x) AL }
