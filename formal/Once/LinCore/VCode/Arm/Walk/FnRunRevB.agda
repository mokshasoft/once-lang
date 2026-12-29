-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.FnRunRevB — plan 0.159 arm 4 (rev) B2(d), lent: ★★ THE LENT REVERSING WALK'S RUN AT ITS
-- NAME (`Sim.Step.WalkSiteL.WalkFnRunBL`): the entry `AccWalkCode.listLent` at the build (`CoverRev.accRB`), its call
-- `Arm.Walk.CallReuse.CallL.callRunL` (a fresh cell a node, `Arm.Walk.LoopLent`); the answer's cells at the fresh blocks
-- reversed, then the accumulator's (`Arm.Walk.Assign.assign`), its words the fresh cells onto the accumulator's chain
-- (`LoopLent.push-seg`). The owned walk's: `Arm.Walk.FnRunRev`. Below, its header's account of the owned one:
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

module Once.LinCore.VCode.Arm.Walk.FnRunRevB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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

module FB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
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

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    one≰0 : 1 ≤ 0 → ⊥
    one≰0 ()

  -- what holds of the blocks holds of the cells at them
  unser : ∀ {P : ℕ → Set} l → All P (serials l) → All (λ j → P (serial j)) l
  unser []      _                                   = Data.List.Relation.Unary.All.[]
  unser (k ∷ l) (p Data.List.Relation.Unary.All.∷ ps) = p Data.List.Relation.Unary.All.∷ unser l ps

  -- ★ the lent reversing walk's core run: the site's (`InductionB.siteRunB`)
  orunRB : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (shapeF (LIST b)) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
         → PushRead ds′ alg → ∀ ev v a n → WalkOut ds′ pa (borrows p) alg ev v a n
  orunRB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} R (mpair vl e) mone a n =
    InductionB.SiteOutB.wo (InductionB.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO refl tt e vl a n)
    where open PushReadAt R

  -- ★★ THE LENT REVERSING WALK'S RUN at its name
  module Lent (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                   → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRunRB : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath} {p : lentOn ≡ true}
                    {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (shapeF (LIST b)) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
                    (q : (bsig (just (μt (LIST b) ⊗t E)) One (Fn many g (μt (LIST b)) (μt (LIST b))) , kbfold {at = pa} ds′ (LIST b) p alg) ∈ allK U)
                    (C : CovR ds′ alg)
                → WalkFnRunBL ds′ pa p alg (orunRB (CovR.R C)) (nameA (idx q))
    walkFnRunRB {ds′ = ds′} {b = b} {E = E} {g = g} {pa = pa} {p = p} {alg = alg} q C
                frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) wa θ (mpair vl e) a n eg (vpair {wa = wl} {we} vL vE) vA CLa IA CT U1 hm =
      N , mF , wR , RUN , LE , TR
      where
        open PushReadAt (CovR.R C)
        xN = wsz E
        module K = CodeR b false xN
        acc = K.AW.acc
        pac : acc ≡ xN + 5
        pac = lift 3 xN 2
        pt : suc xN ≡ xN + 1
        pt = sym (Data.Nat.Properties.+-comm xN 1)
        pm : 2 + xN ≡ xN + 2
        pm = sym (Data.Nat.Properties.+-comm xN 2)
        pfb : K.AW.flds + 0 ≡ xN + 3
        pfb = lift 3 xN 0
        SO = InductionB.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO refl tt e vl a n
        w = WalkOut.w (InductionB.SiteOutB.wo SO)
        EP = walk-push (InductionB.SiteOutB.wr SO)
        rdm = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀

        -- the list's segment, below the counter
        isL = map (place θ) (ids vl)
        isA = map (place θ) (ids a)
        LS = vv-lseg vL
        xw = proj₁ LS
        WL : wl ≡ xw ∷ []
        WL = proj₁ (proj₂ LS)
        SG : LSeg rdm xw (heads vl) isL
        SG = proj₂ (proj₂ LS)
        LSa = vv-lseg vA
        SGa : LSeg rdm wa (heads a) isA
        SGa = subst (λ y → LSeg rdm y (heads a) isA) (sym (∷-inj (proj₁ (proj₂ LSa)))) (proj₂ (proj₂ LSa))
        BL : All (λ j → serial j Data.Nat.< nx) isL
        BL = Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.map (λ lv → proj₁ (proj₂ (proj₂ lv))) (vv-live vL))
        BA : All (λ j → serial j Data.Nat.< nx) isA
        BA = Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.map (λ lv → proj₁ (proj₂ (proj₂ lv))) (vv-live vA))

        -- the parameters' words: the node's, the view's, then the accumulator's
        prm = (xN ∷ upTo xN) ++ acc ∷ []
        LENp : length (xN ∷ upTo xN) ≡ length (xw ∷ we)
        LENp = cong suc (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        WSq : (wl ++ we) ++ wa ∷ [] ≡ (xw ∷ we) ++ wa ∷ []
        WSq = cong (λ z → (z ++ we) ++ wa ∷ []) WL
        EA = trans (cong (λ ws → sets ∅ prm ws acc) WSq) (sets-last ∅ (xN ∷ upTo xN) (xw ∷ we) acc wa LENp)
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX = trans (cong (λ ws → sets ∅ prm ws xN) WSq)
               (trans (cong (λ en → en xN) (sets-snoc ∅ (xN ∷ upTo xN) (xw ∷ we) acc wa LENp))
                 (trans (set-miss (sets ∅ (xN ∷ upTo xN) (xw ∷ we)) acc wa xN (dist xN (x0 xN) pac (λ ())))
                   (trans (sets-miss (set ∅ xN xw) (upTo xN) we xN UP) (set-hit ∅ xN xw))))

        -- ★ the call
        F = accNamed (idx q) K.walkRB
        module CRm = Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        module CL = CRm.CallL F (nameA (idx q)) xN (suc xN) (2 + xN) (K.AW.flds + 0) acc
                      (dist xN (x0 xN) pm (λ ())) (dist xN pm pfb (λ ())) (dist xN pac pfb (λ ())) (dist xN pac pm (λ ()))
                      (dist xN (x0 xN) pac (λ ())) (dist xN (x0 xN) pfb (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pt (λ ()))
                      (fPa q (accRB {pa = pa} {p = p} C)) refl refl refl
        CALL = CL.callRunL frm₀ bl₀ cK st₀ e₀ m₀ as c ((wl ++ we) ++ wa ∷ []) (heads vl) isL {xw} {wa} eg EX EA SG BL (proj₂ CT) hm
        N = proj₁ CALL
        mF = proj₁ (proj₂ CALL)
        RUN = proj₁ (proj₂ (proj₂ CALL))
        HP = proj₁ (proj₂ (proj₂ (proj₂ CALL)))
        AL : Mem.alloc mF ≡ alK (heads vl) al₀
        AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))
        HL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL)))))
        LG = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        hs = heads vl
        wR = lastF nx wa hs

        -- ★ the answer's placement: its cells at the fresh blocks reversed, then the accumulator's; its nil at 0
        Fb = serials (freshs nx hs)
        Ba = serials isA
        Bs = revOnto Fb Ba
        dθ : Id → ℕ
        dθ i = sel (nilId w ≟ᵢ i) 0 (θ i)
        θ′ = assign (ids w) Bs dθ

        lenP : ∀ l → length (serials (map (place θ) l)) ≡ length l
        lenP []      = refl
        lenP (k ∷ l) = cong suc (lenP l)
        LEN : length (ids w) ≡ length Bs
        LEN = trans (ids-length w) (trans (cong length (elems-er w)) (trans (cong length EP)
                (trans (revOnto-length (elems vl) (elemsE (er a))) (trans (cong₂ _+_ LV LA) (sym (revOnto-length Fb Ba))))))
          where
            LV = sym (trans (fresh-length nx hs) (trans (cong length (heads-elems vl)) (Data.List.Properties.length-map wordOf (elems vl))))
            LA = trans (cong length (sym (elems-er a))) (trans (sym (ids-length a)) (sym (lenP (ids a))))
        MAP : map θ′ (ids w) ≡ Bs
        MAP = assign-map (ids w) Bs dθ (occ-le1 w U1) LEN

        APs : All (λ x → All (λ y → ¬ x ≡ y) Ba) Fb
        APs = Data.List.Relation.Unary.All.map (λ {x} le → Data.List.Relation.Unary.All.tabulate λ {y} my e →
                let (k , mk , ey) = ser-in θ (ids a) my
                in Data.Nat.Properties.<⇒≱ (subst (Data.Nat._< nx) (sym ey) (proj₁ (proj₂ (proj₂ (Data.List.Relation.Unary.All.lookup (vv-live vA) mk)))))
                                           (subst (nx ≤_) e le))
                (fresh-above nx hs)
        UBs = uniq-revOnto (fresh-uniq nx hs) (Cells.c-uniq CLa) APs

        z0 : θ′ (nilId w) ≡ 0
        z0 = trans (assign-off (ids w) Bs dθ (nilId w) (nil-off w U1)) (sel-yes refl (nilId w ≟ᵢ nilId w) 0 (θ (nilId w)))
        occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (ids w)
        occ-pos i h q′ = by (occ i (ids w)) refl
          where
            by : ∀ k → occ i (ids w) ≡ k → 1 ≤ occ i (ids w)
            by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) (trans (assign-off (ids w) Bs dθ i o) (sel-yes (held-nil w i h o) (nilId w ≟ᵢ i) 0 (θ i))) q′))
            by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)
        keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
        keep i z = trans (assign-off (ids w) Bs dθ i (proj₁ (off-held w i z))) (sel-δ (nilId w ≟ᵢ i) (proj₂ (off-held w i z)) 0 (θ i))
        injW : ∀ i j → 1 ≤ cnt w i → 1 ≤ cnt w j → 1 ≤ θ′ i → θ′ i ≡ θ′ j → i ≡ j
        injW i j hi hj q′ e′ = assign-inj (ids w) Bs dθ LEN UBs i j (occ-pos i hi q′) (occ-pos j hj (subst (1 ≤_) e′ q′)) e′
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ (mpair mone a) (nxt m₀) (θ′ i)
        plc i h q′ = by (∈-revOnto Fb Ba (assign-in (ids w) Bs dθ i LEN (occ-pos i h q′)))
          where
            by : θ′ i ∈ Fb ⊎ θ′ i ∈ Ba → OldOrNew θ (mpair mone a) (nxt m₀) (θ′ i)
            by (inj₁ m) = inj₂ (Data.List.Relation.Unary.All.lookup (fresh-above nx hs) m)
            by (inj₂ m) = let (k , mk , ek) = ser-in θ (ids a) m in inj₁ (k , ids-held a mk , ek)

        -- ★ the answer's words: the fresh cells, then the accumulator's chain
        HW : heads w ≡ revOnto (heads vl) (heads a)
        HW = trans (heads-elems w) (trans (cong (map wordOf) (trans (elems-er w) EP))
               (trans (revOnto-map wordOf (elems vl) (elemsE (er a)))
                 (cong₂ revOnto (sym (heads-elems vl)) (trans (cong (map wordOf) (sym (elems-er a))) (sym (heads-elems a))))))
        PW : map (place θ′) (ids w) ≡ revOnto (freshs nx hs) isA
        PW = trans (place-map θ′ (ids w)) (trans (cong (map (λ b′ → (0 , b′))) MAP)
               (trans (revOnto-map (λ b′ → (0 , b′)) Fb Ba) (cong₂ revOnto (fresh-place nx hs) (place-ser θ (ids a)))))
        RS = push-seg rdm nx wa hs SGa BA
        H′ = LocState.heapMem (Mem.loc mF)
        LS′ : LSeg H′ wR (heads w) (map (place θ′) (ids w))
        LS′ = subst (λ hs′ → LSeg H′ wR hs′ (map (place θ′) (ids w))) (sym HW)
                (subst (LSeg H′ wR (revOnto (heads vl) (heads a))) (sym PW) (lseg-ext HP (revOnto hs (heads a)) (revOnto (freshs nx hs) isA) RS))

        alF = alK hs al₀
        liveA : ∀ {x} → LiveB al₀ x (wCell b) → LiveB alF x (wCell b)
        liveA {x} (fz , sz , lt , ps) =
          trans (alK-freed hs al₀ x) fz , trans (alK-size hs al₀ x lt) sz
          , subst (x Data.Nat.<_) (sym (alK-next hs al₀)) (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.m≤n+m nx (length hs))) , ps
        liveF : All (λ b′ → LiveB alF b′ (wCell b)) Fb
        liveF = Data.List.Relation.Unary.All.tabulate λ {x} mx →
                  trans (alK-freed hs al₀ x) (proj₂ CT x (Data.List.Relation.Unary.All.lookup (fresh-above nx hs) mx))
                , Data.List.Relation.Unary.All.lookup (alK-fresh hs al₀) mx
                , subst (x Data.Nat.<_) (sym (alK-next hs al₀)) (Data.List.Relation.Unary.All.lookup (fresh-below nx hs) mx)
                , Data.Nat.Properties.≤-trans (proj₁ CT) (Data.List.Relation.Unary.All.lookup (fresh-above nx hs) mx)
        live : ∀ {x} → LiveB alF x (wCell b) → LiveB (Mem.alloc mF) x (wCell b)
        live {x} = subst (λ al → LiveB al x (wCell b)) (sym AL)
        LVall : All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b)) Bs
        LVall = Data.List.Relation.Unary.All.map live
                  (all-revOnto liveF (all-at θ (ids a) (Data.List.Relation.Unary.All.map liveA (vv-live vA))))
        LVw : All (λ i → LiveB (Mem.alloc mF) (θ′ i) (wCell b)) (ids w)
        LVw = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b))) (sym MAP) LVall)

        -- the frame: the fresh cells written, the allocator bumped a cell
        FM : Frm rdm H′ (Mem.alloc mF) (Mem.alloc mF) Fb
        FM = record { h-miss = λ hl d → trans (HP hl) (push-off rdm nx wa hs hl d)
                    ; a-size = λ x → refl ; a-next = refl ; a-free = λ x _ → refl }
        GR : Grow al₀ (Mem.alloc mF)
        GR = record { g-next = subst (nx ≤_) (sym (trans (cong AllocState.next-heap-ref AL) (alK-next hs al₀))) (Data.Nat.Properties.m≤n+m nx (length hs))
                    ; g-size = λ x lt → trans (cong (λ al → AllocState.block-size al x) AL) (alK-size hs al₀ x lt)
                    ; g-free = λ x _ → trans (cong (λ al → AllocState.freed al x) AL) (alK-freed hs al₀ x) }

        LE : ListEnd m₀ mF θ (mpair mone a) n w wR
        LE = record { θ′ = θ′ ; al₁ = Mem.alloc mF ; L = Fb ; vv = lseg-vv w LS′ z0 LVw
                    ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR
                    ; fm = FM ; wrt = Data.List.Relation.Unary.All.map inj₂ (fresh-above nx hs) ; hlt = HL ; log = LG
                    ; slots = trans (cong AllocState.frame-slots AL) (alK-slots hs al₀)
                    ; saved = trans (cong savedOf AL) (alK-savedOf hs al₀)
                    ; kfree′ = λ x _ → trans (cong (λ al → AllocState.freed al x) AL) (alK-freed hs al₀ x) }
