-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyNode — plan 0.159, the other tree walks, map B41: ★★ THE LENT COPY'S CELL IS
-- THE ANSWER'S NODE (`CopyMeaning.CM.At.Mean.MNodeC`), as `MapNode` for the owned map. Each of the answer's slots read
-- off the copy's cell: a child slot `j`'s, the word the children's writes left there, the walked child's at field
-- `src j` (`KidsAt` over the walked children, `Walked.pw-zip` with the layer's children, `SumSem.kids-pw`), its answer's
-- (`MapRunFacts.slot-y`, `MapFields.kid-entry`); a word's, the copy's store of it (every own word written, `CopyStatic.CS.word-in`; the stores' fields distinct, so the last store to it is its own:
-- `CopyStores.WL.wr-hit`); the cell live where the answer is allocated.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
import Data.Bool.Base
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module MemOps)

module Once.LinCore.VCode.Arm.TreeWrite.CopyNode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_; Bt; coh)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; has)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CellWords fmt ans bw using (module CW)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module CA)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.Moved
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (PW; wks; wks-pw; pw-zip; pw-∈)
import Data.List.Membership.Propositional.Properties
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (module CS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning fmt ans bw using (module CM)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyHoles fmt ans bw using (off-inj)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStores fmt ans bw using (module WL)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-len; module SlotsOf; module View)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapFields

private
  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

  ∨-l : ∀ a b → a ≡ true → a ∨ b ≡ true
  ∨-l true b _ = refl

  ∨-r : ∀ a b → b ≡ true → a ∨ b ≡ true
  ∨-r true  b _ = refl
  ∨-r false b e = e

  in-has : ∀ {L : List ℕ} {k} → k ∈ L → has L k ≡ true
  in-has {y ∷ ys} {k} (here refl) = ∨-l (k ≡ᵇ k) (has ys k) (tT (Data.Nat.Properties.≡⇒≡ᵇ k k refl))
    where
      tT : ∀ {b} → Data.Bool.Base.T b → b ≡ true
      tT {true} _ = refl
  in-has {y ∷ ys} {k} (there m) = ∨-r (k ≡ᵇ y) (has ys k) (in-has m)

  has-nth : ∀ (ks : List ℕ) k → has ks k ≡ true → Σ ℕ λ c → nth ks c ≡ just k
  has-nth (y ∷ ys) k h = by (k ≡ᵇ y) refl h
    where
      by : ∀ b → (k ≡ᵇ y) ≡ b → b ∨ has ys k ≡ true → Σ ℕ λ c → nth (y ∷ ys) c ≡ just k
      by true  q _  = 0 , cong just (sym (Data.Nat.Properties.≡ᵇ⇒≡ k y (subst Data.Bool.Base.T (sym q) tt)))
      by false _ h′ = let (c , e) = has-nth ys k h′ in suc c , e

  nth-some : ∀ {X : Set} (xs : List X) j → j < length xs → Σ X λ y → nth xs j ≡ just y
  nth-some (y ∷ ys) zero    _        = y , refl
  nth-some (y ∷ ys) (suc j) (s≤s lt) = nth-some ys j lt

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  shiftW : ∀ {X Y : Set} {Q : X → Set} {g : X → Y} {L : List Y} {z : Y} → Σ X (λ a → Q a × (g a ∈ L)) → Σ X (λ a → Q a × (g a ∈ z ∷ L))
  shiftW (a , q , m) = a , q , there m

module CN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x : ℕ}
          (CB : CNB.CovNB U ncty ds′ G alg x) {E′} {e : MV E′} (Mc : MapCore (CNB.CovNB.fG CB) e (CNB.CovNB.c CB))
          (nA : NotFn (μt (Kone ⊕f G))) where
  C = CR.ofNB U ncty CB
  open CA U ncty C Mc nA using (T; wC; nE; LS; ansOf; module CoreAt; nth-fieldAt; module Cells; sb-word; sk-inj)
  open MapCore Mc using (yOf; slot-y)
  open CR.CovR C using (fG; fs; p; qs; kE; kidV)
  open Lowering U ncty using (module TreeWrite; cellOff; fieldAt)
  open TreeWrite x wC p qs fs using (words; kid)
  open MS U ncty x wC p qs fs G kE using (kid-var; kid-has)
  open CS U ncty x wC p qs fs using (word-in; uniq-words)
  open SlotsOf {G} using (sb; sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open CSU {FS} U ncty wordOf ldConst fr P using (CSetup; module Loop)
  open CM {FS} U ncty wordOf ldConst fr P CB Mc nA using (copyCode; module At)
  open VRelW {FS} U wordOf using (VV; Rd; vcons; LiveB; place)
  open View {FS} U wordOf fG using (SWs; SW; []; _∷_; sws-len)
  open CW {FS} U ncty wordOf using (at-ord-of)
  open CW.Layer {FS} U ncty wordOf fG using (slots-vv)
  open Rel {FS} U wordOf using (W; cellLoc)
  open Cells {FS} wordOf using (build)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; KidsAt; ka-pw)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; srcIn)

  module At′ (lok : LitOK) (oV : OpC) (popL takeL endL : ℕ)
             (plWB : all (λ w → plainE (proj₂ w)) words ≡ true)
             {frm : ℕ} {bl : List (VBlock ℕ)} {st} (S : CSetup (copyCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL takeL endL) frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS})
             (φ : Id → ℕ) (alF : AllocState {FS}) (φ0 : ∀ j → θ j ≡ 0 → φ j ≡ 0) (φ1 : ∀ j → 1 ≤ φ j → 1 ≤ θ j) where
    module AA = At lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL takeL endL plWB S θ hp₀ al₀
    open AA.LP using (module NodeAt)
    open AA.Mean φ alF φ0 φ1 using (MNodeC)

    module NodeW {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp))
                 (nv : ℕ) (h H₀ : HeapLocation → Maybe W) where
      c = place φ i
      open CoreAt i pv nv using (σc; p′; wEq; wslot; pv′; KidAt; kidAt; WordAt; wordAt)
      open NodeAt vvp at nv c using (module CO)
      open AA.OkAt vvp at nv c using (cwok)
      R : Rd
      R = φ , h , alF

      ok₀ = cwok words (λ m → m)
      WR = CO.cwrs ok₀

      -- (each own word's store: its slot's word)
      cwok-mem : ∀ ws′ (inc : ∀ {j e′} → (j , e′) ∈ ws′ → (j , e′) ∈ words) {j e′} → (j , e′) ∈ ws′
               → Σ (Σ Base ⟦_⟧b) λ by → (nth (slots fG p′) j ≡ just (sb {proj₁ by} (proj₂ by))) × ((j , wordOf (proj₂ by)) ∈ CO.cwrs (cwok ws′ inc))
      cwok-mem ((j , e′) ∷ ws′) inc (here refl) = hd (wslot (inc (here refl)))
        where
          hd : ∀ {L : List (ℕ × W)} (Wt : Σ Base λ b → Σ ⟦ b ⟧b λ d → (nth (slots fG p′) j ≡ just (sb {b} d)) × Mt σc e′ (Bt b) (mbase d))
             → Σ (Σ Base ⟦_⟧b) λ by → (nth (slots fG p′) j ≡ just (sb {proj₁ by} (proj₂ by))) × ((j , wordOf (proj₂ by)) ∈ ((j , wordOf (proj₁ (proj₂ Wt))) ∷ L))
          hd (b , d , q , _) = (b , d) , q , here refl
      cwok-mem (_ ∷ ws′) inc (there m) = shiftW (cwok-mem ws′ (λ m″ → inc (there m″)) m)

      cwrs-fst : ∀ {ws′} (ok : CO.CWOk ws′) → map proj₁ (CO.cwrs ok) ≡ map proj₁ ws′
      cwrs-fst CO.c[] = refl
      cwrs-fst (CO.c∷ {j} b y _ _ _ _ ok) = cong (j ∷_) (cwrs-fst ok)

      module WS = WL {FS} (λ j → cellLoc c (cellOff wC j))
                    (λ {a} {b} q → off-inj {U} {ncty} wC a b (cong HeapLocation.heap-offset q))
                    CO.wrC (λ _ _ → refl) (λ _ _ _ _ _ → refl)

      uqW : Unique (map proj₁ WR)
      uqW = subst Unique (sym (cwrs-fst ok₀)) uniq-words

      module Cell (tv : VV (θ , hp₀ , al₀) (mmu i (minr pv)) (treeW θ (mmu i (minr pv)) ∷ []))
                  (hW : ∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q) → h (cellLoc c k) ≡ CO.wrC H₀ WR (cellLoc c k))
                  (KA : KidsAt h c φ wC (p ∷ qs) (wks (p ∷ qs) (map src (p ∷ qs)) (SM.LayerSem.kidsN LS pv nv)))
                  (kidsV : All (λ kv → VV R (ansOf kv) (treeW φ (proj₁ kv) ∷ [])) (SM.LayerSem.kidsN LS pv nv))
                  (lv : LiveB alF (φ i) wC) where
        kidCase : ∀ j r → nth (slots fG pv′) j ≡ just (sk r) → Σ W λ w → SW R (sk r) w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        kidCase j r q = treeW φ (KidAt.v K)
                      , subst (λ r′ → VV R r′ (treeW φ (KidAt.v K) ∷ [])) (sym (KidAt.rE K)) (Data.List.Relation.Unary.All.lookup kidsV (KidAt.km K))
                      , subst (λ u → h (cellLoc c (cellOff wC j)) ≡ just (treeW φ u)) (sym vk) (proj₁ (proj₂ Z))
          where
            K = kidAt j r q
            -- the cell's slot `j`: the walked child at field `src j`, the child the layer holds there
            SL = subst (λ ks → PW (λ q′ kv → nth (slots fG pv) q′ ≡ just (sk (proj₁ kv))) ks (SM.LayerSem.kidsN LS pv nv)) (sym kE) (SM.kids-pw fG LS pv nv)
            WK = wks-pw (map src (p ∷ qs)) SL (λ m → let (k , km , ke) = Data.List.Membership.Propositional.Properties.∈-map⁻ src m in subst (_∈ p ∷ qs) (sym ke) (srcIn km))
            Z = pw-∈ (pw-zip (ka-pw KA) WK) (KidAt.jm K)
            vk : KidAt.v K ≡ proj₁ (proj₁ Z)
            vk = sk-inj (trans (sym (KidAt.at K)) (proj₂ (proj₂ Z)))

        wordCase : ∀ j {b} (d : ⟦ b ⟧b) → nth (slots fG pv′) j ≡ just (sb {b} d) → Σ W λ w → SW R (sb d) w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        wordCase j {b} d q = wordOf d , refl , trans (hW (cellOff wC j) notK) (WS.wr-hit H₀ WR uqW mm′)
          where
            Wd = wordAt j d q
            CM′ = cwok-mem words (λ m → m) (word-in (WordAt.lt Wd) (WordAt.nk Wd))
            mm′ : (j , wordOf d) ∈ WR
            mm′ = subst (λ ww → (j , ww) ∈ WR) (sym (sb-word wordOf (trans (sym (WordAt.nb Wd)) (proj₁ (proj₂ CM′))))) (proj₂ (proj₂ CM′))
            notK : ∀ {q′} → q′ ∈ p ∷ qs → ¬ cellOff wC j ≡ cellOff wC q′
            notK m e′ = t≢f (trans (sym (in-has (subst (_∈ p ∷ qs) (sym (off-inj {U} {ncty} wC j _ e′)) m))) (WordAt.nk Wd))

        slotAt : ∀ j s → nth (slots fG pv′) j ≡ just s → Σ W λ w → SW R s w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        slotAt j (sk r) q = kidCase j r q
        slotAt j (sb d) q = wordCase j d q

        BW = build {R} {λ j w → h (cellLoc c (cellOff wC j)) ≡ just w} (slots fG pv′) slotAt

        lenW : length (proj₁ BW) ≡ wC
        lenW = trans (sws-len (proj₁ (proj₂ BW))) (trans (sym (FL.layIn-len fG 0 pv′)) nE)

        cell : VV R (mmu i (minr pv′)) (treeW φ (mmu i (minr pv)) ∷ [])
        cell = vcons (slots-vv fG (proj₁ (proj₂ BW)))
                 (at-ord-of (proj₁ BW) (λ {j} {w} q → subst (λ L → h (cellLoc c (cellOff L j)) ≡ just w) (sym lenW) (proj₂ (proj₂ BW) j w q)))
                 lv

        res : VV R (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minr pv)) ∷ [])
        res = subst (λ w → VV R (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src (mmu i (minr pv)) (er w)) (treeW φ (mmu i (minr pv)) ∷ [])) (sym wEq) cell

    -- ★★ the copy's cell: the answer's node
    mnode : MNodeC
    mnode vvp at nv h H₀ tv hW KA kidsV lv = NodeW.Cell.res vvp at nv h H₀ tv hW KA kidsV lv
