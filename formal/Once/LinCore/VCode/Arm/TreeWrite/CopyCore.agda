-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCore — plan 0.159, the other tree walks, map B42: ★ WHAT A TREE MAP'S CORE RUN
-- GIVES AT A NODE, whichever run it is. `MapCore`: the answer at a subtree and counter (`run`), the counters (`cnt`), a
-- node's layer of answers (`yOf`: its words the node's, `same-y`, `word-y`; each child its answer at the counter the walk
-- meets it at, `slot-y`), the node's normal form standing for its answer at that layer (`node-mt`) — the owned map's
-- `MapRunFacts.MRF`/`MapRun.map-node-mt` give one, the lent map's `MapRunFactsB` another. Over it, at a cover's reading
-- (`CoverRead.CR.CovR`), the node's answer read field by field (`CA.CoreAt`, as `MapMeaning.MM.CoreAt` for the owned
-- run): its layer each field's term's (`FM`), an own symbol the machine's (`tr-at`), a copy word's slot a word, its
-- term's value (`wslot`), a symbol's place (`mtvar`), a word's slot no child's (`notKid`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
import Data.Bool.Base
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.List.Properties
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue)

module Once.LinCore.VCode.Arm.TreeWrite.CopyCore (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_; Bt; coh)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; has; own)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; module Asg; Mt; m-var)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; σS)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-len; module SlotsOf; module View)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns; layerSem)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (module CS)
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.Shape

-- ★ a tree map's core run, at a node
record MapCore {E G} (fG : Flat G) (e : MV E) (c : SV) : Set where
  field
    run     : MV (μt (Kone ⊕f G)) → ℕ → MV (μt (Kone ⊕f G))
    cnt     : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ
    yOf     : MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → MV (LF∙ G (μt (Kone ⊕f G)))
    same-y  : ∀ pv nv n″ → Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF.SameB fmt ans bw {G} fG (yOf pv nv) (NVG.mapY fG noAns cnt e fG pv n″)
    word-y  : ∀ pv nv {j b} {h : ⟦ b ⟧b} → nth (SlotsOf.slots {G} fG pv) j ≡ just (SlotsOf.sb {G} {b} h)
            → nth (SlotsOf.slots {G} fG (yOf pv nv)) j ≡ just (SlotsOf.sb {G} {b} h)
    slot-y  : ∀ pv nv {j v} → nth (SlotsOf.slots {G} fG pv) j ≡ just (SlotsOf.sk {G} v)
            → Σ ℕ λ n′ → (nth (SlotsOf.slots {G} fG (yOf pv nv)) j ≡ just (SlotsOf.sk {G} (run v n′))) × ((v , n′) ∈ NVG.kidsN fG noAns cnt e fG pv nv)

-- ★ the node's normal form standing for its answer at that layer (at every node a map's; at a kept node a prune's)
NodeMt : ∀ {E G} {fG : Flat G} {e : MV E} {c : SV} → MapCore fG e c → Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Set
NodeMt {G = G} {fG} {c = c} M i pv nv =
  Mt (σT (layInT fG 0 (MapCore.yOf M pv nv))) c (μt (Kone ⊕f G)) (MapCore.run M (mmu i (minr pv)) nv)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

  sk-inj′ : ∀ {G} {v v′ : MV (μt (Kone ⊕f G))} → just (SlotsOf.sk {G} v) ≡ just (SlotsOf.sk {G} v′) → v ≡ v′
  sk-inj′ refl = refl

  not-t : ∀ {b} → Data.Bool.Base.not b ≡ true → b ≡ false
  not-t {false} _ = refl

  nth-some : ∀ {X : Set} (xs : List X) j → j < length xs → Σ X λ y → nth xs j ≡ just y
  nth-some (y ∷ ys) zero    _         = y , refl
  nth-some (y ∷ ys) (suc j) (s≤s lt) = nth-some ys j lt

  has-nth : ∀ (ks : List ℕ) k → has ks k ≡ true → Σ ℕ λ c → nth ks c ≡ just k
  has-nth (y ∷ ys) k h = by (k ≡ᵇ y) refl h
    where
      by : ∀ b → (k ≡ᵇ y) ≡ b → b ∨ has ys k ≡ true → Σ ℕ λ c → nth (y ∷ ys) c ≡ just k
      by true  q _  = 0 , cong just (sym (Data.Nat.Properties.≡ᵇ⇒≡ k y (subst Data.Bool.Base.T (sym q) tt)))
      by false _ h′ = let (c , e) = has-nth ys k h′ in suc c , e

module CA (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          {G : LF} {x : ℕ} (C : CR.CovR U ncty G x)
          {E′} {e : MV E′} (M : MapCore (CR.CovR.fG C) e (CR.CovR.c C)) (nA : NotFn (μt (Kone ⊕f G)))
          (cut : Id → MV (LF∙ G (μt (Kone ⊕f G))) → MV (μt (Kone ⊕f G))) where
  open CR.CovR C using (fG; fs; p; qs; kE; wE; kidV; ok; cE; fsE)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; mvs)
  module RPm = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw (CR.CovR.fG C) src cut
  open MapCore M using (run; cnt; yOf; same-y; slot-y)
  open Lowering U ncty using (module TreeWrite; cellOff; fieldAt)
  open SlotsOf {G} using (Slot; sb; sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (FMts; mt-fields; fmts-nth; fmts-len; own-tr; sk-kid; kid-entry)

  T : LTy
  T = μt (Kone ⊕f G)

  wC : ℕ
  wC = wCT G

  nE : proj₂ (layIn G 0) ≡ wC
  nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst Data.Bool.Base.T (sym wE) tt)

  open TreeWrite x wC p qs fs using (words; kid)
  open MS U ncty x wC p qs fs G kE using (kid-has; kid-src; module Placed)
  open CS U ncty x wC p qs fs using (mem-words)

  LS : SM.LayerSem fG
  LS = layerSem fG cnt e

  -- ★ the answer at a subtree: the run's, at the subtree's names, each child slot `q` at the walked child `src q`
  ansOf : MV T × ℕ → MV T
  ansOf (v , n) = RPm.relabP v (er (run v n))

  nth-fieldAt : ∀ (vs : List SV) j → j < length vs → nth vs j ≡ just (fieldAt vs j)
  nth-fieldAt (v ∷ vs) zero    _        = refl
  nth-fieldAt (v ∷ vs) (suc j) (s≤s lt) = nth-fieldAt vs j lt

  -- (a field's offset in a cell of `w` words, inside it)
  off-in : ∀ {j w} → j < w → cellOff w j < 1 ⊔ w
  off-in {j} {w} lt = by (suc j ≡ᵇ w) refl
    where
      by : ∀ b → (suc j ≡ᵇ w) ≡ b → (if b then 0 else suc j) < 1 ⊔ w
      by true  _ = Data.Nat.Properties.m≤m⊔n 1 w
      by false q = Data.Nat.Properties.≤-trans
                     (Data.Nat.Properties.≤∧≢⇒< lt (λ eq → subst Data.Bool.Base.T q (Data.Nat.Properties.≡⇒≡ᵇ (suc j) w eq)))
                     (Data.Nat.Properties.m≤n⊔m 1 w)

  -- ★ an own symbol: the machine's for the core's
  tr-at : ∀ pv nv {k A d} → own (kidsOf G 0) (proj₂ (layIn G 0)) (sv-var k) ≡ true
        → Asg.at (σT (layInT fG 0 (yOf pv nv))) k A d → Asg.at (σS (SM.LayerSem.syms LS pv nv)) k A d
  tr-at pv nv o (nf , m) = own-tr fG 0 (yOf pv nv) (NVG.mapY fG noAns cnt e fG pv nv) (same-y pv nv nv) m (not-t (∧-r o))

  -- ★ the core's answer at a node: a node, its layer each field's term's
  module CoreAt (i : Id) (pv : MV (LF∙ G T)) (nv : ℕ) (nm : NodeMt M i pv nv) where
    σc : Asg
    σc = σT (layInT fG 0 (yOf pv nv))

    NM = Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-node fmt ans bw
           (subst (λ c′ → Mt σc c′ T (run (mmu i (minr pv)) nv)) cE nm)

    opaque
      p′ : MV (LF∙ G T)
      p′ = proj₁ (proj₂ NM)

      wEq : run (mmu i (minr pv)) nv ≡ mmu (proj₁ NM) (minr p′)
      wEq = proj₁ (proj₂ (proj₂ NM))

      FM : FMts σc fs (slots fG p′)
      FM = mt-fields fG fsE (proj₂ (proj₂ (proj₂ NM)))

      -- ★ a copy word's slot: a word, the core's value of its term
      wslot : ∀ {j e′} → (j , e′) ∈ words → Σ Base λ b → Σ ⟦ b ⟧b λ d → (nth (slots fG p′) j ≡ just (sb {b} d)) × Mt σc e′ (Bt b) (mbase d)
      wslot {j} {e′} m = by (nth-some (slots fG p′) j (subst (j <_) (fmts-len FM) lt))
        where
          MC : (kid j ≡ false) × (e′ ≡ fieldAt fs j) × (j < length fs)
          MC = mem-words m
          lt : j < length fs
          lt = proj₂ (proj₂ MC)
          by : (Σ _ λ s → nth (slots fG p′) j ≡ just s) → Σ Base λ b → Σ ⟦ b ⟧b λ d → (nth (slots fG p′) j ≡ just (sb {b} d)) × Mt σc e′ (Bt b) (mbase d)
          by (sb {b} d , q) = b , d , q , subst (λ e″ → Mt σc e″ (Bt b) (mbase d)) (sym (proj₁ (proj₂ MC))) (fmts-nth FM (nth-fieldAt fs j lt) q)
          by (sk v , q) = Data.Empty.⊥-elim (t≢f (trans (sym (sk-kid fG 0 p′ q)) (trans (sym (kid-has j)) (proj₁ MC))))

    mtvar : ∀ {k A q} → Mt σc (sv-var k) A q → (k , (A , er q)) ∈ layInT fG 0 (yOf pv nv)
    mtvar (m-var (_ , m)) = m

    -- (a word's slot is no child's)
    notKid : ∀ {j b} {h0 : ⟦ b ⟧b} → nth (slots fG pv) j ≡ just (sb {b} h0) → kid j ≡ false
    notKid {j} na = kf (kid j) refl
      where
        sb≢sk : ∀ {b} {d : ⟦ b ⟧b} {v : MV T} → just (sb {b} d) ≡ just (sk v) → Data.Empty.⊥
        sb≢sk ()
        kf : ∀ bb → kid j ≡ bb → kid j ≡ false
        kf false q = q
        kf true  q =
          let (cn , ncn) = has-nth (p ∷ qs) j q
              ncn′ = subst (λ l → nth l cn ≡ just j) kE ncn
              lt2 = subst (cn <_) (SM.LayerSem.kids-len LS pv nv) (nth-len (kidsOf G 0) ncn′)
              (vn , nk) = nth-some (SM.LayerSem.kidsN LS pv nv) cn lt2
              (j₁ , e₁ , ns) = SM.LayerSem.kid-slot LS pv nv {v = proj₁ vn} {nc = proj₂ vn} ncn′ nk
          in Data.Empty.⊥-elim (sb≢sk (trans (sym na) (subst (λ z → nth (slots fG pv) z ≡ just (sk (proj₁ vn))) (sym e₁) ns)))

    -- ★ the answer's layer, the walked node's names on the core's answer
    pv′ : MV (LF∙ G T)
    pv′ = RPm.fillL fG (slots fG pv) 0 pv (coh G T (er p′))

    RS₀ = RPm.relabP-slots fG (slots fG pv) 0 pv p′ ([] , [] , sym (Data.List.Properties.++-identityʳ (slots fG pv)) , refl) (mvs pv)

    -- ★ a child's slot `j` of the answer: its answer at the child the walk meets at field `src j`
    record KidAt (j : ℕ) (r : MV T) : Set where
      field
        v   : MV T
        n′  : ℕ
        rE  : r ≡ ansOf (v , n′)
        km  : (v , n′) ∈ SM.LayerSem.kidsN LS pv nv
        at  : nth (slots fG pv) (src j) ≡ just (sk v)
        jm  : j ∈ p ∷ qs

    kidAt : ∀ j r → nth (slots fG pv′) j ≡ just (sk r) → KidAt j r
    kidAt j r q =
      let (v , q′ , na , nb , re) = RPm.rsP-kid RS₀ q
          lt = subst (j <_) (sym (fmts-len FM)) (nth-len (slots fG p′) nb)
          kj = trans (kid-has j) (sk-kid fG 0 p′ nb)
          fv = kid-src kidV (has-∈ (p ∷ qs) j kj)
          mem = mtvar (subst (λ e′ → Mt σc e′ T q′) fv (fmts-nth FM (nth-fieldAt fs j lt) nb))
          (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf pv nv) mem
          (n′ , ny , km) = slot-y pv nv na
          vEq = sk-inj′ (trans (sym (subst (λ z → nth (slots fG (yOf pv nv)) z ≡ just (sk v₁)) (sym e₁) ny₁)) ny)
      in record { v = v ; n′ = n′ ; rE = trans re (cong (RPm.relabP v) (trans dv₁ (cong er vEq))) ; km = km
                ; at = na ; jm = has-∈ (p ∷ qs) j kj }

    -- ★ a word's slot of the answer: an own field's, the core's answer's word there
    record WordAt (j : ℕ) {b} (d : ⟦ b ⟧b) : Set where
      field
        nk : kid j ≡ false
        lt : j < length fs
        nb : nth (slots fG p′) j ≡ just (sb {b} d)

    wordAt : ∀ j {b} (d : ⟦ b ⟧b) → nth (slots fG pv′) j ≡ just (sb {b} d) → WordAt j d
    wordAt j {b} d q =
      let (h0 , na , nb) = RPm.rsP-wrd RS₀ q
      in record { nk = notKid na ; lt = subst (j <_) (sym (fmts-len FM)) (nth-len (slots fG p′) nb) ; nb = nb }

  -- a slot's word from each slot's
  module Cells {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
    open VRelW {FS} U wordOf using (VV; Rd; LiveB)
    open View {FS} U wordOf fG using (SWs; SW; []; _∷_)
    open Rel {FS} U wordOf using (W)

    build : ∀ {R} {Q : ℕ → W → Set} (ss : List Slot) → (∀ j s → nth ss j ≡ just s → Σ W λ w → SW R s w × Q j w)
          → Σ (List W) λ ws → SWs R ss ws × (∀ j w → nth ws j ≡ just w → Q j w)
    build []       f = [] , [] , λ _ _ ()
    build {R} {Q} (s ∷ ss) f =
      let (w , sw , qw) = f 0 s refl
          (ws , sws , qws) = build {R} {λ j → Q (suc j)} ss (λ j s′ q → f (suc j) s′ q)
      in w ∷ ws , sw ∷ sws , λ { zero w′ refl → qw ; (suc j) w′ q → qws j w′ q }

  sb-word : ∀ {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) {b b′} {d : ⟦ b ⟧b} {y : ⟦ b′ ⟧b}
          → just (sb {b} d) ≡ just (sb {b′} y) → wordOf d ≡ wordOf y
  sb-word wordOf refl = refl

  sk-inj : ∀ {v v′ : MV T} → just (sk v) ≡ just (sk v′) → v ≡ v′
  sk-inj refl = refl
