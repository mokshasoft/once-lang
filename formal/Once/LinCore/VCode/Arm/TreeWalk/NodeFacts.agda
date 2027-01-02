-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.NodeFacts — plan 0.159, the other tree walks W6: ★ WHAT A NODE'S WORDS GIVE ITS
-- BLOCK'S RUN. A cons node related at a reader (`VRelW.vcons`: its cell holds its payload's words, the last first)
-- gives the node block (`NodeLent.node-lent`) what it reads: a word field's word at its offset (`hO`), the layer
-- symbol's value it stands for (`sym-ok`), each child field's word that child's (`kids-at`: the pushed children's
-- `KidsAt`, and each child related at the same reader, for the walk below it). Over the walk's meaning as the loop
-- reads it (`SumSem`), owned or lent.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
import Data.Bool.Base
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing; fromMaybe)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.NodeFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; has)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf; module View; module CellAt)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

  not-t : ∀ b → not b ≡ true → b ≡ false
  not-t false e = refl
  not-t true  ()

  ∷-inj : ∀ {X : Set} {a b : X} → a ∷ [] ≡ b ∷ [] → a ≡ b
  ∷-inj refl = refl

  -- a place below a list's length holds a word
  nth-some : ∀ {X : Set} (xs : List X) j → j < length xs → Σ X λ x → nth xs j ≡ just x
  nth-some (x ∷ xs) zero    _                    = x , refl
  nth-some (x ∷ xs) (suc j) (Data.Nat.s≤s lt)    = nth-some xs j lt

module NF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} (fG : Flat G) (LS : SM.LayerSem fG) where
  open Rel {FS} U wordOf using (W; At; cellLoc)
  open VRelW {FS} U wordOf using (VV; place)
  open CellAt {FS} U ncty wordOf using (at-ord)
  open View {FS} U wordOf {G} fG using (SWs; vv-slots; sws-nth)
  open SlotsOf {G} using (T; slots)
  open SM.LayerSem LS using (kidsN; syms; sym-field; kid-slot)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; kid-word; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Lowering U ncty using (cellOff)

  ks : List ℕ
  ks = kidsOf G 0

  n : ℕ
  n = proj₂ (layIn G 0)

  -- a tree related with its one word
  TV : (Id → ℕ) → (HeapLocation → Maybe W) → AllocState {FS} → MV T × ℕ → Set
  TV θ hp al vn = VV (θ , hp , al) (proj₁ vn) (treeW θ (proj₁ vn) ∷ [])

  -- (children's words, at a heap read the same)
  ka-eq : ∀ {hp hp′ ci θ wC qs ks′} → (∀ l → hp′ l ≡ hp l) → KidsAt hp ci θ wC qs ks′ → KidsAt hp′ ci θ wC qs ks′
  ka-eq q ka[]       = ka[]
  ka-eq q (ka∷ h K) = ka∷ (trans (q _) h) (ka-eq q K)

  module At (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (wC : ℕ) (nE : n ≡ wC) where

    -- ★ a node's facts: its payload `pv` with the words `wp`, its cell at `place θ i`
    module Node {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
                (wl : length wp ≡ wC) (nv : ℕ) where
      ci : Id
      ci = place θ i

      -- the cell's word at a field
      H : ℕ → W
      H j = fromMaybe (SV-Tag 0) (nth wp j)

      SWp : SWs (θ , hp₀ , al₀) (slots fG pv) wp
      SWp = vv-slots fG vvp

      at-wp : ∀ {j w} → nth wp j ≡ just w → hp₀ (cellLoc ci (cellOff wC j)) ≡ just w
      at-wp {j} {w} q = subst (λ c → hp₀ (cellLoc ci (cellOff c j)) ≡ just w) wl (at-ord wp at q)

      H-at : ∀ {j w} → nth wp j ≡ just w → H j ≡ w
      H-at q = cong (fromMaybe (SV-Tag 0)) q

      own-lt : ∀ {j} → OwnF ks n j → j < length wp
      own-lt {j} ow =
        subst (j <_) (trans nE (sym wl)) (Data.Nat.Properties.<ᵇ⇒< j n (subst Data.Bool.Base.T (sym (∧-l (j <ᵇ n) ow)) tt))

      -- ★ a word field's word at its offset
      hO : ∀ {j} → OwnF ks n j → hp₀ (cellLoc ci (cellOff wC j)) ≡ just (H j)
      hO {j} ow = let (w , q) = nth-some wp j (own-lt ow) in trans (at-wp q) (cong just (sym (H-at q)))

      -- ★ any field's word at its offset (a child moved by a mirror is loaded too)
      hW : ∀ {j} → j < n → hp₀ (cellLoc ci (cellOff wC j)) ≡ just (H j)
      hW {j} lt = let (w , q) = nth-some wp j (subst (j <_) (trans nE (sym wl)) lt) in trans (at-wp q) (cong just (sym (H-at q)))

      -- ★ a word field's symbol stands for the word there
      sym-ok : ∀ {k b h} → (k , (b , h)) ∈ syms pv nv → OwnF ks n k → H k ≡ wordOf {b} h
      sym-ok {k} m ow =
        let (j , ke , nq) = sym-field pv nv m (not-t (has ks k) (∧-r (k <ᵇ n) ow))
            (w , nw , sw) = sws-nth SWp nq
        in trans (cong H ke) (trans (H-at nw) sw)

      -- ★ the `c`th child field: the `c`th child's word, the child related
      kid-at : ∀ {c q vn} → nth ks c ≡ just q → nth (kidsN pv nv) c ≡ just vn
             → (hp₀ (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))) × TV θ hp₀ al₀ vn
      kid-at {c} {q} {vn} a b =
        let (j , qe , ns) = kid-slot pv nv a b
            (w , nw , vv) = sws-nth SWp ns
            weq = ∷-inj (kid-word vv)
        in subst (λ q′ → hp₀ (cellLoc ci (cellOff wC q′)) ≡ just (treeW θ (proj₁ vn))) (sym qe) (trans (at-wp nw) (cong just weq))
           , subst (λ w′ → VV (θ , hp₀ , al₀) (proj₁ vn) (w′ ∷ [])) weq vv

      -- the children's words and relations, field by field
      build : ∀ qs′ ks′ → length qs′ ≡ length ks′
            → (∀ {c q vn} → nth qs′ c ≡ just q → nth ks′ c ≡ just vn → (hp₀ (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))) × TV θ hp₀ al₀ vn)
            → KidsAt hp₀ ci θ wC qs′ ks′ × All (TV θ hp₀ al₀) ks′
      build []        []        _ _ = ka[] , Data.List.Relation.Unary.All.[]
      build (q ∷ qs′) (vn ∷ ks′) l f =
        let (h , v) = f {0} refl refl
            (K , A) = build qs′ ks′ (Data.Nat.Properties.suc-injective l) (λ {c} a b → f {suc c} a b)
        in ka∷ h K , Data.List.Relation.Unary.All._∷_ v A
      build []        (_ ∷ _)   () _
      build (_ ∷ _)   []        () _

      -- ★ all the children: the first (`p`) and the pushed ones (`qs`)
      kids-at : ∀ p qs → p ∷ qs ≡ ks → length ks ≡ length (kidsN pv nv)
              → KidsAt hp₀ ci θ wC (p ∷ qs) (kidsN pv nv) × All (TV θ hp₀ al₀) (kidsN pv nv)
      kids-at p qs kE kl =
        build (p ∷ qs) (kidsN pv nv) (trans (cong length kE) kl) (λ a b → kid-at (subst (λ l → nth l _ ≡ just _) kE a) b)
