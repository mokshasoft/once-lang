-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.EndFresh — plan 0.159, FLATTEN B F3(b): ★★ A WALK THAT CONSES FRESH CELLS ONTO THE
-- ACCUMULATOR ENDS AS `Sim.Step.WalkSiteL.ListEnd` SAYS. Lifted from the lent reversing walk's run
-- (`Arm.Walk.FnRunRevB`, its first instance) at its second (the tree walk, flatten): the walk's words in its order `xs`
-- (a list's, rev; a tree's right to left, flatten), the machine's end the fresh cells pushed in that order onto the
-- accumulator's chain (`LoopLent.pushH`, the allocator `alK`), the core's end the words reversed onto the accumulator's
-- (`CorePush.walk-cons`). The answer's cells: at the fresh blocks reversed, then the accumulator's
-- (`Arm.Walk.Assign.assign`), its nil at 0. (F3(d)) A walk that also frees blocks `L₀` (the owned flatten: the walked
-- tree's nodes, the old top's blocks) ends so too, its frame over the fresh cells and `L₀` (`endFreshF`): the heap and
-- the marks as the lent walk leaves them off `L₀`, the accumulator's cells off it; the lent end its instance.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Arm.Walk.EndFresh (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; serial; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (elems-er; elemsE; revOnto; revOnto-map; revOnto-length; ∈-revOnto; all-revOnto; uniq-revOnto)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-δ; occ; assign-map; assign-off; assign-in; assign-inj;
  nilId; occ-le1; nil-off; held-nil; off-held; ids-held; ids-length)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.ChainVV
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.Words

module EF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg; Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; vv-live)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place; LiveB)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (pushH; lastF; freshs; alK; push-seg; push-off; fresh-length; fresh-place; fresh-above; fresh-below; fresh-uniq;
           alK-next; alK-freed; alK-size; alK-fresh; alK-slots; alK-savedOf; alK-upd)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.Walk.ChainVV.CV fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (wCell; lseg-vv; lseg-ext; ser-in; all-at; place-ser; place-map)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (heads-elems)

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    one≰0 : 1 ≤ 0 → ⊥
    one≰0 ()

  -- a property of a cell's serial, read at the cells
  ser⁻ : ∀ {P : ℕ → Set} is → All P (serials is) → All (λ i → P (serial i)) is
  ser⁻ []       Data.List.Relation.Unary.All.[]       = Data.List.Relation.Unary.All.[]
  ser⁻ (i ∷ is) (p Data.List.Relation.Unary.All.∷ ps) = p Data.List.Relation.Unary.All.∷ ser⁻ is ps

  -- a segment kept by a heap that agrees off blocks its cells avoid
  lseg-off : ∀ {H H′ : HeapLocation → Maybe W} (L : List ℕ) → (∀ l → All (λ b′ → ¬ ref-of {FS} l ≡ b′) L → H′ l ≡ H l)
           → ∀ {x} hs is → All (λ i → All (λ b′ → ¬ serial i ≡ b′) L) is → LSeg H x hs is → LSeg H′ x hs is
  lseg-off L e []       []       _        s = s
  lseg-off L e (h ∷ hs) (i ∷ is) (o Data.List.Relation.Unary.All.∷ os) (px , hh , n , hn , s) = px , trans (e _ o) hh , n , trans (e _ o) hn , lseg-off L e hs is os s
  lseg-off L e []       (_ ∷ _)  _        ()

  -- ★★ THE END of a walk consing fresh cells, in the order of the words `xs`, onto the accumulator `a`
  endFreshF : ∀ (m₀ mF : Mem) (θ : Id → ℕ) {X} (top : MV X) n {b} (xs : List ⟦ b ⟧b) (a w : MV (μt (LIST b))) wa
           → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
           → Cells (wCell b) (Mem.alloc m₀) (map (place θ) (ids a))
           → (1 ≤ AllocState.next-heap-ref (Mem.alloc m₀)) × (∀ x → AllocState.next-heap-ref (Mem.alloc m₀) ≤ x → AllocState.freed (Mem.alloc m₀) x ≡ false)
           → (∀ i → cnt w i ≤ 1)
           → elemsE (er w) ≡ revOnto xs (elemsE (er a))
           → (∀ k → 1 ≤ cnt a k → 1 ≤ cnt top k)
           → (L₀ : List ℕ) (M′ : ℕ → Data.Bool.Base.Bool)
           → All (OldOrNew θ top (nxt m₀)) L₀ → All (Data.Nat._< AllocState.next-heap-ref (Mem.alloc m₀)) L₀
           → All (λ b′ → All (λ b″ → ¬ b′ ≡ b″) L₀) (serials (map (place θ) (ids a)))
           → (∀ l → All (λ b′ → ¬ ref-of {FS} l ≡ b′) L₀ → LocState.heapMem (Mem.loc mF) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) wa (map wordOf xs) l)
           → Mem.alloc mF ≡ record (alK (map wordOf xs) (Mem.alloc m₀)) { freed = M′ }
           → (∀ x → All (λ b′ → ¬ x ≡ b′) L₀ → M′ x ≡ AllocState.freed (Mem.alloc m₀) x)
           → LocState.halted (Mem.loc mF) ≡ false
           → LocState.ev-log (Mem.loc mF) ≡ LocState.ev-log (Mem.loc m₀)
           → ListEnd m₀ mF θ top n w (lastF (AllocState.next-heap-ref (Mem.alloc m₀)) wa (map wordOf xs))
  endFreshF m₀ mF θ top n {b} xs a w wa vA CLa CT U1 EP topA L₀ M′ wrt₀ lo₀ offA HP AL MO HL LG = LE
    where
      rdm = LocState.heapMem (Mem.loc m₀)
      al₀ = Mem.alloc m₀
      nx = AllocState.next-heap-ref al₀
      hs = map wordOf xs
      wR = lastF nx wa hs
      isA = map (place θ) (ids a)
      LSa = vv-lseg vA
      SGa : LSeg rdm wa (heads a) isA
      SGa = subst (λ y → LSeg rdm y (heads a) isA) (sym (∷-inj (proj₁ (proj₂ LSa)))) (proj₂ (proj₂ LSa))
      BA : All (λ j → serial j Data.Nat.< nx) isA
      BA = Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.map (λ lv → proj₁ (proj₂ (proj₂ lv))) (vv-live vA))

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
              (trans (revOnto-length xs (elemsE (er a))) (trans (cong₂ _+_ LV LA) (sym (revOnto-length Fb Ba))))))
        where
          LV = sym (trans (fresh-length nx hs) (Data.List.Properties.length-map wordOf xs))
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
      plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ top (nxt m₀) (θ′ i)
      plc i h q′ = by (∈-revOnto Fb Ba (assign-in (ids w) Bs dθ i LEN (occ-pos i h q′)))
        where
          by : θ′ i ∈ Fb ⊎ θ′ i ∈ Ba → OldOrNew θ top (nxt m₀) (θ′ i)
          by (inj₁ m) = inj₂ (Data.List.Relation.Unary.All.lookup (fresh-above nx hs) m)
          by (inj₂ m) = let (k , mk , ek) = ser-in θ (ids a) m in inj₁ (k , topA k (ids-held a mk) , ek)

      -- ★ the answer's words: the fresh cells, then the accumulator's chain
      HW : heads w ≡ revOnto hs (heads a)
      HW = trans (heads-elems w) (trans (cong (map wordOf) (trans (elems-er w) EP))
             (trans (revOnto-map wordOf xs (elemsE (er a)))
               (cong (revOnto hs) (trans (cong (map wordOf) (sym (elems-er a))) (sym (heads-elems a))))))
      PW : map (place θ′) (ids w) ≡ revOnto (freshs nx hs) isA
      PW = trans (place-map θ′ (ids w)) (trans (cong (map (λ b′ → (0 , b′))) MAP)
             (trans (revOnto-map (λ b′ → (0 , b′)) Fb Ba) (cong₂ revOnto (fresh-place nx hs) (place-ser θ (ids a)))))
      RS = push-seg rdm nx wa hs SGa BA
      H′ = LocState.heapMem (Mem.loc mF)
      LS′ : LSeg H′ wR (heads w) (map (place θ′) (ids w))
      -- the fresh blocks and the accumulator's cells off the blocks freed
      offF : All (λ b′ → All (λ b″ → ¬ b′ ≡ b″) L₀) Fb
      offF = Data.List.Relation.Unary.All.map (λ {x} le → Data.List.Relation.Unary.All.map (λ {y} ly e → Data.Nat.Properties.<⇒≱ (subst (Data.Nat._< nx) (sym e) ly) le) lo₀)
               (fresh-above nx hs)
      offI : All (λ i → All (λ b″ → ¬ serial i ≡ b″) L₀) (revOnto (freshs nx hs) isA)
      offI = all-revOnto (ser⁻ (freshs nx hs) offF) (ser⁻ isA offA)
      LS′ = subst (λ hs′ → LSeg H′ wR hs′ (map (place θ′) (ids w))) (sym HW)
              (subst (LSeg H′ wR (revOnto hs (heads a))) (sym PW) (lseg-off L₀ HP (revOnto hs (heads a)) (revOnto (freshs nx hs) isA) offI RS))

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
      live : ∀ {x} → LiveB alF x (wCell b) × All (λ b″ → ¬ x ≡ b″) L₀ → LiveB (Mem.alloc mF) x (wCell b)
      live {x} ((fz , sz , lt , ps) , o) =
        trans (cong (λ al → AllocState.freed al x) AL) (trans (MO x o) (trans (sym (alK-freed hs al₀ x)) fz))
        , trans (cong (λ al → AllocState.block-size al x) AL) sz , subst (x Data.Nat.<_) (sym (cong AllocState.next-heap-ref AL)) lt , ps
      LVall : All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b)) Bs
      LVall = all-revOnto (Data.List.Relation.Unary.All.zipWith live (liveF , offF))
                (Data.List.Relation.Unary.All.zipWith live (all-at θ (ids a) (Data.List.Relation.Unary.All.map liveA (vv-live vA)) , offA))
      LVw : All (λ i → LiveB (Mem.alloc mF) (θ′ i) (wCell b)) (ids w)
      LVw = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b))) (sym MAP) LVall)

      -- the frame: the fresh cells written, the allocator bumped a cell each
      FM : Frm rdm H′ alF (Mem.alloc mF) (Fb ++ L₀)
      FM = record { h-miss = λ hl d → trans (HP hl (proj₂ (Data.List.Relation.Unary.All.Properties.++⁻ Fb d)))
                                        (push-off rdm nx wa hs hl (proj₁ (Data.List.Relation.Unary.All.Properties.++⁻ Fb d)))
                  ; a-size = λ x → cong (λ al → AllocState.block-size al x) AL ; a-next = cong AllocState.next-heap-ref AL
                  ; a-free = λ x d → trans (cong (λ al → AllocState.freed al x) AL)
                                       (trans (MO x (proj₂ (Data.List.Relation.Unary.All.Properties.++⁻ Fb d))) (sym (alK-freed hs al₀ x))) }
      GR : Grow al₀ alF
      GR = record { g-next = subst (nx ≤_) (sym (alK-next hs al₀)) (Data.Nat.Properties.m≤n+m nx (length hs))
                  ; g-size = λ x lt → alK-size hs al₀ x lt
                  ; g-free = λ x _ → alK-freed hs al₀ x }
      nF : nxt mF ≡ length hs + nx
      nF = trans (cong AllocState.next-heap-ref AL) (alK-next hs al₀)

      LE : ListEnd m₀ mF θ top n w wR
      LE = record { θ′ = θ′ ; al₁ = alF ; L = Fb ++ L₀ ; vv = lseg-vv w LS′ z0 LVw
                  ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR
                  ; fm = FM ; wrt = Data.List.Relation.Unary.All.Properties.++⁺ (Data.List.Relation.Unary.All.map inj₂ (fresh-above nx hs)) wrt₀
                  ; hlt = HL ; log = LG
                  ; slots = trans (cong AllocState.frame-slots AL) (alK-slots hs al₀)
                  ; saved = trans (cong savedOf AL) (alK-savedOf hs al₀)
                  ; kfree′ = λ x q → trans (cong (λ al → AllocState.freed al x) AL)
                                       (MO x (Data.List.Relation.Unary.All.map (λ {y} ly e → Data.Nat.Properties.<⇒≱ (subst (Data.Nat._< nx) (sym e) ly)
                                               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m nx (length hs)) (subst (_≤ x) nF q))) lo₀)) }

  -- the lent walk's end: nothing freed
  endFresh : ∀ (m₀ mF : Mem) (θ : Id → ℕ) {X} (top : MV X) n {b} (xs : List ⟦ b ⟧b) (a w : MV (μt (LIST b))) wa
           → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
           → Cells (wCell b) (Mem.alloc m₀) (map (place θ) (ids a))
           → (1 ≤ AllocState.next-heap-ref (Mem.alloc m₀)) × (∀ x → AllocState.next-heap-ref (Mem.alloc m₀) ≤ x → AllocState.freed (Mem.alloc m₀) x ≡ false)
           → (∀ i → cnt w i ≤ 1)
           → elemsE (er w) ≡ revOnto xs (elemsE (er a))
           → (∀ k → 1 ≤ cnt a k → 1 ≤ cnt top k)
           → (∀ l → LocState.heapMem (Mem.loc mF) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) wa (map wordOf xs) l)
           → Mem.alloc mF ≡ alK (map wordOf xs) (Mem.alloc m₀)
           → LocState.halted (Mem.loc mF) ≡ false
           → LocState.ev-log (Mem.loc mF) ≡ LocState.ev-log (Mem.loc m₀)
           → ListEnd m₀ mF θ top n w (lastF (AllocState.next-heap-ref (Mem.alloc m₀)) wa (map wordOf xs))
  endFresh m₀ mF θ top n {b} xs a w wa vA CLa CT U1 EP topA HP AL HL LG =
    endFreshF m₀ mF θ top n xs a w wa vA CLa CT U1 EP topA [] (AllocState.freed (Mem.alloc m₀)) Data.List.Relation.Unary.All.[] Data.List.Relation.Unary.All.[]
      (Data.List.Relation.Unary.All.tabulate (λ _ → Data.List.Relation.Unary.All.[])) (λ l _ → HP l)
      (trans AL (sym (alK-upd (map wordOf xs) (Mem.alloc m₀)))) (λ _ _ → refl) HL LG
