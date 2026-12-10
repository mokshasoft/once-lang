-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyStepSim — plan 0.157 S2 step 7, D513 (2b): the image's
-- one-step list copy (`i-lcopy`), matched by its flat code (`CopyLoop`) at a
-- path of a root: the code's blocks and labels where the lowering put them
-- (`Labelled`), the copy loop's proof (`CopyLoopAll.copy-all`) run there,
-- and the configuration after it rebuilt.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _⊔_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
import Data.List.Properties
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractTrace; AbstractInstr; instr-ctrl; c-label; module AllocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.CopyStepSim
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; Slots; see; Cfg; _∥_; _∷ˢ_; vw; ln)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open Univ using (nus)
open import Once.LinCore.Layout fmt bw
open import Once.LinCore.Lower fmt bw using (jl; module Lowering)
open import Once.LinCore.LowAt fmt ans bw using (Inside; in-trans; in-r; in-∷; module At)
open import Once.LinCore.PointAt fmt ans bw using (module Fetch)
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (Sub; next)
open import Once.LinCore.StepLocal fmt ans bw using (module Loc)
import Once.LinCore.Moves
open import Once.LinCore.CopyLoop using (cat; cat-++; copyPieces)
import Once.LinCore.CopyLoopSim
import Once.LinCore.CopySpine
import Once.LinCore.CopyLoopRun
import Once.LinCore.CopyLoopAll
import Once.LinCore.LowerSimL
open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; Sized; freesOf)
open import Once.LinCore.LiveRun fmt ans bw using (LiveId; FreshAl; StepFx; kt)
open import Data.Empty using (⊥)
open import Once.LinCore.CopySpine fmt ans bw using (wL)
open import Once.LinCore.CopyStep fmt ans bw using (catIn; cat-split; in-subst; module FetchIn; nodes; copy-next; copy-allocs; frees-copy)

module CS {FS : FrameSemantics} (U : Univ)
          (ncty : ∀ {F S} → (F , S) ∈ nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (prog : AbstractTrace)
          {sh₀ U₀} (root : Codeᴵ sh₀ U₀) (j : ℕ)
          (L₀ : At.Low U ncty ldConst (frameOf root) j root)
          (R : Inside prog (At.code U ncty ldConst (frameOf root) j L₀)) where
  open Loc {FS} U ncty ldConst wordOf prog root j L₀ R
  open At U ncty ldConst φ j using (module Low; code)
  open Low using (lm; lfin; lcin)
  open Lowering U ncty ldConst using (lowI; lowC; Tp)
  open FlatMachine {FS} using (find-label; FlatState; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem)
  open Once.LinCore.Moves {FS} using (slot; module Keep)
  open Rel {FS} U wordOf
  open CfgW
  open Here
  open Once.LinCore.LowerSimL.SimL fmt ans bw {FS} U wordOf using (module Steps)
  open Steps prog using (Go; module Go)
  open Go using (g-n; g-st; g-keep)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps)
  open import Once.LinCore.Moves {FS} using (Keep)
  open Fetch {FS} using (in-seg)
  open Sim {FS} U wordOf using (env-below; topW; envW-heap; envW-frame; stkW-heap; stkW-frame; cntE; cntS)
  open Frame using (EP; OP)

  -- ★ THE COPY'S CODE AT A PATH: its pieces, inside the program
  module AtCopy {Es F S V} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) V} (s : Sub root (lcopy l ⨾ k)) where
    m : ℕ
    m = lm (lowAt s)
    L : ℕ → _
    L k′ = jl j (m + k′)
    wl e T b : ℕ
    wl = wsz (LF∙ F (μt F))
    e = ws Es
    T = Tp φ S
    b = T ∸ (4 + wl)
    pcs : List AbstractTrace
    pcs = copyPieces L e b wl
    -- the code after the copy
    K : AbstractTrace
    K = proj₁ (lowC φ j (proj₂ (lowI φ j m (lcopy {Es} {F} {S} l) (proj₁ (lcin (lowAt s))))) (lfin (lowAt s)) k (proj₂ (lcin (lowAt s))))

    insAll : Inside prog (cat pcs K)
    insAll = subst (Inside prog) (cat-++ pcs K) (here-in s)

    -- the rest after `n` pieces, inside the program
    inAt : ∀ n → Inside prog (cat (Data.List.drop n pcs) K)
    inAt n = in-trans insAll (proj₁ (catIn pcs n K))

    pos-at : ∀ n → length (proj₁ (inAt n)) ≡ pos s + length (cat (Data.List.take n pcs) [])
    pos-at n = trans (Data.List.Properties.length-++ (proj₁ insAll))
                 (cong₂′ (trans (cong length (in-subst (cat-++ pcs K) (here-in s))) (sym (pos-def s)))
                         (cong length (proj₂ (catIn pcs n K))))
      where cong₂′ : ∀ {a b c d : ℕ} → a ≡ b → c ≡ d → a + c ≡ b + d
            cong₂′ refl refl = refl

    -- the blocks: the round down's (piece 7), the bottom's (8), the round back's (11), the last's (12),
    -- the empty list's (in piece 19, after the jump), the end's (22)
    ins₀ = inAt 7
    ins₁ = inAt 8
    ins₂ = inAt 11
    ins₃ = inAt 12
    ins₄ = in-trans (inAt 19) in-∷
    ins₅ = inAt 22

    o₀ o₁ o₂ o₃ o₄ o₅ : ℕ
    o₀ = length (proj₁ ins₀)
    o₁ = length (proj₁ ins₁)
    o₂ = length (proj₁ ins₂)
    o₃ = length (proj₁ ins₃)
    o₄ = length (proj₁ ins₄)
    o₅ = length (proj₁ ins₅)

    -- ★ the end: one past the end label
    pc-end : suc o₅ ≡ pos (next s)
    pc-end =
      trans (cong suc (pos-at 22))
        (trans (sym (Data.Nat.Properties.+-suc (pos s) _))
          (trans (cong (pos s +_) (trans (Data.Nat.Properties.+-comm 1 _)
                    (sym (trans (cong length (cat-split pcs 22 [])) (Data.List.Properties.length-++ (cat (Data.List.take 22 pcs) []))))))
                 (sym (pos-next s))))

    module Labels (lab : Labelled) where
      fl₀ = lab ins₀
      fl₁ = lab ins₁
      fl₂ = lab ins₂
      fl₃ = lab ins₃
      fl₄ = lab ins₄
      fl₅ = lab ins₅

      just-inj : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
      just-inj refl = refl

      -- the end label at one place only
      uniq₅ : ∀ q′ → Once.LinCore.Moves.Seg {FS} prog q′ (instr-ctrl (c-label (L 5)) ∷ []) → q′ ≡ o₅
      uniq₅ q′ (f , _) = case FetchIn.fetch-in {FS} prog q′ f of λ where
        (insq , len) → trans (sym len) (just-inj (trans (sym (lab insq)) fl₅))

    ----------------------------------------------------------------------
    -- ★ THE STEP: the copy loop run at the path, the configuration after.
    ----------------------------------------------------------------------

    module Step (lab : Labelled) where
      open Labels lab
      open Once.LinCore.CopyLoopSim.Scratch fmt ans bw b wl using (Out)
      open Once.LinCore.CopyLoop.Slots b wl using (t; p; c; a)
      open Once.LinCore.CopySpine.Spine fmt ans bw {FS} U wordOf using (Sp; sers; vw→sp; sp→vwμ; sp-dist)
      open Once.LinCore.CopyLoopRun.Run fmt ans bw {FS} U wordOf prog l b L using (Live)
      open Once.LinCore.CopyLoopAll.AllM fmt ans bw {FS} U wordOf prog l b L using (module All)
      open All e (cat (Data.List.drop 8 pcs) K) (cat (Data.List.drop 12 pcs) K)
               (instr-ctrl (c-label (L 4)) ∷ cat (Data.List.drop 20 pcs) K) K
               fl₀ fl₁ fl₂ fl₃ fl₄ fl₅ (in-seg ins₀) (in-seg ins₁) (in-seg ins₂) (in-seg ins₃) (in-seg ins₄) (in-seg ins₅)
               uniq₅ using (copy-all)

      -- the frame: the scratch below the stack's top, the environment below the scratch
      fitOP : (4 + wl) + ws S ≤ OP φ
      fitOP = proj₂ (ins-fits s)
      T≥ : 4 + wl ≤ T
      T≥ = Data.Nat.Properties.m+n≤o⇒m≤o∸n (4 + wl) (≤-trans fitOP (Data.Nat.Properties.m≤n+m (OP φ) (EP φ)))
        where open Data.Nat.Properties using (≤-trans)
      -- (the result's slot is the stack's new top)
      T≡ : (4 + wl) + b ≡ T
      T≡ = trans (Data.Nat.Properties.+-comm (4 + wl) b) (Data.Nat.Properties.m∸n+n≡m T≥)
      EP≤b : EP φ ≤ b
      EP≤b = subst (EP φ ≤_) (sym (trans (Data.Nat.Properties.∸-+-assoc (budget φ) (ws S) (4 + wl))
                                         (cong (budget φ ∸_) (Data.Nat.Properties.+-comm (ws S) (4 + wl)))))
               (env-below φ ((4 + wl) + ws S) fitOP)

      private
        born-rep : ∀ k n {bs : ℕ → ℕ} {cz} → (∀ r → n ≤ r → r < k + n → bs r ≡ cz)
                 → Once.LinCore.Moves.BornAt {FS} (Data.List.replicate k cz) n bs
        born-rep zero    n f = tt
        born-rep (suc k) n f =
          f n Data.Nat.Properties.≤-refl (s≤s (Data.Nat.Properties.m≤n+m n k))
          , born-rep k (suc n) (λ r le lt → f r (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n n) le)
                                                (subst (r <_) (Data.Nat.Properties.+-suc k n) lt))

      -- ★ the step, its viewed list split
      step-core : ∀ {es : Slots (μt F ∷ Es)} {os : Stk S} {fs} (V : MV (μt F)) → see es ≡ V
                → Here s (es ∥ mone ∷ˢ os) fs
                → (∀ q → q ∈ sers l V → Live fs q)
                → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
                → (∀ i → 1 ≤ cntE es i + cntS os i → serial i < AllocState.next-heap-ref (falloc fs))
                → Moved′ (next s) fs (Data.List.replicate (nodes l V) (1 ⊔ wl)) [] []
                         (es ∥ proj₁ (copy V (AllocState.next-heap-ref (falloc fs))) ∷ˢ os)
      step-core {es} {os} {fs} (mmu i v) eq H lv fz below =
        case topW es (c-env (h-cfg H)) of λ where
          (w , pw , sw) → go w (subst (λ z → VW (heapMem (floc fs)) z w) eq pw) sw
        where
          n = AllocState.next-heap-ref (falloc fs)
          C = h-cfg H
          budget≤ : budget φ < AllocState.frame-slots (falloc fs)
          budget≤ = slots< {fs} (h-slots H)
          T≤B : T ≤ budget φ
          T≤B = Data.Nat.Properties.m∸n≤m (budget φ) (ws S)
          top : suc a ≤ AllocState.frame-slots (falloc fs)
          top = subst (_≤ AllocState.frame-slots (falloc fs)) (sym T≡) (Data.Nat.Properties.≤-trans T≤B (Data.Nat.Properties.<⇒≤ budget≤))
          e<b : e < b
          e<b = Data.Nat.Properties.≤-trans (c-efit C) EP≤b
          s₀ : Once.LinCore.Moves.Seg {FS} prog (fpc fs) (cat pcs K)
          s₀ = subst (λ z → Once.LinCore.Moves.Seg {FS} prog (fpc fs) z) (cat-++ pcs K) (seg-at s H)
          a≡ : a ≡ budget φ ∸ ws (μt F ∷ S)
          a≡ = trans (cong (_∸ 1) T≡) (trans (Data.Nat.Properties.∸-+-assoc (budget φ) (ws S) 1)
                                             (cong (budget φ ∸_) (Data.Nat.Properties.+-comm (ws S) 1)))
          go : ∀ w → VW (heapMem (floc fs)) (mmu i v) w → SlotsAt (slot fs) e w
             → Moved′ (next s) fs (Data.List.replicate (nodes l (mmu i v)) (1 ⊔ wl)) [] []
                      (es ∥ proj₁ (copy (mmu i v) n) ∷ˢ os)
          go .(cellPtr i ∷ []) (vmu pv ca) (ee , _) =
            case copy-all fs s₀ (h-run H) top e<b ee sp (sp-dist sp) lv fz of λ where
              (fs′ , G , S′ , pcq , a′ , spC , nx , sz , rs , out) →
                let K′ = g-keep G
                    nn = trans nx (copy-next l (mmu i v) n)
                    ev = envW-heap es (λ j kk c → rs (cellLoc j kk) (below j (Data.Nat.Properties.≤-trans c (Data.Nat.Properties.m≤m+n _ _))))
                           (envW-frame es (λ x x< → out x (inj₁ (Data.Nat.Properties.<-≤-trans x< (Data.Nat.Properties.≤-trans (c-efit C) EP≤b)))) (c-env C))
                    rest = stkW-heap os (λ j kk c → rs (cellLoc j kk) (below j (Data.Nat.Properties.≤-trans c (Data.Nat.Properties.m≤n+m _ _))))
                             (stkW-frame os (Data.Nat.Properties.m≤n+m (ws S) (4 + wl) |> λ q → Data.Nat.Properties.≤-trans q (Data.Nat.Properties.≤-trans fitOP (Data.Nat.Properties.m≤n+m (OP φ) (EP φ))))
                                (λ x lo hi → out x (inj₂ (subst (_≤ x) (sym T≡) lo))) (proj₂ (c-stk C)))
                in
                g-n G , fs′ , g-st G
                , record { h-pc = trans pcq pc-end ; h-run = trans (Keep.k-halt K′) (h-run H)
                         ; h-cfg = cfgK s ev (((_ , sp→vwμ spC , (subst (λ z → slot fs′ z ≡ just (cellPtr (szμ F , proj₁ (proj₂ (copy v n))))) a≡ a′ , tt)) , rest))
                         ; h-slots = trans (Keep.k-slots K′) (h-slots H) }
                , K′
                , trans nn (cong (_+ n) (sym (Data.List.Properties.length-replicate (nodes l (mmu i v)))))
                , born-rep (nodes l (mmu i v)) n (λ r le lt → sz r le (subst (r <_) (sym nn) lt))
                , (λ hl lt _ → rs hl lt)
                , (λ x le → out x (inj₂ (Data.Nat.Properties.≤-trans (subst (_≤ budget φ) (sym T≡) T≤B) le)))
            where
              sp = vw→sp l (vmu pv ca)
              _|>_ : ∀ {A B : Set} → A → (A → B) → B
              x |> f = f x

      one≤ : ∀ i c → 1 ≤ δ i i + c
      one≤ i c = subst (λ z → 1 ≤ z + c) (sym (δ-same i)) (s≤s z≤n)

      -- ★ a node of the list's spine: a cell the value holds, of a node's size
      sers-node : ∀ {G} (l′ : LoopL G) (V : MV (μt G)) → Sized V → ∀ {q} → q ∈ sers l′ V
                → Σ Id λ x → (serial x ≡ q) × (1 ≤ cnt V x) × (proj₁ x ≡ szμ G)
      sers-node l-list (mmu i (minl _)) (sz , _) (here refl) = i , refl , one≤ i _ , sz
      sers-node l-nat  (mmu i (minl _)) (sz , _) (here refl) = i , refl , one≤ i _ , sz
      sers-node l-list (mmu i (minr (mpair (mbase y) s))) (sz , _) (here refl) = i , refl , one≤ i _ , sz
      sers-node l-nat  (mmu i (minr s)) (sz , _) (here refl) = i , refl , one≤ i _ , sz
      sers-node l-list (mmu i (minr (mpair (mbase y) s))) (_ , (_ , ps)) (there m) = case sers-node l-list s ps m of λ where
        (x , e′ , c′ , z) → x , e′ , Data.Nat.Properties.≤-trans c′ (Data.Nat.Properties.m≤n+m _ (δ i x)) , z
      sers-node l-nat (mmu i (minr s)) (_ , ps) (there m) = case sers-node l-nat s ps m of λ where
        (x , e′ , c′ , z) → x , e′ , Data.Nat.Properties.≤-trans c′ (Data.Nat.Properties.m≤n+m _ (δ i x)) , z

      -- the viewed value's cells: the view's slot's
      see-cntE : ∀ {E Es′} (es : Slots (E ∷ Es′)) x → 1 ≤ cnt (see es) x → 1 ≤ cntE es x
      see-cntE (vw e es′)   x c = Data.Nat.Properties.≤-trans c (Data.Nat.Properties.m≤m+n _ _)
      see-cntE (ln e y es′) x c = Data.Nat.Properties.≤-trans c (Data.Nat.Properties.m≤m+n _ _)

      -- the blocks born from the counter, of one size
      born-at : ∀ k n {bs : ℕ → ℕ} {cz} → Once.LinCore.Moves.BornAt {FS} (Data.List.replicate k cz) n bs
              → ∀ r → n ≤ r → r < k + n → bs r ≡ cz
      born-at zero    n B r le lt = ⊥-elim (Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt le))
      born-at (suc k) n (e₀ , B) r le lt = case Data.Nat.Properties.m≤n⇒m<n∨m≡n le of λ where
        (inj₁ n<r) → born-at k (suc n) B r n<r (subst (r <_) (sym (Data.Nat.Properties.+-suc k n)) lt)
        (inj₂ refl) → e₀

      -- ★ THE STEP'S OUTCOME, as the local theorem takes it: the steps, the next configuration,
      -- the run's effects (no frees; each new cell live at a node's size), the counter, the old
      -- blocks as they were (the lent list restored), the frame's upper slots kept
      step-out : ∀ {es : Slots (μt F ∷ Es)} {os : Stk S} {fs}
               → Here s (es ∥ mone ∷ˢ os) fs
               → (∀ x → 1 ≤ cntE es x + cntS os x → LiveId (falloc fs) x)
               → Sized (see es) → FreshAl (falloc fs)
               → (∀ x → 1 ≤ cntE es x + cntS os x → serial x < AllocState.next-heap-ref (falloc fs))
               → let n = AllocState.next-heap-ref (falloc fs) ; t = proj₂ (proj₂ (copy (see es) n)) in
                 Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps prog N fs fs′ × Here (next s) (es ∥ proj₁ (copy (see es) n) ∷ˢ os) fs′
                   × StepFx t fs fs′ × AllocState.next-heap-ref (falloc fs′) ≡ proj₁ (proj₂ (copy (see es) n))
                   × Once.LinCore.Moves.Old {FS} n (freesOf t) fs fs′ × (∀ x → budget φ ≤ x → slot fs′ x ≡ slot fs x)
      step-out {es} {os} {fs} H live sz fz below =
        case step-core (see es) refl H lv fz below of λ where
          (N , fs′ , st , H′ , K , nx′ , born , old , tp) →
            N , fs′ , st , H′
            , kt [] K (λ ()) (λ ()) (inj₁ (frees-copy (see es) n)) (bornT fs′ K born)
            , trans nx′ (trans (cong (_+ n) (Data.List.Properties.length-replicate (nodes l (see es))))
                               (sym (copy-next l (see es) n)))
            , subst (λ z → Once.LinCore.Moves.Old {FS} n z fs fs′) (sym (frees-copy (see es) n)) old
            , tp
        where
          n = AllocState.next-heap-ref (falloc fs)
          lv : ∀ q → q ∈ sers l (see es) → Live fs q
          lv q m = case sers-node l (see es) sz m of λ where
            (x , refl , c , z) → case live x (Data.Nat.Properties.≤-trans (see-cntE es x c) (Data.Nat.Properties.m≤m+n _ _)) of λ where
              (bs , nf) → subst (wl ≤_) (sym (trans bs z)) (Data.Nat.Properties.m≤n⊔m 1 wl) , nf
                        , below x (Data.Nat.Properties.≤-trans (see-cntE es x c) (Data.Nat.Properties.m≤m+n _ _))
          unfr : ∀ {fs′} → Keep [] fs fs′ → ∀ r → AllocState.freed (falloc fs) r ≡ false → AllocState.freed (falloc fs′) r ≡ false
          unfr {fs′} K r e = no-true (AllocState.freed (falloc fs′) r) refl
            where
              tf : true ≡ false → ⊥
              tf ()
              no-true : ∀ v → AllocState.freed (falloc fs′) r ≡ v → v ≡ false
              no-true false _  = refl
              no-true true  e′ = case Keep.k-unfr K r e′ of λ where
                (inj₁ t′) → ⊥-elim (tf (trans (sym t′) e))
                (inj₂ ())
          bornT : ∀ fs′ → Keep [] fs fs′ → Once.LinCore.Moves.BornAt {FS} (Data.List.replicate (nodes l (see es)) (1 ⊔ wl)) n (AllocState.block-size (falloc fs′))
                → ∀ i → alloc i ∈ proj₂ (proj₂ (copy (see es) n)) → LiveId (falloc fs′) i
          bornT fs′ K B i m = case copy-allocs l (see es) n m of λ where
            (sz′ , le , lt) → trans (born-at (nodes l (see es)) n B (serial i) le lt) (sym sz′) , unfr K (serial i) (fz (serial i) le)
