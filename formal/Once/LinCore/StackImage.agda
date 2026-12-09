-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StackImage — plan 0.157 S2 step 8 (D514): ★ THE EMITTED IMAGE
-- HAS SEGMENTS, so its stack never slowly grows.
--
-- The image is the start (`c-start`, then the main term's code), then each
-- block `j` (its entry `e-fn (nameOf j)`, then its code) and its trampoline.
-- A code holds no opener (no entry: `LabelsC.Ok.ne`; no start: `EmittableI`),
-- its labels are its block's (`jl j _`: `LabelsI.blockOk`, the start's `j₀`),
-- and its jumps name its own labels (`Jumps.lowC-cov`); a trampoline names no
-- label at all. So every label, jump or branch naming block `j`'s label stands
-- where the scan `G` is block `j`'s budget (`image-tag`), and with the start at
-- 0 (`em-start`), the guard (`em-guard`) and no frame op (`em-image`), the
-- room-checked image has `Resources.StackBound.Seg` (`seg`): `bounded` at every step.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.FrameFree using (EmittableI; ImageI)
open import Once.CCC.Label using (LabelId; EntryId; e-fn)
open import Once.CCC.Codegen.RoomChecks using (room-checks)

module Once.LinCore.StackImage
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Layout fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Lower fmt bw
open import Once.LinCore.MoveCode using (mvPS; mvSP)
open import Once.LinCore.Labels fmt ans bw using (module NoLabels)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.Jumps fmt ans bw using (jump-of; jmp; Jmps; Jmps-nj; mvPS-nj; mvSP-nj; module Closed; module Free)
import Once.LinCore.LabelsI
import Once.LinCore.ImageAll
import Once.LinCore.ImageGuard

module Img (nm : CanonicalName) {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld-is : Once.LinCore.ImageAll.LoadConst fmt ans bw ldConst)
           {FS : FrameSemantics} where
  open Program ds f using (U; blocks-in; start-in; ncty)
  open In U
  open Program′ ds f ldConst
  open Lowering U ncty ldConst
  open FlatMachine {FS} using (fetch; fetch-All; FlatState; exec-flat; entry-of?; label-of?)
  open FlatState using (floc; falloc; fpc; fret)
  open AllocState using (frame-slots; saved-frames)
  open LabsC {FS} using (Labs; Ents; ent; lab; Ok; module Ok)
  open Closed {FS} using (Cov; cov-nj; cov-++)
  open import Once.LinCore.Resources.StackBound {FS}
  open import Once.LinCore.StackTag {FS}
  open import Once.CCC.Machine.Footprint using (FpView; fpView; fv-ctrl; fv-alloc; fv-free; fv-room; fv-other)

  module IA  = Once.LinCore.ImageAll.Img fmt ans bw nm ds f ldConst ld-is
  module IAF = IA.Fetch {FS}
  module IOk = Once.LinCore.ImageAll.Ok fmt ans bw nm U ncty ldConst
  ld-nl = IA.ld-nl {FS}
  module LIm = Once.LinCore.LabelsI.Img fmt ans bw {FS} ds f ldConst ld-nl
  module LCC = LabsC.C {FS} U ncty ldConst ld-nl
  module IG  = Once.LinCore.ImageGuard.G.Img fmt ans bw {FS} ds f ldConst ld-nl
  open NoLabels.Free {FS} U ncty ldConst ld-nl using (tramp-nl)

  ld-nj : ∀ {b} (v : Lit b) → jump-of (ldConst v) ≡ nothing
  ld-nj v = nj-go (ld-is v)
    where nj-go : (Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x)
             → jump-of (ldConst v) ≡ nothing
          nj-go (_ , p , x , e) = subst (λ i → jump-of i ≡ nothing) (sym e) refl

  module JC = Closed.C {FS} U ncty ldConst ld-nj
  open Free U ncty ldConst ld-nj using (tramp-nj; view-nj)

  private
    just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
    just≢nothing ()

    just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
    just-inj refl = refl


    ¬∈[] : ∀ {A : Set} {a : A} → a ∈ [] → ⊥
    ¬∈[] ()

    tail-all : ∀ {P : AbstractInstr → Set} {x xs} → All P (x ∷ xs) → All P xs
    tail-all (_ ∷ a) = a

  ----------------------------------------------------------------------
  -- 1. A code holds no opener
  ----------------------------------------------------------------------

  private
    op-none : ∀ x → FpView x → entry-of? x ≡ nothing → EmittableI x → opens x ≡ nothing
    op-none .(instr-ctrl (c-entry e b)) (fv-ctrl (c-entry e b)) () _
    op-none .(instr-ctrl (c-start b r)) (fv-ctrl (c-start b r)) _ ()
    op-none .(instr-ctrl (c-label _)) (fv-ctrl (c-label _)) _ _ = refl
    op-none .(instr-ctrl (c-jmp _)) (fv-ctrl (c-jmp _)) _ _ = refl
    op-none .(instr-ctrl (c-branch-tag-zero _)) (fv-ctrl (c-branch-tag-zero _)) _ _ = refl
    op-none .(instr-ctrl (c-ret _)) (fv-ctrl (c-ret _)) _ _ = refl
    op-none .(instr-ctrl (c-call-fn _)) (fv-ctrl (c-call-fn _)) _ _ = refl
    op-none .(instr-ctrl c-leave) (fv-ctrl c-leave) _ _ = refl
    op-none .(instr-room _) (fv-room _) _ _ = refl
    op-none .(instr-alloc-heap _) (fv-alloc _) _ _ = refl
    op-none .(instr-free-heap _) (fv-free _) _ _ = refl
    op-none .(instr-free-chain _) (FpView.fv-chain _) _ _ = refl
    op-none .(instr-ctrl (c-branch-reg _ _ _)) (fv-ctrl (c-branch-reg _ _ _)) _ _ = refl
    op-none x (fv-other ct _ _) _ _ = cong opens-at ct

  opens-none : ∀ r → All IOk.OK r → Ents r ≡ [] → All (λ i → opens i ≡ nothing) r
  opens-none []      _       _ = []
  opens-none (x ∷ r) (o ∷ a) e = go (entry-of? x) refl e
    where
      go : ∀ m → entry-of? x ≡ m → ent m (Ents r) ≡ [] → All (λ i → opens i ≡ nothing) (x ∷ r)
      go nothing  em e′ = op-none x (fpView x) em (proj₁ o) ∷ opens-none r a e′
      go (just _) em ()

  ----------------------------------------------------------------------
  -- 2. What a code names is its block's
  ----------------------------------------------------------------------

  private
    lab-there : ∀ mo {l ls} → l ∈ ls → l ∈ lab mo ls
    lab-there (just _) m = there m
    lab-there nothing  m = m

    jmp-there : ∀ mo {l ls} → l ∈ ls → l ∈ jmp mo ls
    jmp-there (just _) m = there m
    jmp-there nothing  m = m

  -- a name at a place is a label or a jump of the code
  pos-names : ∀ xs q {x} l → fetch xs q ≡ just x → names x ≡ just l → l ∈ Labs xs ⊎ l ∈ Jmps xs
  pos-names []       q       l () n
  pos-names (y ∷ ys) zero    l refl n = at-head y (fpView y) n
    where
      at-head : ∀ z → FpView z → names z ≡ just l → l ∈ Labs (z ∷ ys) ⊎ l ∈ Jmps (z ∷ ys)
      at-head .(instr-ctrl (c-label m)) (fv-ctrl (c-label m)) n′ = inj₁ (here (sym (just-inj n′)))
      at-head .(instr-ctrl (c-jmp m)) (fv-ctrl (c-jmp m)) n′ = inj₂ (here (sym (just-inj n′)))
      at-head .(instr-ctrl (c-branch-tag-zero m)) (fv-ctrl (c-branch-tag-zero m)) n′ = inj₂ (here (sym (just-inj n′)))
      at-head .(instr-ctrl (c-entry _ _)) (fv-ctrl (c-entry _ _)) ()
      at-head .(instr-ctrl (c-ret _)) (fv-ctrl (c-ret _)) ()
      at-head .(instr-ctrl (c-call-fn _)) (fv-ctrl (c-call-fn _)) ()
      at-head .(instr-ctrl (c-start _ _)) (fv-ctrl (c-start _ _)) ()
      at-head .(instr-ctrl c-leave) (fv-ctrl c-leave) ()
      at-head .(instr-room _) (fv-room _) ()
      at-head .(instr-alloc-heap _) (fv-alloc _) ()
      at-head .(instr-free-heap _) (fv-free _) ()
      at-head .(instr-free-chain _) (FpView.fv-chain _) ()
      at-head .(instr-ctrl (c-branch-reg _ _ m)) (fv-ctrl (c-branch-reg _ _ m)) n′ = inj₂ (here (sym (just-inj n′)))
      at-head z (fv-other ct _ _) n′ = ⊥-elim (just≢nothing (trans (sym n′) (cong names-at ct)))
  pos-names (y ∷ ys) (suc q) l e n = lift-in (pos-names ys q l e n)
    where
      lift-in : l ∈ Labs ys ⊎ l ∈ Jmps ys → l ∈ Labs (y ∷ ys) ⊎ l ∈ Jmps (y ∷ ys)
      lift-in (inj₁ m) = inj₁ (lab-there (label-of? y) m)
      lift-in (inj₂ m) = inj₂ (jmp-there (jump-of y) m)

  -- block `j`'s label
  Lab : LabelId → ℕ → Set
  Lab l j = Σ ℕ λ m → l ≡ jl j m

  uniq : ∀ l {j j′} → Lab l j → Lab l j′ → j ≡ j′
  uniq l (m , e) (m′ , e′) = proj₁ (Once.LinCore.LabelsI.jl-inj fmt ans bw (trans (sym e) e′))

  -- a code whose labels are block `j`'s and whose jumps name its labels names block `j`'s
  code-lab : ∀ j xs is → Labs xs ≡ map (jl j) is → Cov (Labs xs) [] xs
           → ∀ q {x} l → fetch xs q ≡ just x → names x ≡ just l → Lab l j
  code-lab j xs is eq cov q l e n = from-labs (go (pos-names xs q l e n))
    where
      from-labs : l ∈ Labs xs → Lab l j
      from-labs m = let (k , _ , le) = ∈-map⁻ (jl j) (subst (l ∈_) eq m) in k , le

      from-cov : l ∈ Labs xs ⊎ l ∈ [] → l ∈ Labs xs
      from-cov (inj₁ p) = p
      from-cov (inj₂ ())

      go : l ∈ Labs xs ⊎ l ∈ Jmps xs → l ∈ Labs xs
      go (inj₁ m) = m
      go (inj₂ m) = from-cov (Data.List.Relation.Unary.All.lookup cov m)

  -- a trampoline names nothing
  tramp-names : ∀ {σ} j (κ : Key σ) q {x} → fetch (tramp j κ) q ≡ just x → names x ≡ nothing
  tramp-names j κ q {x} e = go (names x) refl
    where
      go : ∀ m → names x ≡ m → names x ≡ nothing
      go nothing  e′ = e′
      go (just l) e′ = ⊥-elim (no (pos-names (tramp j κ) q l e e′))
        where
          no : l ∈ Labs (tramp j κ) ⊎ l ∈ Jmps (tramp j κ) → ⊥
          no (inj₁ m) = ¬∈[] (subst (l ∈_) (LIm.tramp-labs (tramp-nl j κ)) m)
          no (inj₂ m) = ¬∈[] (subst (l ∈_) (Jmps-nj (tramp-nj j κ)) m)

  -- a block's code jumps only to its own labels (`ImageSyms`', private there)
  block-cov : ∀ {σ} j (κ : Key σ) (ev : CIn (blockᴵ κ)) → Cov (Labs (lowBlock j κ ev)) [] (lowBlock j κ ev)
  block-cov {bsig t A B} j κ ev =
    let φ = frameOf (blockᴵ κ) ; M = wsz A ⊔ wsz B ; b = fbudget φ
        fin = restore-input (sv₁ φ) ∷ mvSP (Tp φ (B ∷ [])) (M ∸ wsz B) (wsz B) ++ instr-ctrl (c-ret b) ∷ []
        code = proj₁ (lowC φ j 0 fin (blockᴵ κ) ev)
        pre = instr-ctrl (c-entry (e-fn (nameOf j)) b) ∷ store-at-slot (sv₂ φ) ∷ mov-to-output ∷ store-at-slot (sv₁ φ)
              ∷ mvPS (M ∸ wsz A) (Tp φ (A ∷ [])) (wsz A)
    in cov-++ pre (view-in t φ ++ code)
         (cov-nj {xs = pre} (refl ∷ refl ∷ refl ∷ refl ∷ mvPS-nj (M ∸ wsz A) (Tp φ (A ∷ [])) (wsz A)))
         (cov-++ (view-in t φ) code (cov-nj (view-nj t φ))
           (subst (λ E → Cov (Labs code) E code)
                  (Jmps-nj {fin} (refl ∷ ++⁺ (mvSP-nj (Tp φ (B ∷ [])) (M ∸ wsz B) (wsz B)) (refl ∷ [])))
                  (JC.lowC-cov φ j 0 fin (blockᴵ κ) ev)))

  ----------------------------------------------------------------------
  -- 3. ★ The image's tags: where block `j`'s label is named, block `j`'s budget
  ----------------------------------------------------------------------

  main₀ = compᴵ ds f {[]} {[]} end
  φ₀ = frameOf main₀
  b₀ = fbudget φ₀

  blockBud : ∀ {σ} → Key σ → ℕ
  blockBud {bsig t A B} κ = fbudget (frameOf (blockᴵ κ))

  headB : AbstractTrace → ℕ
  headB (instr-ctrl (c-entry _ b) ∷ _) = b
  {-# CATCHALL #-}
  headB _                              = 0

  headB-low : ∀ {σ} j (κ : Key σ) (ev : CIn (blockᴵ κ)) → headB (lowBlock j κ ev) ≡ blockBud κ
  headB-low {bsig t A B} j κ ev = refl

  -- the budget of block `j` (of the keys' list), the start's past them
  budL : List AKey → ℕ → ℕ
  budL []             j       = b₀
  budL ((σ , κ) ∷ ks) zero    = blockBud κ
  budL ((σ , κ) ∷ ks) (suc j) = budL ks j

  Bud : ℕ → ℕ
  Bud = budL (allK U)

  budL-len : ∀ ks → budL ks (length ks) ≡ b₀
  budL-len []             = refl
  budL-len ((σ , κ) ∷ ks) = budL-len ks

  open Tags Lab Bud using (Tag; tag-++; tag-seg; tag-free)

  block-tag : ∀ g j (a : AKey) (ev : BIn a) → All IOk.OK (lowBlock j (proj₂ a) ev) → Bud j ≡ blockBud (proj₂ a)
            → Tag g (lowBlock j (proj₂ a) ev)
  block-tag g j (σ , κ) ev ok bj = go (LIm.blockOk j (σ , κ) ev)
    where
      go : LIm.BlockOk j (lowBlock j κ ev) → Tag g (lowBlock j κ ev)
      go (n , b , r , e , o) =
        subst (Tag g) (sym e)
          (tag-seg g (instr-ctrl (c-entry (e-fn (nameOf j)) b)) b r j refl refl
             (opens-none r (tail-all (subst (All IOk.OK) e ok)) (Ok.ne o))
             (code-lab j r (Ok.idxs o) (Ok.eq o) (subst (λ xs → Cov (Labs xs) [] xs) e (block-cov j κ ev)))
             (trans bj (trans (sym (headB-low j κ ev)) (cong headB e))))

  blocks-tag : ∀ ks (ev : ∀ {κ} → κ ∈ ks → BIn κ) j g → All IOk.OK (blocksOf ks ev j)
             → (∀ i → Bud (j + i) ≡ budL ks i) → Tag g (blocksOf ks ev j)
  blocks-tag []             ev j g ok h = tag-free g [] (λ q ())
  blocks-tag ((σ , κ) ∷ ks) ev j g ok h =
    let lowB = lowBlock j κ (ev (here refl))
        rest = blocksOf ks (λ p → ev (there p)) (suc j)
        (okB , okR) = ++⁻ lowB ok
        (_ , okR′) = ++⁻ (tramp j κ) okR
    in tag-++ g lowB (tramp j κ ++ rest)
         (block-tag g j (σ , κ) (ev (here refl)) okB (trans (cong Bud (sym (+-identityʳ j))) (h 0)))
         (tag-++ _ (tramp j κ) rest (tag-free _ (tramp j κ) (tramp-names j κ))
            (blocks-tag ks (λ p → ev (there p)) (suc j) _ okR′ (λ i → trans (cong Bud (sym (+-suc j i))) (h (suc i)))))

  code₀ = proj₁ (lowC φ₀ j₀ 0 (instr-ctrl c-leave ∷ []) main₀ (start-in {[]} {[]} tt))
  bl = blocksOf (allK U) blocks-in 0

  -- ★ the image's tags
  image-tag : Tag 0 image
  image-tag =
    let (ok₀ , okB) = ++⁻ code₀ IA.tail-ok
        o₀ = proj₂ (LCC.lowC-ok φ₀ j₀ 0 (instr-ctrl c-leave ∷ []) (refl ∷ []) main₀ (start-in {[]} {[]} tt))
    in tag-++ 0 (instr-ctrl (c-start b₀ start-stack-words) ∷ code₀) bl
         (tag-seg 0 (instr-ctrl (c-start b₀ start-stack-words)) b₀ code₀ j₀ refl refl
            (opens-none code₀ ok₀ (Ok.ne o₀))
            (code-lab j₀ code₀ (Ok.idxs o₀) (Ok.eq o₀) (JC.lowC-cov φ₀ j₀ 0 (instr-ctrl c-leave ∷ []) main₀ (start-in {[]} {[]} tt)))
            (budL-len (allK U)))
         (blocks-tag (allK U) blocks-in 0 _ okB (λ i → refl))

  ----------------------------------------------------------------------
  -- 4. ★★ The room-checked image has segments: its stack is bounded
  ----------------------------------------------------------------------

  module SR = SegRoom Lab Bud uniq image IAF.em-start IG.em-guard image-tag

  P′ : AbstractTrace
  P′ = room-checks image

  seg : Seg P′
  seg = SR.seg

  bounded-image : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
                → ∀ k → LocState.halted (floc (exec-flat k P′ fs₀)) ≡ false → Inv P′ (exec-flat k P′ fs₀)
  bounded-image = Steps.bounded P′ seg
