-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.StackSegments — plan 0.159 T4e (D514's route on the register path):
-- ★ THE `--vcode` IMAGE HAS SEGMENTS, so its stack never slowly grows.
--
-- The image `progC mainF VP` is the start (`c-start (frOf mainF)`, then main's body), then each
-- function `g` (its entry `c-entry (name g) (frOf g)`, then its parameters' copy-in and its body):
-- one static frame per function (`Emit.frOf`). So the openers are the start and the entries, and
-- a segment is a function. What `Resources.StackBound.Seg` asks of the room-checked image
-- (`StackTag.SegRoom`), for ANY main and functions (no program evaluated, D700):
--   * the start at 0 only (`EmittedFields.E.em-start`); every entry guarded
--     (`Guarded.G.em-guard`, from the functions' targets);
--   * no opener inside a function: no entry (`Entries.restNE`, `Body.bodyNE`), no start
--     (`EmittableI`, `EmittedFields.E.tailS`);
--   * TAGS by function: `Lab l j` — `l` is a label `labOf` of the name of function `j` of
--     `mainF ∷ VP`, `Bud j` its frame. A function's labels are its own (`SymbolsAny.F.funOwn`,
--     `IF.bodyOwn`), its jumps and branches name its own labels (`funCl`, `IF.bodyCl`: its
--     targets checked), so where a label is named the scan `G` is its function's frame; the
--     functions' names apart (`NamesU`) and `labOf` injective (`ImageFacts.labOf-inj`) make
--     `Lab l` name one function.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Nat using (ℕ)

module Once.LinCore.VCode.Image.StackSegments (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat using (zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁻)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.FrameFree using (EmittableI)
open import Once.CCC.Machine.Footprint using (FpView; fpView; fv-ctrl; fv-alloc; fv-free; fv-chain; fv-room; fv-other)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF)
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (LdC; VS; module E)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.Jumps fmt ans bw using (jump-of; Jmps; jmp)
open import Once.LinCore.Resources.StackBound {FS} using (Seg; opens; opens-at; Inv; module Steps)
open import Once.LinCore.StackTag {FS} using (names; names-at; module Tags; module SegRoom)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.SymbolsAny
import Once.LinCore.VCode.Image.Guarded
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; FlatState; exec-flat; label-of?; entry-of?)
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (frame-slots; saved-frames)
open LabsC {FS} using (Labs; lab)
open Once.LinCore.VCode.Image.SymbolsAny fmt ans bw {FS} using (OwnL; module OwnL)

private
  just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
  just≢nothing ()

  tail-all : ∀ {P : AbstractInstr → Set} {x xs} → All P (x ∷ xs) → All P xs
  tail-all (_ ∷ a) = a

------------------------------------------------------------------------
-- 1. What an instruction names: a label it defines, or one it jumps to
------------------------------------------------------------------------

names-lj : ∀ x {l} → names x ≡ just l → label-of? x ≡ just l ⊎ jump-of x ≡ just l
names-lj x n = go x (fpView x) n
  where
    go : ∀ y {l} → FpView y → names y ≡ just l → label-of? y ≡ just l ⊎ jump-of y ≡ just l
    go .(instr-ctrl (c-label _)) (fv-ctrl (c-label _)) n′ = inj₁ n′
    go .(instr-ctrl (c-jmp _)) (fv-ctrl (c-jmp _)) n′ = inj₂ n′
    go .(instr-ctrl (c-branch-tag-zero _)) (fv-ctrl (c-branch-tag-zero _)) n′ = inj₂ n′
    go .(instr-ctrl (c-branch-reg _ _ _)) (fv-ctrl (c-branch-reg _ _ _)) n′ = inj₂ n′
    go .(instr-ctrl (c-entry _ _)) (fv-ctrl (c-entry _ _)) ()
    go .(instr-ctrl (c-ret _)) (fv-ctrl (c-ret _)) ()
    go .(instr-ctrl (c-call-fn _)) (fv-ctrl (c-call-fn _)) ()
    go .(instr-ctrl (c-start _ _)) (fv-ctrl (c-start _ _)) ()
    go .(instr-ctrl c-leave) (fv-ctrl c-leave) ()
    go .(instr-room _) (fv-room _) ()
    go .(instr-alloc-heap _ _) (fv-alloc _ _) ()
    go .(instr-free-heap _) (fv-free _) ()
    go .(instr-free-chain _) (fv-chain _) ()
    go y (fv-other ct _ _) n′ = ⊥-elim (just≢nothing (trans (sym n′) (cong names-at ct)))

-- a label defined at a place is among the code's labels; a label jumped to there, among its jumps
lab-at : ∀ xs q {x l} → fetch xs q ≡ just x → label-of? x ≡ just l → l ∈ Labs xs
lab-at []       q       () e
lab-at (y ∷ ys) zero    {l = l} refl e = subst (λ m → l ∈ lab m (Labs ys)) (sym e) (here refl)
lab-at (y ∷ ys) (suc q) {l = l} f e = go (label-of? y)
  where
    go : ∀ mo → l ∈ lab mo (Labs ys)
    go (just _) = there (lab-at ys q f e)
    go nothing  = lab-at ys q f e

jmp-at : ∀ xs q {x l} → fetch xs q ≡ just x → jump-of x ≡ just l → l ∈ Jmps xs
jmp-at []       q       () e
jmp-at (y ∷ ys) zero    {l = l} refl e = subst (λ m → l ∈ jmp m (Jmps ys)) (sym e) (here refl)
jmp-at (y ∷ ys) (suc q) {l = l} f e = go (jump-of y)
  where
    go : ∀ mo → l ∈ jmp mo (Jmps ys)
    go (just _) = there (jmp-at ys q f e)
    go nothing  = jmp-at ys q f e

-- a label of a code whose labels are an owner's is the owner's
own-in : ∀ {o} xs → All (OwnL o) xs → ∀ {l} → l ∈ Labs xs → Σ ℕ λ t → l ≡ labOf o t
own-in {o} []       []      ()
own-in {o} (x ∷ xs) (h ∷ a) {l} m = go (label-of? x) refl m
  where
    go : ∀ mo → label-of? x ≡ mo → l ∈ lab mo (Labs xs) → Σ ℕ λ t → l ≡ labOf o t
    go nothing   e m′          = own-in xs a m′
    go (just l′) e (here refl) = OwnL.own-f h l e
    go (just l′) e (there m′)  = own-in xs a m′

-- ★ a function's code: whatever it names is its owner's label
seg-lab : ∀ {o} xs → All (OwnL o) xs → All (λ L → L ∈ Labs xs) (Jmps xs)
        → ∀ q {x} l → fetch xs q ≡ just x → names x ≡ just l → Σ ℕ λ t → l ≡ labOf o t
seg-lab xs ow cl q {x} l e n = own-in xs ow (pick (names-lj x n))
  where
    pick : label-of? x ≡ just l ⊎ jump-of x ≡ just l → l ∈ Labs xs
    pick (inj₁ a) = lab-at xs q e a
    pick (inj₂ b) = Data.List.Relation.Unary.All.lookup cl (jmp-at xs q e b)

------------------------------------------------------------------------
-- 2. No opener inside a function
------------------------------------------------------------------------

private
  op-none : ∀ x → FpView x → entry-of? x ≡ nothing → EmittableI x → opens x ≡ nothing
  op-none .(instr-ctrl (c-entry _ _)) (fv-ctrl (c-entry _ _)) () _
  op-none .(instr-ctrl (c-start _ _)) (fv-ctrl (c-start _ _)) _ ()
  op-none .(instr-ctrl (c-label _)) (fv-ctrl (c-label _)) _ _ = refl
  op-none .(instr-ctrl (c-jmp _)) (fv-ctrl (c-jmp _)) _ _ = refl
  op-none .(instr-ctrl (c-branch-tag-zero _)) (fv-ctrl (c-branch-tag-zero _)) _ _ = refl
  op-none .(instr-ctrl (c-branch-reg _ _ _)) (fv-ctrl (c-branch-reg _ _ _)) _ _ = refl
  op-none .(instr-ctrl (c-ret _)) (fv-ctrl (c-ret _)) _ _ = refl
  op-none .(instr-ctrl (c-call-fn _)) (fv-ctrl (c-call-fn _)) _ _ = refl
  op-none .(instr-ctrl c-leave) (fv-ctrl c-leave) _ _ = refl
  op-none .(instr-room _) (fv-room _) _ _ = refl
  op-none .(instr-alloc-heap _ _) (fv-alloc _ _) _ _ = refl
  op-none .(instr-free-heap _) (fv-free _) _ _ = refl
  op-none .(instr-free-chain _) (fv-chain _) _ _ = refl
  op-none x (fv-other ct _ _) _ _ = cong opens-at ct

opens-ne : ∀ xs → All (λ x → entry-of? x ≡ nothing) xs → All VS xs → All (λ x → opens x ≡ nothing) xs
opens-ne []       []       []       = []
opens-ne (x ∷ xs) (n ∷ ns) (v ∷ vs) = op-none x (fpView x) n (proj₁ v) ∷ opens-ne xs ns vs

------------------------------------------------------------------------
-- 3. The functions by index, their names apart
------------------------------------------------------------------------

nth : List (VFun ℕ) → ℕ → Maybe (VFun ℕ)
nth []       j       = nothing
nth (g ∷ gs) zero    = just g
nth (g ∷ gs) (suc j) = nth gs j

NamesU : List (VFun ℕ) → Set
NamesU = Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS}

private
  nth-all : ∀ {P : VFun ℕ → Set} gs j {g} → All P gs → nth gs j ≡ just g → P g
  nth-all (h ∷ hs) zero    (p ∷ ps) refl = p
  nth-all (h ∷ hs) (suc j) (p ∷ ps) e    = nth-all hs j ps e

-- two indices of functions with one name are one
nth-inj : ∀ gs → NamesU gs → ∀ j j′ {g g′} → nth gs j ≡ just g → nth gs j′ ≡ just g′ → VFun.name g ≡ VFun.name g′ → j ≡ j′
nth-inj (h ∷ hs) nu zero    zero     e e′ q = refl
nth-inj (h ∷ hs) nu zero    (suc j′) refl e′ q = ⊥-elim (nth-all {λ g → VFun.name h ≢ VFun.name g} hs j′ (proj₁ nu) e′ q)
nth-inj (h ∷ hs) nu (suc j) zero     e refl q = ⊥-elim (nth-all {λ g → VFun.name h ≢ VFun.name g} hs j (proj₁ nu) e (sym q))
nth-inj (h ∷ hs) nu (suc j) (suc j′) e e′ q = cong suc (nth-inj hs (proj₂ nu) j j′ e e′ q)

------------------------------------------------------------------------
-- 4. ★★ The image: its tags, its segments, its stack bounded
------------------------------------------------------------------------

module F (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; colOf; usesF)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  open Once.LinCore.VCode.Image.SymbolsAny.F fmt ans bw {FS} ldConst ld k ro free using (module IF; funOwn; funCl)
  private
    module EE = E ldConst ld k ro free
    module GD = Once.LinCore.VCode.Image.Guarded.G fmt {FS} ldConst ld k ro free

  -- a function's frame, none's 0
  frM : Maybe (VFun ℕ) → ℕ
  frM (just g) = frOf g
  frM nothing  = 0

  -- main's body
  bodyM : VFun ℕ → AbstractTrace
  bodyM mainF = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF

  module At (mainF : VFun ℕ) (VP : List (VFun ℕ)) (nu : NamesU (mainF ∷ VP))
            (tm : targetsF mainF ≡ true) (ts : All (λ g → targetsF g ≡ true) VP) where

    Fs : List (VFun ℕ)
    Fs = mainF ∷ VP

    -- ★ `l` is a label of function `j`; `j`'s frame
    Lab : LabelId → ℕ → Set
    Lab l j = Σ (VFun ℕ) λ g → nth Fs j ≡ just g × Σ ℕ λ t → l ≡ labOf (VFun.name g) t

    Bud : ℕ → ℕ
    Bud j = frM (nth Fs j)

    uniq : ∀ l {j j′} → Lab l j → Lab l j′ → j ≡ j′
    uniq l {j} {j′} (g , ng , t , e) (g′ , ng′ , t′ , e′) =
      nth-inj Fs nu j j′ ng ng′
        (proj₁ (Once.LinCore.VCode.Emit.ImageFacts.labOf-inj fmt {FS} (VFun.name g) (VFun.name g′) t t′ (trans (sym e) e′)))

    open Tags Lab Bud using (Tag; tag-++; tag-seg; tag-free)

    private
      bud-at : ∀ j {g} → nth Fs j ≡ just g → Bud j ≡ frOf g
      bud-at j e = cong frM e

    -- a function's segment
    funTag : ∀ h j → nth Fs j ≡ just h → targetsF h ≡ true → All VS (funC h) → ∀ g₀ → Tag g₀ (funC h)
    funTag h j nj t vs g₀ =
      tag-seg g₀ (instr-ctrl (c-entry (VFun.name h) (frOf h))) (frOf h) (Data.List.drop 1 (funC h)) j refl refl
        (opens-ne (Data.List.drop 1 (funC h)) (EE.EN.restNE h) (tail-all vs))
        (λ q l e n → h , nj , seg-lab (funC h) (funOwn h) (funCl h t) (suc q) l e n)
        (bud-at j nj)

    funsTag : ∀ VP′ j → (∀ i {g} → nth VP′ i ≡ just g → nth Fs (j + i) ≡ just g) → All (λ g → targetsF g ≡ true) VP′
            → All VS (funsC VP′) → ∀ g₀ → Tag g₀ (funsC VP′)
    funsTag []        j hp []       vs g₀ = tag-free g₀ [] (λ q ())
    funsTag (h ∷ hs) j hp (t ∷ ts′) vs g₀ =
      let (vh , vr) = ++⁻ (funC h) vs
      in tag-++ g₀ (funC h) (funsC hs)
           (funTag h j (subst (λ n → nth Fs n ≡ just h) (+-identityʳ j) (hp 0 refl)) t vh g₀)
           (funsTag hs (suc j) (λ i {g} e → subst (λ n → nth Fs n ≡ just g) (+-suc j i) (hp (suc i) e)) ts′ vr _)

    -- main's segment: the start, then main's body
    mainTag : All VS (bodyM mainF) → Tag 0 (instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyM mainF)
    mainTag vs =
      tag-seg 0 (instr-ctrl (c-start (frOf mainF) start-stack-words)) (frOf mainF) (bodyM mainF) 0 refl refl
        (opens-ne (bodyM mainF)
           (Once.LinCore.VCode.Emit.ImageFacts.Body.bodyNE fmt {FS} ldConst k ro EE.ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF)
           vs)
        (λ q l e n → mainF , refl , seg-lab (bodyM mainF) (IF.bodyOwn mainF mainF) (IF.bodyCl mainF mainF tm) q l e n)
        refl

    -- ★ the image's tags
    image-tag : Tag 0 (progC mainF VP)
    image-tag =
      let (vm , vf) = ++⁻ (bodyM mainF) (EE.tailS mainF VP)
      in tag-++ 0 (instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyM mainF) (funsC VP)
           (mainTag vm) (funsTag VP 1 (λ i e → e) ts vf _)

    -- ★★ the room-checked image has segments
    seg : Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) (progC mainF VP))
    seg = SegRoom.seg Lab Bud uniq (progC mainF VP) (EE.em-start mainF VP) (GD.em-guard mainF VP tm ts) image-tag

    -- ★★ its stack is bounded: at every step a run from a start state has not halted at, the frames
    -- in use are `F` of where it is
    bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
            → ∀ n → LocState.halted (floc (exec-flat n (Rooms.room-checks (FrameSemantics.fs-rooms FS) (progC mainF VP)) fs₀)) ≡ false
            → Inv (Rooms.room-checks (FrameSemantics.fs-rooms FS) (progC mainF VP)) (exec-flat n (Rooms.room-checks (FrameSemantics.fs-rooms FS) (progC mainF VP)) fs₀)
    bounded = Steps.bounded (Rooms.room-checks (FrameSemantics.fs-rooms FS) (progC mainF VP)) seg
