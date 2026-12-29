-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeLoop — plan 0.159, FLATTEN B F3(c,d): ★★ THE TREE ACCUMULATOR WALK'S LOOP ON THE
-- MACHINE, at any take block (`Lowering.AccWalkCode.fn`'s tree case: bench/cata/hand/tree-flatten.s at CHAIN). From
-- the node block with a tree in `x` (the pop block, at nil) the walk reaches the pop block with the stack as it was
-- (`run-tree`): a node's block pushes it and goes down its right child (`Walk.TreeTake.TT.Blocks.down-run`), the right
-- child's walk ends with the node on top, popped (`TreeWalk.Steps.TS.pop-runH`), taken (`take`: a fresh cell of its
-- word and the accumulator; owned, the node freed: `FN`), then its left child walked. So the induction is on the tree
-- alone. The heap gains the fresh cells in the walk's order (`Walk.LoopLent.pushH` over `wordsT`), the allocator
-- bumped a cell each (`alK`), both off the blocks the walk frees (`FB`, a node's own block at most: `fn-sub`); the
-- tree is read at its node blocks (`NB`, in the walk's order) while unfreed (`Sep`: lent nothing to keep apart, owned
-- the blocks distinct). Each block's run is a lemma at any memory, each run met at the spelling of its own start.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; false)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.FlatPtrBounds using (size-with-old)

module Once.LinCore.VCode.Arm.Walk.TreeLoop (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF∙; _⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase; wsz; serial)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (lay-null; cellW)
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vpush; vpop; brt; _⨾_; module Step; module Machine)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Trace.Residue

module TL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open MemOps {FS} using (writeHeapMem)
  open VRelW {FS} U wordOf using (VV; LiveB; place; vpair; vbase; vnil; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘; pop-runH)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; isNil; kid-word; tag-tree)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bump; next-stk; size-stk)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; pushH; lastF; alK; alK-next; alK-size; push-miss)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (T; Heap; cellLink; wordsT; wh-cong; pushH-cong; pushH-at; pushH-++; lastF-++; alK-++; miss2; tr-∘; C3)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)

  -- a tree node's cell width (the one `VV` places it at)
  wT : ℕ
  wT = cellW lay-null (wsz (LF∙ (TREE int) T))

  module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t)
              (endC : VCode ℕ)
              (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
              (b4 : blockAt bl 4 ≡ just (vblock [] endC))
              (θ : Id → ℕ) (hp₀ : Heap) (al₀ : AllocState {FS}) where
    open Once.LinCore.VCode.Arm.Walk.TreeTake.TT.Blocks fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x t m h acc
           d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at b1 b2 θ
      using (nodeC; popC; atC; node-at; DOut; module DOut; down-run; TOutG; module TOutG)

    N₀ : ℕ
    N₀ = AllocState.next-heap-ref al₀

    R₀ = (θ , hp₀ , al₀)

    -- the tree's node blocks, in the walk's order (the right child's, the node's, the left child's)
    NB : MV T → List ℕ
    NB (mmu i (minl _))                      = []
    NB (mmu i (minr (mpair l (mpair _ r)))) = NB r ++ θ i ∷ NB l

    -- each below the walk's first fresh block
    nb-lo : ∀ v {ws} → VV R₀ v ws → ∀ b → b ∈ NB v → b < N₀
    nb-lo (mmu i (minl mone)) (vnil z) b ()
    nb-lo (mmu i (minl mone)) (vmuC () _ _ _)
    nb-lo (mmu i (minr (mpair l (mpair (mbase w) r)))) (vcons (vpair vl (vpair vbase vr)) at lb) b q =
      go (Data.List.Membership.Propositional.Properties.∈-++⁻ (NB r) q)
      where
        go : b ∈ NB r ⊎ b ∈ θ i ∷ NB l → b < N₀
        go (inj₁ q′)          = nb-lo r vr b q′
        go (inj₂ (here refl)) = proj₁ (proj₂ (proj₂ lb))
        go (inj₂ (there q′))  = nb-lo l vl b q′
    nb-lo (mmu i (minr _)) (vmuC () _ _ _)

    -- each unfreed
    nb-free : ∀ v {ws} → VV R₀ v ws → ∀ b → b ∈ NB v → AllocState.freed al₀ b ≡ false
    nb-free (mmu i (minl mone)) (vnil z) b ()
    nb-free (mmu i (minl mone)) (vmuC () _ _ _)
    nb-free (mmu i (minr (mpair l (mpair (mbase w) r)))) (vcons (vpair vl (vpair vbase vr)) at lb) b q =
      go (Data.List.Membership.Propositional.Properties.∈-++⁻ (NB r) q)
      where
        go : b ∈ NB r ⊎ b ∈ θ i ∷ NB l → AllocState.freed al₀ b ≡ false
        go (inj₁ q′)          = nb-free r vr b q′
        go (inj₂ (here refl)) = proj₁ lb
        go (inj₂ (there q′))  = nb-free l vl b q′
    nb-free (mmu i (minr _)) (vmuC () _ _ _)

    -- ★ a take block: its run at a node, the blocks it frees `FN`
    TakeT : VCode ℕ → ℕ → (Id → List ℕ) → Set
    TakeT K C FN = ∀ (e : Env) mm a M rs (ci : Id) (wv : W) (v : MV T) {y} → e x ≡ just (cellPtr ci) → e acc ≡ just y → Stk a M rs mm
                 → M (AllocState.next-heap-ref (Mem.alloc mm)) ≡ false → serial ci < AllocState.next-heap-ref (Mem.alloc mm)
                 → LocState.heapMem (Mem.loc mm) (cellLoc ci 2) ≡ just wv → LocState.heapMem (Mem.loc mm) (cellLoc ci hd) ≡ just (treeW θ v)
                 → AllocState.block-size (Mem.alloc mm) (serial ci) ≡ wT → M (serial ci) ≡ false
                 → TOutG K C (FN ci) e mm a M rs y wv v

    module Run (K3 : VCode ℕ) (C : ℕ) (b3 : blockAt bl 3 ≡ just (vblock [] K3)) (FN : Id → List ℕ)
               (fn-sub : ∀ ci b → b ∈ FN ci → b ≡ serial ci) (take : TakeT K3 C FN) where
      -- the blocks the walk frees, in its order
      FB : MV T → List ℕ
      FB (mmu i (minl _))                      = []
      FB (mmu i (minr (mpair l (mpair _ r)))) = FB r ++ FN (place θ i) ++ FB l

      fb-sub : ∀ v b → b ∈ FB v → b ∈ NB v
      fb-sub (mmu i (minl _)) b ()
      fb-sub (mmu i (minr (mpair l (mpair _ r)))) b q = go (Data.List.Membership.Propositional.Properties.∈-++⁻ (FB r) q)
        where
          go : b ∈ FB r ⊎ b ∈ FN (place θ i) ++ FB l → b ∈ NB r ++ θ i ∷ NB l
          go (inj₁ q′) = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (fb-sub r b q′)
          go (inj₂ q′) = go′ (Data.List.Membership.Propositional.Properties.∈-++⁻ (FN (place θ i)) q′)
            where
              go′ : b ∈ FN (place θ i) ⊎ b ∈ FB l → b ∈ NB r ++ θ i ∷ NB l
              go′ (inj₁ q″) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (NB r) (here (fn-sub (place θ i) b q″))
              go′ (inj₂ q″) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (NB r) (there (fb-sub l b q″))

      -- a block at or past the first fresh one is never freed
      off-hi : ∀ v {ws} → VV R₀ v ws → ∀ b → N₀ ≤ b → All (λ b′ → ¬ b ≡ b′) (FB v)
      off-hi v vv b q = Data.List.Relation.Unary.All.tabulate
        (λ {b′} m e → Data.Nat.Properties.<⇒≱ (subst (_< N₀) (sym e) (nb-lo v vv b′ (fb-sub v b′ m))) q)

      -- ★ what a walk from a block to the pop block gives: the fresh cells of the words `hs` consed onto `y`, the
      -- heap and the marks as they were off the blocks freed
      record Out (cd : VCode ℕ) (e₀ : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (y : W) (hs : List W) (v : MV T) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS P N (vstate frm bl cd e₀ mm st) ≡ vstate frm bl popC e′ m′ st
          accE : e′ acc ≡ just (lastF (AllocState.next-heap-ref a) y hs)
          heap : ∀ l → All (λ b → ¬ ref-of {FS} l ≡ b) (FB v) → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc mm)) (AllocState.next-heap-ref a) y hs l
          M′   : ℕ → Bool
          mOff : ∀ b → All (λ b′ → ¬ b ≡ b′) (FB v) → M′ b ≡ M b
          mNo  : FB v ≡ [] → M′ ≡ M
          stk  : Stk (alK hs a) M′ rs m′
          log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
          tr   : Tr N (vstate frm bl cd e₀ mm st)

      -- what keeps the frees off the parts still read: a node's parts apart, its right child's frees off it and its
      -- left child, its own off its left child
      SepNode : (MV T → Set) → Set
      SepNode Sp = ∀ i l w r → Sp (mmu i (minr (mpair l (mpair (mbase w) r))))
                 → Sp r × Sp l × All (λ b → All (λ b′ → ¬ b ≡ b′) (FB r)) (θ i ∷ NB l)
                   × All (λ b → All (λ b′ → ¬ b ≡ b′) (FN (place θ i))) (NB l)

      module Sep (Sp : MV T → Set) (sep-node : SepNode Sp) where
        -- the run of a tree from a code, as a type: the tree read at its node blocks, those unfreed and of their
        -- sizes, the fresh blocks free
        RC : VCode ℕ → MV T → List W → Set
        RC cd v hs = ∀ (e₀ : Env) mm a M rs y → e₀ x ≡ just (treeW θ v) → e₀ acc ≡ just y → Stk a M rs mm
                   → N₀ ≤ AllocState.next-heap-ref a → (∀ b → AllocState.next-heap-ref a ≤ b → M b ≡ Data.Bool.Base.false)
                   → (∀ l → ref-of {FS} l ∈ NB v → LocState.heapMem (Mem.loc mm) l ≡ hp₀ l)
                   → (∀ b → b < N₀ → AllocState.block-size a b ≡ AllocState.block-size al₀ b)
                   → (∀ b → b ∈ NB v → M b ≡ Data.Bool.Base.false) → Sp v
                   → Out cd e₀ mm a M rs y hs v

        RT : MV T → Set
        RT v = RC (atC v) v (wordsT v)

        -- ★ a node's walk: pushed, its right child walked, popped, taken, its left child walked
        node-run : ∀ i (l : MV T) (w : ⟦ int ⟧b) (r : MV T) {wl wr} → VV R₀ l wl → VV R₀ r wr
                 → At hp₀ (place θ i) 0 (ordW (wl ++ wordOf {int} w ∷ wr))
                 → LiveB al₀ (θ i) wT → RT r → RT l
                 → RC nodeC (mmu i (minr (mpair l (mpair (mbase w) r)))) (wordsT r ++ wordOf {int} w ∷ wordsT l)
        node-run i l w r vl vr at lb IHr IHl e₀ mm a M rs y ex ea S n≤ fz rd sz fm sp = record
          { N = C3 + (Out.N O1 + (2 + (C + Out.N O2)))
          ; e′ = Out.e′ O2 ; m′ = Out.m′ O2 ; run = RUN ; accE = ACC ; heap = HP ; M′ = Out.M′ O2 ; mOff = MO ; mNo = MN
          ; stk = STK ; log = LOG ; tr = TR }
          where
            lt : θ i < N₀
            lt = proj₁ (proj₂ (proj₂ lb))
            SN = sep-node i l w r sp
            sepR = proj₁ (proj₂ (proj₂ SN))
            sepN = proj₂ (proj₂ (proj₂ SN))
            inN : θ i ∈ NB r ++ θ i ∷ NB l
            inN = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (NB r) (here refl)
            inR : ∀ {b} → b ∈ NB r → b ∈ NB r ++ θ i ∷ NB l
            inR = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ
            inNL : ∀ {b} → b ∈ θ i ∷ NB l → b ∈ NB r ++ θ i ∷ NB l
            inNL = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (NB r)
            NA = node-at {hp₀} {place θ i} {l} {r} {w} (kid-word vl) (kid-word vr) at
            ptr = cellPtr (place θ i)
            ww = wordOf {int} w
            nx = AllocState.next-heap-ref a
            hr = wordsT r
            hl = wordsT l
            Hm = LocState.heapMem (Mem.loc mm)
            -- block 1: the node pushed, its right child
            D = down-run e₀ mm a M rs (place θ i) r ex S (trans (rd _ inN) (proj₁ NA))
            e1 = DOut.e′ D
            m2 = DOut.m′ D
            rd2 : ∀ l′ → ref-of {FS} l′ ∈ NB r → LocState.heapMem (Mem.loc m2) l′ ≡ hp₀ l′
            rd2 l′ q = trans (DOut.heap D l′) (rd l′ (inR q))
            -- the right child's walk
            O1 : Out (atC r) e1 m2 a M (ptr ∷ rs) y hr r
            O1 = IHr e1 m2 a M (ptr ∷ rs) y (DOut.xE D) (trans (DOut.keep D acc d-ax) ea) (DOut.stk D) n≤ fz rd2 sz
                   (λ b q → fm b (inR q)) (proj₁ SN)
            M1 = Out.M′ O1
            a2 = alK hr a
            yr = lastF nx y hr
            -- block 2: the node popped
            PR = pop-runH frm bl st x 4 3 endC K3 b4 b3 (Out.e′ O1) (Out.m′ O1) (Out.stk O1) (tag-tree θ (mmu i (minr (mpair l (mpair (mbase w) r)))))
            e3 = set (Out.e′ O1) x ptr
            m3 = popM (Out.m′ O1)
            S3 : Stk a2 M1 rs m3
            S3 = proj₁ (proj₂ PR)
            SP3 = proj₁ (proj₂ (proj₂ PR))
            Hr = pushH Hm nx y hr
            H3E : ∀ l′ → All (λ b → ¬ ref-of {FS} l′ ≡ b) (FB r) → LocState.heapMem (Mem.loc m3) l′ ≡ Hr l′
            H3E l′ q = trans (Same.s-heap SP3 l′) (trans (Out.heap O1 l′ q) (pushH-cong (LocState.heapMem (Mem.loc m2)) Hm nx y hr (DOut.heap D) l′))
            loN : ∀ {b} → b ∈ θ i ∷ NB l → b < N₀
            loN (here e) = subst (_< N₀) (sym e) lt
            loN (there q) = nb-lo l vl _ q
            rd3 : ∀ l′ → ref-of {FS} l′ ∈ θ i ∷ NB l → LocState.heapMem (Mem.loc m3) l′ ≡ hp₀ l′
            rd3 l′ q = trans (H3E l′ (Data.List.Relation.Unary.All.lookup sepR q))
                         (trans (push-miss Hm nx y hr l′ (Data.Nat.Properties.<-≤-trans (loN q) n≤)) (rd l′ (inNL q)))
            -- block 3: the node taken
            nm = AllocState.next-heap-ref (Mem.alloc m3)
            nmE : nm ≡ length hr + nx
            nmE = trans (next-stk S3) (alK-next hr a)
            nx≤ : nx ≤ nm
            nx≤ = subst (nx ≤_) (sym nmE) (Data.Nat.Properties.m≤n+m nx (length hr))
            cA = cellPtr (0 , nm)
            ltm : θ i < nm
            ltm = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.<-≤-trans lt n≤) nx≤
            a5 : e3 acc ≡ just yr
            a5 = trans (set-miss (Out.e′ O1) x ptr acc d-ax) (Out.accE O1)
            fz1 : ∀ b → nx ≤ b → M1 b ≡ Data.Bool.Base.false
            fz1 b q = trans (Out.mOff O1 b (off-hi r vr b (Data.Nat.Properties.≤-trans n≤ q))) (fz b q)
            bz : AllocState.block-size (Mem.alloc m3) (θ i) ≡ wT
            bz = trans (size-stk S3 (θ i)) (trans (alK-size hr a (θ i) (Data.Nat.Properties.<-≤-trans lt n≤))
                   (trans (sz (θ i) lt) (proj₁ (proj₂ lb))))
            fc : M1 (θ i) ≡ Data.Bool.Base.false
            fc = trans (Out.mOff O1 (θ i) (Data.List.Relation.Unary.All.lookup sepR (here refl))) (fm (θ i) inN)
            TK : TOutG K3 C (FN (place θ i)) e3 m3 a2 M1 rs yr ww l
            TK = take e3 m3 a2 M1 rs (place θ i) ww l (set-hit (Out.e′ O1) x ptr) a5 S3 (fz1 nm nx≤) ltm
                   (trans (rd3 _ (here refl)) (proj₂ (proj₂ NA))) (trans (rd3 _ (here refl)) (proj₁ (proj₂ NA))) bz fc
            e8 = TOutG.e′ TK
            m8 = TOutG.m′ TK
            M2 = TOutG.M′ TK
            -- the left child's walk
            n2E : AllocState.next-heap-ref a2 ≡ length hr + nx
            n2E = alK-next hr a
            nxm : nx ≤ suc (AllocState.next-heap-ref a2)
            nxm = Data.Nat.Properties.≤-trans nx≤ (subst (_≤ suc (AllocState.next-heap-ref a2)) (sym (next-stk S3)) (Data.Nat.Properties.n≤1+n _))
            H5 = LocState.heapMem (Mem.loc m3)
            rd8 : ∀ l′ → ref-of {FS} l′ ∈ NB l → LocState.heapMem (Mem.loc m8) l′ ≡ hp₀ l′
            rd8 l′ q = trans (TOutG.heap TK l′ (Data.List.Relation.Unary.All.lookup sepN q))
                         (trans (miss2 H5 nm ww yr l′ (Data.Nat.Properties.<-≤-trans (nb-lo l vl _ q) (Data.Nat.Properties.≤-trans n≤ nx≤))) (rd3 l′ (there q)))
            sz2 : ∀ b → b < N₀ → AllocState.block-size (bump 2 a2) b ≡ AllocState.block-size al₀ b
            sz2 b q = trans (size-with-old FS 2 (AllocState.next-heap-ref a2) (AllocState.block-size a2) b
                              (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans q (Data.Nat.Properties.≤-trans n≤
                                 (subst (nx ≤_) (sym n2E) (Data.Nat.Properties.m≤n+m nx (length hr)))))))
                        (trans (alK-size hr a b (Data.Nat.Properties.<-≤-trans q n≤)) (sz b q))
            fz2 : ∀ b → AllocState.next-heap-ref (bump 2 a2) ≤ b → M2 b ≡ Data.Bool.Base.false
            fz2 b q = trans (TOutG.mOff TK b (Data.List.Relation.Unary.All.tabulate (λ {b′} m e →
                              Data.Nat.Properties.<⇒≱ (subst (_< N₀) (sym (trans e (fn-sub (place θ i) b′ m))) lt)
                                (Data.Nat.Properties.≤-trans n≤ (Data.Nat.Properties.≤-trans nxm q)))))
                        (fz1 b (Data.Nat.Properties.≤-trans nxm q))
            fm2 : ∀ b → b ∈ NB l → M2 b ≡ Data.Bool.Base.false
            fm2 b q = trans (TOutG.mOff TK b (Data.List.Relation.Unary.All.lookup sepN q))
                        (trans (Out.mOff O1 b (Data.List.Relation.Unary.All.lookup sepR (there q))) (fm b (inNL (there q))))
            O2 : Out (atC l) e8 m8 (bump 2 a2) M2 rs cA hl l
            O2 = IHl e8 m8 (bump 2 a2) M2 rs cA (TOutG.xE TK) (TOutG.accE TK) (TOutG.stk TK)
                   (Data.Nat.Properties.≤-trans n≤ nxm) fz2 rd8 sz2 fm2 (proj₁ (proj₂ SN))
            -- ★ the whole: each run met at the spelling of its own start
            RUN : stepsS P (C3 + (Out.N O1 + (2 + (C + Out.N O2))))
                    (vstate frm bl nodeC e₀ mm st) ≡ vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st
            RUN = steps-∘ C3 (Out.N O1 + (2 + (C + Out.N O2)))
                    (vstate frm bl nodeC e₀ mm st) (vstate frm bl (atC r) e1 m2 st) (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (DOut.run D)
                    (steps-∘ (Out.N O1) (2 + (C + Out.N O2))
                       (vstate frm bl (atC r) e1 m2 st) (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st)
                       (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (Out.run O1)
                       (steps-∘ 2 (C + Out.N O2)
                          (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (vstate frm bl K3 e3 m3 st)
                          (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (proj₁ PR)
                          (steps-∘ C (Out.N O2) (vstate frm bl K3 e3 m3 st)
                             (vstate frm bl (atC l) e8 m8 st) (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (TOutG.run TK) (Out.run O2))))
            TR : Tr (C3 + (Out.N O1 + (2 + (C + Out.N O2))))
                   (vstate frm bl nodeC e₀ mm st)
            TR = tr-∘ C3 (Out.N O1 + (2 + (C + Out.N O2)))
                   (vstate frm bl nodeC e₀ mm st) (vstate frm bl (atC r) e1 m2 st) (DOut.run D) (DOut.tr D)
                   (tr-∘ (Out.N O1) (2 + (C + Out.N O2))
                      (vstate frm bl (atC r) e1 m2 st) (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (Out.run O1) (Out.tr O1)
                      (tr-∘ 2 (C + Out.N O2)
                         (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (vstate frm bl K3 e3 m3 st)
                         (proj₁ PR) (proj₂ (proj₂ (proj₂ PR)))
                         (tr-∘ C (Out.N O2) (vstate frm bl K3 e3 m3 st)
                            (vstate frm bl (atC l) e8 m8 st) (TOutG.run TK) (TOutG.tr TK) (Out.tr O2))))
            ACC : Out.e′ O2 acc ≡ just (lastF nx y (hr ++ ww ∷ hl))
            ACC = trans (Out.accE O2) (cong just (trans (cong₂ (λ p q → lastF (suc p) (cellPtr (0 , q)) hl) n2E nmE) (sym (lastF-++ nx y hr (ww ∷ hl)))))
            -- the frees split: the right child's, the node's, the left child's
            FBn = FB r ++ FN (place θ i) ++ FB l
            split : ∀ {Q : ℕ → Set} → All Q FBn → All Q (FB r) × All Q (FN (place θ i)) × All Q (FB l)
            split q = proj₁ (Data.List.Relation.Unary.All.Properties.++⁻ (FB r) q)
                    , Data.List.Relation.Unary.All.Properties.++⁻ (FN (place θ i)) (proj₂ (Data.List.Relation.Unary.All.Properties.++⁻ (FB r) q))
            G : HeapLocation → ℕ → ℕ → Maybe W
            G l′ p q = pushH (writeHeapMem (writeHeapMem Hr (cellLoc (0 , q) hd) ww) (cellLoc (0 , q) cellLink) yr) (suc p) (cellPtr (0 , q)) hl l′
            H8E : ∀ l′ → All (λ b → ¬ ref-of {FS} l′ ≡ b) (FB r) → All (λ b → ¬ ref-of {FS} l′ ≡ b) (FN (place θ i))
                → LocState.heapMem (Mem.loc m8) l′ ≡ writeHeapMem (writeHeapMem Hr (cellLoc (0 , nm) hd) ww) (cellLoc (0 , nm) cellLink) yr l′
            H8E l′ qr qn = trans (TOutG.heap TK l′ qn) (wh-cong (writeHeapMem H5 (cellLoc (0 , nm) hd) ww) (writeHeapMem Hr (cellLoc (0 , nm) hd) ww)
                             (cellLoc (0 , nm) cellLink) yr l′ (wh-cong H5 Hr (cellLoc (0 , nm) hd) ww l′ (H3E l′ qr)))
            HP : ∀ l′ → All (λ b → ¬ ref-of {FS} l′ ≡ b) FBn → LocState.heapMem (Mem.loc (Out.m′ O2)) l′ ≡ pushH Hm nx y (hr ++ ww ∷ hl) l′
            HP l′ q = trans (Out.heap O2 l′ (proj₂ (proj₂ (split q))))
                        (trans (pushH-at (LocState.heapMem (Mem.loc m8)) (writeHeapMem (writeHeapMem Hr (cellLoc (0 , nm) hd) ww) (cellLoc (0 , nm) cellLink) yr)
                                         (suc (AllocState.next-heap-ref a2)) cA hl l′ (H8E l′ (proj₁ (split q)) (proj₁ (proj₂ (split q)))))
                          (trans (cong₂ (G l′) n2E nmE) (sym (pushH-++ Hm nx y hr (ww ∷ hl) l′))))
            MO : ∀ b → All (λ b′ → ¬ b ≡ b′) FBn → Out.M′ O2 b ≡ M b
            MO b q = trans (Out.mOff O2 b (proj₂ (proj₂ (split q)))) (trans (TOutG.mOff TK b (proj₁ (proj₂ (split q)))) (Out.mOff O1 b (proj₁ (split q))))
            MN : FBn ≡ [] → Out.M′ O2 ≡ M
            MN e = trans (Out.mNo O2 (Data.List.Properties.++-conicalʳ (FN (place θ i)) (FB l) enl))
                     (trans (TOutG.mNo TK (Data.List.Properties.++-conicalˡ (FN (place θ i)) (FB l) enl))
                       (Out.mNo O1 (Data.List.Properties.++-conicalˡ (FB r) (FN (place θ i) ++ FB l) e)))
              where
                enl = Data.List.Properties.++-conicalʳ (FB r) (FN (place θ i) ++ FB l) e
            STK : Stk (alK (hr ++ ww ∷ hl) a) (Out.M′ O2) rs (Out.m′ O2)
            STK = subst (λ a′ → Stk a′ (Out.M′ O2) rs (Out.m′ O2)) (sym (alK-++ hr (ww ∷ hl) a)) (Out.stk O2)
            LOG : LocState.ev-log (Mem.loc (Out.m′ O2)) ≡ LocState.ev-log (Mem.loc mm)
            LOG = trans (Out.log O2) (trans (TOutG.log TK) (trans (Same.s-log SP3) (trans (Out.log O1) (DOut.log D))))

        -- ★★ THE LOOP: by the tree
        run-tree : ∀ v {ws} → VV R₀ v ws → RT v
        run-tree (mmu i (minl mone)) (vnil z) e₀ mm a M rs y ex ea S n≤ fz rd sz fm sp = record
          { N = 0 ; e′ = e₀ ; m′ = mm ; run = refl ; accE = ea ; heap = λ _ _ → refl ; M′ = M ; mOff = λ _ _ → refl ; mNo = λ _ → refl
          ; stk = S ; log = refl ; tr = tr-0 }
        run-tree (mmu i (minl mone)) (vmuC () _ _ _)
        run-tree (mmu i (minr (mpair l (mpair (mbase w) r)))) (vcons (vpair vl (vpair vbase vr)) at lb) =
          node-run i l w r vl vr at lb (run-tree r vr) (run-tree l vl)
        run-tree (mmu i (minr _)) (vmuC () _ _ _)
