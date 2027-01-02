-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.ListFree — plan 0.159, the drop of an owned list: ★★ A LIST'S FREE RUNS.
-- `Lowering.listFree` (the hand's `freeL`): a null list returns at once; else the loop walks to the last cell (`mov p c;
-- ld n [c + link]; brt n`: the cell kept as the previous before its link is loaded), and `vfreec x l` splices the whole
-- list onto the free list. A list's cells are already a chain (D633: a null-nil layer's one recursive field is its
-- payload's last word, the cell's word 0, the allocator's link), so the walk reads the chain `vfreec` wants
-- (`AllocExpandChain.Lnk`): each cell's link the next cell (`NodeFacts.NF.At.Node.kid-at` at the link word).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; LocState; module LocState)

module Once.LinCore.VCode.Arm.TreeWalk.ListFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vblock; vmov; vld; brt; vfreec; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellLink)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
import Once.CCC.Codegen.AllocExpandChain
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.DrainCall
import Once.LinCore.VCode.Arm.TreeWrite.MapSem
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.Core.Values
import Once.LinCore.Core.Syntax
import Once.LinCore.VCode.Sim.Words

private
  -- a list of one
  one : ∀ {X : Set} (xs : List X) → length xs ≡ 1 → Σ X λ x → xs ≡ x ∷ []
  one (x ∷ []) _ = x , refl
  one []       ()
  one (_ ∷ _ ∷ _) ()

module LFR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; place; vcons; vnil; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Kept; module Kept; kept-trans; kept-refl; kept-ld; mov-step; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk)
  open Once.LinCore.VCode.Arm.Monoid.DrainCall.DC fmt ans bw {FS} U ncty wordOf ldConst fr P using (gets1)
  open Lowering U ncty using (cellOff)

  -- the loop's code and the free's (`Lowering.listFree`: x 0, c 1, p 2, n 3, l 4)
  loopC : VCode ℕ
  loopC = vmov 2 1 ⨾ vld 3 1 cellLink ⨾ brt 3 1 (2 ∷ []) 0 (3 ∷ [])

  freeC : ℕ → VCode ℕ
  freeC wC = vfreec 0 4 wC ⨾ ret []

  private
    tr-then : ∀ {N} frm bl i c e m st {σ₁} → stepS P (vstate frm bl (i ⨾ c) e m st) ≡ σ₁ → VResR (vstate frm bl (i ⨾ c) e m st)
            → Tr N σ₁ → Tr (suc N) (vstate frm bl (i ⨾ c) e m st)
    tr-then {N} frm bl i c e m st q r t = tr-step r (subst (Tr N) (sym q) t)

  module Walk {G : LF} (fG : Flat G) (p wC : ℕ) (kE : p ∷ [] ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
              (wlen : Once.LinCore.Core.Values.wsz fmt bw (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (lnkE : cellOff wC p ≡ cellLink)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (b0 : blockAt bl 0 ≡ just (vblock (1 ∷ []) loopC)) (b1 : blockAt bl 1 ≡ just (vblock (4 ∷ []) (freeC wC)))
              (θ : Id → ℕ) (hp : HeapLocation → Maybe W) (al : AllocState {FS}) where
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open SM fG using (sz; szs; szL)
    LS : SM.LayerSem fG
    LS = Once.LinCore.VCode.Arm.TreeWrite.MapSem.layerSem fmt ans bw {E = Once.LinCore.Core.Syntax.One} fG (λ _ _ n → n) mone
    open SM.LayerSem LS using (kidsN; kids-len; sz-kids)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; module At)
    open At θ hp al wC nE using (module Node)

    -- ★ what the walk from a cell gives: at the free block, `l` the last cell, the cells from this one a chain
    record WOut (e : Env) (m : Mem) (i₀ : Id) (v : MV T) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        last : Id
        rest : List Id
        run  : stepsS P N (vstate frm bl loopC e m st) ≡ vstate frm bl (freeC wC) e′ m′ st
        ide  : cs v ≡ i₀ ∷ rest
        lnk  : Lnk hp (θ i₀) (map θ rest) (θ last)
        el   : e′ 4 ≡ just (cellPtr (place θ last))
        ex   : e′ 0 ≡ e 0
        kept : Kept m m′
        tr   : Tr N (vstate frm bl loopC e m st)

    -- ★★ the walk, by the list's size
    walk : ∀ k i (pv : MV (LF∙ G T)) nv → sz (mmu i (minr pv)) ≤ k → TV θ hp al (mmu i (minr pv) , nv)
         → ∀ (e : Env) m → e 1 ≡ just (cellPtr (place θ i)) → (∀ l → LocState.heapMem (Mem.loc m) l ≡ hp l)
         → LocState.halted (Mem.loc m) ≡ false → WOut e m i (mmu i (minr pv))
    walk zero    i pv nv () tv e m ec hpE hm
    walk (suc k) i pv nv (s≤s le) (vcons vvp at lb) e m ec hpE hm = go (proj₁ KD) (proj₂ KD)
      where
        ci = place θ i
        module ND = Node vvp at (trans (Once.LinCore.VCode.Sim.Words.VRelW.vv-len fmt ans bw {FS} U wordOf vvp) wlen) nv using (kid-at)
        KD : Σ (MV T × ℕ) λ vn′ → kidsN pv nv ≡ vn′ ∷ []
        KD = one (kidsN pv nv) (trans (sym (kids-len pv nv)) (cong length (sym kE)))
        go : ∀ vn′ → kidsN pv nv ≡ vn′ ∷ [] → WOut e m i (mmu i (minr pv))
        go vn′ kq = byKid (proj₁ vn′) refl
          where
            KA = ND.kid-at {0} {p} {vn′} (subst (λ l → nth l 0 ≡ just p) kE refl) (subst (λ l → nth l 0 ≡ just vn′) (sym kq) refl)
            tw : W
            tw = treeW θ (proj₁ vn′)
            -- the link word, the next cell's word
            hL : LocState.heapMem (Mem.loc m) (cellLoc ci cellLink) ≡ just tw
            hL = trans (hpE _) (subst (λ o → hp (cellLoc ci o) ≡ just tw) lnkE (proj₁ KA))
            e₁ e₂ : Env
            e₁ = set e 2 (cellPtr ci)
            e₂ = set e₁ 3 tw
            m₂ : Mem
            m₂ = ldM m (cellPtr ci) tw
            K₂ : Kept m m₂
            K₂ = kept-ld m (cellPtr ci) tw hm
            σ₀ σ₁ σ₂ : VState
            σ₀ = vstate frm bl loopC e m st
            σ₁ = vstate frm bl (vld 3 1 cellLink ⨾ brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e₁ m st
            σ₂ = vstate frm bl (brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e₂ m₂ st
            S1 : stepS P σ₀ ≡ σ₁
            S1 = mov-step frm bl _ st 2 1 e m ec hm
            S2 : stepS P σ₁ ≡ σ₂
            S2 = ld-step frm bl _ st 3 1 cellLink ci e₁ m (trans (set-miss e 2 (cellPtr ci) 1 (λ ())) ec) hL hm
            -- (the cs of a list cell: its id, then its one child's)
            csE : cs (mmu i (minr pv)) ≡ i ∷ cs (proj₁ vn′)
            csE = cong (i ∷_) (trans (Once.LinCore.VCode.Arm.TreeWalk.Visited.KC.csL-kids fmt ans bw fG
                                         (Once.LinCore.VCode.Arm.TreeWrite.MapSem.noAns fmt ans bw) (λ _ _ n → n) mone fG pv nv)
                                       (trans (cong css kq) (Data.List.Properties.++-identityʳ (cs (proj₁ vn′)))))
            byKid : ∀ u → proj₁ vn′ ≡ u → WOut e m i (mmu i (minr pv))
            -- the last cell: its link null, on to the free with `l` the cell
            byKid (mmu j (minl x)) q = record
              { N = 3 ; e′ = set e₂ 4 (cellPtr ci) ; m′ = m₂ ; last = i ; rest = []
              ; run = step+ 2 σ₀ σ₁ S1 (step+ 1 σ₁ σ₂ S2 (step+ 0 σ₂ _ S3 refl))
              ; ide = trans csE (cong (i ∷_) (cong cs q))
              ; lnk = refl
              ; el = set-hit e₂ 4 (cellPtr ci)
              ; ex = trans (set-miss e₂ 4 (cellPtr ci) 0 (λ ())) (trans (set-miss e₁ 3 tw 0 (λ ())) (set-miss e 2 (cellPtr ci) 0 (λ ())))
              ; kept = K₂
              ; tr = tr-then frm bl (vmov 2 1) (vld 3 1 cellLink ⨾ brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e m st S1 (λ _ → Data.Unit.Base.tt) (tr-then frm bl (vld 3 1 cellLink) (brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e₁ m st S2 (λ _ → Data.Unit.Base.tt) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ()))) }
              where
                twN : tw ≡ treeW θ (mmu j (minl x))
                twN = cong (treeW θ) q
                S3 : stepS P σ₂ ≡ vstate frm bl (freeC wC) (set e₂ 4 (cellPtr ci)) m₂ st
                S3 = trans (brt-step frm bl st 3 1 (2 ∷ []) 0 (3 ∷ []) e₂ m₂ (trans (set-hit e₁ 3 tw) (cong just twN)) refl (Kept.k-hlt K₂))
                           (jump-eq σ₂ 1 (2 ∷ []) b1 (gets1 e₂ {2} (trans (set-miss e₁ 3 tw 2 (λ ())) (set-hit e 2 (cellPtr ci)))))
            -- a next cell: on round the loop at it
            byKid (mmu j (minr pv₂)) q = record
              { N = 3 + WOut.N W₃ ; e′ = WOut.e′ W₃ ; m′ = WOut.m′ W₃ ; last = WOut.last W₃ ; rest = j ∷ WOut.rest W₃
              ; run = step+ (2 + WOut.N W₃) σ₀ σ₁ S1 (step+ (1 + WOut.N W₃) σ₁ σ₂ S2 (step+ (WOut.N W₃) σ₂ _ S3 (WOut.run W₃)))
              ; ide = trans csE (cong (i ∷_) (trans (cong cs q) (WOut.ide W₃)))
              ; lnk = trans (subst (λ o → hp (cellLoc ci o) ≡ just tw) lnkE (proj₁ KA)) (cong just twC) , WOut.lnk W₃
              ; el = WOut.el W₃
              ; ex = trans (WOut.ex W₃) (trans (set-miss e₂ 1 tw 0 (λ ())) (trans (set-miss e₁ 3 tw 0 (λ ())) (set-miss e 2 (cellPtr ci) 0 (λ ()))))
              ; kept = kept-trans K₂ (WOut.kept W₃)
              ; tr = tr-then frm bl (vmov 2 1) (vld 3 1 cellLink ⨾ brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e m st S1 (λ _ → Data.Unit.Base.tt) (tr-then frm bl (vld 3 1 cellLink) (brt 3 1 (2 ∷ []) 0 (3 ∷ [])) e₁ m st S2 (λ _ → Data.Unit.Base.tt) (tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr (WOut.N W₃)) (sym S3) (WOut.tr W₃)))) }
              where
                twC : tw ≡ cellPtr (place θ j)
                twC = cong (treeW θ) q
                e₃ : Env
                e₃ = set e₂ 1 tw
                S3 : stepS P σ₂ ≡ vstate frm bl loopC e₃ m₂ st
                S3 = trans (brt-step frm bl st 3 1 (2 ∷ []) 0 (3 ∷ []) e₂ m₂ (trans (set-hit e₁ 3 tw) (cong just twC)) refl (Kept.k-hlt K₂))
                           (jump-eq σ₂ 0 (3 ∷ []) b0 (gets1 e₂ {3} (set-hit e₁ 3 tw)))
                -- (the child's size below the cell's)
                szK : sz (mmu j (minr pv₂)) ≤ k
                szK = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz (mmu j (minr pv₂))) 0)
                        (subst (_≤ k) (trans (sz-kids pv nv) (trans (cong szs kq) (cong (λ u → sz u + 0) q))) le)
                W₃ : WOut e₃ m₂ j (mmu j (minr pv₂))
                W₃ = walk k j pv₂ (proj₂ vn′) szK (subst (λ u → TV θ hp al (u , proj₂ vn′)) q (proj₂ KA)) e₃ m₂
                       (trans (set-hit e₂ 1 tw) (cong just twC)) (λ l → trans (Kept.k-heap K₂ l) (hpE l)) (Kept.k-hlt K₂)
