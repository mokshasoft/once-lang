-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.LoadCell (was `VLoad`, T4b) — plan 0.159 R2b (D615): ★ A CELL'S WORDS LOADED
-- INTO FRESH NAMES on the VCode machine (`eout`, `xchg`, the cells' opens).
--
-- `vld d p o`, `p` holding a cell's pointer: `d` bound to the heap's word
-- at the cell's offset `o`, the heap, allocator and halting kept (only
-- `Input1`/`Output` change). `ldN p o ds`: one such step per name, the
-- names bound pairwise to the cell's words (`sets`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (true; false; if_then_else_)
open import Once.Type using (fits-int)
import Data.Bool
open import Data.List using (List; []; _∷_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation; heap-loc; _≟HL_)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
import Relation.Nullary
import Data.Empty
import Data.List.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)

module Once.LinCore.VCode.Machine.LoadCell
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vld; vst; vtag; vlit; valloc; vbumpt; vfits; vfree; vcode; vop; vnz; _⨾_; module Step; module Machine)
import Once.CCC.Codegen.AllocExpandRen
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.Core.Syntax
open import Once.LinCore.VCode.Compile.Lower fmt bw using (ldN; stN)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Emit.Stop

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)

module L {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; withI; withO; named; set; sets; gets; stepI; faultM; outOf; vopRun; nzRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; gets-∷; gets-len)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ns-heap; gate-ns; ld-res)
  open ExecFinal {FS} using (exec-load-at-resolved; exec-load-with-value)
  open MemOps {FS} using (writeHeapMem; writeLoc)
  open Lowering U ncty using (seqI)

  -- the machine after `x` in `Input1`, the word in `Output`
  ldM : Mem → W → W → Mem
  ldM m x w = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 x) Output w }) (Mem.alloc m)

  -- ★ the load of a cell's word
  vld-cell : ∀ i j m {w} → LocState.heapMem (Mem.loc m) (cellLoc i j) ≡ just w
           → run (load-at j) (withI (cellPtr i) m) ≡ ldM m (cellPtr i) w
  vld-cell i j (mem s al) {w} h =
    cong (λ L → mem L al)
      (trans (cong (λ G → exec-load-at-resolved j Output G s′) (gate-ns ns-heap al j))
        (trans (ld-res j Output (just (AtDynamic (cellLoc i 0))) s′)
          (cong (λ x → exec-load-with-value Output x s′)
            (trans (cong (λ o → LocState.heapMem s (heap-loc _ o)) (Data.Nat.Properties.+-identityʳ j)) h))))
    where
      s′ = record s { regs = writeReg (LocState.regs s) Input1 (cellPtr i) }

  -- a running machine steps by its instruction
  step-run : ∀ {σ X : VState} → stepS P σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
           → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → stepS P σ ≡ X
  step-run {σ} {X} e h = trans e (cong (λ b → if b then σ else X) h)

  -- (lifted from Sim.Step.Op for Arm.Recursion.Expr's comparison, plan 0.159 height B H6) ★ an op's step on the machine
  op-step : ∀ frm bl c sk s as rs (e : Env) m {ws} → gets e as ≡ just ws → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vop s as rs ⨾ c) e m sk)
            ≡ vstate frm bl c (sets e rs (proj₁ (vopRun s ws (length rs) m))) (proj₂ (vopRun s ws (length rs) m)) sk
  op-step frm bl c sk s as rs e m {ws} g h =
    trans (step-run refl h)
          (cong (λ z → let q = maybe′ (λ ws′ → let r = vopRun s ws′ (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) z
                       in vstate frm bl c (proj₁ q) (proj₂ q) sk) g)

  -- a comparison's truth: `Output` its word made a tag, nothing else moved
  nz-step : ∀ frm bl c sk d a (e : Env) m {w} → e a ≡ just w → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vnz d a ⨾ c) e m sk) ≡ vstate frm bl c (set e d (outOf (nzRun w m))) (nzRun w m) sk
  nz-step frm bl c sk d a e m {w} g h =
    trans (step-run refl h)
          (cong (λ z → let q = maybe′ (λ x → set e d (outOf (nzRun x m)) , nzRun x m) (e , faultM m) z
                       in vstate frm bl c (proj₁ q) (proj₂ q) sk) g)

  -- (H6) a compare block: its sigop, then its truth, over variables (Arm.Recursion.Expr's cmpX reads it so)
  cmp-steps : ∀ frm bl k st s as c (e : Env) m {ws w₁} → gets e as ≡ just ws → LocState.halted (Mem.loc m) ≡ false
            → sets e (c ∷ []) (proj₁ (vopRun s ws 1 m)) c ≡ just w₁ → LocState.halted (Mem.loc (proj₂ (vopRun s ws 1 m))) ≡ false
            → stepsS P 2 (vstate frm bl (vop s as (c ∷ []) ⨾ vnz (suc c) c ⨾ k) e m st)
              ≡ vstate frm bl k (set (sets e (c ∷ []) (proj₁ (vopRun s ws 1 m))) (suc c) (outOf (nzRun w₁ (proj₂ (vopRun s ws 1 m)))))
                                (nzRun w₁ (proj₂ (vopRun s ws 1 m))) st
  cmp-steps frm bl k st s as c e m g h g₁ h₁ =
    trans (cong (stepsS P 1) (op-step frm bl (vnz (suc c) c ⨾ k) st s as (c ∷ []) e m g h))
          (nz-step frm bl k st (suc c) c (sets e (c ∷ []) (proj₁ (vopRun s _ 1 m))) (proj₂ (vopRun s _ 1 m)) g₁ h₁)

  -- (H6) an int word's truth: `Output` written twice, the word then its tag
  nz-lit : ∀ n m → sv-word {FS} (SV-Lit fits-int n) ≡ true
         → nzRun (SV-Lit {FS} fits-int n) m
           ≡ mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n)) Output (sv-nz (SV-Lit {FS} fits-int n)) }) (Mem.alloc m)
  nz-lit n m wrd = cong (λ b → if b then mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n)) Output (sv-nz (SV-Lit {FS} fits-int n)) }) (Mem.alloc m)
                               else faultM (mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n) }) (Mem.alloc m))) wrd

  -- steps compose
  steps-+ : ∀ a b σ → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
  steps-+ zero    b σ = refl
  steps-+ (suc a) b σ = steps-+ a b (stepS P σ)

  -- ★ one load step
  ld-step : ∀ frm bl c st d p o i (e : Env) m {w} → e p ≡ just (cellPtr i)
          → LocState.heapMem (Mem.loc m) (cellLoc i o) ≡ just w → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vld d p o ⨾ c) e m st) ≡ vstate frm bl c (set e d w) (ldM m (cellPtr i) w) st
  ld-step frm bl c st d p o i e m {w} ep hp h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x → named d e (run (load-at o) (withI x m))) (e , faultM m)) ep)
               (cong (named d e) (vld-cell i o m hp))))

  -- (D725) a tag literal into `Output`
  tagM : Mem → ℕ → Mem
  tagM m t = mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Tag t) }) (Mem.alloc m)

  tag-run : ∀ t s al → run (instr-load-tag-lit t) (mem s al) ≡ tagM (mem s al) t
  tag-run t s al = refl

  -- ★★ a cell's words, from offset `o`, into the names `ds`
  ldN-run : ∀ frm bl c st p i o ds ws (e : Env) m → e p ≡ just (cellPtr i) → All (λ d → ¬ p ≡ d) ds
          → At (LocState.heapMem (Mem.loc m)) i o ws → length ds ≡ length ws → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′ → stepsS P (length ds) (vstate frm bl (seqI (ldN p o ds) c) e m st) ≡ vstate frm bl c (sets e ds ws) m′ st
              × LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m) × LocState.halted (Mem.loc m′) ≡ false
              × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  ldN-run frm bl c st p i o []       []       e m ep nd _        _  h = m , refl , refl , h , refl , refl
  ldN-run frm bl c st p i o (d ∷ ds) (w ∷ ws) e m ep (pd ∷ nd) (hw , at) eq h =
    let r = ldN-run frm bl c st p i (suc o) ds ws (set e d w) (ldM m (cellPtr i) w)
              (trans (set-miss e d w p pd) ep) nd at (Data.Nat.Properties.suc-injective eq) h
    in proj₁ r
       , trans (cong (stepsS P (length ds)) (ld-step frm bl (seqI (ldN p (suc o) ds) c) st d p o i e m ep hw h)) (proj₁ (proj₂ r))
       , proj₂ (proj₂ r)

  -- ★ (D725) one tag step: the name bound to the tag word, only the registers changed
  tag-step : ∀ frm bl c st d t (e : Env) m → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (vtag d t ⨾ c) e m st) ≡ vstate frm bl c (set e d (SV-Tag t)) (tagM m t) st
  tag-step frm bl c st d t e (mem s al) h = step-run refl h

  -- ★ (D725) names each bound to the tag `t` (a null layer's words)
  tagsN-run : ∀ frm bl c st ds t (e : Env) m → LocState.halted (Mem.loc m) ≡ false
            → Σ Mem λ m′ → stepsS P (length ds) (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st)
                             ≡ vstate frm bl c (sets e ds (Data.List.map (λ _ → SV-Tag t) ds)) m′ st
                × LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m) × LocState.halted (Mem.loc m′) ≡ false
                × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  tagsN-run frm bl c st []       t e m h = m , refl , refl , h , refl , refl
  tagsN-run frm bl c st (d ∷ ds) t e (mem s al) h =
    let r = tagsN-run frm bl c st ds t (set e d (SV-Tag t)) (tagM (mem s al) t) h
    in proj₁ r
       , trans (cong (stepsS P (length ds)) (tag-step frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) st d t e (mem s al) h)) (proj₁ (proj₂ r))
       , proj₂ (proj₂ r)

  -- ★ (D726) a store into a cell's word: `Input1` the pointer, `Output` the word, the heap written there
  stM : Mem → W → W → HeapLocation → Mem
  stM m x y hl = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 x) Output y
                                         ; heapMem = writeHeapMem (LocState.heapMem (Mem.loc m)) hl y }) (Mem.alloc m)

  writeLoc-dyn : ∀ (s : LocState FS) hl v → writeLoc s (AtDynamic hl) v ≡ record s { heapMem = writeHeapMem (LocState.heapMem s) hl v }
  writeLoc-dyn s hl (SV-Ptr (AtStack f k))  = refl
  writeLoc-dyn s hl (SV-Ptr (AtDynamic v))  = refl
  writeLoc-dyn s hl (SV-Tag t)              = refl
  writeLoc-dyn s hl (SV-Lit p v)            = refl
  writeLoc-dyn s hl (SV-Code c)             = refl

  vst-cell : ∀ i j m y → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc i (j + 0))) ≡ true
           → run (store-at j) (withO y (withI (cellPtr i) m)) ≡ stM m (cellPtr i) y (cellLoc i (j + 0))
  vst-cell i j (mem s al) y ib =
    cong (λ L → mem L al)
      (trans (cong (λ G → ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} al) j G y s′) (gate-ns ns-heap al j))
             (trans (cong (λ b → ExecFinal.exec-store-in-block {FS} b (AtDynamic (cellLoc i (j + 0))) y s′) ib)
                    (writeLoc-dyn s′ (cellLoc i (j + 0)) y)))
    where
      s′ = record s { regs = writeReg (writeReg (LocState.regs s) Input1 (cellPtr i)) Output y }

  -- the heap written: the location written holds the word, every other its old one
  wh-hit : ∀ (H : HeapLocation → Maybe W) hl y → writeHeapMem H hl y hl ≡ just y
  wh-hit H hl y = hit (hl ≟HL hl)
    where
      hit : (d : Relation.Nullary.Dec (hl ≡ hl)) → MemOps.writeHeapMem-aux {FS} d (H hl) y ≡ just y
      hit (Relation.Nullary.yes _) = refl
      hit (Relation.Nullary.no ne) = Data.Empty.⊥-elim (ne refl)

  wh-miss : ∀ (H : HeapLocation → Maybe W) hl y hl′ → ¬ hl ≡ hl′ → writeHeapMem H hl y hl′ ≡ H hl′
  wh-miss H hl y hl′ ne = miss (hl ≟HL hl′)
    where
      miss : (d : Relation.Nullary.Dec (hl ≡ hl′)) → MemOps.writeHeapMem-aux {FS} d (H hl′) y ≡ H hl′
      miss (Relation.Nullary.yes e) = Data.Empty.⊥-elim (ne e)
      miss (Relation.Nullary.no _)  = refl

  -- a live block takes a store at an offset below its size
  ltb : ∀ m n → m Data.Nat.< n → (m Data.Nat.<ᵇ n) ≡ true
  ltb zero    (suc n) _                   = refl
  ltb (suc m) (suc n) (Data.Nat.s≤s le) = ltb m n le

  inb : ∀ (al : AllocState {FS}) x o → AllocState.freed al (serial x) ≡ false → o Data.Nat.< AllocState.block-size al (serial x)
      → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} al) (AtDynamic (cellLoc x o)) ≡ true
  inb al x o fr lt =
    trans (cong (λ b → o Data.Nat.<ᵇ (if b then 0 else AllocState.block-size al (serial x))) fr) (ltb o _ lt)

  -- ★ one store step
  st-step : ∀ frm bl c st p o s x (e : Env) m {y} → e p ≡ just (cellPtr x) → e s ≡ just y
          → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc x o)) ≡ true
          → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vst p o s ⨾ c) e m st) ≡ vstate frm bl c e (stM m (cellPtr x) y (cellLoc x o)) st
  st-step frm bl c st p o s x e m {y} ep es ib h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x′ → maybe′ (λ y′ → e , run (store-at o) (withO y′ (withI x′ m))) (e , faultM m) (e s)) (e , faultM m)) ep)
          (trans (cong (maybe′ (λ y′ → e , run (store-at o) (withO y′ (withI (cellPtr x) m))) (e , faultM m)) es)
                 (cong (e ,_) (trans (vst-cell x o m y (subst (λ q → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc x q)) ≡ true)
                                                              (sym (Data.Nat.Properties.+-identityʳ o)) ib))
                                     (cong (λ q → stM m (cellPtr x) y (cellLoc x q)) (Data.Nat.Properties.+-identityʳ o)))))))

  -- ★★ the names' words into a cell, from offset `o`: the cell reads them back, the rest of the heap as it was
  stN-run : ∀ frm bl c st p x o ns ws (e : Env) m → e p ≡ just (cellPtr x) → gets e ns ≡ just ws
          → AllocState.freed (Mem.alloc m) (serial x) ≡ false → o + length ns Data.Nat.≤ AllocState.block-size (Mem.alloc m) (serial x)
          → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′ → stepsS P (length ns) (vstate frm bl (seqI (stN p o ns) c) e m st) ≡ vstate frm bl c e m′ st
              × At (LocState.heapMem (Mem.loc m′)) x o ws
              × (∀ hl → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl Data.Nat.< o) → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m) hl)
              × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  stN-run frm bl c st p x o []       []       e m ep g fr le h = m , refl , tt , (λ _ _ → refl) , h , refl , refl
  stN-run frm bl c st p x o []       (w ∷ ws) e m ep () fr le h
  stN-run frm bl c st p x o (n ∷ ns) []       e m ep g fr le h = Data.Empty.⊥-elim (len0 (gets-len e (n ∷ ns) g))
    where
      len0 : ∀ {k} → 0 ≡ suc k → Data.Empty.⊥
      len0 ()
  stN-run frm bl c st p x o (n ∷ ns) (w ∷ ws) e m ep g fr le h =
    proj₁ R
    , trans (cong (stepsS P (length ns)) S₁) (proj₁ (proj₂ R))
    , (trans (Un (cellLoc x o) (inj₂ (Data.Nat.Properties.n<1+n o))) (wh-hit H (cellLoc x o) w) , proj₁ (proj₂ (proj₂ R)))
    , (λ hl q → trans (Un hl (weak q)) (wh-miss H (cellLoc x o) w hl (ne hl q)))
    , proj₂ (proj₂ (proj₂ (proj₂ R)))
    where
      G = gets-∷ e n ns g
      wi : w ∷ ws ≡ proj₁ G ∷ proj₁ (proj₂ G)
      wi = proj₁ (proj₂ (proj₂ G))
      en : e n ≡ just w
      en = trans (proj₁ (proj₂ (proj₂ (proj₂ G)))) (cong just (sym (Data.List.Properties.∷-injectiveˡ wi)))
      gr : gets e ns ≡ just ws
      gr = trans (proj₂ (proj₂ (proj₂ (proj₂ G)))) (cong just (sym (Data.List.Properties.∷-injectiveʳ wi)))
      H = LocState.heapMem (Mem.loc m)
      lt : o Data.Nat.< AllocState.block-size (Mem.alloc m) (serial x)
      lt = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.m<m+n o (Data.Nat.s≤s Data.Nat.z≤n)) le
      S₁ = st-step frm bl (seqI (stN p (suc o) ns) c) st p o n x e m ep en (inb (Mem.alloc m) x o fr lt) h
      m₁ = stM m (cellPtr x) w (cellLoc x o)
      le′ : suc o + length ns Data.Nat.≤ AllocState.block-size (Mem.alloc m) (serial x)
      le′ = subst (Data.Nat._≤ AllocState.block-size (Mem.alloc m) (serial x)) (Data.Nat.Properties.+-suc o (length ns)) le
      R = stN-run frm bl c st p x (suc o) ns ws e m₁ ep gr fr le′ h
      Un = proj₁ (proj₂ (proj₂ (proj₂ R)))
      weak : ∀ {hl} → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl Data.Nat.< o)
           → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl Data.Nat.< suc o)
      weak (inj₁ a) = inj₁ a
      weak (inj₂ b) = inj₂ (Data.Nat.Properties.m<n⇒m<1+n b)
      ne : ∀ hl → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl Data.Nat.< o) → ¬ cellLoc x o ≡ hl
      ne .(cellLoc x o) (inj₁ a) refl = a refl
      ne .(cellLoc x o) (inj₂ b) refl = Data.Nat.Properties.<-irrefl refl b

  -- ★ (D730) an allocation: the counter's block, of `k` words, its pointer in `Output`, the counter bumped
  allocM : Mem → ℕ → Mem
  allocM m k =
    mem (record (Mem.loc m) { regs = writeReg (dropScratch Output (LocState.regs (Mem.loc m))) Output
                                       (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m))) })
        (record (Mem.alloc m) { next-heap-ref = suc (AllocState.next-heap-ref (Mem.alloc m))
                              ; block-size = size-with k (AllocState.next-heap-ref (Mem.alloc m)) (AllocState.block-size (Mem.alloc m)) })

  alloc-step : ∀ frm bl c st d k (e : Env) m → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (valloc d k ⨾ c) e m st)
               ≡ vstate frm bl c (set e d (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)))) (allocM m k) st
  alloc-step frm bl c st d k e (mem s al) h = step-run refl h

  -- (D833 option a) an allocation with words pushed: on this machine the same block, its pointer, the counter bumped
  bumpt-step : ∀ frm bl c st d k (e : Env) m → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (vbumpt d k ⨾ c) e m st)
               ≡ vstate frm bl c (set e d (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)))) (allocM m k) st
  bumpt-step frm bl c st d k e (mem s al) h = step-run refl h

  -- (D833 option a) the frontier checked against the limit: nothing changes on this machine
  fits-step : ∀ frm bl c st (e : Env) m → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vfits ⨾ c) e m st) ≡ vstate frm bl c e m st
  fits-step frm bl c st e (mem s al) h = step-run refl h

  -- ★ (D732) a step writing `Output` alone (a tag's, a literal's load)
  outM : Mem → W → Mem
  outM m w = mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output w }) (Mem.alloc m)

  -- the instance's literal load writes the literal's word, and nothing else (owed by the instance:
  -- `Machine.Literals.ld` is the flat machine's)
  LitOK : Set
  LitOK = ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false
        → run (ldConst v) m ≡ outM m (wordOf (Once.LinCore.Core.Syntax.lit fmt v))

  lit-step : ∀ frm bl c st d {b} (v : Lit b) (e : Env) m → LocState.halted (Mem.loc m) ≡ false
           → run (ldConst v) m ≡ outM m (wordOf (Once.LinCore.Core.Syntax.lit fmt v))
           → stepS P (vstate frm bl (vlit d v ⨾ c) e m st)
             ≡ vstate frm bl c (set e d (wordOf (Once.LinCore.Core.Syntax.lit fmt v))) (outM m (wordOf (Once.LinCore.Core.Syntax.lit fmt v))) st
  lit-step frm bl c st d v e m h ok =
    trans (step-run refl h) (cong (λ m′ → vstate frm bl c (set e d (outOf m′)) m′ st) ok)

  -- ★ (D733) a free's step: the pointer into `Input1`, the free's run
  free-step : ∀ frm bl c st p k (e : Env) m {x} → e p ≡ just x → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vfree p k ⨾ c) e m st) ≡ vstate frm bl c e (run (instr-free-heap k) (withI x m)) st
  free-step frm bl c st p k e m {x} ep h =
    trans (step-run refl h)
      (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st)
        (cong (maybe′ (λ x′ → e , run (instr-free-heap k) (withI x′ m)) (e , faultM m)) ep))

  -- ★ the free of a live block of its size: the block freed (`ChainFreeOk.freeAll` of one)
  free-run : ∀ k (m : Mem) b → AllocState.block-size (Mem.alloc m) b ≡ k → AllocState.freed (Mem.alloc m) b ≡ false
           → 0 Data.Nat.< k
           → run (instr-free-heap k) (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) m)
             ≡ mem (proj₁ (Once.CCC.Codegen.ChainFreeOk.freeAll {FS} (b ∷ []) (Mem.loc (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) m)) (Mem.alloc m)))
                   (proj₂ (Once.CCC.Codegen.ChainFreeOk.freeAll {FS} (b ∷ []) (Mem.loc (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) m)) (Mem.alloc m)))
  free-run k (mem s al) b bs fr pos =
    cong (λ g → if (g Data.Bool.∧ true) then _ else faultM (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) (mem s al))) (Once.CCC.Codegen.ChainFreeOk.base-t {FS} k b al bs fr pos)

  -- ★ (D734) a code address into a name (a cell header's words 1–4): ungated, `Output` the address
  code-step : ∀ frm bl c st d ℓ (e : Env) m → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vcode d ℓ ⨾ c) e m st) ≡ vstate frm bl c (set e d (SV-Code ℓ)) (outM m (SV-Code ℓ)) st
  code-step frm bl c st d ℓ e (mem s al) h = step-run refl h
