-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.SinkFn — plan 0.159, ana Part B, B4: ★ A FUNCTION AND ITS SUNK FORM (`Compile.Lower.sinkFn`):
-- block by block a code and its sunk code (`Passes.Sunk.Blks`); so its instructions are the function's (`all-sink`, its
-- ops the universe's), and its frame's need the function's (`fit-sink`: a sizing covering the sunk form covers it).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_; _⊔_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Passes.SinkFn (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Lower fmt bw using (sinkFn; sinkAt; sinkBk)
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Sink
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig)
open import Once.LinCore.VCode.Passes.Sunk fmt
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Machine.PureStep
import Once.LinCore.VCode.Image.EveryInstruction

sinkAt-blks : ∀ n ls bs → Blks bs (sinkAt n ls bs)
sinkAt-blks n ls []       = []
sinkAt-blks n ls (b ∷ bs) = go (Once.LinCore.VCode.Compile.Alloc.memN fmt n ls) ∷ sinkAt-blks (suc n) ls bs
  where
    go : ∀ q → BlkR b (if q then sinkBk b else b)
    go true  = blkR (sinkC-sk _ (VBlock.body b))
    go false = blkR (refl-sk (VBlock.body b))

sink-blks : ∀ f → Blks (VFun.blocks f) (VFun.blocks (sinkFn f))
sink-blks f = sinkAt-blks 0 (VFun.arms f) (VFun.blocks f)

------------------------------------------------------------------------
-- ★ ITS INSTRUCTIONS
------------------------------------------------------------------------

module _ {FS : FrameSemantics} {P : VIns ℕ → Set} where
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  all-sk : ∀ {D c c′} → Sk D c c′ → All P D → AllC P c → AllC P c′
  all-sk (ctl _)        ds a       = a
  all-sk (push _ s)     ds (p , a) = all-sk s (Data.List.Relation.Unary.All.Properties.++⁺ ds (p ∷ [])) a
  all-sk (pop D₁ _ s)   ds a       =
    let r = Data.List.Relation.Unary.All.Properties.++⁻ʳ D₁ ds
    in Data.List.Relation.Unary.All.head r , all-sk s (Data.List.Relation.Unary.All.Properties.++⁺ (Data.List.Relation.Unary.All.Properties.++⁻ˡ D₁ ds) (Data.List.Relation.Unary.All.tail r)) a
  all-sk (step _ _ s)   ds (p , a) = p , all-sk s ds a
  all-sk (load _ _ s)   ds (p , a) = p , all-sk s ds a

  all-blks : ∀ {bs bs′} → Blks bs bs′ → All (λ b → AllC P (VBlock.body b)) bs → All (λ b → AllC P (VBlock.body b)) bs′
  all-blks []            []       = []
  all-blks (blkR s ∷ ss) (a ∷ as) = all-sk s [] a ∷ all-blks ss as

  all-sink : ∀ f → AllF P f → AllF P (sinkFn f)
  all-sink f (e , bs) = e , all-blks (sink-blks f) bs

  all-sinks : ∀ fs → All (AllF P) fs → All (AllF P) (Data.List.Base.map sinkFn fs)
  all-sinks []       []       = []
  all-sinks (f ∷ fs) (a ∷ as) = all-sink f a ∷ all-sinks fs as

------------------------------------------------------------------------
-- ★ ITS FRAME'S NEED (a sinking instruction needs no buffer)
------------------------------------------------------------------------

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (litW : ∀ {b} → Lit b → StoredValue FS) (fr : VFun ℕ → ℕ) where
  private
    module F  = Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst (λ f → fr (sinkFn f))
    module F′ = Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr
    open Once.LinCore.VCode.Compile.Sink fmt using (k-pure; kindI; pureK)

    kd : ∀ b → pureK b ≡ k-pure → b ≡ true
    kd true  _ = refl
    kd false ()

    pure0 : ∀ i c → kindI i ≡ k-pure → F.needS (i ⨾ c) ≡ F.needS c
    pure0 i c k = go (F.needV i) k
      where
        go : ∀ {i} → F.NeedV i → kindI i ≡ k-pure → F.needS (i ⨾ c) ≡ F.needS c
        go (F.n-op {s} {as} {rs}) k = cong (λ b → (if b then 0 else _) ⊔ F.needS c) (Once.LinCore.VCode.Machine.PureStep.PS.word-pureW fmt {FS} ldConst litW s (kd (wordSig s) k))
        go (F.n-no q)             k = q c

    pure0′ : ∀ i c → kindI i ≡ k-pure → F′.needS (i ⨾ c) ≡ F′.needS c
    pure0′ i c k = go (F′.needV i) k
      where
        go : ∀ {i} → F′.NeedV i → kindI i ≡ k-pure → F′.needS (i ⨾ c) ≡ F′.needS c
        go (F′.n-op {s} {as} {rs}) k = cong (λ b → (if b then 0 else _) ⊔ F′.needS c) (Once.LinCore.VCode.Machine.PureStep.PS.word-pureW fmt {FS} ldConst litW s (kd (wordSig s) k))
        go (F′.n-no q)             k = q c

    both : ∀ j {c c′} → F.needS c ≡ F′.needS c′ → F.needS (j ⨾ c) ≡ F′.needS (j ⨾ c′)
    both j {c} {c′} e = go (F.needV j) (F′.needV j)
      where
        go : ∀ {j} → F.NeedV j → F′.NeedV j → F.needS (j ⨾ c) ≡ F′.needS (j ⨾ c′)
        go (F.n-op {s} {as} {rs}) _           = cong (F.needOpS s (length as) (length rs) ⊔_) e
        go (F.n-no _) (F′.n-op {s} {as} {rs}) = cong (F.needOpS s (length as) (length rs) ⊔_) e
        go (F.n-no q) (F′.n-no q′)            = trans (q c) (trans e (sym (q′ c′)))

  need-sk : ∀ {D c c′} → All (λ i → kindI i ≡ k-pure) D → Sk D c c′ → F.needS c ≡ F′.needS c′
  need-sk ps (ctl c-jmp)            = refl
  need-sk ps (ctl c-brt)            = refl
  need-sk ps (ctl c-ret)            = refl
  need-sk ps (ctl c-leave)          = refl
  need-sk ps (push {i = i} {c} k s) = trans (pure0 i c k) (need-sk (Data.List.Relation.Unary.All.Properties.++⁺ ps (k ∷ [])) s)
  need-sk ps (pop D₁ {i = i} {c} {c′} _ s) =
    let r = Data.List.Relation.Unary.All.Properties.++⁻ʳ D₁ ps
    in trans (need-sk (Data.List.Relation.Unary.All.Properties.++⁺ (Data.List.Relation.Unary.All.Properties.++⁻ˡ D₁ ps) (Data.List.Relation.Unary.All.tail r)) s)
             (sym (pure0′ i c′ (Data.List.Relation.Unary.All.head r)))
  need-sk ps (step {j = j} _ _ s)   = both j (need-sk ps s)
  need-sk ps (load {j = j} _ _ s)   = both j (need-sk ps s)

  need-blks : ∀ {bs bs′} → Blks bs bs′ → F.needBS bs ≡ F′.needBS bs′
  need-blks []            = refl
  need-blks (blkR s ∷ ss) = cong₂ _⊔_ (need-sk [] s) (need-blks ss)

  fit-sink : ∀ f → F′.FitF (sinkFn f) → F.FitF f
  fit-sink f (e , b) = subst (_≤ fr (sinkFn f)) (sym (need-sk [] (refl-sk (VFun.entry f)))) e
                     , subst (_≤ fr (sinkFn f)) (sym (need-blks (sink-blks f))) b
