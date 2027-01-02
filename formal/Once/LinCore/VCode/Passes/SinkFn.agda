-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.SinkFn — plan 0.159, ana Part B, B4: ★ A FUNCTION AND ITS EMITTED FORM (`passFn`): its arm
-- blocks sunk (`Compile.Lower.sinkFn`), then a room check before each SigOp it calls with words pushed (`Compile.CallRoom`,
-- step 4a). Code by code the two are `Passes.Sunk.Sk`; so its instructions are the function's and checks (`all-pass`, its
-- ops the universe's), and its frame's need the function's (`fit-pass`: a sizing covering the emitted form covers it).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_; _⊔_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps; StoredValue)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Passes.SinkFn (fmt : TargetNum) (bw : Base → ℕ) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where

open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Lower fmt bw using (sinkFn; sinkAt; sinkBk)
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Sink
open import Once.LinCore.VCode.Compile.CallRoom fmt ldConst k ro using (owed; before; roomC; roomIf; roomBk; roomFn; selfRoom)
open import Once.LinCore.VCode.Compile.Emit fmt using (module Emit; module EmitAt)
open Emit ldConst k ro using (pushesF; usesF)
open EmitAt ldConst k ro (λ _ → k) using (colOf; regFramed; module Prog)
open Prog (λ _ → false) using (frOf)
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

-- ★ the function emitted
passFn : VFun ℕ → VFun ℕ
passFn f = roomFn (sinkFn f)

private
  before-sk : ∀ m {D c c′} → Sk D c c′ → Sk D c (before m c′)
  before-sk nothing  s = s
  before-sk (just n) s = room s

  -- the instruction a load is before stays next, or a check is
  room-next : ∀ t us reg p {c c′} → Next c c′ → Next c (roomC t us reg p c′)
  room-next t us reg p (n-ins {j} {c′ = c′}) = go (owed t us reg p (j ⨾ c′))
    where
      go : ∀ m → Next (j ⨾ _) (before m (j ⨾ roomC t us reg (just j) c′))
      go nothing  = n-ins
      go (just n) = n-room
  room-next t us reg p (n-ctl c-jmp)         = n-ctl c-jmp
  room-next t us reg p (n-ctl c-brt)         = n-ctl c-brt
  room-next t us reg p (n-ctl c-ret)         = n-ctl c-ret
  room-next t us reg p (n-ctl c-leave)       = n-ctl c-leave
  room-next t us reg p n-room                = n-room

  room-sk : ∀ t us reg p {D c c′} → Sk D c c′ → Sk D c (roomC t us reg p c′)
  room-sk t us reg p (ctl c-jmp)                     = ctl c-jmp
  room-sk t us reg p (ctl c-brt)                     = ctl c-brt
  room-sk t us reg p (ctl c-ret)                     = ctl c-ret
  room-sk t us reg p (ctl c-leave)                   = ctl c-leave
  room-sk t us reg p (push q s)                      = push q (room-sk t us reg p s)
  room-sk t us reg p (pop D₁ {i = i} {c′ = c′} ps s) = before-sk (owed t us reg p (i ⨾ c′)) (pop D₁ ps (room-sk t us reg (just i) s))
  room-sk t us reg p (step {j = j} {c′ = c′} l ps s) = before-sk (owed t us reg p (j ⨾ c′)) (step l ps (room-sk t us reg (just j) s))
  room-sk t us reg p (load {j} {c′ = c′} l n s)      = before-sk (owed t us reg p (j ⨾ c′)) (load l (room-next t us reg (just j) n) (room-sk t us reg (just j) s))
  room-sk t us reg p (room {n = n} s)                = room (room-sk t us reg (just (vroom n)) s)

  roomIf-sk : ∀ b t us reg {c c′} → Sk [] c c′ → Sk [] c (roomIf b t us reg c′)
  roomIf-sk true  t us reg s = room-sk t us reg nothing s
  roomIf-sk false t us reg s = s

  roomBks : ∀ b t us reg {bs bs′} → Blks bs bs′ → Blks bs (map (roomBk b t us reg) bs′)
  roomBks b t us reg []            = []
  roomBks b t us reg (blkR s ∷ ss) = blkR (roomIf-sk b t us reg s) ∷ roomBks b t us reg ss

pass-entry : ∀ f → Sk [] (VFun.entry f) (VFun.entry (passFn f))
pass-entry f = roomIf-sk (pushesF (sinkFn f)) (selfRoom (regFramed (sinkFn f)) (frOf (sinkFn f))) (usesF (sinkFn f)) (λ n → colOf (sinkFn f) n <ᵇ k) (refl-sk (VFun.entry f))

pass-blks : ∀ f → Blks (VFun.blocks f) (VFun.blocks (passFn f))
pass-blks f = roomBks (pushesF (sinkFn f)) (selfRoom (regFramed (sinkFn f)) (frOf (sinkFn f))) (usesF (sinkFn f)) (λ n → colOf (sinkFn f) n <ᵇ k) (sink-blks f)

------------------------------------------------------------------------
-- ★ ITS INSTRUCTIONS
------------------------------------------------------------------------

-- (`r`: a check has it)
module _ {FS : FrameSemantics} {P : VIns ℕ → Set} (r : ∀ n → P (vroom n)) where
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  all-sk : ∀ {D c c′} → Sk D c c′ → All P D → AllC P c → AllC P c′
  all-sk (ctl _)        ds a       = a
  all-sk (push _ s)     ds (p , a) = all-sk s (Data.List.Relation.Unary.All.Properties.++⁺ ds (p ∷ [])) a
  all-sk (pop D₁ _ s)   ds a       =
    let q = Data.List.Relation.Unary.All.Properties.++⁻ʳ D₁ ds
    in Data.List.Relation.Unary.All.head q , all-sk s (Data.List.Relation.Unary.All.Properties.++⁺ (Data.List.Relation.Unary.All.Properties.++⁻ˡ D₁ ds) (Data.List.Relation.Unary.All.tail q)) a
  all-sk (step _ _ s)   ds (p , a) = p , all-sk s ds a
  all-sk (load _ _ s)   ds (p , a) = p , all-sk s ds a
  all-sk (room s)       ds a       = r _ , all-sk s ds a

  all-blks : ∀ {bs bs′} → Blks bs bs′ → All (λ b → AllC P (VBlock.body b)) bs → All (λ b → AllC P (VBlock.body b)) bs′
  all-blks []            []       = []
  all-blks (blkR s ∷ ss) (a ∷ as) = all-sk s [] a ∷ all-blks ss as

  all-pass : ∀ f → AllF P f → AllF P (passFn f)
  all-pass f (e , bs) = all-sk (pass-entry f) [] e , all-blks (pass-blks f) bs

  all-passes : ∀ fs → All (AllF P) fs → All (AllF P) (map passFn fs)
  all-passes []       []       = []
  all-passes (f ∷ fs) (a ∷ as) = all-pass f a ∷ all-passes fs as

------------------------------------------------------------------------
-- ★ ITS FRAME'S NEED (a sinking instruction needs no buffer, a check none)
------------------------------------------------------------------------

module _ {FS : FrameSemantics} (litW : ∀ {b} → Lit b → StoredValue FS) (fr : VFun ℕ → ℕ) where
  private
    module F  = Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst (λ f → fr (passFn f))
    module F′ = Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitF; NeedV; n-no; n-op; needBS; needS; needV)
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
  need-sk ps (room s)               = need-sk ps s

  need-blks : ∀ {bs bs′} → Blks bs bs′ → F.needBS bs ≡ F′.needBS bs′
  need-blks []            = refl
  need-blks (blkR s ∷ ss) = cong₂ _⊔_ (need-sk [] s) (need-blks ss)

  fit-pass : ∀ f → F′.FitF (passFn f) → F.FitF f
  fit-pass f (e , b) = subst (_≤ fr (passFn f)) (sym (need-sk [] (pass-entry f))) e
                     , subst (_≤ fr (passFn f)) (sym (need-blks (pass-blks f))) b
