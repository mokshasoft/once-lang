-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Ops — plan 0.159, the other tree walks, map B20: ★ A COVERED OWNED TREE MAP'S
-- FUNCTION WRITES ONLY THE UNIVERSE'S OPS (`Image.Ops.OpIn`), `TreeWalk.Ops.TO.walk-arm`'s form: what `Passes.OpsKept`
-- narrows `Image.ProgramOps.ArmOps` by. Where the cover reads the key (`Cover.CN.CovN`) the key's block is the map's
-- function (`BlockMap.BM.block-map`); its one op-writing piece is the node block's in-place writes (`TreeWrite.inPlace`):
-- each changed word's code (`svCE`, `RO.svCE-ok`), the word a field of the node's normal form, whose ops are the
-- algebra's code's (`AddInUniverse.nf-ops`). The walk's own blocks write none. No recursion is formed (its gate shut),
-- so nothing follows it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.List using (List; []; _∷_; _++_; upTo; filterᵇ; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; filter⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Arm.TreeWrite.Ops (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_; _⊗f_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; envOf; cap; sv-in; sv-inr; sv-pair)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; fieldsOf; treeFold?; tnode)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; bsig)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recOn; recGate)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; VBlock; module VBlock; vblock; _⨾_; vst; vld; vmov; vpush)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (module CN; tf-node)
import Once.LinCore.VCode.Arm.TreeWrite.BlockMap
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse

module TWO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open Lowering U ncty using (blockFun; recMore; recFns; recFns-off; seqI; svCE; envF; fieldAt; module TreeWrite; module TreeNames)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src fmt bw {FS} U ncty kin using (ok-ops)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (OkV; RunOK; nf-ops; envOf-ok; ok-unit; ok-in; ok-inr; ok-pair; ok-var; ok-hidden; ok-app; ok-op; ok-cond)
  open CN U ncty using (CovN; module CovN)
  open Once.LinCore.VCode.Arm.TreeWrite.BlockMap.BM fmt ans bw U ncty using (block-map)
  open In U using (AIn)
  open Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  OI : VIns ℕ → Set
  OI = OpIn U

  -- (the pieces the copy's and the prune's proofs share: `OpsB`, `OpsPrune`)
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  okv-of : ∀ {B} (m : Maybe (ℕ × SV)) {z} → RunOK m B → map proj₂ m ≡ just z → OkV z B
  okv-of nothing        o ()
  okv-of (just (_ , y)) o refl = o

  allC-seqI : (is : List (VIns ℕ)) (k : VCode ℕ) → All OI is → AllC OI k → AllC OI (seqI is k)
  allC-seqI []       k ps ok = ok
  allC-seqI (i ∷ is) k (p ∷ ps) ok = p , allC-seqI is k ps ok

  -- ★ a flat layer's fields, read off a value of the layer: each of the universe's ops where the value is
  fields-ok : ∀ {G X y fs} → Flat G → OkV y (LF∙ G X) → fieldsOf G y ≡ just fs → All OpsV fs
  fields-ok f-id o refl = ok-ops o ∷ []
  fields-ok f-b  o refl = ok-ops o ∷ []
  fields-ok f-one o refl = []
  fields-ok {G ⊗f H} {fs = fs} (f-pair fa fb) (ok-pair {a} {b} oa ob) e = go (fieldsOf G a) refl (fieldsOf H b) refl e
    where
      go : ∀ m → fieldsOf G a ≡ m → ∀ n → fieldsOf H b ≡ n → (m >>= λ as → n >>= λ bs → just (as ++ bs)) ≡ just fs → All OpsV fs
      go (just as) ea (just bs) eb refl = ++⁺ (fields-ok fa oa ea) (fields-ok fb ob eb)
      go (just as) ea nothing   eb ()
      go nothing   ea n         eb ()
  fields-ok (f-pair fa fb) ok-var ()
  fields-ok (f-pair fa fb) ok-hidden ()
  fields-ok (f-pair fa fb) (ok-app _) ()
  fields-ok (f-pair fa fb) (ok-op _ _ _) ()
  fields-ok (f-pair fa fb) (ok-cond _ _ _) ()

  -- a flat layer's fields, read as variables (`TreeWalk.Ops.TO.lay-ok`)
  lay-ok : ∀ {G X} → Flat G → ∀ n → OkV (proj₁ (layIn G n)) (LF∙ G X)
  lay-ok f-id n = ok-var
  lay-ok f-one n = ok-unit
  lay-ok f-b n = ok-var
  lay-ok (f-pair {A} fa fb) n = ok-pair (lay-ok fa n) (lay-ok fb (proj₂ (layIn A n)))

  field-ok : ∀ {fs} → All OpsV fs → ∀ i → OpsV (fieldAt fs i)
  field-ok []       i       = tt
  field-ok (o ∷ os) zero    = o
  field-ok (o ∷ os) (suc i) = field-ok os i

  -- ★★ the map's code at a layer: its in-place writes, and its blocks, the universe's ops where the fields' are
  module Code (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (FO : All OpsV fs) where
    open TreeWrite x wC p qs fs using (words; changed; put; goW; inPlace; loads; moved; missing; reads; src; childK; module MapD; mapStart; mapFun; kid; off)
    open TreeNames x using (flds; t)

    words-ok : ∀ is → All (λ w → OpsV (proj₂ w)) (Data.List.map (λ i → i , fieldAt fs i) is)
    words-ok []       = []
    words-ok (i ∷ is) = field-ok FO i ∷ words-ok is

    changed-ok : All (λ w → OpsV (proj₂ w)) changed
    changed-ok = filter⁺ _ (words-ok (filterᵇ (λ i → not (kid i)) (upTo (length fs))))

    lds : ∀ is → All OI (loads is)
    lds []       = []
    lds (i ∷ is) = tt ∷ lds is

    vsts : ∀ (is : List ℕ) → All OI (Data.List.map (λ i → vst x (off i) (flds + src i)) is)
    vsts []       = []
    vsts (i ∷ is) = tt ∷ vsts is

    goW-ok : ∀ ws fr → All (λ w → OpsV (proj₂ w)) ws → ∀ {c f′} → goW ws fr ≡ just (c , f′) → All OI c
    goW-ok []             fr _          refl = vsts _
    goW-ok ((i , e) ∷ ws) fr (oe ∷ oes) {c} {f′} q = at (svCE e (envF flds) fr) (svCE-ok e oe (envF flds) fr) q
      where
        at : ∀ m → OkM m → put x i m (goW ws) ≡ just (c , f′) → All OI c
        at (just (is , (v ∷ []) , fr₁)) om q′ = bm (goW ws fr₁) refl q′
          where
            bm : ∀ r → goW ws fr₁ ≡ r → map (λ q → is ++ vst x (off i) v ∷ proj₁ q , proj₂ q) r ≡ just (c , f′) → All OI c
            bm (just (c₁ , f₁)) e₁ refl = ++⁺ om (tt ∷ goW-ok ws fr₁ oes e₁)
            bm nothing          _  ()
        at nothing                       _ ()
        at (just (is , [] , fr₁))        _ ()
        at (just (is , v ∷ w ∷ vs , fr₁)) _ ()

    -- (`rd`: the words read already, a prune's test's)
    inPlace-ok : ∀ rd fr {is c′} → inPlace rd fr ≡ just (is , c′) → All OI is
    inPlace-ok rd fr q = bm (goW changed fr) refl q
      where
        bm : ∀ r → goW changed fr ≡ r → ∀ {is c′} → map (λ q → loads (missing rd (reads changed)) ++ loads moved ++ proj₁ q , proj₂ q) r ≡ just (is , c′) → All OI is
        bm (just (c₁ , f₁)) e refl = ++⁺ (lds (missing rd (reads changed))) (++⁺ (lds moved) (goW-ok changed fr changed-ok e))
        bm nothing          e ()

    -- the walk's blocks: no op
    childK-ok : ∀ y q k → AllC OI k → AllC OI (childK y q k)
    childK-ok y q k ok = by (src q ≡ᵇ q)
      where
        by : ∀ b → AllC OI (if b then vld y x (off q) ⨾ k else vmov y (flds + src q) ⨾ k)
        by true  = tt , ok
        by false = tt , ok

    waits-ok : ∀ n rs → AllC OI (MapD.Apart.waits t (childK t) (λ q k → vpush t ⨾ k) n rs)
    waits-ok n []       = childK-ok x p _ tt
    waits-ok n (r ∷ rs) = childK-ok t r _ tt

    wblocks-ok : ∀ n rs → All (λ b → AllC OI (VBlock.body b)) (Data.List.map (vblock []) (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) n rs))
    wblocks-ok n []       = []
    wblocks-ok n (r ∷ rs) = (tt , tt) ∷ waits-ok (2 + n) rs ∷ wblocks-ok (2 + n) rs

    fun-ok : ∀ j ps is fr → All OI is → AllF OI (mapFun j ps (is , fr))
    fun-ok j ps is fr io =
      tt , ++⁺ (++⁺ ((tt , tt , tt , tt) ∷ allC-seqI is MapD.nextC io (waits-ok MapD.waitL qs) ∷ wblocks-ok MapD.waitL qs)
                    ((tt , tt) ∷ tt ∷ []))
               (tt ∷ [])

  -- ★★ a covered owned tree map's block function, and what follows it, hold only the universe's ops
  map-arm : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
          → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CovN ds′ G alg (wsz E))
          → AIn (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg)
          → ∀ j ev → AllF OI (blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev)
                     × All (AllF OI) (recMore j (recFns j (kfold {at = pa} ds′ (Kone ⊕f G) alg)))
  map-arm {ds′ = ds′} {E} {G} {pa} {alg} w C a j ev =
      subst (AllF OI) (sym (block-map j {ds′ = ds′} {E} {G} {pa} {alg} ev C w))
            (Code.fun-ok (wsz E) (wCT G) (CovN.p C) (CovN.qs C) (CovN.fs C) FO j (upTo (wsz E) ++ wsz E ∷ []) (CovN.is C) (CovN.fr C)
               (Code.inPlace-ok (wsz E) (wCT G) (CovN.p C) (CovN.qs C) (CovN.fs C) FO [] _ (CovN.isE C)))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kfold {at = pa} ds′ (Kone ⊕f G) alg) off)) []
    where
      OC : OkV (CovN.c C) (μt (Kone ⊕f G))
      OC = okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok E) (ok-inr (lay-ok (CovN.fG C) 0))) (CovN.nodeT C)
      oy : OkV (sv-in (sv-inr (CovN.y C))) (μt (Kone ⊕f G)) → OkV (CovN.y C) (LF∙ G (μt (Kone ⊕f G)))
      oy (ok-in (ok-inr o)) = o
      FO : All OpsV (CovN.fs C)
      FO = fields-ok (CovN.fG C) (oy (subst (λ c → OkV c (μt (Kone ⊕f G))) (CovN.cE C) OC)) (CovN.fsE C)
      TF : treeFold? ds′ (Kone ⊕f G) alg ≡ just (tnode nothing (CovN.fs C))
      TF = tf-node {E = E} {G = G} {ds = ds′} {alg = alg} (CovN.fG C) (CovN.kids C) (CovN.nilS C) (CovN.nodeT C) (CovN.sl C) (CovN.nodeE C)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      off : recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kfold {at = pa} ds′ (Kone ⊕f G) alg))) w) shut
