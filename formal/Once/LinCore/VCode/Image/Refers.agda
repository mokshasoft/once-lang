-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Refers (was `VImgLow`, T4b) — plan 0.159 (D743 item 7, the VCode image's facts):
-- ★ WHAT EVERY INSTRUCTION THE LOWERING WRITES REFERS TO (`RI`), over an
-- abstract universe `U` (D700). A cell's size is a word at least (`valloc`,
-- `vfree`, `vfreec`: a header and more, `1 ⊔`, `cellW`); a code word's label
-- is a key's trampoline (`CodeK`: `tl (idx p)`, and `tramp (idx p)` is one
-- function: a body's and an observation's always, a copy's and a free's at
-- a cell type, D486's live index); a sigop is what an op of the universe
-- lowers to (`OpK`: itself, or a comparison's block, `opSig`, as the slot
-- lowering's `ImageAll.Ref`); a direct call names a key's block.
--
-- `lowC-ok`/`lowI-ok`: one mutual induction over the image code beside
-- `VCode.Compile.Lower.lowC`/`lowI` (as `ImageAll.Low`, but over the builder's state:
-- every block the run fills has `RI` throughout, `Gd`). Then each key's
-- function (`blockFun-ok`: the recognised fold's schema with its add an op
-- of the universe, `VCode.Arm.Monoid.AddInUniverse.sum-op`; a lent fold's read-only loop
-- likewise, `lentFold-ok` by `lent-sum-op` (T3b S6b); else the image code's), its
-- trampolines (`tramp-ok`), and main (`main-ok`, at any code: D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_; s≤s; z≤n; _≡ᵇ_)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Image.Refers (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Nat.Properties using (m≤m⊔n)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.TagBound using (TagW)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (SigOpSem; blockV; primV; ffiV; callsV; emitsV; haltsV; module SigOpInfo)
open import Once.Arith.SigOp.Compare using (cmp-of)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; AKey; allK; cty; module In)
open import Once.LinCore.Lower fmt bw using (nameOf; nameA; tl; idx; lentW; cmpOf; opSig)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; vpush; vpop; vpushz; vkeep; vtake; vgive; vbump; vbumpt; vfits; vroom; vcallt)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Core.BoolSwap fmt using (sw; nsw; swapV)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAddSem)
open import Once.LinCore.CoreOpt.Recognise.Entry using (g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; BLIST; NAT; monoidFold-inv; MonoidInv; monoid-inv; monoid-case; monoid-nat; module MonoidAlg; module NatAlg)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (LentInv; lentRead-inv; lent-case; lent-op; lent-nat)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (ArmKey; NotArm; arm?)
import Once.LinCore.VCode.Lowering.BlockChoice
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FSm} using (AllC; AllF)
open import Once.LinCore.VCode.Image.WhileCode fmt bw {FSm} using (renK-all; popK-all; bumpK-all; allocs-all; sinkC-all)
import Once.LinCore.VCode.Compile.Simplify
import Once.LinCore.VCode.Compile.Sink
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse

-- a cell of `1 ⊔` words, or a header and more, has a word
one≤⊔ : ∀ n → 1 ≤ 1 ⊔ n
one≤⊔ n = m≤m⊔n 1 n

one≤hdr : ∀ w → 1 ≤ hdr + w
one≤hdr w = s≤s z≤n

cellW-ok : ∀ lay w → 1 ≤ cellW lay w
cellW-ok lay-cell w = one≤⊔ w
cellW-ok lay-null w = one≤⊔ (w ∸ 1)

-- the integer add is no comparison
add-cmp : ∀ {A B} (sm : SigOpSem A B) → isAddSem sm ≡ true → cmp-of sm ≡ nothing
add-cmp (blockV e eA eB) q = refl
add-cmp (primV p) ()
add-cmp ffiV ()
add-cmp callsV ()
add-cmp (emitsV _) ()
add-cmp (haltsV _) ()

module R (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where   -- every block inside (`Image.Universe.ProgramW.blocks-in`)
  open Lowering U ncty
  open In U using (BIn; CIn; IIn; PrimIn; inCc; inFc; inO)
  open Once.LinCore.VCode.Lowering.BlockChoice.Choice fmt ans bw U ncty using (block-sum; block-lent; fold-rest; lent-rest; free-rest; copy-rest)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (sum-op; nat-op; lent-sum-op; lent-nat-op)

  ----------------------------------------------------------------------
  -- ★ the property
  ----------------------------------------------------------------------

  -- block `j`'s one trampoline
  TrK : ∀ {σ} → ℕ → Key σ → Set
  TrK j κ = Σ (VFun ℕ) λ g → tramp j κ ≡ g ∷ []

  -- a code word's label: a key's trampoline
  CodeK : LabelId → Set
  CodeK ℓ = Σ AKey λ a → Σ (a ∈ allK U) λ p → ℓ ≡ tl (idx p) × TrK (idx p) (proj₂ a)

  -- a sigop: an op of the universe, lowered (`ImageAll.Ref`'s)
  OpK : Sig → Set
  OpK s = Σ Sig λ s′ → s′ ∈ Univ.ops U × s ≡ opSig s′ (cmpOf s′)

  -- a direct call: a key's block, or (plan 0.159 arm 3, foldl) a key's accumulator entry (`Lowering.AccWalkCode`)
  CallK : CanonicalName → Set
  CallK f = Σ AKey λ a → Σ (a ∈ allK U) λ p → (f ≡ nameOf (idx p)) ⊎ (f ≡ nameA (idx p))

  RI : VIns ℕ → Set
  RI (valloc d j)    = 1 ≤ j
  RI (vfree p j)     = 1 ≤ j
  RI (vfreec f l j)  = 1 ≤ j
  RI (vcode d ℓ)     = CodeK ℓ
  RI (vop s as rs)   = OpK s
  RI (vcall f as rs) = CallK f
  RI (vmov d s)      = ⊤
  RI (vld d p j)     = ⊤
  RI (vst p j s)     = ⊤
  RI (vaddr d p j)   = ⊤
  RI (vlit d v)      = ⊤
  RI (vtag d t)      = TagW t   -- D765 continued: a coproduct injection's
  RI (vnz d s)       = ⊤
  RI (vz d s)        = ⊤
  RI (vcallc c w as rs) = ⊤
  -- (plan 0.159: the loop forms')
  RI (vcallt f as rs) = CallK f
  RI (vtake d j)    = 1 ≤ j
  RI (vgive s j)    = 1 ≤ j
  RI (vbump d j)    = 1 ≤ j
  RI (vbumpt d j)   = 1 ≤ j
  RI (vpush s)      = ⊤
  RI (vpop d)       = ⊤
  RI (vpushz p j)   = ⊤
  RI (vkeep s)      = ⊤
  RI vfits          = ⊤
  RI (vroom n)      = ⊤

  -- the builder's blocks, a run's result, a continuation's
  Gs : St → Set
  Gs σ = All (λ b → AllC RI (VBlock.body b)) (St.blks σ)

  Ok : VCode ℕ × St → Set
  Ok r = AllC RI (proj₁ r) × Gs (proj₂ r)

  KN : (Nm → St → VCode ℕ × St) → Set
  KN kk = ∀ r σ → Gs σ → Ok (kk r σ)

  KS : ∀ {T} → Kont T → Set
  KS k = ∀ nm σ → Gs σ → Ok (k nm σ)

  ----------------------------------------------------------------------
  -- the builder
  ----------------------------------------------------------------------

  pre-ok : ∀ is r → All RI is → Ok r → Ok (pre is r)
  pre-ok []       r []       o = o
  pre-ok (i ∷ is) r (p ∷ ps) o = (p , proj₁ (pre-ok is r ps o)) , proj₂ (pre-ok is r ps o)

  seqI-ok : ∀ is c → All RI is → AllC RI c → AllC RI (seqI is c)
  seqI-ok []       c []       a = a
  seqI-ok (i ∷ is) c (p ∷ ps) a = p , seqI-ok is c ps a

  ldN-ok : ∀ p o ns → All RI (ldN p o ns)
  ldN-ok p o []       = []
  ldN-ok p o (n ∷ ns) = tt ∷ ldN-ok p (suc o) ns

  stN-ok : ∀ p o ns → All RI (stN p o ns)
  stN-ok p o []       = []
  stN-ok p o (n ∷ ns) = tt ∷ stN-ok p (suc o) ns

  tags-ok : ∀ t → TagW t → ∀ (ns : Nm) → All RI (Data.List.map (λ n → vtag n t) ns)
  tags-ok t w []       = []
  tags-ok t w (n ∷ ns) = w ∷ tags-ok t w ns

  freeIf-ok : ∀ b p n → 1 ≤ n → All RI (freeIf b p n)
  freeIf-ok true  p n q = q ∷ []
  freeIf-ok false p n q = []

  private
    setAt-ok : ∀ {P : VBlock ℕ → Set} xs n b → All P xs → P b → All P (setAt xs n b)
    setAt-ok []       n       b []       q = []
    setAt-ok (x ∷ xs) zero    b (p ∷ ps) q = q ∷ ps
    setAt-ok (x ∷ xs) (suc n) b (p ∷ ps) q = p ∷ setAt-ok xs n b ps q

  fill-ok : ∀ l b σ → Gs σ → AllC RI (VBlock.body b) → Gs (fill l b σ)
  fill-ok l b σ g a = setAt-ok (St.blks σ) l b g a

  res-ok : ∀ σ → Gs σ → Gs (proj₂ (reserve σ))
  res-ok σ g = ++⁺ g (tt ∷ [])

  resN-ok : ∀ n σ → Gs σ → Gs (proj₂ (reserveN n σ))
  resN-ok zero    σ g = g
  resN-ok (suc n) σ g = resN-ok n (proj₂ (reserve σ)) (res-ok σ g)

  freshA-ok : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → Gs σ → Gs (proj₂ (freshA ns σ))
  freshA-ok []       σ g = g
  freshA-ok (n ∷ ns) σ g = freshA-ok ns (proj₂ (freshN (length n) σ)) g

  freshS-ok : ∀ {sh} (nm : Nms sh) σ → Gs σ → Gs (proj₂ (freshS nm σ))
  freshS-ok (es ∥ₙ os) σ g = freshA-ok os (proj₂ (freshA es σ)) (freshA-ok es σ g)

  ----------------------------------------------------------------------
  -- code words: a key's trampoline
  ----------------------------------------------------------------------

  private
    mapWith∈-∈ : ∀ {A B : Set} (xs : List A) (h : ∀ {x} → x ∈ xs → B) {x} (m : x ∈ xs) → h m ∈ mapWith∈ xs h
    mapWith∈-∈ (x ∷ xs) h (here refl) = here refl
    mapWith∈-∈ (x ∷ xs) h (there m)   = there (mapWith∈-∈ xs (λ p → h (there p)) m)

    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    ∨-l : ∀ {a} b → a ≡ true → (a ∨ b) ≡ true
    ∨-l b refl = refl

    ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
    ∨-r true  e = refl
    ∨-r false e = e

    any-∈ : ∀ j (xs : List ℕ) → j ∈ xs → any (j ≡ᵇ_) xs ≡ true
    any-∈ j (x ∷ xs) (here refl) = ∨-l _ (≡ᵇ-refl j)
    any-∈ j (x ∷ xs) (there m)   = ∨-r (j ≡ᵇ x) (any-∈ j xs m)

    ifT : ∀ (b : Bool) (g : VFun ℕ) → b ≡ true → Σ (VFun ℕ) λ g′ → _≡_ {A = List (VFun ℕ)} (if b then g ∷ [] else []) (g′ ∷ [])
    ifT true g refl = g , refl

  live-c : ∀ {T} (m : T ∈ Univ.cts U) → liveT (idx (inCc m)) ≡ true
  live-c m = any-∈ _ liveIdx (∈-++⁺ˡ (mapWith∈-∈ (Univ.cts U) (λ m′ → idx (inCc m′)) m))

  live-f : ∀ {T} (m : T ∈ Univ.cts U) → liveT (idx (inFc m)) ≡ true
  live-f m = any-∈ _ liveIdx (∈-++⁺ʳ (mapWith∈ (Univ.cts U) (λ m′ → idx (inCc m′))) (mapWith∈-∈ (Univ.cts U) (λ m′ → idx (inFc m′)) m))

  code-at : ∀ {a} (p : a ∈ allK U) → TrK (idx p) (proj₂ a) → CodeK (tl (idx p))
  code-at p t = _ , p , refl , t

  code-c : ∀ {T} (m : T ∈ Univ.cts U) → CodeK (tl (idx (inCc m)))
  code-c m = code-at (inCc m) (ifT (liveT (idx (inCc m))) _ (live-c m))

  code-f : ∀ {T} (m : T ∈ Univ.cts U) → CodeK (tl (idx (inFc m)))
  code-f m = code-at (inFc m) (ifT (liveT (idx (inFc m))) _ (live-f m))

  -- ★ D498: a many-use closure's word 1, the lent entry's or the owned body's
  code-lent : ∀ {Γ} {ds : Defs Γ} {g X A B} {b : Tm Γ X A B} {γ : Gd g b} {Γ′} {ds′ : Defs Γ′} {X′ A′ B′ g′}
                {b′ : Tm Γ′ One (X′ ⊗t A′) B′} {γ′ : Gd g′ b′} (l : Bool)
            → (kb : l ≡ true → (_ , kbodyω ds b γ) ∈ allK U) (ko : (_ , kbody1 ds′ b′ γ′) ∈ allK U)
            → CodeK (tl (lentW l kb (idx ko)))
  code-lent true  kb ko = code-at (kb refl) (_ , refl)
  code-lent false kb ko = code-at ko (_ , refl)

  header-ok : ∀ c w jb jc jf jo xs σ → CodeK (tl jb) → CodeK (tl jc) → CodeK (tl jf) → CodeK (tl jo)
            → All RI (proj₁ (header c w jb jc jf jo xs σ))
  header-ok c w jb jc jf jo xs σ qb qc qf qo =
    one≤hdr w ∷ tt ∷ qb ∷ tt ∷ qc ∷ tt ∷ qf ∷ tt ∷ qo ∷ tt ∷ stN-ok c hdr xs

  recloseIs-ok : ∀ c w xs ns → All RI (recloseIs c w xs ns)
  recloseIs-ok c w xs ns = one≤hdr w ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ stN-ok (nth ns 0) hdr xs

  ----------------------------------------------------------------------
  -- ★ a prim's code
  ----------------------------------------------------------------------

  opCode-ok : ∀ s → s ∈ Univ.ops U → ∀ c → cmpOf s ≡ c → ∀ ns n → All RI (proj₁ (opCode s ns n c))
  opCode-ok s p nothing  e ns n = (s , p , sym (cong (opSig s) e)) ∷ []
  opCode-ok s p (just o) e ns n = (s , p , sym (cong (opSig s) e)) ∷ tt ∷ []

  -- (the bool prototype) the braiding of `Bool`: its one `vz`, or nothing
  swapL-ok : ∀ {Γ A B C} (f : LTm Γ A C) (g : LTm Γ B C) ns n v → All RI (proj₁ (swapL f g ns n v))
  swapL-ok f g ns n (sw _ _) = tt ∷ []
  swapL-ok f g ns n nsw = []

  lowP-ok : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) ns n → All RI (proj₁ (lowP ds g ev ns n))
  lowP-ok ds lid           () ns n
  lowP-ok ds (f ∘l g)      () ns n
  lowP-ok ds (f ⊗l g)      () ns n
  lowP-ok ds (lcase f g)   ev ns n = swapL-ok f g ns n (swapV f g)
  lowP-ok ds lzero         () ns n
  lowP-ok ds (lcata F w alg) () ns n
  lowP-ok ds (liter f φ)   () ns n
  lowP-ok ds (lapp p)      () ns n
  lowP-ok ds dup           () ns n
  lowP-ok ds lev           () ns n
  lowP-ok ds levω          () ns n
  lowP-ok ds lout          () ns n
  lowP-ok ds (blift f)     () ns n
  lowP-ok ds bcopy         () ns n
  lowP-ok ds (lend b)      () ns n
  lowP-ok ds ρl ev ns n      = []
  lowP-ok ds ρl⁻ ev ns n     = []
  lowP-ok ds lul ev ns n     = []
  lowP-ok ds lul⁻ ev ns n    = []
  lowP-ok ds lassoc ev ns n  = []
  lowP-ok ds lassoc⁻ ev ns n = []
  lowP-ok ds lswap ev ns n   = []
  lowP-ok ds drop ev ns n    = []
  lowP-ok ds ldist ev ns n   = []
  lowP-ok ds (lclo F p) ev ns n = []
  lowP-ok ds linl ev ns n    = tt ∷ []
  lowP-ok ds linr ev ns n    = tt ∷ []
  lowP-ok ds (lIn {F = F}) ev ns n = one≤⊔ (wsz (LF∙ F (μt F))) ∷ stN-ok _ 0 ns
  lowP-ok ds (lOutμ {F = F}) ev ns n = ++⁺ (ldN-ok (hd ns) 0 _) (one≤⊔ (wsz (LF∙ F (μt F))) ∷ [])
  lowP-ok ds (lconst v) ev ns n = tt ∷ []
  lowP-ok ds (lop s) ev ns n = opCode-ok s ev (cmpOf s) refl ns n
  lowP-ok ds (llam {X = X} b γ) (kb , x) ns n =
    header-ok _ (wsz X) _ _ _ _ ns _ (code-at kb (_ , refl)) (code-c x) (code-f x) (code-at kb (_ , refl))
  lowP-ok ds (llamω {g = g} {X = X} {A} {B} b γ) (kb , x , ko) ns n =
    header-ok _ (wsz X) _ _ _ _ ns _ (code-lent (Univ.lct U (Fn many g A B)) kb ko) (code-c x) (code-f x) (code-at ko (_ , refl))
  lowP-ok ds (llamωᶜ {g = g} {X = X} {A} {B} b₀ γ) (kb , x , ko) ns n =
    header-ok _ (wsz X) _ _ _ _ ns _ (code-lent (Univ.lct U (Fn many g A B)) kb ko) (code-c x) (code-f x) (code-at ko (_ , refl))
  lowP-ok ds (lunf {F = F} {S = S₀}) (nu , o) ns n =
    header-ok _ (wsz (cty (F , S₀))) _ _ _ _ ns _ (code-at (inO o nu) (_ , refl)) (code-c (ncty nu)) (code-f (ncty nu)) (code-at (inO o nu) (_ , refl))

  ----------------------------------------------------------------------
  -- ★ the branching helpers: a join, a node, a read, an exchange, a copy
  ----------------------------------------------------------------------

  branchJ-ok : ∀ t w (z nz : ℕ → St → VCode ℕ × St) kk σ → (∀ J σ → Gs σ → Ok (z J σ)) → (∀ J σ → Gs σ → Ok (nz J σ))
             → KN kk → Gs σ → Ok (branchJ t w z nz kk σ)
  branchJ-ok t w z nz kk σ zo no kn g =
    let σa = proj₂ (reserve σ) ; L0 = proj₁ (reserve σ)
        σb = proj₂ (reserve σa) ; L1 = proj₁ (reserve σa)
        σc = proj₂ (reserve σb) ; J = proj₁ (reserve σb)
        js = proj₁ (freshN w σc) ; σd = proj₂ (freshN w σc)
        Z = z J σd
        oZ = zo J σd (res-ok σb (res-ok σa (res-ok σ g)))
        σe = fill L0 (vblock [] (proj₁ Z)) (proj₂ Z)
        N = nz J σe
        oN = no J σe (fill-ok L0 (vblock [] (proj₁ Z)) (proj₂ Z) (proj₂ oZ) (proj₁ oZ))
        σf = fill L1 (vblock [] (proj₁ N)) (proj₂ N)
        K = kk js σf
        oK = kn js σf (fill-ok L1 (vblock [] (proj₁ N)) (proj₂ N) (proj₂ oN) (proj₁ oN))
    in tt , fill-ok J (vblock js (proj₁ K)) (proj₂ K) (proj₂ oK) (proj₁ oK)

  -- (D803) a branch to two blocks of their own
  arms-ok : ∀ t (f₀ f₁ : St → VCode ℕ × St) σ → (∀ σ → Gs σ → Ok (f₀ σ)) → (∀ σ → Gs σ → Ok (f₁ σ)) → Gs σ → Ok (arms t f₀ f₁ σ)
  arms-ok t f₀ f₁ σ o₀ o₁ g =
    let σa = proj₂ (reserve σ) ; σb = proj₂ (reserve σa)
        A = f₀ σb
        oA = o₀ σb (res-ok σa (res-ok σ g))
        σc = fill (length (St.blks σ)) (vblock [] (proj₁ A)) (proj₂ A)
        B = f₁ σc
        oB = o₁ σc (fill-ok (length (St.blks σ)) (vblock [] (proj₁ A)) (proj₂ A) (proj₂ oA) (proj₁ oA))
    in tt , fill-ok (length (St.blks σa)) (vblock [] (proj₁ B)) (proj₂ B) (proj₂ oB) (proj₁ oB)

  muIn-ok : ∀ lay w ns kk σ → KN kk → Gs σ → Ok (muIn lay w ns kk σ)
  muIn-ok lay-cell w ns kk σ kn g =
    pre-ok (valloc (hd (proj₁ (freshN 1 σ))) (cellW lay-cell w) ∷ stN (hd (proj₁ (freshN 1 σ))) 0 ns)
           (kk (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ)))
           (one≤⊔ w ∷ stN-ok _ 0 ns) (kn _ _ g)
  muIn-ok lay-null w ns kk σ kn g =
    branchJ-ok (hd ns) 1
      (λ J σ₁ → vtag (hd (proj₁ (freshN 1 σ₁))) nullTag ⨾ jmp J (proj₁ (freshN 1 σ₁)) , proj₂ (freshN 1 σ₁))
      (λ J σ₁ → seqI (valloc (hd (proj₁ (freshN 1 σ₁))) (cellW lay-null w)
                       ∷ stN (hd (proj₁ (freshN 1 σ₁))) 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 ns))))
                     (jmp J (proj₁ (freshN 1 σ₁))) , proj₂ (freshN 1 σ₁))
      kk σ
      (λ J σ₁ g₁ → (tt , tt) , g₁)
      (λ J σ₁ g₁ → seqI-ok (valloc (hd (proj₁ (freshN 1 σ₁))) (cellW lay-null w)
                             ∷ stN (hd (proj₁ (freshN 1 σ₁))) 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 ns))))
                           (jmp J (proj₁ (freshN 1 σ₁))) (one≤⊔ (w ∸ 1) ∷ stN-ok _ 0 _) tt , g₁)
      kn g

  muOut-ok : ∀ lay w fr p kk σ → KN kk → Gs σ → Ok (muOut lay w fr p kk σ)
  muOut-ok lay-cell w fr p kk σ kn g =
    pre-ok (ldN p 0 (proj₁ (freshN w σ)) ++ freeIf fr p (cellW lay-cell w)) (kk (proj₁ (freshN w σ)) (proj₂ (freshN w σ)))
           (++⁺ (ldN-ok p 0 _) (freeIf-ok fr p _ (one≤⊔ w))) (kn _ _ g)
  muOut-ok lay-null w fr p kk σ kn g =
    branchJ-ok p w
      (λ J σ₁ → seqI (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ₁))) (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁))
      (λ J σ₁ → seqI (vtag (hd (proj₁ (freshN w σ₁))) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ₁))))
                       ++ freeIf fr p (cellW lay-null w))
                     (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁))
      kk σ
      (λ J σ₁ g₁ → seqI-ok (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ₁))) (jmp J (proj₁ (freshN w σ₁)))
                           (tags-ok nullTag tt _) tt , g₁)
      (λ J σ₁ g₁ → seqI-ok (vtag (hd (proj₁ (freshN w σ₁))) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ₁))))
                             ++ freeIf fr p (cellW lay-null w))
                           (jmp J (proj₁ (freshN w σ₁)))
                           (tt ∷ ++⁺ (ldN-ok p 0 _) (freeIf-ok fr p _ (one≤⊔ (w ∸ 1)))) tt , g₁)
      kn g

  xchgL-ok : ∀ lay w p l (k : Nm → Nm → St → VCode ℕ × St) σ → (∀ a b σ → Gs σ → Ok (k a b σ)) → Gs σ → Ok (xchgL lay w p l k σ)
  xchgL-ok lay-cell w p l k σ kn g =
    pre-ok (ldN (hd p) 0 (proj₁ (freshN w σ)) ++ stN (hd p) 0 l) (k p (proj₁ (freshN w σ)) (proj₂ (freshN w σ)))
           (++⁺ (ldN-ok (hd p) 0 _) (stN-ok (hd p) 0 l)) (kn _ _ _ g)
  xchgL-ok lay-null w p l k σ kn g =
    branchJ-ok (hd p) (suc w) (λ J σ₁ → xnNil w l J (freshN w σ₁)) (λ J σ₁ → xnCons w (hd p) l J (freshN w σ₁))
      (λ js σ′ → k (Data.List.take 1 js) (Data.List.drop 1 js) σ′) σ
      (λ J σ₁ g₁ → pre-ok (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ₁)))
                          (muIn lay-null w l (λ r σ₃ → jmp J (r ++ proj₁ (freshN w σ₁)) , σ₃) (proj₂ (freshN w σ₁)))
                          (tags-ok nullTag tt _)
                          (muIn-ok lay-null w l (λ r σ₃ → jmp J (r ++ proj₁ (freshN w σ₁)) , σ₃) (proj₂ (freshN w σ₁)) (λ r σ₃ g₃ → tt , g₃) g₁))
      (λ J σ₁ g₁ → pre-ok (vtag (hd (proj₁ (freshN w σ₁))) consTag ∷ ldN (hd p) 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ₁)))))
                          (arms (hd l) (λ σ₃ → xnFree w (hd p) J (proj₁ (freshN w σ₁)) (freshN 1 σ₃)) (xnKeep w (hd p) l J (proj₁ (freshN w σ₁)))
                                (proj₂ (freshN w σ₁)))
                          (tt ∷ ldN-ok (hd p) 0 _)
                          (arms-ok (hd l) (λ σ₃ → xnFree w (hd p) J (proj₁ (freshN w σ₁)) (freshN 1 σ₃)) (xnKeep w (hd p) l J (proj₁ (freshN w σ₁)))
                                   (proj₂ (freshN w σ₁))
                                   (λ σ₃ g₃ → seqI-ok (vfree (hd p) (cellW lay-null w) ∷ vtag (hd (proj₁ (freshN 1 σ₃))) nullTag ∷ [])
                                                      (jmp J (proj₁ (freshN 1 σ₃) ++ proj₁ (freshN w σ₁))) (one≤⊔ (w ∸ 1) ∷ tt ∷ []) tt , g₃)
                                   (λ σ₃ g₃ → seqI-ok (stN (hd p) 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 l))))
                                                      (jmp J (hd p ∷ proj₁ (freshN w σ₁))) (stN-ok (hd p) 0 _) tt , g₃)
                                   g₁))
      (λ js σ′ g′ → kn (Data.List.take 1 js) (Data.List.drop 1 js) σ′ g′) g

  copyV-ok : ∀ e wL kk σ₀ → KN kk → Gs σ₀ → Ok (copyV e wL kk σ₀)
  copyV-ok e wL kk σ₀ kn g₀ =
    let r  = freshN (wL + 5) σ₀ ; ns = proj₁ r
        bs = Data.List.take wL ns ; t = nth ns wL ; p = nth ns (wL + 1) ; c = nth ns (wL + 2)
        a  = nth ns (wL + 3) ; g = nth ns (wL + 4) ; q = lastN bs ; b₀ = hd bs
        new = valloc a (1 ⊔ wL) ∷ stN a 0 bs
        newo : All RI new
        newo = one≤⊔ wL ∷ stN-ok a 0 bs
        r₁ = reserve (proj₂ r) ; Lr = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; L0 = proj₁ r₂
        r₃ = reserve (proj₂ r₂) ; L0b = proj₁ r₃ ; r₄ = reserve (proj₂ r₃) ; L1 = proj₁ r₄
        r₅ = reserve (proj₂ r₄) ; L2 = proj₁ r₅ ; r₆ = reserve (proj₂ r₅) ; L2b = proj₁ r₆
        r₇ = reserve (proj₂ r₆) ; L3 = proj₁ r₇ ; r₈ = reserve (proj₂ r₇) ; L4 = proj₁ r₈
        r₉ = reserve (proj₂ r₈) ; L5 = proj₁ r₉
        g₉ = resN-ok 9 (proj₂ r) g₀
        kk′ = kk (a ∷ []) (proj₂ r₉)
        ok = kn (a ∷ []) (proj₂ r₉) g₉
        b₁ = vblock [] (seqI (ldN c 0 bs ++ vmov p c ∷ vmov c q ∷ vtag b₀ 0 ∷ stN p 0 bs) (jmp L0 []))
        σ₁ = fill Lr b₁ (proj₂ kk′)
        g₁ = fill-ok Lr b₁ (proj₂ kk′) (proj₂ ok) (seqI-ok _ (jmp L0 []) (++⁺ (ldN-ok c 0 bs) (tt ∷ tt ∷ tt ∷ stN-ok p 0 bs)) tt)
        b₂ = vblock [] (vld g c 0 ⨾ brt g L1 [] L0b [])
        σ₂ = fill L0 b₂ σ₁
        g₂ = fill-ok L0 b₂ σ₁ g₁ (tt , tt)
        b₃ = vblock [] (seqI (ldN c 0 bs ++ vmov t q ∷ vmov q p ∷ vmov p c ∷ vmov c t ∷ stN p 0 bs) (jmp L0 []))
        σ₃ = fill L0b b₃ σ₂
        g₃ = fill-ok L0b b₃ σ₂ g₂ (seqI-ok _ (jmp L0 []) (++⁺ (ldN-ok c 0 bs) (tt ∷ tt ∷ tt ∷ tt ∷ stN-ok p 0 bs)) tt)
        b₄ = vblock [] (seqI (ldN c 0 bs ++ new) (jmp L2 []))
        σ₄ = fill L1 b₄ σ₃
        g₄ = fill-ok L1 b₄ σ₃ g₃ (seqI-ok _ (jmp L2 []) (++⁺ (ldN-ok c 0 bs) newo) tt)
        b₅ = vblock [] (vld g p 0 ⨾ brt g L3 [] L2b [])
        σ₅ = fill L2 b₅ σ₄
        g₅ = fill-ok L2 b₅ σ₄ g₄ (tt , tt)
        b₆ = vblock [] (seqI (ldN p 0 bs ++ vmov t q ∷ vmov q c ∷ vmov c p ∷ vmov p t ∷ stN c 0 bs ++ vmov q a ∷ new) (jmp L2 []))
        σ₆ = fill L2b b₆ σ₅
        g₆ = fill-ok L2b b₆ σ₅ g₅
               (seqI-ok _ (jmp L2 []) (++⁺ (ldN-ok p 0 bs) (tt ∷ tt ∷ tt ∷ tt ∷ ++⁺ (stN-ok c 0 bs) (tt ∷ newo))) tt)
        b₇ = vblock [] (seqI (ldN p 0 bs ++ vtag b₀ 1 ∷ vmov q c ∷ stN p 0 bs ++ vmov q a ∷ new) (jmp L5 []))
        σ₇ = fill L3 b₇ σ₆
        g₇ = fill-ok L3 b₇ σ₆ g₆ (seqI-ok _ (jmp L5 []) (++⁺ (ldN-ok p 0 bs) (tt ∷ tt ∷ ++⁺ (stN-ok p 0 bs) (tt ∷ newo))) tt)
        b₈ = vblock [] (seqI (ldN c 0 bs ++ new) (jmp L5 []))
        σ₈ = fill L4 b₈ σ₇
        g₈ = fill-ok L4 b₈ σ₇ g₇ (seqI-ok _ (jmp L5 []) (++⁺ (ldN-ok c 0 bs) newo) tt)
    in (tt , (tt , tt)) , fill-ok L5 (vblock [] (proj₁ kk′)) σ₈ g₈ (proj₁ ok)

  copyL-ok : ∀ lay e w kk σ → KN kk → Gs σ → Ok (copyL lay e w kk σ)
  copyL-ok lay-cell e w kk σ kn g = copyV-ok e w kk σ kn g
  copyL-ok lay-null e w kk σ kn g =
    let wG = w ∸ 1 ; cw = cellW lay-null w
        ns = proj₁ (freshN (11 + (wG + wG)) σ) ; σ₀ = proj₂ (freshN (11 + (wG + wG)) σ)
        ls = proj₁ (reserveN 6 σ₀) ; σ₁ = proj₂ (reserveN 6 σ₀)
        g₁ = resN-ok 6 σ₀ g
        r₀ = nth ns 0 ; c = nth ns 1 ; f = nth ns 2 ; pv = nth ns 3 ; s = nth ns 4
        f′ = nth ns 5 ; pv′ = nth ns 6 ; s′ = nth ns 7 ; c′ = nth ns 8 ; f″ = nth ns 9 ; x = nth ns 10
        xs = Data.List.take wG (Data.List.drop 11 ns) ; ys = Data.List.take wG (Data.List.drop (11 + wG) ns)
        Lnull = nth ls 0 ; Lfirst = nth ls 1 ; L = nth ls 2 ; Lstep = nth ls 3 ; Lend = nth ls 4 ; X = nth ls 5
        b₂ = vblock [] (vtag r₀ nullTag ⨾ jmp X (r₀ ∷ []))
        σ₂ = fill Lnull b₂ σ₁
        g₂ = fill-ok Lnull b₂ σ₁ g₁ (tt , tt)
        b₃ = vblock [] (seqI (ldN e 0 xs ++ valloc c cw ∷ stN c 0 xs) (jmp L (c ∷ c ∷ nth xs cellLink ∷ [])))
        σ₃ = fill Lfirst b₃ σ₂
        g₃ = fill-ok Lfirst b₃ σ₂ g₂ (seqI-ok _ (jmp L (c ∷ c ∷ nth xs cellLink ∷ [])) (++⁺ (ldN-ok e 0 xs) (one≤⊔ wG ∷ stN-ok c 0 xs)) tt)
        b₄ = vblock (f ∷ pv ∷ s ∷ []) (brt s Lend (f ∷ []) Lstep (f ∷ pv ∷ s ∷ []))
        σ₄ = fill L b₄ σ₃
        g₄ = fill-ok L b₄ σ₃ g₃ tt
        b₅ = vblock (f′ ∷ pv′ ∷ s′ ∷ [])
               (seqI (ldN s′ 0 ys ++ valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) (jmp L (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))
        σ₅ = fill Lstep b₅ σ₄
        g₅ = fill-ok Lstep b₅ σ₄ g₄
               (seqI-ok _ (jmp L (f′ ∷ c′ ∷ nth ys cellLink ∷ [])) (++⁺ (ldN-ok s′ 0 ys) (one≤⊔ wG ∷ ++⁺ (stN-ok c′ 0 ys) (tt ∷ []))) tt)
        b₆ = vblock (f″ ∷ []) (jmp X (f″ ∷ []))
        σ₆ = fill Lend b₆ σ₅
        g₆ = fill-ok Lend b₆ σ₅ g₅ tt
        K = kk (x ∷ []) σ₆
        oK = kn (x ∷ []) σ₆ g₆
    in tt , fill-ok X (vblock (x ∷ []) (proj₁ K)) (proj₂ K) (proj₂ oK) (proj₁ oK)

  callK-ok : ∀ (i : Nm → VIns ℕ) w kk σ → (∀ rs → RI (i rs)) → KN kk → Gs σ → Ok (callK i w kk σ)
  callK-ok i w kk σ ri kn g = (ri _ , proj₁ (kn _ _ g)) , proj₂ (kn _ _ g)

  -- (the cata prototype) a call skipped at a null pointer: the branch, its two blocks and the join
  nullC-ok : ∀ x nullRes (mk : Nm → VIns ℕ) w kk σ → (∀ rs → RI (mk rs)) → KN kk → Gs σ → Ok (nullC x nullRes mk w kk σ)
  nullC-ok x nullRes mk w kk σ ri kn g =
    branchJ-ok x w (nullZ nullRes) (λ J σ₁ → nullNZ mk J (freshN w σ₁)) kk σ
      (λ J σ₁ g₁ → tt , g₁)
      (λ J σ₁ g₁ → (ri (proj₁ (freshN w σ₁)) , tt) , g₁)
      kn g

  if-ok : ∀ b {r r′} → Ok r → Ok r′ → Ok (if b then r else r′)
  if-ok true  o o′ = o
  if-ok false o o′ = o′

  -- ★ a call of a key's block, its contents flat or not, at any rest (an instruction's, a cell's trampoline's)
  callN-ok : ∀ {Es A B S} (nm : Nms (Es ∣ A ∷ S)) (κ : Key (bsig nothing A B)) (p : (_ , κ) ∈ allK U) (k : Kont (Es ∣ B ∷ S)) σ m
           → KS k → Gs σ → Ok (callN nm κ (idx p) k σ m)
  callN-ok nm κ p k σ (just (ffree w)) ks gd = ks _ σ gd
  callN-ok {B = B} nm κ p k σ nothing ks gd =
    if-ok (nullK κ)
      (nullC-ok (hd (topO nm)) [] (vcall (nameOf (idx p)) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → _ , p , inj₁ refl)
                (λ rs σ′ g′ → ks _ σ′ g′) gd)
      (callK-ok (vcall (nameOf (idx p)) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → _ , p , inj₁ refl) (λ rs σ′ g′ → ks _ σ′ g′) gd)

  callJ-ok : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (κ : Key (bsig (just E) A B)) (p : (_ , κ) ∈ allK U) (k : Kont (E ∷ Es ∣ B ∷ S)) σ m
           → KS k → Gs σ → Ok (callJ nm κ (idx p) k σ m)
  callJ-ok nm κ p k σ (just (fcopy w)) ks gd = ks _ σ gd
  callJ-ok {B = B} nm κ p k σ nothing ks gd =
    if-ok (nullK κ)
      (nullC-ok (hd (topE nm)) (topE nm) (vcall (nameOf (idx p)) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → _ , p , inj₁ refl)
                (λ rs σ′ g′ → ks _ σ′ g′) gd)
      (callK-ok (vcall (nameOf (idx p)) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → _ , p , inj₁ refl)
                (λ rs σ′ g′ → ks _ σ′ g′) gd)

  ----------------------------------------------------------------------
  -- ★ a prim
  ----------------------------------------------------------------------

  primL-ok : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a kk σ → KN kk → Gs σ
           → Ok (pre (proj₁ (lowP ds g ev a (St.fresh σ)))
                     (kk (proj₁ (proj₂ (lowP ds g ev a (St.fresh σ)))) (record σ { fresh = proj₂ (proj₂ (lowP ds g ev a (St.fresh σ))) })))
  primL-ok ds g ev a kk σ kn gd = pre-ok _ _ (lowP-ok ds g ev a (St.fresh σ)) (kn _ _ gd)

  primC-ok : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a kk σ → KN kk → Gs σ → Ok (primC ds g ev a kk σ)
  primC-ok ds (lIn {F = F}) ev a kk σ kn gd   = muIn-ok (muLay F) (wsz (LF∙ F (μt F))) a kk σ kn gd
  primC-ok ds (lOutμ {F = F}) ev a kk σ kn gd = muOut-ok (muLay F) (wsz (LF∙ F (μt F))) true (hd a) kk σ kn gd
  primC-ok ds g@ρl ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@ρl⁻ ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@lul ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@lul⁻ ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@lassoc ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@lassoc⁻ ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@lswap ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds g@drop ev a kk σ kn gd = primL-ok ds g ev a kk σ kn gd
  primC-ok ds (linl {A = A} {B = B}) ev a kk σ kn gd = primL-ok ds (linl {A = A} {B = B}) ev a kk σ kn gd
  primC-ok ds (ldist {X = X} {A = A} {B = B}) ev a kk σ kn gd = primL-ok ds (ldist {X = X} {A = A} {B = B}) ev a kk σ kn gd
  primC-ok ds (linr {A = A} {B = B}) ev a kk σ kn gd = primL-ok ds (linr {A = A} {B = B}) ev a kk σ kn gd
  primC-ok ds (lclo F p) ev a kk σ kn gd = primL-ok ds (lclo F p) ev a kk σ kn gd
  primC-ok ds (lconst v) ev a kk σ kn gd = primL-ok ds (lconst v) ev a kk σ kn gd
  primC-ok ds (lop s) ev a kk σ kn gd    = primL-ok ds (lop s) ev a kk σ kn gd
  primC-ok ds (llam b γ) ev a kk σ kn gd = primL-ok ds (llam b γ) ev a kk σ kn gd
  primC-ok ds (llamω b γ) ev a kk σ kn gd = primL-ok ds (llamω b γ) ev a kk σ kn gd
  primC-ok ds (llamωᶜ b₀ γ) ev a kk σ kn gd = primL-ok ds (llamωᶜ b₀ γ) ev a kk σ kn gd
  primC-ok ds lunf ev a kk σ kn gd       = primL-ok ds lunf ev a kk σ kn gd
  primC-ok ds lid           () a kk σ kn gd
  primC-ok ds (f ∘l g)      () a kk σ kn gd
  primC-ok ds (f ⊗l g)      () a kk σ kn gd
  primC-ok ds (lcase f g) ev a kk σ kn gd = primL-ok ds (lcase f g) ev a kk σ kn gd
  primC-ok ds lzero         () a kk σ kn gd
  primC-ok ds (lcata F w alg) () a kk σ kn gd
  primC-ok ds (liter f φ)   () a kk σ kn gd
  primC-ok ds (lapp p)      () a kk σ kn gd
  primC-ok ds dup           () a kk σ kn gd
  primC-ok ds lev           () a kk σ kn gd
  primC-ok ds levω          () a kk σ kn gd
  primC-ok ds lout          () a kk σ kn gd
  primC-ok ds (blift f)     () a kk σ kn gd
  primC-ok ds bcopy         () a kk σ kn gd
  primC-ok ds (lend b)      () a kk σ kn gd

  primK-ok : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a kk σ x → KN kk → Gs σ → Ok (primK ds g ev a kk σ x)
  primK-ok ds g ev a kk σ (ren r) kn gd = kn r σ gd
  primK-ok ds g ev a kk σ code    kn gd = primC-ok ds g ev a kk σ kn gd

  ----------------------------------------------------------------------
  -- ★ (plan 0.159, ana Part B) G1's roll of a known side; the while's pieces
  ----------------------------------------------------------------------

  -- what an instruction refers to is no name: a renaming keeps it
  ren-RI : ∀ ρ i → RI i → RI (Once.LinCore.VCode.Compile.Simplify.renI fmt ρ i)
  ren-RI ρ (vmov d s) q = q
  ren-RI ρ (vld d p k) q = q
  ren-RI ρ (vst p k s) q = q
  ren-RI ρ (vaddr d p k) q = q
  ren-RI ρ (valloc d k) q = q
  ren-RI ρ (vfree p k) q = q
  ren-RI ρ (vlit d v) q = q
  ren-RI ρ (vtag d t) q = q
  ren-RI ρ (vcode d ℓ) q = q
  ren-RI ρ (vop s as rs) q = q
  ren-RI ρ (vnz d s) q = q
  ren-RI ρ (vz d s) q = q
  ren-RI ρ (vcall f as rs) q = q
  ren-RI ρ (vcallc c w as rs) q = q
  ren-RI ρ (vfreec f l k) q = q
  ren-RI ρ (vpush s) q = q
  ren-RI ρ (vpop d) q = q
  ren-RI ρ (vpushz p k) q = q
  ren-RI ρ (vtake d k) q = q
  ren-RI ρ (vgive s k) q = q
  ren-RI ρ (vbump d k) q = q
  ren-RI ρ (vbumpt d k) q = q
  ren-RI ρ vfits q = q
  ren-RI ρ (vroom n) q = q
  ren-RI ρ (vkeep s) q = q
  ren-RI ρ (vcallt f as rs) q = q

  ite-ok : ∀ b {x y : VCode ℕ × St} → Ok x → Ok y → Ok (if b then x else y)
  ite-ok true  ox oy = ox
  ite-ok false ox oy = oy

  ite-gs : ∀ b {x y : St} → Gs x → Gs y → Gs (if b then x else y)
  ite-gs true  gx gy = gx
  ite-gs false gx gy = gy

  rollPick-ok : ∀ lay w s ns kr gen σ → KN kr → (∀ σ′ → Gs σ′ → Ok (gen σ′)) → Gs σ → Ok (rollPick lay w s ns kr gen σ)
  rollPick-ok lay-null w false ns kr gen σ kn og g =
    pre-ok (vtag (hd (proj₁ (freshN 1 σ))) nullTag ∷ []) (kr (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ))) (tt ∷ []) (kn _ _ g)
  rollPick-ok lay-null w true ns kr gen σ kn og g =
    ite-ok (length ns ≡ᵇ (w ∸ 1))
      (pre-ok (valloc (hd (proj₁ (freshN 1 σ))) (cellW lay-null w) ∷ stN (hd (proj₁ (freshN 1 σ))) 0 (cellOrd ns))
              (kr (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ))) (cellW-ok lay-null w ∷ stN-ok _ 0 _) (kn _ _ g))
      (og σ g)
  rollPick-ok lay-cell w s ns kr gen σ kn og g = og σ g

  rollAt-ok : ∀ {Γ X Y} (t : LTm Γ X Y) (v : RollV t) s ns kr gen σ → KN kr → (∀ σ′ → Gs σ′ → Ok (gen σ′)) → Gs σ
            → Ok (rollAt t v s ns kr gen σ)
  rollAt-ok _ (rv-in {F = F}) s ns kr gen σ kn og g = rollPick-ok (muLay F) (wsz (LF∙ F (μt F))) s ns kr gen σ kn og g
  rollAt-ok _ rv-o            s ns kr gen σ kn og g = og σ g

  armNamesV-ok : ∀ {sh T} {c : Codeᴵ sh T} (v : Once.LinCore.VCode.Compile.While.ArmV fmt bw c) nP σ → Gs σ → Gs (proj₂ (armNamesV v nP σ))
  armNamesV-ok (Once.LinCore.VCode.Compile.While.around _ _) nP σ g = g
  armNamesV-ok (Once.LinCore.VCode.Compile.While.aout _ _)   nP σ g = freshS-ok nP σ g
  armNamesV-ok Once.LinCore.VCode.Compile.While.ano          nP σ g = freshS-ok nP σ g

  armNames-ok : ∀ {sh T} (c : Codeᴵ sh T) nP σ → Gs σ → Gs (proj₂ (armNames c nP σ))
  armNames-ok c = armNamesV-ok (Once.LinCore.VCode.Compile.While.armV fmt bw c)

  sinkA-ok : ∀ a → AllC RI a → AllC RI (sinkA a)
  sinkA-ok a = sinkC-all (Once.LinCore.VCode.Compile.Sink.constK fmt a) a

  twoGo-ok : ∀ l lp lb ps a σ xs b → All (λ dk → RI (valloc (proj₁ dk) (proj₂ dk))) xs → Gs σ → AllC RI a → Gs (twoGo l lp lb ps a σ xs b)
  twoGo-ok l lp lb ps a σ ((d , k) ∷ []) false (p ∷ []) g aa =
    let rh = freshN 1 σ ; h = hd (proj₁ rh) ; rn = freshN 1 (proj₂ rh) ; nx = hd (proj₁ rn)
        σ₁ = fill l (vblock ps (vtake h k ⨾ brt h lb ps lp (ps ++ h ∷ []))) (proj₂ rn)
        g₁ = fill-ok l (vblock ps (vtake h k ⨾ brt h lb ps lp (ps ++ h ∷ []))) (proj₂ rn) g (p , tt)
        σ₂ = fill lp (vblock (ps ++ h ∷ []) (vld nx h 0 ⨾ vgive nx k ⨾ Once.LinCore.VCode.Compile.While.popK fmt bw h a)) σ₁
        g₂ = fill-ok lp (vblock (ps ++ h ∷ []) (vld nx h 0 ⨾ vgive nx k ⨾ Once.LinCore.VCode.Compile.While.popK fmt bw h a)) σ₁ g₁
                     (tt , (p , popK-all ren-RI h a aa))
        ns = Data.List.filterᵇ (λ d → Data.Bool.not (any (_≡ᵇ_ d) ps)) (Once.LinCore.VCode.Compile.While.defsK fmt bw a)
        rb = freshN (length ns) σ₂
        ρ = Once.LinCore.VCode.Compile.While.renTo fmt bw ns (proj₁ rb)
    in fill-ok lb (vblock ps (Once.LinCore.VCode.Compile.Simplify.renK fmt ρ (Once.LinCore.VCode.Compile.While.bumpK fmt bw l lb a))) (proj₂ rb) g₂
               (renK-all ren-RI ρ _ (bumpK-all (λ d′ k′ q → q) l lb a aa))
  twoGo-ok l lp lb ps a σ []                  b    _ g aa = fill-ok l (vblock ps a) σ g aa
  twoGo-ok l lp lb ps a σ ((d , k) ∷ [])      true _ g aa = fill-ok l (vblock ps a) σ g aa
  twoGo-ok l lp lb ps a σ (_ ∷ _ ∷ _)         b    _ g aa = fill-ok l (vblock ps a) σ g aa

  twoFill-ok : ∀ l lp lb ps a σ → Gs σ → AllC RI a → Gs (twoFill l lp lb ps a σ)
  twoFill-ok l lp lb ps a σ g aa =
    twoGo-ok l lp lb ps a σ (Once.LinCore.VCode.Compile.While.allocsK fmt bw a) (Once.LinCore.VCode.Compile.While.freesK fmt bw a)
             (allocs-all a aa) g aa

  fillA-ok : ∀ tw side l ps a σ → Gs σ → AllC RI a → Gs (fillA tw side l ps a σ)
  fillA-ok (just (lp , lb , cf)) side l ps a σ g aa =
    ite-gs (cf Data.Bool.∧ side Data.Bool.∨ Data.Bool.not cf Data.Bool.∧ Data.Bool.not side)
      (twoFill-ok l lp lb ps a σ g aa) (fill-ok l (vblock ps a) σ g aa)
  fillA-ok nothing side l ps a σ g aa = fill-ok l (vblock ps a) σ g aa

  vmovs-ok : ∀ (ps : List (ℕ × ℕ)) → All RI (Data.List.map (λ p → vmov (proj₁ p) (proj₂ p)) ps)
  vmovs-ok []       = []
  vmovs-ok (p ∷ ps) = tt ∷ vmovs-ok ps

  movesT-ok : ∀ {sh} (nC : Nms sh) t as (nA : Nms sh) σ → (∀ n σ′ → Gs σ′ → Ok (t n σ′)) → Gs σ → Ok (movesT nC t as nA σ)
  movesT-ok nC t as nA σ tok g =
    let mv = Data.List.filterᵇ (λ p → Data.Bool.not (proj₁ p ≡ᵇ proj₂ p)) (Data.List.zip (flatN nC) as)
    in ite-ok (any (λ p → any (λ q → proj₁ q ≡ᵇ proj₂ p) mv) mv) (tok nA σ g)
         (pre-ok (Data.List.map (λ p → vmov (proj₁ p) (proj₂ p)) mv) (t nC σ) (vmovs-ok mv) (tok nC σ g))

  ----------------------------------------------------------------------
  -- ★★ THE MUTUAL INDUCTION
  ----------------------------------------------------------------------

  lowI-ok : ∀ {sh sh′} (nm : Nms sh) (i : Insᴵ sh sh′) (ev : IIn i) (k : Kont sh′) σ → KS k → Gs σ → Ok (lowI nm i ev k σ)
  lowC-ok : ∀ {sh T} (nm : Nms sh) (c : Codeᴵ sh T) (ev : CIn c) (k : Kont T) σ → KS k → Gs σ → Ok (lowC nm c ev k σ)
  -- (plan 0.159 arm 3, foldl) the accumulator site, by the lowering's views: the default, else one call of a key's entry
  lowSV-ok : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) (k : Kont T) σ → KS k → Gs σ
           → (v : UpV i) → Ok (lowSV nm i c ei ec k σ v)
  siteAV-ok : ∀ {Es A B S T} (nm : Nms (Es ∣ (A ⊗t B) ∷ S)) (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) (k : Kont T) σ → KS k → Gs σ
            → ∀ {d} → Ok d → (v : CaV c) → Ok (siteAV nm c ec k σ d v)
  siteBV-ok : ∀ {Es B S T σ′} (nm : Nms (BSig.top σ′ ⊳ Es ∣ _ ∷ S)) (κ : Key σ′) (κ∈ : (σ′ , κ) ∈ allK U)
              (c : Codeᴵ (BSig.top σ′ ⊳ Es ∣ BSig.cod σ′ ∷ B ∷ S) T) (ec : CIn c) (k : Kont T) σ → KS k → Gs σ
            → ∀ {d} → Ok d → (v : SgV σ′) → Ok (siteBV nm κ κ∈ c ec k σ d v)
  siteCV-ok : ∀ {Es X C B S T σ′} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) (ew : Nm) (κ : Key σ′) (j : ℕ) → CallK (nameA j)
              → (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) (ec : CIn c) (k : Kont T) → ∀ σ → KS k → Gs σ
            → ∀ {d} → Ok d → (v : PoV c) → Ok (siteCV nm ew κ j c ec k σ d v)
  siteK-ok : ∀ {Es X B S R T} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) (ew : Nm) (j : ℕ) → CallK (nameA j)
             → (c : Codeᴵ (Es ∣ R ∷ S) T) (ec : CIn c) (k : Kont T) → ∀ σ → KS k → Gs σ
           → ∀ (m : Maybe (VFun ℕ)) {d} → Ok d → Ok (siteK nm ew j c ec k σ m d)
  -- (G1) an injection then a case: the arm it picks; then a roll: the node it picks
  lowSI-ok : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) (k : Kont T) σ → KS k → Gs σ
           → (v : InjV i c) → Ok (lowSI nm i c ei ec k σ v)
  -- the loop, plain or a while
  plainL-ok : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
              (k : Kont (E ∷ Es ∣ B ∷ S)) σ → KS k → Gs σ → Ok (plainL nm c ev k σ)
  whileW-ok : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
              (k : Kont (E ∷ Es ∣ B ∷ S)) σ → KS k → Gs σ → ∀ tp b → Ok (whileW nm c ev k σ tp b)
  lowT₁-ok : ∀ {E Es A B S sh} (tw : Maybe (ℕ × ℕ × Bool)) (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S))
             (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (nm : Nms sh)
             (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ec : CIn c) σ → KS x → Gs σ → Ok (lowT₁ tw l₁ l₂ x cR evR nC nm c ec σ)
  lowT₂-ok : ∀ {sh T} (l₁ l₂ : ℕ) (nm : Nms sh) (c : Codeᴵ sh T) (ec : CIn c) σ → Gs σ → Ok (lowT₂ l₁ l₂ nm c ec σ)
  lowArm-ok : ∀ {E Es A B S sh} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S))
              (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
              (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ec : CIn c) σ → KS x → Gs σ → Ok (lowArm l₁ l₂ x cR evR nC n c ec σ)
  lowArmI-ok : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S))
               (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
               (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ei : IIn i) (ec : CIn c) (f : FinS i) σ → KS x → Gs σ
             → Ok (lowArmI l₁ l₂ x cR evR nC n i c ei ec f σ)
  lowArmJ-ok : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S))
               (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
               (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ei : IIn i) (ec : CIn c) (v : InjV i c) σ → KS x → Gs σ
             → Ok (lowArmJ l₁ l₂ x cR evR nC n i c ei ec v σ)

  lowI-ok nm unpair ev k σ ks gd = ks _ σ gd
  lowI-ok nm pair ev k σ ks gd = ks _ σ gd
  lowI-ok nm swap ev k σ ks gd = ks _ σ gd
  lowI-ok nm unit ev k σ ks gd = ks _ σ gd
  lowI-ok nm untag ev k σ ks gd = ks _ σ gd
  lowI-ok nm untag₁ ev k σ ks gd = ks _ σ gd
  lowI-ok nm tag₁ ev k σ ks gd = ks _ σ gd
  lowI-ok nm oncify ev k σ ks gd = ks _ σ gd
  lowI-ok nm elend ev k σ ks gd = ks _ σ gd
  lowI-ok nm eunlend ev k σ ks gd = ks _ σ gd
  lowI-ok nm elift ev k σ ks gd = ks _ σ gd
  lowI-ok nm efst ev k σ ks gd = ks _ σ gd
  lowI-ok nm esnd ev k σ ks gd = ks _ σ gd
  lowI-ok nm eapp ev k σ ks gd = ks _ σ gd
  lowI-ok nm epop ev k σ ks gd = ks _ σ gd
  lowI-ok nm eword ev k σ ks gd = ks _ σ gd
  lowI-ok nm (epair p q) ev k σ ks gd = ks _ σ gd
  lowI-ok nm (prim ds g) ev k σ ks gd =
    primK-ok ds g ev (hdA (Nms.opdN nm)) (λ r → k (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm)))) σ (renP g (hdA (Nms.opdN nm)))
             (λ r σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (eout {F = F}) ev k σ ks gd =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) (λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)) σ
             (λ r σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (eoutq {F = F}) ev k σ ks gd =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) (λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)) σ
             (λ r σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (xchg {F = F} {L = L} e) ev k σ ks gd =
    xchgL-ok (muLay F) (wsz L) (hdA (Nms.opdN nm)) (hdA (tlA (Nms.opdN nm)))
             (λ p′ old σ′ → k (Nms.envN nm ∥ₙ (p′ ∷ old ∷ tlA (tlA (Nms.opdN nm)))) σ′) σ
             (λ p′ old σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (call {bsig nothing A B} κ) κ∈ k σ ks gd  = callN-ok nm κ κ∈ k σ (flatK? κ) ks gd
  lowI-ok nm (call {bsig (just E) A B} κ) κ∈ k σ ks gd = callJ-ok nm κ κ∈ k σ (flatK? κ) ks gd
  lowI-ok nm (icall {B = B}) ev k σ ks gd =
    callK-ok (vcallc (hd (topO nm)) 4 (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → tt) (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (icallω {B = B}) ev k σ ks gd =
    callK-ok (vcallc (hd (topE nm)) 1 (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ (λ rs → tt) (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (iobs ds {F = F}) ev k σ ks gd =
    callK-ok (vcallc (hd (topO nm)) 1 (topO nm)) (wsz (LF∙ F (Nu F))) (λ rs → k (withTop nm rs)) σ (λ rs → tt) (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm ccopy ev k σ ks gd =
    callK-ok (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ (λ rs → tt) (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm ncopy ev k σ ks gd =
    callK-ok (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ (λ rs → tt) (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm cfree ev k σ ks gd = (tt , proj₁ (ks _ σ gd)) , proj₂ (ks _ σ gd)
  lowI-ok nm nfree ev k σ ks gd = (tt , proj₁ (ks _ σ gd)) , proj₂ (ks _ σ gd)
  lowI-ok nm (reclose {X = X}) ev k σ ks gd =
    pre-ok (recloseIs (hd (topE nm)) (wsz X) (topO nm) (proj₁ (freshN 5 σ)))
           (k (withTop nm (hd (proj₁ (freshN 5 σ)) ∷ [])) (proj₂ (freshN 5 σ)))
           (recloseIs-ok (hd (topE nm)) (wsz X) (topO nm) (proj₁ (freshN 5 σ))) (ks _ _ gd)
  lowI-ok nm (lcopy {F = F} l) ev k σ ks gd =
    copyL-ok (muLay F) (hd (topE nm)) (wsz (LF∙ F (μt F))) (λ rs → k (withTop nm rs)) σ (λ rs σ′ g′ → ks _ σ′ g′) gd
  lowI-ok nm (loop {cnt = cnt} c) ev k σ ks gd =
    ite-ok (cnt Data.Bool.∧ canWhile c) (whileW-ok nm c ev k σ ks gd (twoPlan c) (outsC c ≡ᵇ 1)) (plainL-ok nm c ev k σ ks gd)
  lowI-ok nm stuck ev k σ ks gd = tt , gd
  lowI-ok nm open1 ev k σ ks gd = tt , gd
  lowI-ok nm openω ev k σ ks gd = tt , gd
  lowI-ok nm nopen ev k σ ks gd = tt , gd
  lowI-ok nm copen ev k σ ks gd = tt , gd
  lowI-ok nm fopen ev k σ ks gd = tt , gd

  lowC-ok nm end ev k σ ks gd = ks nm σ gd
  lowC-ok nm halted ev k σ ks gd = tt , gd
  lowC-ok nm (i ⨾ c) (ei , ec) k σ ks gd = lowSV-ok nm i c ei ec k σ ks gd (upV i)
  lowC-ok nm (case {A = A} {B} c₁ c₂) (e₁ , e₂) k σ ks gd =
    let ab = topO nm ; r₁ = reserve σ ; l₁ = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; l₂ = proj₁ r₂
        a₁ = lowC (withTop nm (payload A ab)) c₁ e₁ k (proj₂ r₂)
        o₁ = lowC-ok (withTop nm (payload A ab)) c₁ e₁ k (proj₂ r₂) ks (res-ok (proj₂ r₁) (res-ok σ gd))
        σ₁ = fill l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁)
        g₁ = fill-ok l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁) (proj₂ o₁) (proj₁ o₁)
        a₂ = lowC (withTop nm (payload B ab)) c₂ e₂ k σ₁
        o₂ = lowC-ok (withTop nm (payload B ab)) c₂ e₂ k σ₁ ks g₁
    in tt , fill-ok l₂ (vblock [] (proj₁ a₂)) (proj₂ a₂) (proj₂ o₂) (proj₁ o₂)
  lowC-ok nm (ecase {E₁} {E₂} c₁ c₂) (e₁ , e₂) k σ ks gd =
    let e = topE nm ; r₁ = reserve σ ; l₁ = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; l₂ = proj₁ r₂
        a₁ = lowC ((payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₁ e₁ k (proj₂ r₂)
        o₁ = lowC-ok ((payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₁ e₁ k (proj₂ r₂) ks (res-ok (proj₂ r₁) (res-ok σ gd))
        σ₁ = fill l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁)
        g₁ = fill-ok l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁) (proj₂ o₁) (proj₁ o₁)
        a₂ = lowC ((payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₂ e₂ k σ₁
        o₂ = lowC-ok ((payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₂ e₂ k σ₁ ks g₁
    in tt , fill-ok l₂ (vblock [] (proj₁ a₂)) (proj₂ a₂) (proj₂ o₂) (proj₁ o₂)

  lowSV-ok nm _ c e₀ ec k σ ks gd up-u =
    siteAV-ok nm c ec k σ ks gd (lowI-ok nm unpair e₀ (λ nm′ σ′ → lowC nm′ c ec k σ′) σ (λ nm′ σ′ g′ → lowC-ok nm′ c ec k σ′ ks g′) gd) (caV c)
  lowSV-ok nm i c ei ec k σ ks gd up-o = lowSI-ok nm i c ei ec k σ ks gd (injV i c)

  lowSI-ok nm _ _ ei (e₁ , e₂) k σ ks gd (iv-l {c₁ = c₁}) = lowC-ok nm c₁ e₁ k σ ks gd
  lowSI-ok nm _ _ ei (e₁ , e₂) k σ ks gd (iv-r {c₂ = c₂}) = lowC-ok nm c₂ e₂ k σ ks gd
  lowSI-ok nm i _ ei (et , ec) k σ ks gd (iv-in {ds′ = ds′} {s = s} {t = t} {c = c} _) =
    rollAt-ok t (rollV t) s (hdA (Nms.opdN nm)) (λ r σ′ → lowC (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′)
      (lowI nm i ei (λ nm′ σ′ → lowC nm′ (prim ds′ t ⨾ c) (et , ec) k σ′)) σ
      (λ r σ′ g′ → lowC-ok (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′ ks g′)
      (λ σ′ g′ → lowI-ok nm i ei (λ nm′ σ″ → lowC nm′ (prim ds′ t ⨾ c) (et , ec) k σ″) σ′
                   (λ nm′ σ″ g″ → lowC-ok nm′ (prim ds′ t ⨾ c) (et , ec) k σ″ ks g″) g′) gd
  lowSI-ok nm i c ei ec k σ ks gd iv-o =
    lowI-ok nm i ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ (λ nm′ σ′ g′ → lowC-ok nm′ c ec k σ′ ks g′) gd

  plainL-ok {E} {Es} {A} {B} {S} nm c ev k σ ks gd =
    let r₁ = reserve σ ; h = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; x = proj₁ r₂
        r₃ = freshS nm (proj₂ r₂) ; hn = proj₁ r₃
        g₃ = freshS-ok nm (proj₂ r₂) (res-ok (proj₂ r₁) (res-ok σ gd))
        dk = dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))
        r₄ = lowC hn c ev dk (proj₂ r₃)
        o₄ = lowC-ok hn c ev dk (proj₂ r₃) (λ nT σ′ g′ → tt , g′) g₃
        σ₄ = fill h (vblock (flatN hn) (proj₁ r₄)) (proj₂ r₄)
        g₄ = fill-ok h (vblock (flatN hn) (proj₁ r₄)) (proj₂ r₄) (proj₂ o₄) (proj₁ o₄)
        an = withTop {B = B} hn (replicate (wsz B) 0)
        r₅ = freshS an σ₄ ; xn = proj₁ r₅
        g₅ = freshS-ok an σ₄ g₄
        r₆ = k xn (proj₂ r₅)
        o₆ = ks xn (proj₂ r₅) g₅
    in tt , fill-ok x (vblock (flatN xn) (proj₁ r₆)) (proj₂ r₆) (proj₂ o₆) (proj₁ o₆)

  whileW-ok nm c ev k σ ks gd nothing true =
    lowT₁-ok nothing (proj₁ (reserve σ)) (proj₁ (reserve (proj₂ (reserve σ)))) k c ev nm nm c ev (proj₂ (reserve (proj₂ (reserve σ))))
             ks (res-ok (proj₂ (reserve σ)) (res-ok σ gd))
  whileW-ok {B = B} nm c ev k σ ks gd nothing false =
    let r₁ = reserve σ ; l₁ = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; l₂ = proj₁ r₂ ; r₃ = reserve (proj₂ r₂) ; x = proj₁ r₃
        r₄ = lowT₁ nothing l₁ l₂ (λ nB σ′ → jmp x (flatN nB) , σ′) c ev nm nm c ev (proj₂ r₃)
        o₄ = lowT₁-ok nothing l₁ l₂ (λ nB σ′ → jmp x (flatN nB) , σ′) c ev nm nm c ev (proj₂ r₃) (λ nB σ′ g′ → tt , g′)
                      (res-ok (proj₂ r₂) (res-ok (proj₂ r₁) (res-ok σ gd)))
        r₅ = freshS (withTop {B = B} nm (replicate (wsz B) 0)) (proj₂ r₄) ; xn = proj₁ r₅
        g₅ = freshS-ok (withTop {B = B} nm (replicate (wsz B) 0)) (proj₂ r₄) (proj₂ o₄)
        r₆ = k xn (proj₂ r₅)
        o₆ = ks xn (proj₂ r₅) g₅
    in proj₁ o₄ , fill-ok x (vblock (flatN xn) (proj₁ r₆)) (proj₂ r₆) (proj₂ o₆) (proj₁ o₆)
  whileW-ok nm c ev k σ ks gd (just cf) b =
    let L0 = length (St.blks σ) in
    lowT₁-ok (just (1 + L0 , 3 + L0 , cf)) (if cf then L0 else 2 + L0) (if cf then 2 + L0 else L0) k c ev nm nm c ev
             (proj₂ (reserveN 4 σ)) ks (resN-ok 4 σ gd)

  lowT₁-ok tw l₁ l₂ x cR evR nC nm (i ⨾ c) (ei , ec) σ kx gd =
    lowI-ok nm i ei (λ nm′ σ′ → lowT₁ tw l₁ l₂ x cR evR nC nm′ c ec σ′) σ (λ nm′ σ′ g′ → lowT₁-ok tw l₁ l₂ x cR evR nC nm′ c ec σ′ kx g′) gd
  lowT₁-ok tw l₁ l₂ x cR evR nC nm (case {A = X} {B = Y} c₁ c₂) (e₁ , e₂) σ kx gd =
    let r₁ = armNames c₁ (withTop {B = X} nm (payload X (topO nm))) σ ; n₁ = proj₁ r₁
        g₁ = armNames-ok c₁ (withTop {B = X} nm (payload X (topO nm))) σ gd
        b₁ = lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁ (proj₂ r₁)
        o₁ = lowArm-ok l₁ l₂ x cR evR nC n₁ c₁ e₁ (proj₂ r₁) kx g₁
        σ₁ = fillA tw true l₁ (flatN n₁) (sinkA (proj₁ b₁)) (proj₂ b₁)
        h₁ = fillA-ok tw true l₁ (flatN n₁) (sinkA (proj₁ b₁)) (proj₂ b₁) (proj₂ o₁) (sinkA-ok (proj₁ b₁) (proj₁ o₁))
        r₂ = armNames c₂ (withTop {B = Y} nm (payload Y (topO nm))) σ₁ ; n₂ = proj₁ r₂
        g₂ = armNames-ok c₂ (withTop {B = Y} nm (payload Y (topO nm))) σ₁ h₁
        b₂ = lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂ (proj₂ r₂)
        o₂ = lowArm-ok l₁ l₂ x cR evR nC n₂ c₂ e₂ (proj₂ r₂) kx g₂
    in tt , fillA-ok tw false l₂ (flatN n₂) (sinkA (proj₁ b₂)) (proj₂ b₂) (proj₂ o₂) (sinkA-ok (proj₁ b₂) (proj₁ o₂))
  lowT₁-ok tw l₁ l₂ x cR evR nC nm end ec σ kx gd = tt , gd
  lowT₁-ok tw l₁ l₂ x cR evR nC nm halted ec σ kx gd = tt , gd
  lowT₁-ok tw l₁ l₂ x cR evR nC nm (ecase c₁ c₂) ec σ kx gd = tt , gd

  lowT₂-ok l₁ l₂ nm (i ⨾ c) (ei , ec) σ gd =
    lowI-ok nm i ei (λ nm′ σ′ → lowT₂ l₁ l₂ nm′ c ec σ′) σ (λ nm′ σ′ g′ → lowT₂-ok l₁ l₂ nm′ c ec σ′ g′) gd
  lowT₂-ok l₁ l₂ nm (case c₁ c₂) ec σ gd = tt , gd
  lowT₂-ok l₁ l₂ nm end ec σ gd = tt , gd
  lowT₂-ok l₁ l₂ nm halted ec σ gd = tt , gd
  lowT₂-ok l₁ l₂ nm (ecase c₁ c₂) ec σ gd = tt , gd

  lowArm-ok l₁ l₂ x cR evR nC n (i ⨾ c) (ei , ec) σ kx gd = lowArmI-ok l₁ l₂ x cR evR nC n i c ei ec (finS i) σ kx gd
  lowArm-ok l₁ l₂ x cR evR nC n end ec σ kx gd = tt , gd
  lowArm-ok l₁ l₂ x cR evR nC n halted ec σ kx gd = tt , gd
  lowArm-ok l₁ l₂ x cR evR nC n (case c₁ c₂) ec σ kx gd = tt , gd
  lowArm-ok l₁ l₂ x cR evR nC n (ecase c₁ c₂) ec σ kx gd = tt , gd

  lowArmI-ok {B = B} l₁ l₂ x cR evR nC n i c ei ec fin-l σ kx gd =
    ite-ok (isPops c)
      (lowC-ok (withTop n (topO n)) c ec (λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′) σ (λ nE σ′ g′ → kx _ σ′ g′) gd)
      (lowArmJ-ok l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ kx gd)
  lowArmI-ok {A = A} l₁ l₂ x cR evR nC n i c ei ec fin-r σ kx gd =
    ite-ok (isPops c)
      (lowC-ok (withTop n (topO n)) c ec
         (λ nA σ′ → movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′) σ
         (λ nA σ′ g′ → movesT-ok nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′
                         (λ n′ σ″ g″ → lowT₂-ok l₁ l₂ n′ cR evR σ″ g″) g′) gd)
      (lowArmJ-ok l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ kx gd)
  lowArmI-ok l₁ l₂ x cR evR nC n i c ei ec fin-o σ kx gd =
    lowI-ok n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ (λ n′ σ′ g′ → lowArm-ok l₁ l₂ x cR evR nC n′ c ec σ′ kx g′) gd

  lowArmJ-ok l₁ l₂ x cR evR nC n i _ ei (et , ec′) (iv-in {ds′ = ds′} {s = s} {t = t} {c = c′} _) σ kx gd =
    rollAt-ok t (rollV t) s (hdA (Nms.opdN n)) (λ r σ′ → lowArm l₁ l₂ x cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′)
      (lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ′)) σ
      (λ r σ′ g′ → lowArm-ok l₁ l₂ x cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′ kx g′)
      (λ σ′ g′ → lowI-ok n i ei (λ n′ σ″ → lowArm l₁ l₂ x cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ″) σ′
                   (λ n′ σ″ g″ → lowArm-ok l₁ l₂ x cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ″ kx g″) g′) gd
  lowArmJ-ok l₁ l₂ x cR evR nC n i c ei ec iv-l σ kx gd =
    lowI-ok n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ (λ n′ σ′ g′ → lowArm-ok l₁ l₂ x cR evR nC n′ c ec σ′ kx g′) gd
  lowArmJ-ok l₁ l₂ x cR evR nC n i c ei ec iv-r σ kx gd =
    lowI-ok n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ (λ n′ σ′ g′ → lowArm-ok l₁ l₂ x cR evR nC n′ c ec σ′ kx g′) gd
  lowArmJ-ok l₁ l₂ x cR evR nC n i c ei ec iv-o σ kx gd =
    lowI-ok n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ (λ n′ σ′ g′ → lowArm-ok l₁ l₂ x cR evR nC n′ c ec σ′ kx g′) gd

  siteAV-ok nm _ ec k σ ks gd od (ca-k {σ = s} κ c) = siteBV-ok nm κ (proj₁ ec) c (proj₂ ec) k σ ks gd od (sgV s)
  siteAV-ok nm c ec k σ ks gd od ca-o               = od

  siteBV-ok nm κ κ∈ c ec k σ ks gd od (sg-j E X C) =
    siteCV-ok nm (topE nm) κ (idx κ∈) (_ , κ∈ , inj₂ refl) c ec k σ ks gd od (poV c)
  siteBV-ok nm κ κ∈ c ec k σ ks gd od sg-o       = od

  siteCV-ok nm ew κ j cj _ ec k σ ks gd od (po-k c) = siteK-ok nm ew j cj c (proj₂ (proj₂ (proj₂ ec))) k σ ks gd (accFn j κ) od
  siteCV-ok nm ew κ j cj c ec k σ ks gd od po-o   = od

  siteK-ok {R = R} nm ew j cj c ec k σ ks gd (just _) od =
    callK-ok (vcall (nameA j) (ew ++ topO nm)) (wsz R) (λ rs → lowC (withTop nm rs) c ec k) σ (λ rs → cj)
             (λ rs σ′ g′ → lowC-ok (withTop nm rs) c ec k σ′ ks g′) gd
  siteK-ok nm ew j cj c ec k σ ks gd nothing od = od

  ----------------------------------------------------------------------
  -- ★★ the functions
  ----------------------------------------------------------------------

  -- a key's image code
  lowBlock-ok : ∀ {σ} j (κ : Key σ) ev → AllF RI (lowBlock j κ ev)
  lowBlock-ok {bsig nothing A B} j κ ev =
    lowC-ok ([] ∥ₙ (proj₁ (freshN (wsz A) st₀) ∷ [])) (blockᴵ κ) ev (λ nT σ → ret (topO nT) , σ) (proj₂ (freshN (wsz A) st₀))
            (λ nT σ g → tt , g) []
  lowBlock-ok {bsig (just E) A B} j κ ev =
    lowC-ok ((proj₁ (freshN (wsz E) st₀) ∷ []) ∥ₙ (proj₁ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀))) ∷ [])) (blockᴵ κ) ev
            (λ nT σ → ret (topO nT) , σ) (proj₂ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀))))
            (λ nT σ g → tt , g) []

  -- what a recognised fold's schema needs of the universe: the op form's add an op of it; the case
  -- form's drain loop, nothing (no sigop)
  FoldOK : MonoidFold → Set
  FoldOK (mfold _ _ s _) = OpK s
  FoldOK (mcase _ _)     = ⊤

  -- the recognised fold's schema
  monoidFold-ok : ∀ j wE wC (r : MonoidFold) → 1 ≤ wC → FoldOK r → AllF RI (monoidFoldFun j wE wC r)
  monoidFold-ok j wE wC (mfold (+_ zero) g-head s hf) w o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , (tt , tt)))) ∷ (w , tt) ∷ tt ∷ [])
  monoidFold-ok j wE wC (mfold (+_ zero) (g-lit _) s hf) w o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , (tt , tt))) ∷ (w , tt) ∷ tt ∷ [])
  monoidFold-ok j wE wC (mfold (+_ (suc n)) g-head s hf) w o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , (tt , tt)))) ∷ (w , tt) ∷ (tt , (o , tt)) ∷ [])
  monoidFold-ok j wE wC (mfold (+_ (suc n)) (g-lit _) s hf) w o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , (tt , tt))) ∷ (w , tt) ∷ (tt , (o , tt)) ∷ [])
  monoidFold-ok j wE wC (mfold -[1+ n ] g-head s hf) w o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , (tt , tt)))) ∷ (w , tt) ∷ (tt , (o , tt)) ∷ [])
  monoidFold-ok j wE wC (mfold -[1+ n ] (g-lit _) s hf) w o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , (tt , tt))) ∷ (w , tt) ∷ (tt , (o , tt)) ∷ [])
  -- (the case forms split on their tags: a `vtag` of a literal tag is `TagW`'s `⊤`, D765 continued)
  monoidFold-ok j wE wC (mcase false false) w _ =
    tt , (tt ∷ (tt , tt) ∷ (tt , (tt , tt)) ∷ (w , tt) ∷ (tt , (tt , tt)) ∷ (w , (tt , tt)) ∷ (tt , tt) ∷ [])
  monoidFold-ok j wE wC (mcase false true ) w _ =
    tt , (tt ∷ (tt , tt) ∷ (tt , (tt , tt)) ∷ (w , tt) ∷ (tt , (tt , tt)) ∷ (w , (tt , tt)) ∷ (tt , tt) ∷ [])
  monoidFold-ok j wE wC (mcase true  false) w _ =
    tt , (tt ∷ (tt , tt) ∷ (tt , (tt , tt)) ∷ (w , tt) ∷ (tt , (tt , tt)) ∷ (w , (tt , tt)) ∷ (tt , tt) ∷ [])
  monoidFold-ok j wE wC (mcase true  true ) w _ =
    tt , (tt ∷ (tt , tt) ∷ (tt , (tt , tt)) ∷ (w , tt) ∷ (tt , (tt , tt)) ∷ (w , (tt , tt)) ∷ (tt , tt) ∷ [])

  private
    sum-opK : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) → CIn (blockᴵ (kfold {at = pa} ds′ F alg))
            → ∀ {r} → MonoidInv ds′ F alg r → FoldOK r
    sum-opK ds′ .(LIST _) {pa = pa} alg ev {mfold c g s hf} (monoid-inv sa) =
      s , sum-op ds′ {pa = pa} alg ev (MonoidAlg.consS sa) , sym (cong (opSig s) (add-cmp (SigOpInfo.sem (Sig.info s)) (MonoidAlg.addS sa)))
    sum-opK ds′ .BLIST alg ev {mcase c z} (monoid-case ca) = tt
    sum-opK ds′ .NAT {pa = pa} alg ev {mfold c _ s hf} (monoid-nat na) =
      s , nat-op ds′ {pa = pa} alg ev (NatAlg.consS na) , sym (cong (opSig s) (add-cmp (SigOpInfo.sem (Sig.info s)) (NatAlg.addS na)))

  -- (T3b S6b) the lent arms' schemas: no free; the op form's ops its add, the case form's nothing a block needs
  lentFold-ok : ∀ j wE (r : MonoidFold) → FoldOK r → AllF RI (lentFoldFun j wE r)
  lentFold-ok j wE (mfold (+_ zero) g-head s hf) o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , tt))) ∷ tt ∷ [])
  lentFold-ok j wE (mfold (+_ zero) (g-lit _) s hf) o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , tt)) ∷ tt ∷ [])
  lentFold-ok j wE (mfold (+_ (suc n)) g-head s hf) o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , tt))) ∷ (tt , (o , tt)) ∷ [])
  lentFold-ok j wE (mfold (+_ (suc n)) (g-lit _) s hf) o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , tt)) ∷ (tt , (o , tt)) ∷ [])
  lentFold-ok j wE (mfold -[1+ n ] g-head s hf) o =
    (tt , tt) , (tt ∷ (tt , (o , (tt , tt))) ∷ (tt , (o , tt)) ∷ [])
  lentFold-ok j wE (mfold -[1+ n ] (g-lit _) s hf) o =
    (tt , (tt , tt)) , (tt ∷ (o , (tt , tt)) ∷ (tt , (o , tt)) ∷ [])
  lentFold-ok j wE (mcase false false) _ = tt , (tt ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ [])
  lentFold-ok j wE (mcase false true ) _ = tt , (tt ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ [])
  lentFold-ok j wE (mcase true  false) _ = tt , (tt ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ [])
  lentFold-ok j wE (mcase true  true ) _ = tt , (tt ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ (tt , tt) ∷ [])

  private
    lent-opK : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} {p : lentOn ≡ true} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
             → CIn (blockᴵ (kbfold {at = pa} ds′ F p alg)) → ∀ {r} → LentInv ds′ F alg r → FoldOK r
    lent-opK ds′ .(LIST _) {pa = pa} {p = p} alg ev {mfold c g s hf} (lent-op _ sa) =
      s , lent-sum-op ds′ {pa = pa} {p = p} alg ev (MonoidAlg.consS sa) , sym (cong (opSig s) (add-cmp (SigOpInfo.sem (Sig.info s)) (MonoidAlg.addS sa)))
    lent-opK ds′ .BLIST alg ev {mcase c z} (lent-case _ _) = tt
    lent-opK ds′ .NAT {pa = pa} {p = p} alg ev {mfold c _ s hf} (lent-nat _ na) =
      s , lent-nat-op ds′ {pa = pa} {p = p} alg ev (NatAlg.consS na) , sym (cong (opSig s) (add-cmp (SigOpInfo.sem (Sig.info s)) (NatAlg.addS na)))

  private
    at-fun : ∀ {f g} → f ≡ g → AllF RI g → AllF RI f
    at-fun refl a = a

  -- ★ a key's function, an arm's (`ArmKey`) owed to that arm's proof (`arm`: only at this key, so a program with no
  -- arm key, `Shape.NoArm`, owes none)
  module _ where

    blockFun-ok : ∀ {σ} j (κ : Key σ) ev → (ArmKey κ → AllF RI (blockFun j κ ev)) → AllF RI (blockFun j κ ev)
    blockFun-ok j κ@(kfold ds′ F {E} {A} alg) ev arm = go (monoidFold? ds′ F alg) refl (arm? κ)
      where
        go : ∀ m → monoidFold? ds′ F alg ≡ m → ArmKey κ ⊎ NotArm κ → AllF RI (blockFun j κ ev)
        go (just r) q _ =
          at-fun (block-sum j ds′ F alg ev q)
            (monoidFold-ok j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r (cellW-ok (muLay F) _)
                           (sum-opK ds′ F alg ev (monoidFold-inv ds′ F alg q)))
        go nothing  q (inj₁ a)  = arm a
        go nothing  q (inj₂ na) = at-fun (fold-rest j ds′ F alg ev q na) (lowBlock-ok j κ ev)
    blockFun-ok j κ@(kbfold ds′ F {E} {A} p alg) ev arm = go (lentRead ds′ F alg) refl (arm? κ)
      where
        go : ∀ m → lentRead ds′ F alg ≡ m → ArmKey κ ⊎ NotArm κ → AllF RI (blockFun j κ ev)
        go (just r) q _ = at-fun (block-lent j ds′ F p alg ev q) (lentFold-ok j (wsz E) r (lent-opK ds′ F {p = p} alg ev (lentRead-inv ds′ F alg q)))
        go nothing  q (inj₁ a)  = arm a
        go nothing  q (inj₂ na) = at-fun (lent-rest j ds′ F p alg ev q na) (lowBlock-ok j κ ev)
    blockFun-ok j κ@(kfree T) ev arm = go (arm? κ)
      where
        go : ArmKey κ ⊎ NotArm κ → AllF RI (blockFun j κ ev)
        go (inj₁ a)  = arm a
        go (inj₂ na) = at-fun (free-rest j T ev na) (lowBlock-ok j κ ev)
    blockFun-ok j κ@(kbody1 _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(kbodyω _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(kobs _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(kcopy T) ev arm = go (arm? κ)
      where
        go : ArmKey κ ⊎ NotArm κ → AllF RI (blockFun j κ ev)
        go (inj₁ a)  = arm a
        go (inj₂ na) = at-fun (copy-rest j T ev na) (lowBlock-ok j κ ev)
    blockFun-ok j κ@(ktr1 _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(ktrω _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(ktro _ _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(ktrc _ _) ev arm = lowBlock-ok j κ ev
    blockFun-ok j κ@(ktrf _ _) ev arm = lowBlock-ok j κ ev

  -- ★ a key's trampolines (block `idx p`'s, calling it)
  private
    allIf : ∀ (b : Bool) {xs : List (VFun ℕ)} → All (AllF RI) xs → All (AllF RI) (if b then xs else [])
    allIf true  a = a
    allIf false a = []

  tfun-ok : ∀ j n (body : ℕ → Nm → Nm → VCode ℕ) m → (∀ c as ns → AllC RI (body c as ns)) → AllF RI (tfun j n body m)
  tfun-ok j n body m h = h _ _ _ , []

  -- a cell's copy and free trampolines: the prologue, then their point's lowering (`Lower.copyTail`/`freeTail`)
  trampC-ok : ∀ {T₀} (p : (_ , kcopy T₀) ∈ allK U) m → AllF RI (trampCm (idx p) T₀ m)
  trampC-ok {T₀} p m =
    let r  = freshV (wsz T₀) 1
        nm = (proj₁ r ∷ (0 ∷ []) ∷ []) ∥ₙ ([] ∷ [])
        o  = callJ-ok {Es = Nu Kone ∷ []} nm (kcopy T₀) p
               (λ nm′ σ′ → lowC nm′ (epop ⨾ reclose {X = T₀} {C = Nu Kone} ⨾ end) (tt , tt , tt) trampRet σ′) (st (proj₂ r) []) m
               (λ nm′ σ′ g′ → lowC-ok nm′ (epop ⨾ reclose {X = T₀} {C = Nu Kone} ⨾ end) (tt , tt , tt) trampRet σ′ (λ nT σ g → tt , g) g′) []
    in seqI-ok (ldN 0 hdr (proj₁ r)) (proj₁ (copyTail (idx p) T₀ m)) (ldN-ok 0 hdr (proj₁ r)) (proj₁ o) , proj₂ o

  trampF-ok : ∀ {T₀} (p : (_ , kfree T₀) ∈ allK U) m → AllF RI (trampFm (idx p) T₀ m)
  trampF-ok {T₀} p m =
    let r = freshV (wsz T₀) 1
        o = callN-ok ([] ∥ₙ (proj₁ r ∷ [])) (kfree T₀) p trampRet (st (proj₂ r) []) m (λ nT σ g → tt , g) []
    in seqI-ok (ldN 0 hdr (proj₁ r) ++ vfree 0 (hdr + wsz T₀) ∷ []) (proj₁ (freeTail (idx p) T₀ m))
               (++⁺ (ldN-ok 0 hdr (proj₁ r)) (one≤hdr (wsz T₀) ∷ [])) (proj₁ o) , proj₂ o

  tramp-ok : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → All (AllF RI) (tramp (idx p) κ)
  tramp-ok {κ = kbody1 {X = X} {A = A} {B = B} ds b γ} p =
    tfun-ok (idx p) (wsz A)
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz X) ns) ++ vfree c (hdr + wsz X) ∷ [])
                        (vcall (nameOf (idx p)) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns → seqI-ok (ldN c hdr (Data.List.take (wsz X) ns) ++ vfree c (hdr + wsz X) ∷ [])
                           (vcall (nameOf (idx p)) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns))
                           (++⁺ (ldN-ok c hdr _) (one≤hdr (wsz X) ∷ [])) ((_ , p , inj₁ refl) , tt))
    ∷ []
  tramp-ok {κ = kbodyω {X = X} {A = A} {B = B} ds b γ} p =
    tfun-ok (idx p) (wsz A)
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz X) ns))
                        (vcall (nameOf (idx p)) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns → seqI-ok (ldN c hdr (Data.List.take (wsz X) ns))
                           (vcall (nameOf (idx p)) (Data.List.take (wsz X) ns ++ as) (Data.List.drop (wsz X) ns) ⨾ ret (Data.List.drop (wsz X) ns))
                           (ldN-ok c hdr _) ((_ , p , inj₁ refl) , tt))
    ∷ []
  tramp-ok {κ = kobs ds F S} p =
    tfun-ok (idx p) 0
      (λ c as ns → seqI (ldN c hdr (Data.List.take (wsz (cty (F , S))) ns) ++ vfree c (hdr + wsz (cty (F , S))) ∷ [])
                        (vcall (nameOf (idx p)) (Data.List.take (wsz (cty (F , S))) ns) (Data.List.drop (wsz (cty (F , S))) ns) ⨾ ret (Data.List.drop (wsz (cty (F , S))) ns)))
      (wsz (cty (F , S)) + wsz (LF∙ F (Nu F)))
      (λ c as ns → seqI-ok (ldN c hdr (Data.List.take (wsz (cty (F , S))) ns) ++ vfree c (hdr + wsz (cty (F , S))) ∷ [])
                           (vcall (nameOf (idx p)) (Data.List.take (wsz (cty (F , S))) ns) (Data.List.drop (wsz (cty (F , S))) ns) ⨾ ret (Data.List.drop (wsz (cty (F , S))) ns))
                           (++⁺ (ldN-ok c hdr _) (one≤hdr (wsz (cty (F , S))) ∷ [])) ((_ , p , inj₁ refl) , tt))
    ∷ []
  tramp-ok {κ = kcopy T₀} p = allIf (liveT (idx p)) (trampC-ok p (flatK? (kcopy T₀)) ∷ [])
  tramp-ok {κ = kfree T₀} p = allIf (liveT (idx p)) (trampF-ok p (flatK? (kfree T₀)) ∷ [])
  tramp-ok {κ = kfold _ _ _} p    = []
  tramp-ok {κ = kbfold _ _ _ _} p = []
  tramp-ok {κ = ktr1 _ _ _} p     = []
  tramp-ok {κ = ktrω _ _ _} p     = []
  tramp-ok {κ = ktro _ _ _} p     = []
  tramp-ok {κ = ktrc _ _} p       = []
  tramp-ok {κ = ktrf _ _} p       = []

  -- ★ main: any code from the start's names, its end the leave (a user substitutes `ProgramV.mainV`'s, D700)
  main-ok : ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev
          → AllF RI (mkFunW 0 x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀))
  main-ok x c ev = lowC-ok (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀ (λ _ σ g → tt , g) []
