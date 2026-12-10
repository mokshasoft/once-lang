-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.AddInUniverse (was `VImgSevOps`, T4b) — plan 0.159 (D743 item 7, the VCode image's
-- `named-op`): ★ THE RECOGNISED FOLD'S ADD IS AN OP OF THE UNIVERSE.
--
-- `VCode.Compile.Lower.sumFoldFun` calls the add `s` that `CoreOpt.Rewrite.sumFold?` read off the
-- fold's algebra by the symbolic run `sev`, not an op the lowering met as a
-- `prim`. `sev` follows only the algebra's own code (`compᴵ`, no closure's
-- body), so every op in a symbolic value it gives is the input's, or a
-- `lop` of the code, whose evidence (`In.PrimIn`) puts it in the universe
-- (`sev-ops`). The fold key's block evidence holds its algebra's code's
-- (`alg-in`), so the add is in `ops U` (`sum-op`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Data.Nat.Base using (ℕ)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.ListSum.AddInUniverse (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.Core.FlatTypes using (int; float)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-int; sv-op; sev; envOf; m1; m2; pureSig)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module In; module Univ)

module S (U : Univ) where
  open In U using (CIn; IIn; PrimIn)
  open Univ U using (ops)

  -- ★ every op in a symbolic value is the universe's
  OpsOK : SV → Set
  OpsOK sv-unit       = ⊤
  OpsOK (sv-pair a b) = OpsOK a × OpsOK b
  OpsOK (sv-inl a)    = OpsOK a
  OpsOK (sv-inr b)    = OpsOK b
  OpsOK (sv-var _)    = ⊤
  OpsOK (sv-int _)    = ⊤
  OpsOK (sv-op s a)   = s ∈ ops × OpsOK a

  SevOK : Maybe SV → Set
  SevOK nothing  = ⊤
  SevOK (just y) = OpsOK y

  envOf-ok : ∀ E → OpsOK (envOf E)
  envOf-ok One        = tt
  envOf-ok (A ⊗t B)   = envOf-ok A , envOf-ok B
  envOf-ok (Bt b)     = tt
  envOf-ok Zero       = tt
  envOf-ok (A ⊕t B)   = tt
  envOf-ok (Ct l X)   = tt
  envOf-ok (Fn k g A B) = tt
  envOf-ok (Nu F)     = tt
  envOf-ok (μt F)     = tt

  private
    m1-ok : ∀ (h : SV → SV) → (∀ {y} → OpsOK y → OpsOK (h y)) → ∀ m → SevOK m → SevOK (m1 h m)
    m1-ok h p (just y) o = p o
    m1-ok h p nothing  o = tt

    m2-ok : ∀ m n → SevOK m → SevOK n → SevOK (m2 sv-pair m n)
    m2-ok (just a) (just b) oa ob = oa , ob
    m2-ok (just a) nothing  oa ob = tt
    m2-ok nothing  n        oa ob = tt

    bind-ok : ∀ m (k : SV → Maybe SV) → SevOK m → (∀ y → OpsOK y → SevOK (k y)) → SevOK (m >>= k)
    bind-ok (just y) k o p = p y o
    bind-ok nothing  k o p = tt

    if-ok : ∀ b s x → s ∈ ops → OpsOK x → SevOK (if b then just (sv-op s x) else nothing)
    if-ok true  s x m o = m , o
    if-ok false s x m o = tt

  ----------------------------------------------------------------------
  -- a code's evidence holds its continuation's
  ----------------------------------------------------------------------

  kont-in : ∀ {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
          → CIn (compᴵ ds t k) → CIn k
  right-kin : ∀ {Γ} (ds : Defs Γ) {E B B′} (h : Tm Γ E B B′) (m : Maybe (IsLid h)) {Es A S T}
              {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T} → CIn (rightᴵ ds h m k) → CIn k
  kont-in ds lid c = c
  kont-in ds (f ∘l g) c = kont-in ds f (kont-in ds g c)
  kont-in ds (f ⊗l g) (_ , c) = proj₂ (right-kin ds g (isLid? g) (kont-in ds f c))
  kont-in ds (lcase f g) (c , _) = kont-in ds f c
  kont-in ds (lcata F owns alg) (_ , c) = c
  kont-in ds (lcata F (borrows p) alg) (_ , c) = c
  kont-in ds (liter f φ) (_ , c) = c
  kont-in ds (lapp p) (_ , _ , c) = c
  kont-in ds (lend b) (_ , c) = proj₂ (kont-in ds b c)
  kont-in ds (blift f) (_ , c) = proj₂ (kont-in ds f c)
  kont-in ds (bfst f) (_ , c) = proj₂ (kont-in ds f c)
  kont-in ds (bsnd f) (_ , c) = proj₂ (kont-in ds f c)
  kont-in ds (bcaseE f g) (c , _) = proj₂ (kont-in ds f c)
  kont-in ds (bout f) (_ , c) = proj₂ (kont-in ds f c)
  kont-in ds bcopy (_ , c) = c
  kont-in ds (bapp p) (_ , _ , _ , c) = c
  kont-in ds ρl (_ , c) = c
  kont-in ds ρl⁻ (_ , c) = c
  kont-in ds lul (_ , c) = c
  kont-in ds lul⁻ (_ , c) = c
  kont-in ds lassoc (_ , c) = c
  kont-in ds lassoc⁻ (_ , c) = c
  kont-in ds lswap (_ , c) = c
  kont-in ds dup (_ , _ , _ , _ , _ , _ , _ , _ , c) = c
  kont-in ds drop (_ , c) = c
  kont-in ds linl (_ , c) = c
  kont-in ds ldist (_ , c) = c
  kont-in ds linr (_ , c) = c
  kont-in ds lIn (_ , c) = c
  kont-in ds lOutμ (_ , c) = c
  kont-in ds (lclo F p) (_ , c) = c
  kont-in ds (lconst v) (_ , c) = c
  kont-in ds (lop s) (_ , c) = c
  kont-in ds lzero (_ , c) = c
  kont-in ds (llam b γ) (_ , c) = c
  kont-in ds (llamω b γ) (_ , c) = c
  kont-in ds lev (_ , c) = c
  kont-in ds bev (_ , c) = c
  kont-in ds (llamωᶜ b₀ γ) (_ , c) = c
  kont-in ds levω (_ , _ , c) = c
  kont-in ds lunf (_ , c) = c
  kont-in ds lout (_ , c) = c
  right-kin ds h (just is-lid) c = c
  right-kin ds h nothing (_ , c) = proj₂ (kont-in ds h c)

  ----------------------------------------------------------------------
  -- ★ the symbolic run's ops: the input's, or the code's own
  ----------------------------------------------------------------------

  sev-ops : ∀ {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
          → CIn (compᴵ ds t k) → ∀ e x → OpsOK e → OpsOK x → SevOK (sev t e x)
  right-ops : ∀ {Γ} (ds : Defs Γ) {E B B′} (h : Tm Γ E B B′) (m : Maybe (IsLid h)) {Es A S T}
              {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T} → CIn (rightᴵ ds h m k) → ∀ e x → OpsOK e → OpsOK x → SevOK (sev h e x)
  sev-ops ds lid c e x oe ox = ox
  sev-ops ds (f ∘l g) c e x oe ox =
    bind-ok (sev g e x) (sev f e) (sev-ops ds g c e x oe ox) (λ y oy → sev-ops ds f (kont-in ds g c) e y oe oy)
  sev-ops ds (f ⊗l g) (_ , c) e sv-unit oe ox = tt
  sev-ops ds (f ⊗l g) (_ , c) e (sv-pair a b) oe (oa , ob) =
    m2-ok (sev f e a) (sev g e b) (sev-ops ds f c e a oe oa) (right-ops ds g (isLid? g) (kont-in ds f c) e b oe ob)
  sev-ops ds (f ⊗l g) (_ , c) e (sv-inl a) oe ox = tt
  sev-ops ds (f ⊗l g) (_ , c) e (sv-inr a) oe ox = tt
  sev-ops ds (f ⊗l g) (_ , c) e (sv-var n) oe ox = tt
  sev-ops ds (f ⊗l g) (_ , c) e (sv-int z) oe ox = tt
  sev-ops ds (f ⊗l g) (_ , c) e (sv-op s a) oe ox = tt
  sev-ops ds ρl c e sv-unit oe ox = tt
  sev-ops ds ρl c e (sv-pair a b) oe (oa , ob) = oa
  sev-ops ds ρl c e (sv-inl a) oe ox = tt
  sev-ops ds ρl c e (sv-inr a) oe ox = tt
  sev-ops ds ρl c e (sv-var n) oe ox = tt
  sev-ops ds ρl c e (sv-int z) oe ox = tt
  sev-ops ds ρl c e (sv-op s a) oe ox = tt
  sev-ops ds ρl⁻ c e x oe ox = ox , tt
  sev-ops ds lul c e sv-unit oe ox = tt
  sev-ops ds lul c e (sv-pair a b) oe (oa , ob) = ob
  sev-ops ds lul c e (sv-inl a) oe ox = tt
  sev-ops ds lul c e (sv-inr a) oe ox = tt
  sev-ops ds lul c e (sv-var n) oe ox = tt
  sev-ops ds lul c e (sv-int z) oe ox = tt
  sev-ops ds lul c e (sv-op s a) oe ox = tt
  sev-ops ds lul⁻ c e x oe ox = tt , ox
  sev-ops ds lassoc c e sv-unit oe ox = tt
  sev-ops ds lassoc c e (sv-pair sv-unit b) oe ox = tt
  sev-ops ds lassoc c e (sv-pair (sv-pair a b) d) oe ((oa , ob) , od) = oa , (ob , od)
  sev-ops ds lassoc c e (sv-pair (sv-inl a) b) oe ox = tt
  sev-ops ds lassoc c e (sv-pair (sv-inr a) b) oe ox = tt
  sev-ops ds lassoc c e (sv-pair (sv-var n) b) oe ox = tt
  sev-ops ds lassoc c e (sv-pair (sv-int z) b) oe ox = tt
  sev-ops ds lassoc c e (sv-pair (sv-op s a) b) oe ox = tt
  sev-ops ds lassoc c e (sv-inl a) oe ox = tt
  sev-ops ds lassoc c e (sv-inr a) oe ox = tt
  sev-ops ds lassoc c e (sv-var n) oe ox = tt
  sev-ops ds lassoc c e (sv-int z) oe ox = tt
  sev-ops ds lassoc c e (sv-op s a) oe ox = tt
  sev-ops ds lassoc⁻ c e sv-unit oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a sv-unit) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-pair b d)) oe (oa , (ob , od)) = (oa , ob) , od
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-inl b)) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-inr b)) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-var n)) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-int z)) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-pair a (sv-op s b)) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-inl a) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-inr a) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-var n) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-int z) oe ox = tt
  sev-ops ds lassoc⁻ c e (sv-op s a) oe ox = tt
  sev-ops ds lswap c e sv-unit oe ox = tt
  sev-ops ds lswap c e (sv-pair a b) oe (oa , ob) = ob , oa
  sev-ops ds lswap c e (sv-inl a) oe ox = tt
  sev-ops ds lswap c e (sv-inr a) oe ox = tt
  sev-ops ds lswap c e (sv-var n) oe ox = tt
  sev-ops ds lswap c e (sv-int z) oe ox = tt
  sev-ops ds lswap c e (sv-op s a) oe ox = tt
  sev-ops ds dup c e x oe ox = ox , ox
  sev-ops ds drop c e x oe ox = tt
  sev-ops ds linl c e x oe ox = ox
  sev-ops ds linr c e x oe ox = ox
  sev-ops ds (lcase f g) c e sv-unit oe ox = tt
  sev-ops ds (lcase f g) c e (sv-pair a b) oe ox = tt
  sev-ops ds (lcase f g) (cf , cg) e (sv-inl a) oe ox = sev-ops ds f cf e a oe ox
  sev-ops ds (lcase f g) (cf , cg) e (sv-inr b) oe ox = sev-ops ds g cg e b oe ox
  sev-ops ds (lcase f g) c e (sv-var n) oe ox = tt
  sev-ops ds (lcase f g) c e (sv-int z) oe ox = tt
  sev-ops ds (lcase f g) c e (sv-op s a) oe ox = tt
  sev-ops ds ldist c e sv-unit oe ox = tt
  sev-ops ds ldist c e (sv-pair x sv-unit) oe ox = tt
  sev-ops ds ldist c e (sv-pair x (sv-pair a b)) oe ox = tt
  sev-ops ds ldist c e (sv-pair x (sv-inl a)) oe (ox , oa) = ox , oa
  sev-ops ds ldist c e (sv-pair x (sv-inr b)) oe (ox , ob) = ox , ob
  sev-ops ds ldist c e (sv-pair x (sv-var n)) oe ox = tt
  sev-ops ds ldist c e (sv-pair x (sv-int z)) oe ox = tt
  sev-ops ds ldist c e (sv-pair x (sv-op s a)) oe ox = tt
  sev-ops ds ldist c e (sv-inl a) oe ox = tt
  sev-ops ds ldist c e (sv-inr a) oe ox = tt
  sev-ops ds ldist c e (sv-var n) oe ox = tt
  sev-ops ds ldist c e (sv-int z) oe ox = tt
  sev-ops ds ldist c e (sv-op s a) oe ox = tt
  sev-ops ds (lend b) c e sv-unit oe ox = tt
  sev-ops ds (lend b) (_ , c) e (sv-pair x a) oe (ox , oa) =
    m1-ok (sv-pair x) (λ oy → ox , oy) (sev b (sv-pair e x) a) (sev-ops ds b c (sv-pair e x) a (oe , ox) oa)
  sev-ops ds (lend b) c e (sv-inl a) oe ox = tt
  sev-ops ds (lend b) c e (sv-inr a) oe ox = tt
  sev-ops ds (lend b) c e (sv-var n) oe ox = tt
  sev-ops ds (lend b) c e (sv-int z) oe ox = tt
  sev-ops ds (lend b) c e (sv-op s a) oe ox = tt
  sev-ops ds (blift f) (_ , c) e x oe ox = sev-ops ds f c sv-unit x tt ox
  sev-ops ds (bfst f) c sv-unit x oe ox = tt
  sev-ops ds (bfst f) (_ , c) (sv-pair e₁ e₂) x (o₁ , o₂) ox = sev-ops ds f c e₁ x o₁ ox
  sev-ops ds (bfst f) c (sv-inl a) x oe ox = tt
  sev-ops ds (bfst f) c (sv-inr a) x oe ox = tt
  sev-ops ds (bfst f) c (sv-var n) x oe ox = tt
  sev-ops ds (bfst f) c (sv-int z) x oe ox = tt
  sev-ops ds (bfst f) c (sv-op s a) x oe ox = tt
  sev-ops ds (bsnd f) c sv-unit x oe ox = tt
  sev-ops ds (bsnd f) (_ , c) (sv-pair e₁ e₂) x (o₁ , o₂) ox = sev-ops ds f c e₂ x o₂ ox
  sev-ops ds (bsnd f) c (sv-inl a) x oe ox = tt
  sev-ops ds (bsnd f) c (sv-inr a) x oe ox = tt
  sev-ops ds (bsnd f) c (sv-var n) x oe ox = tt
  sev-ops ds (bsnd f) c (sv-int z) x oe ox = tt
  sev-ops ds (bsnd f) c (sv-op s a) x oe ox = tt
  sev-ops ds (bcaseE f g) c sv-unit x oe ox = tt
  sev-ops ds (bcaseE f g) c (sv-pair a b) x oe ox = tt
  sev-ops ds (bcaseE f g) (cf , cg) (sv-inl e₁) x oe ox = sev-ops ds f cf e₁ x oe ox
  sev-ops ds (bcaseE f g) (cf , cg) (sv-inr e₂) x oe ox = sev-ops ds g cg e₂ x oe ox
  sev-ops ds (bcaseE f g) c (sv-var n) x oe ox = tt
  sev-ops ds (bcaseE f g) c (sv-int z) x oe ox = tt
  sev-ops ds (bcaseE f g) c (sv-op s a) x oe ox = tt
  sev-ops ds bcopy c e x oe ox = oe
  sev-ops ds (lconst {b = int} v) c e x oe ox = tt
  sev-ops ds (lconst {b = float} v) c e x oe ox = tt
  sev-ops ds (lop s) (m , c) e x oe ox = if-ok (pureSig s) s x m ox
  sev-ops ds lzero c e x oe ox = tt
  sev-ops ds lIn c e x oe ox = tt
  sev-ops ds lOutμ c e x oe ox = tt
  sev-ops ds (lcata F w alg) c e x oe ox = tt
  sev-ops ds (lclo F p) c e x oe ox = tt
  sev-ops ds (lapp p) c e x oe ox = tt
  sev-ops ds (bout f) c e x oe ox = tt
  sev-ops ds (bapp p) c e x oe ox = tt
  sev-ops ds (llam b γ) c e x oe ox = tt
  sev-ops ds (llamω b γ) c e x oe ox = tt
  sev-ops ds lev c e x oe ox = tt
  sev-ops ds bev c e x oe ox = tt
  sev-ops ds (llamωᶜ b₀ γ) c e x oe ox = tt
  sev-ops ds levω c e x oe ox = tt
  sev-ops ds lunf c e x oe ox = tt
  sev-ops ds lout c e x oe ox = tt
  sev-ops ds (liter f φ) c e x oe ox = tt
  right-ops ds h (just is-lid) c e x oe ox = ox
  right-ops ds h nothing (_ , c) e x oe ox = sev-ops ds h c e x oe ox

  ----------------------------------------------------------------------
  -- ★ the list fold's block holds its algebra's code
  ----------------------------------------------------------------------

  LIST : LF
  LIST = Kone ⊕f (Kb int ⊗f Idf)

  alg-in : ∀ {Γ} (ds : Defs Γ) {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ LIST A) A)
         → CIn (blockᴵ (kfold {at = pa} ds LIST alg)) → Σ (Codeᴵ (E ∷ [] ∣ A ∷ μt LIST ∷ []) (E ∷ [] ∣ A ∷ [])) λ k → CIn (compᴵ ds alg k)
  alg-in ds alg (_ , _ , _ , _ , _ , _ , _ , c) = _ , c

  -- ★★ an op the symbolic run of the algebra gives (`VCode.Arm.ListSum.ImageRun.SumAlg.consS`) is the universe's
  sum-op : ∀ {Γ} (ds : Defs Γ) {E} {pa : SrcPath} (alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)) → CIn (blockᴵ (kfold {at = pa} ds LIST alg))
         → ∀ {s a} → sev alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s a) → s ∈ ops
  sum-op ds {E} {pa} alg ev {s} {a} q = go (sev alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) q
    (sev-ops ds alg (proj₂ (alg-in ds {pa = pa} alg ev)) (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) (envOf-ok E) (tt , tt))
    where
      go : ∀ m → m ≡ just (sv-op s a) → SevOK m → s ∈ ops
      go .(just (sv-op s a)) refl o = proj₁ o
