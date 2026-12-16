-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.AddInUniverse (was `ListSum.AddInUniverse`, `VImgSevOps`, T4b) — plan 0.159 (D743 item 7, the VCode image's
-- `named-op`): ★ THE RECOGNISED FOLD'S ADD IS AN OP OF THE UNIVERSE.
--
-- `VCode.Compile.Lower.monoidFoldFun` calls the add `s` that `CoreOpt.Recognise.Monoid.monoidFold?` read off the
-- fold's algebra by the normaliser (`CoreOpt.Normalise`), not an op the lowering met as a
-- `prim`. The normaliser follows the algebra's own code (`compᴵ`), and the bodies of the closures
-- and labels that code builds or calls, each a block of the universe, whose code is inside it
-- (`kin`, `Image.Universe.ProgramW.blocks-in`). So every op in a normal form is the input's, or a
-- `lop` of such a code, whose evidence (`In.PrimIn`) puts it in the universe (`nf-ops`). What a
-- symbolic value's parts need for that is `OkV`, at the value's type: a many-use closure's lent
-- body is a block only where its type is lent-called (D498), which a `bev`'s own evidence says.
-- The fold key's block evidence holds its algebra's code's (`alg-in`), so the add is in
-- `ops U` (`sum-op`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.AddInUniverse (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.Core.FlatTypes using (int; Lit)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; IsInr; IsInl; is-inr; is-inl)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct;
  sv-in; sv-cond; distV; distM; maybeF; sv-hidden; sv-app; stepC;
  envOf; pureSig; Found; found; findBody; Fuelled; give; unread; nf; step; label1; labelω; cap; normal)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; allK; module In; module Univ)

module S (U : Univ) (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open In U using (CIn; IIn; PrimIn; BIn)
  open Univ U using (ops; lct)

  -- ★ a symbolic value at a type, every op in it the universe's, every closure's body a block of it
  data OkV : SV → LTy → Set where
    ok-unit  : OkV sv-unit One
    ok-pair  : ∀ {a b A B} → OkV a A → OkV b B → OkV (sv-pair a b) (A ⊗t B)
    ok-inl   : ∀ {a A B} → OkV a A → OkV (sv-inl a) (A ⊕t B)
    ok-inr   : ∀ {b A B} → OkV b B → OkV (sv-inr b) (A ⊕t B)
    ok-var   : ∀ {k A} → OkV (sv-var k) A
    ok-hidden : ∀ {A} → OkV sv-hidden A
    ok-app   : ∀ {k a X A} → OkV a X → OkV (sv-app k a) A      -- (plan 0.159 C7) a symbol called
    ok-lit   : ∀ {b} {z : Lit b} → OkV (sv-lit z) (Bt b)
    ok-op    : ∀ {s a B} → ⌜ scod s ⌝ ≡ B → s ∈ ops → OkV a ⌜ sdom s ⌝ → OkV (sv-op s a) B
    ok-lam1  : ∀ {Γ g X A B} {ds : Defs Γ} {b : LTm Γ (X ⊗t A) B} {γ : Gd g b} {c}
             → BIn (_ , kbody1 ds b γ) → OkV c X → OkV (sv-lam1 ds b c) (Fn once g A B)
    ok-lamω  : ∀ {Γ g X A B} {ds : Defs Γ} {b : Tm Γ X A B} {γ : Gd g b} {c}
             → (lct (Fn many g A B) ≡ true → BIn (_ , kbodyω ds b γ)) → BIn (_ , kbody1 ds (ownω b) (own-gdb b γ))
             → OkV c X → OkV (sv-lamω ds b c) (Fn many g A B)
    ok-lamωᶜ : ∀ {Γ g X A B} {ds : Defs Γ} {b : LTm Γ (X ⊗t A) B} {γ : Gd g b} {c}
             → (lct (Fn many g A B) ≡ true → BIn (_ , kbodyω ds (cin b) (cin-gd b γ))) → BIn (_ , kbody1 ds b γ)
             → OkV c X → OkV (sv-lamωᶜ ds b c) (Fn many g A B)
    ok-ct    : ∀ {l X c} → OkV c X → OkV (sv-ct c) (Ct l X)
    -- (prototype, SA) a node built; a conditional (its test at any type)
    ok-in    : ∀ {F x} → OkV x (LF∙ F (μt F)) → OkV (sv-in x) (μt F)
    ok-cond  : ∀ {c a b A C} → OkV c C → OkV a A → OkV b A → OkV (sv-cond c a b) A

  -- a run's result
  RunOK : Maybe (ℕ × SV) → LTy → Set
  RunOK nothing        B = ⊤
  RunOK (just (_ , y)) B = OkV y B

  envOf-ok : ∀ E → OkV (envOf E) E
  envOf-ok One        = ok-unit
  envOf-ok (A ⊗t B)   = ok-pair (envOf-ok A) (envOf-ok B)
  envOf-ok (Bt b)     = ok-hidden
  envOf-ok Zero       = ok-hidden
  envOf-ok (A ⊕t B)   = ok-hidden
  envOf-ok (Ct l X)   = ok-hidden
  envOf-ok (Fn k g A B) = ok-hidden
  envOf-ok (Nu F)     = ok-hidden
  envOf-ok (μt F)     = ok-hidden

  private
    bind-ok : ∀ (r : Maybe (ℕ × SV)) {k : SV → Fuelled SV} {A B} → RunOK r A → (∀ y j → OkV y A → RunOK (k y j) B)
            → RunOK (r >>= λ p → k (proj₂ p) (proj₁ p)) B
    bind-ok (just (j , y)) o h = h y j o
    bind-ok nothing        o h = tt

    if-ok : ∀ b {s x} j → s ∈ ops → OkV x ⌜ sdom s ⌝ → RunOK ((if b then give (sv-op s x) else unread) j) ⌜ scod s ⌝
    if-ok true  j m o = ok-op refl m o
    if-ok false j m o = tt

    -- (prototype, SA) a distribution's result: absent, or at the distributed type
    MOk : Maybe SV → LTy → Set
    MOk nothing  A = ⊤
    MOk (just y) A = OkV y A

    maybe-ok : ∀ m {A} j → MOk m A → RunOK (maybeF m j) A
    maybe-ok (just y) j o = o
    maybe-ok nothing  j o = tt

    distM-ok : ∀ {c C A} ma mb → OkV c C → MOk ma A → MOk mb A → MOk (distM c ma mb) A
    distM-ok (just a) (just b) oc oa ob = ok-cond oc oa ob
    distM-ok (just a) nothing  oc oa ob = tt
    distM-ok nothing  mb       oc oa ob = tt

    distV-ok : ∀ {x v X A B} → OkV x X → OkV v (A ⊕t B) → MOk (distV x v) ((X ⊗t A) ⊕t (X ⊗t B))
    distV-ok ox (ok-inl oa) = ok-inl (ok-pair ox oa)
    distV-ok ox (ok-inr ob) = ok-inr (ok-pair ox ob)
    distV-ok {x} ox (ok-cond {a = a} {b} oc oa ob) = distM-ok (distV x a) (distV x b) oc (distV-ok ox oa) (distV-ok ox ob)
    distV-ok ox ok-var = tt
    distV-ok ox ok-hidden = tt
    distV-ok ox (ok-app _) = tt
    distV-ok ox (ok-op _ _ _) = tt

  -- ★ (prototype, SA) a term on a conditional: the term on each side (`stepC`), else its step
  stepC-ok : ∀ d {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {e x} j → OkV x A
           → (∀ {y} i → OkV y A → RunOK (nf d ds t e y i) B) → RunOK (step d ds t e x j) B → RunOK (stepC d ds t e x j) B
  stepC-ok d ds t {e} j (ok-cond {a = a} {b} oc oa ob) h s =
    bind-ok (nf d ds t e a j) (h j oa) (λ a′ i oa′ → bind-ok (nf d ds t e b i) (h i ob) (λ b′ _ ob′ → ok-cond oc oa′ ob′))
  stepC-ok d ds t j ok-unit        h s = s
  stepC-ok d ds t j (ok-pair _ _)  h s = s
  stepC-ok d ds t j (ok-inl _)     h s = s
  stepC-ok d ds t j (ok-inr _)     h s = s
  stepC-ok d ds t j ok-var         h s = s
  stepC-ok d ds t j ok-hidden      h s = s
  stepC-ok d ds t j (ok-app _)     h s = s
  stepC-ok d ds t j ok-lit         h s = s
  stepC-ok d ds t j (ok-op _ _ _)  h s = s
  stepC-ok d ds t j (ok-lam1 _ _)  h s = s
  stepC-ok d ds t j (ok-lamω _ _ _)  h s = s
  stepC-ok d ds t j (ok-lamωᶜ _ _ _) h s = s
  stepC-ok d ds t j (ok-ct _)      h s = s
  stepC-ok d ds t j (ok-in _)      h s = s

  -- (plan 0.159 bool L1) the braiding's arms, `inr` and `inl` (`BoolSwap.swapV`'s views): an injection's run
  inj-step : ∀ d {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) → IsInr t ⊎ IsInl t → ∀ {e x} j → OkV x A → RunOK (step d ds t e x j) B
  inj-step d ds t (inj₁ is-inr) j ox = ok-inr ox
  inj-step d ds t (inj₂ is-inl) j ox = ok-inl ox

  inj-ops : ∀ d {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) → IsInr t ⊎ IsInl t → ∀ {e x} j → OkV x A → RunOK (nf d ds t e x j) B
  inj-ops zero    ds t h j       ox = tt
  inj-ops (suc d) ds t h zero    ox = tt
  inj-ops (suc d) ds t h (suc j) ox = stepC-ok d ds t j ox (λ i oy → inj-ops d ds t h i oy) (inj-step d ds t h j ox)

  private
    -- a label's block is its body's
    look-in1 : ∀ {Γ Δ l g X A B} {ds : Defs Γ} {p : Γ ∋[ l ] sg once g X A B} {ds′ : Defs Δ} {b : LTm Δ (X ⊗t A) B} {γ : Gd g b}
             → Look ds p ds′ (b1 b γ) → BIn (_ , key1 ds p) → BIn (_ , kbody1 ds′ b γ)
    look-in1 lk-here      c = c
    look-in1 (lk-there q) c = look-in1 q c

    look-inω : ∀ {Γ Δ l g X A B} {ds : Defs Γ} {p : Γ ∋[ l ] sg many g X A B} {ds′ : Defs Δ} {b : Tm Δ X A B} {γ : Gd g b}
             → Look ds p ds′ (bω b γ) → BIn (_ , keyω ds p) → BIn (_ , kbodyω ds′ b γ)
    look-inω lk-here      c = c
    look-inω (lk-there q) c = look-inω q c

  ----------------------------------------------------------------------
  -- a code's evidence holds its continuation's
  ----------------------------------------------------------------------

  kont-in : ∀ {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
          → CIn (compᴵ ds t k) → CIn k
  -- (plan 0.159 bool L1) a case: `Bool`'s braiding then the continuation, else the left arm's code
  case-kin : ∀ {Γ} (ds : Defs Γ) {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (v : SwapV f g) {Es S T}
             {k : Codeᴵ (E ∷ Es ∣ C ∷ S) T} → CIn (caseᴵ ds f g k v) → CIn k
  right-kin : ∀ {Γ} (ds : Defs Γ) {E B B′} (h : Tm Γ E B B′) (m : Maybe (IsLid h)) {Es A S T}
              {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T} → CIn (rightᴵ ds h m k) → CIn k
  case-kin ds f g (sw _ _) (_ , c) = c
  case-kin ds f g nsw (c , _) = kont-in ds f c
  kont-in ds lid c = c
  kont-in ds (f ∘l g) c = kont-in ds f (kont-in ds g c)
  kont-in ds (f ⊗l g) (_ , c) = proj₂ (right-kin ds g (isLid? g) (kont-in ds f c))
  kont-in ds (lcase f g) c = case-kin ds f g (swapV f g) c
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
  -- ★ a normal form's ops: the input's, or the followed codes' own
  ----------------------------------------------------------------------

  nf-ops : ∀ d {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
         → CIn (compᴵ ds t k) → ∀ {e x} j → OkV e E → OkV x A → RunOK (nf d ds t e x j) B
  step-ops : ∀ d {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
           → CIn (compᴵ ds t k) → ∀ {e x} j → OkV e E → OkV x A → RunOK (step d ds t e x j) B
  right-ops : ∀ d {Γ} (ds : Defs Γ) {E B B′} (h : Tm Γ E B B′) (m : Maybe (IsLid h)) {Es A S T}
              {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T} → CIn (rightᴵ ds h m k) → ∀ {e x} j → OkV e E → OkV x B → RunOK (nf d ds h e x j) B′
  case-ops : ∀ d {Γ} (ds : Defs Γ) {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (v : SwapV f g)
             → ∀ {Es S T} {k : Codeᴵ (E ∷ Es ∣ C ∷ S) T} → CIn (caseᴵ ds f g k v)
             → ∀ {e x} j → OkV e E → OkV x (A ⊕t B) → RunOK (step d ds (lcase f g) e x j) C
  label1-ops : ∀ d {Γ} {ds : Defs Γ} {l g X A B} (p : Γ ∋[ l ] sg once g X A B) (fb : Found ds p) → BIn (_ , key1 ds p)
             → ∀ {c a} j → OkV c X → OkV a A → RunOK (label1 d fb c a j) B
  labelω-ops : ∀ d {Γ} {ds : Defs Γ} {l g X A B} (p : Γ ∋[ l ] sg many g X A B) (fb : Found ds p) → BIn (_ , keyω ds p)
             → ∀ {c a} j → OkV c X → OkV a A → RunOK (labelω d fb c a j) B

  lid-ops : ∀ d {Γ} (ds : Defs Γ) {E A} {e x} j → OkV x A → RunOK (nf d ds (lid {A = A} {E = E}) e x j) A
  lid-ops zero    ds j       ox = tt
  lid-ops (suc d) ds zero    ox = tt
  lid-ops (suc d) ds (suc j) ox = stepC-ok d ds lid j ox (λ i oy → lid-ops d ds i oy) ox

  nf-ops zero    ds t c j       oe ox = tt
  nf-ops (suc d) ds t c zero    oe ox = tt
  nf-ops (suc d) ds t c (suc j) oe ox = stepC-ok d ds t j ox (λ i oy → nf-ops d ds t c i oe oy) (step-ops d ds t c j oe ox)

  step-ops d ds lid c j oe ox = ox
  step-ops d ds (f ∘l g) c {e} {x} j oe ox =
    bind-ok (nf d ds g e x j) (nf-ops d ds g c j oe ox) (λ y i oy → nf-ops d ds f (kont-in ds g c) i oe oy)
  step-ops d ds (f ⊗l g) (_ , c) {e} {sv-pair a b} j oe (ok-pair oa ob) =
    bind-ok (nf d ds f e a j) (nf-ops d ds f c j oe oa) (λ a′ i oa′ →
      bind-ok (nf d ds g e b i) (right-ops d ds g (isLid? g) (kont-in ds f c) i oe ob) (λ b′ _ ob′ → ok-pair oa′ ob′))
  step-ops d ds (f ⊗l g) c j oe ok-var = tt
  step-ops d ds (f ⊗l g) c j oe ok-hidden = tt
  step-ops d ds (f ⊗l g) c j oe (ok-app _) = tt
  step-ops d ds (f ⊗l g) c j oe (ok-op _ _ _) = tt
  step-ops d ds (f ⊗l g) c j oe (ok-cond _ _ _) = tt
  step-ops d ds ρl c j oe (ok-pair oa ob) = oa
  step-ops d ds ρl c j oe ok-var = tt
  step-ops d ds ρl c j oe ok-hidden = tt
  step-ops d ds ρl c j oe (ok-app _) = tt
  step-ops d ds ρl c j oe (ok-op _ _ _) = tt
  step-ops d ds ρl c j oe (ok-cond _ _ _) = tt
  step-ops d ds ρl⁻ c j oe ox = ok-pair ox ok-unit
  step-ops d ds lul c j oe (ok-pair oa ob) = ob
  step-ops d ds lul c j oe ok-var = tt
  step-ops d ds lul c j oe ok-hidden = tt
  step-ops d ds lul c j oe (ok-app _) = tt
  step-ops d ds lul c j oe (ok-op _ _ _) = tt
  step-ops d ds lul c j oe (ok-cond _ _ _) = tt
  step-ops d ds lul⁻ c j oe ox = ok-pair ok-unit ox
  step-ops d ds lassoc c j oe (ok-pair (ok-pair oa ob) oc) = ok-pair oa (ok-pair ob oc)
  step-ops d ds lassoc c j oe (ok-pair ok-var oc) = tt
  step-ops d ds lassoc c j oe (ok-pair ok-hidden oc) = tt
  step-ops d ds lassoc c j oe (ok-pair (ok-app _) oc) = tt
  step-ops d ds lassoc c j oe (ok-pair (ok-op _ _ _) oc) = tt
  step-ops d ds lassoc c j oe (ok-pair (ok-cond _ _ _) oc) = tt
  step-ops d ds lassoc c j oe ok-var = tt
  step-ops d ds lassoc c j oe ok-hidden = tt
  step-ops d ds lassoc c j oe (ok-app _) = tt
  step-ops d ds lassoc c j oe (ok-op _ _ _) = tt
  step-ops d ds lassoc c j oe (ok-cond _ _ _) = tt
  step-ops d ds lassoc⁻ c j oe (ok-pair oa (ok-pair ob oc)) = ok-pair (ok-pair oa ob) oc
  step-ops d ds lassoc⁻ c j oe (ok-pair oa ok-var) = tt
  step-ops d ds lassoc⁻ c j oe (ok-pair oa ok-hidden) = tt
  step-ops d ds lassoc⁻ c j oe (ok-pair oa (ok-app _)) = tt
  step-ops d ds lassoc⁻ c j oe (ok-pair oa (ok-op _ _ _)) = tt
  step-ops d ds lassoc⁻ c j oe (ok-pair oa (ok-cond _ _ _)) = tt
  step-ops d ds lassoc⁻ c j oe ok-var = tt
  step-ops d ds lassoc⁻ c j oe ok-hidden = tt
  step-ops d ds lassoc⁻ c j oe (ok-app _) = tt
  step-ops d ds lassoc⁻ c j oe (ok-op _ _ _) = tt
  step-ops d ds lassoc⁻ c j oe (ok-cond _ _ _) = tt
  step-ops d ds lswap c j oe (ok-pair oa ob) = ok-pair ob oa
  step-ops d ds lswap c j oe ok-var = tt
  step-ops d ds lswap c j oe ok-hidden = tt
  step-ops d ds lswap c j oe (ok-app _) = tt
  step-ops d ds lswap c j oe (ok-op _ _ _) = tt
  step-ops d ds lswap c j oe (ok-cond _ _ _) = tt
  step-ops d ds dup c j oe ox = ok-pair ox ox
  step-ops d ds drop c j oe ox = ok-unit
  step-ops d ds linl c j oe ox = ok-inl ox
  step-ops d ds linr c j oe ox = ok-inr ox
  step-ops d ds (lcase f g) c j oe ox = case-ops d ds f g (swapV f g) c j oe ox
  step-ops d ds ldist c j oe (ok-pair ox (ok-inl oa)) = ok-inl (ok-pair ox oa)
  step-ops d ds ldist c j oe (ok-pair ox (ok-inr ob)) = ok-inr (ok-pair ox ob)
  step-ops d ds ldist c j oe (ok-pair ox ok-var) = tt
  step-ops d ds ldist c j oe (ok-pair ox ok-hidden) = tt
  step-ops d ds ldist c j oe (ok-pair ox (ok-app _)) = tt
  step-ops d ds ldist c j oe (ok-pair ox (ok-op q m o)) = ok-cond (ok-op q m o) (ok-inl (ok-pair ox ok-hidden)) (ok-inr (ok-pair ox ok-hidden))
  step-ops d ds ldist c j oe (ok-pair {a = x} ox (ok-cond {c = c′} {a} {b} oc oa ob)) =
    maybe-ok (distV x (sv-cond c′ a b)) j (distV-ok ox (ok-cond oc oa ob))
  step-ops d ds ldist c j oe ok-var = tt
  step-ops d ds ldist c j oe ok-hidden = tt
  step-ops d ds ldist c j oe (ok-app _) = tt
  step-ops d ds ldist c j oe (ok-op _ _ _) = tt
  step-ops d ds ldist c j oe (ok-cond _ _ _) = tt
  step-ops d ds (lend b) (_ , c) {e} {sv-pair x a} j oe (ok-pair ox oa) =
    bind-ok (nf d ds b (sv-pair e x) a j) (nf-ops d ds b c j (ok-pair oe ox) oa) (λ y _ oy → ok-pair ox oy)
  step-ops d ds (lend b) c j oe ok-var = tt
  step-ops d ds (lend b) c j oe ok-hidden = tt
  step-ops d ds (lend b) c j oe (ok-app _) = tt
  step-ops d ds (lend b) c j oe (ok-op _ _ _) = tt
  step-ops d ds (lend b) c j oe (ok-cond _ _ _) = tt
  step-ops d ds (blift f) (_ , c) j oe ox = nf-ops d ds f c j ok-unit ox
  step-ops d ds (bfst f) (_ , c) j (ok-pair o₁ o₂) ox = nf-ops d ds f c j o₁ ox
  step-ops d ds (bfst f) c j ok-var ox = tt
  step-ops d ds (bfst f) c j ok-hidden ox = tt
  step-ops d ds (bfst f) c j (ok-app _) ox = tt
  step-ops d ds (bfst f) c j (ok-op _ _ _) ox = tt
  step-ops d ds (bfst f) c j (ok-cond _ _ _) ox = tt
  step-ops d ds (bsnd f) (_ , c) j (ok-pair o₁ o₂) ox = nf-ops d ds f c j o₂ ox
  step-ops d ds (bsnd f) c j ok-var ox = tt
  step-ops d ds (bsnd f) c j ok-hidden ox = tt
  step-ops d ds (bsnd f) c j (ok-app _) ox = tt
  step-ops d ds (bsnd f) c j (ok-op _ _ _) ox = tt
  step-ops d ds (bsnd f) c j (ok-cond _ _ _) ox = tt
  step-ops d ds (bcaseE f g) (cf , cg) j (ok-inl o₁) ox = nf-ops d ds f cf j o₁ ox
  step-ops d ds (bcaseE f g) (cf , cg) j (ok-inr o₂) ox = nf-ops d ds g cg j o₂ ox
  step-ops d ds (bcaseE f g) c j ok-var ox = tt
  step-ops d ds (bcaseE f g) c j ok-hidden ox = tt
  step-ops d ds (bcaseE f g) c j (ok-app _) ox = tt
  step-ops d ds (bcaseE f g) c j (ok-op _ _ _) ox = tt
  step-ops d ds (bcaseE f g) c j (ok-cond _ _ _) ox = tt
  step-ops d ds bcopy c j oe ox = oe
  step-ops d ds (lconst v) c j oe ox = ok-lit
  step-ops d ds (lop s) (m , c) j oe ox = if-ok (pureSig s) j m ox
  -- closures and labels: a body's code is its block's
  step-ops d ds (llam b γ) ((m , _) , c) j oe ox = ok-lam1 {γ = γ} (kin m) ox
  step-ops d ds (llamω b γ) ((l , _ , m) , c) j oe ox = ok-lamω {γ = γ} (λ q → kin (l q)) (kin m) ox
  step-ops d ds (llamωᶜ b γ) ((l , _ , m) , c) j oe ox = ok-lamωᶜ {γ = γ} (λ q → kin (l q)) (kin m) ox
  step-ops d ds (lclo Idf p) c j oe ox = ok-ct ox
  step-ops d ds (lclo Kone p) c j oe ox = tt
  step-ops d ds (lclo Kzero p) c j oe ox = tt
  step-ops d ds (lclo (Kb b) p) c j oe ox = tt
  step-ops d ds (lclo (Kμ G) p) c j oe ox = tt
  step-ops d ds (lclo (G ⊕f H) p) c j oe ox = tt
  step-ops d ds (lclo (G ⊗f H) p) c j oe ox = tt
  step-ops d ds lev c j oe (ok-pair (ok-lam1 {ds = ds′} {b = b} (_ , cb) oc) oa) = nf-ops d ds′ b cb j ok-unit (ok-pair oc oa)
  step-ops d ds lev c j oe (ok-pair ok-var oa) = tt
  step-ops d ds lev c j oe (ok-pair ok-hidden oa) = tt
  step-ops d ds lev c j oe (ok-pair (ok-app _) oa) = tt
  step-ops d ds lev c j oe (ok-pair (ok-op _ _ _) oa) = tt
  step-ops d ds lev c j oe (ok-pair (ok-cond _ _ _) oa) = tt
  step-ops d ds lev c j oe ok-var = tt
  step-ops d ds lev c j oe ok-hidden = tt
  step-ops d ds lev c j oe (ok-app _) = tt
  step-ops d ds lev c j oe (ok-op _ _ _) = tt
  step-ops d ds lev c j oe (ok-cond _ _ _) = tt
  step-ops d ds levω c j oe (ok-pair (ok-lamω {ds = ds′} {b = b} _ (_ , cb) oc) oa) = nf-ops d ds′ (ownω b) cb j ok-unit (ok-pair oc oa)
  step-ops d ds levω c j oe (ok-pair (ok-lamωᶜ {ds = ds′} {b = b} _ (_ , cb) oc) oa) = nf-ops d ds′ b cb j ok-unit (ok-pair oc oa)
  step-ops d ds levω c j oe (ok-pair ok-var oa) = ok-app oa
  step-ops d ds levω c j oe (ok-pair ok-hidden oa) = tt
  step-ops d ds levω c j oe (ok-pair (ok-app _) oa) = tt
  step-ops d ds levω c j oe (ok-pair (ok-op _ _ _) oa) = tt
  step-ops d ds levω c j oe (ok-pair (ok-cond _ _ _) oa) = tt
  step-ops d ds levω c j oe ok-var = tt
  step-ops d ds levω c j oe ok-hidden = tt
  step-ops d ds levω c j oe (ok-app _) = tt
  step-ops d ds levω c j oe (ok-op _ _ _) = tt
  step-ops d ds levω c j oe (ok-cond _ _ _) = tt
  step-ops d ds bev (q , c) j (ok-lamω {ds = ds′} {b = b} l _ oc) ox = nf-ops d ds′ b (l q) j oc ox
  step-ops d ds bev (q , c) j (ok-lamωᶜ {ds = ds′} {b = b} l _ oc) ox = nf-ops d ds′ (cin b) (l q) j oc ox
  step-ops d ds bev c j ok-var ox = ok-app ox
  step-ops d ds bev c j ok-hidden ox = tt
  step-ops d ds bev c j (ok-app _) ox = tt
  step-ops d ds bev c j (ok-op _ _ _) ox = tt
  step-ops d ds bev c j (ok-cond _ _ _) ox = tt
  step-ops d ds (lapp p) (_ , m , c) j oe (ok-pair (ok-ct oc) oa) = label1-ops d p (findBody ds p) (kin m) j oc oa
  step-ops d ds (lapp p) c j oe (ok-pair ok-var oa) = tt
  step-ops d ds (lapp p) c j oe (ok-pair ok-hidden oa) = tt
  step-ops d ds (lapp p) c j oe (ok-pair (ok-app _) oa) = tt
  step-ops d ds (lapp p) c j oe (ok-pair (ok-op _ _ _) oa) = tt
  step-ops d ds (lapp p) c j oe (ok-pair (ok-cond _ _ _) oa) = tt
  step-ops d ds (lapp p) c j oe ok-var = tt
  step-ops d ds (lapp p) c j oe ok-hidden = tt
  step-ops d ds (lapp p) c j oe (ok-app _) = tt
  step-ops d ds (lapp p) c j oe (ok-op _ _ _) = tt
  step-ops d ds (lapp p) c j oe (ok-cond _ _ _) = tt
  step-ops d ds (bapp p) (_ , m , c) j (ok-ct oc) ox = labelω-ops d p (findBody ds p) (kin m) j oc ox
  step-ops d ds (bapp p) c j ok-var ox = tt
  step-ops d ds (bapp p) c j ok-hidden ox = tt
  step-ops d ds (bapp p) c j (ok-app _) ox = tt
  step-ops d ds (bapp p) c j (ok-op _ _ _) ox = tt
  step-ops d ds (bapp p) c j (ok-cond _ _ _) ox = tt
  -- not followed
  step-ops d ds lzero c j oe ox = tt
  step-ops d ds lIn c j oe ox = ok-in ox
  step-ops d ds lOutμ c j oe ox = tt
  step-ops d ds (lcata F w alg) c j oe ox = tt
  step-ops d ds (bout f) c j oe ox = tt
  step-ops d ds lunf c j oe ox = tt
  step-ops d ds lout c j oe ox = tt
  step-ops d ds (liter f φ) c j oe ox = tt

  -- (plan 0.159 bool L1) the braiding: its arms injections; else each arm's code; a test's sides each on its
  -- hidden payload (prototype, SA)
  case-ops d ds f g (sw hf hg) c j oe (ok-inl oa) = inj-ops d ds f (inj₁ hf) j oa
  case-ops d ds f g (sw hf hg) c j oe (ok-inr ob) = inj-ops d ds g (inj₂ hg) j ob
  case-ops d ds f g (sw hf hg) c {e} j oe (ok-op q m o) =
    bind-ok (nf d ds f e sv-hidden j) (inj-ops d ds f (inj₁ hf) j ok-hidden) (λ a′ i oa′ →
      bind-ok (nf d ds g e sv-hidden i) (inj-ops d ds g (inj₂ hg) i ok-hidden) (λ b′ _ ob′ → ok-cond (ok-op q m o) oa′ ob′))
  case-ops d ds f g (sw _ _) c j oe ok-var = tt
  case-ops d ds f g (sw _ _) c j oe ok-hidden = tt
  case-ops d ds f g (sw _ _) c j oe (ok-app _) = tt
  case-ops d ds f g (sw _ _) c j oe (ok-cond _ _ _) = tt
  case-ops d ds f g nsw (cf , cg) j oe (ok-inl oa) = nf-ops d ds f cf j oe oa
  case-ops d ds f g nsw (cf , cg) j oe (ok-inr ob) = nf-ops d ds g cg j oe ob
  case-ops d ds f g nsw (cf , cg) {e} j oe (ok-op q m o) =
    bind-ok (nf d ds f e sv-hidden j) (nf-ops d ds f cf j oe ok-hidden) (λ a′ i oa′ →
      bind-ok (nf d ds g e sv-hidden i) (nf-ops d ds g cg i oe ok-hidden) (λ b′ _ ob′ → ok-cond (ok-op q m o) oa′ ob′))
  case-ops d ds f g nsw c j oe ok-var = tt
  case-ops d ds f g nsw c j oe ok-hidden = tt
  case-ops d ds f g nsw c j oe (ok-app _) = tt
  case-ops d ds f g nsw c j oe (ok-cond _ _ _) = tt

  right-ops d ds h (just is-lid) c j oe ox = lid-ops d ds j ox
  right-ops d ds h nothing (_ , c) j oe ox = nf-ops d ds h c j oe ox

  label1-ops d p (found {ds′ = ds′} (b1 b γ) lk) bi j oc oa =
    nf-ops d ds′ b (proj₂ (look-in1 lk bi)) j ok-unit (ok-pair oc oa)

  labelω-ops d p (found {ds′ = ds′} (bω b γ) lk) bi j oc oa = nf-ops d ds′ b (look-inω lk bi) j oc oa

  ----------------------------------------------------------------------
  -- ★ the list fold's block holds its algebra's code
  ----------------------------------------------------------------------

  alg-in : ∀ {Γ} (ds : Defs Γ) {E A b} {pa : SrcPath} (alg : Tm Γ E (LF∙ (LIST b) A) A)
         → CIn (blockᴵ (kfold {at = pa} ds (LIST b) alg)) → Σ (Codeᴵ (E ∷ [] ∣ A ∷ μt (LIST b) ∷ []) (E ∷ [] ∣ A ∷ [])) λ k → CIn (compᴵ ds alg k)
  alg-in ds alg (_ , _ , _ , _ , _ , _ , _ , c) = _ , c

  -- ★ an op the normal form of an algebra whose code is the universe's gives is the universe's
  private
    op-in : ∀ {s a B} → OkV (sv-op s a) B → s ∈ ops
    op-in (ok-op _ m _) = m

    op-go : ∀ {s a} m → map proj₂ m ≡ just (sv-op s a) → RunOK m (Bt int) → s ∈ ops
    op-go (just (_ , .(sv-op _ _))) refl o = op-in o
    op-go nothing ()

  -- (D798) at any input the normaliser reads
  nf-opAt : ∀ {Γ} (ds : Defs Γ) {E X} (alg : Tm Γ E X (Bt int)) {Es S T} {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) T}
          → CIn (compᴵ ds alg k)
          → ∀ {v} → OkV v X → ∀ {s a} → normal ds alg (envOf E) v ≡ just (sv-op s a) → s ∈ ops
  nf-opAt ds {E} alg c {v} ov q = op-go (nf cap ds alg (envOf E) v cap) q (nf-ops cap ds alg c cap (envOf-ok E) ov)

  nf-op : ∀ {Γ} (ds : Defs Γ) {E b} (alg : Tm Γ E (LF∙ (LIST b) (Bt int)) (Bt int)) {Es S T} {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) T}
        → CIn (compᴵ ds alg k)
        → ∀ {s a} → normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s a) → s ∈ ops
  nf-op ds alg c q = nf-opAt ds alg c (ok-inr (ok-pair ok-var ok-var)) q

  -- ★★ an op the algebra's normal form gives (`CoreOpt.Recognise.MonoidInversion.MonoidAlg.consS`) is the universe's
  sum-op : ∀ {Γ} (ds : Defs Γ) {E b} {pa : SrcPath} (alg : Tm Γ E (LF∙ (LIST b) (Bt int)) (Bt int)) → CIn (blockᴵ (kfold {at = pa} ds (LIST b) alg))
         → ∀ {s a} → normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s a) → s ∈ ops
  sum-op ds {pa = pa} alg ev q = nf-op ds alg (proj₂ (alg-in ds {pa = pa} alg ev)) q

  -- ★★ (D798) the owned counter's: its block holds its algebra's code, its cons layer's normal form
  -- (`MonoidInversion.NatAlg.consS`) the universe's op
  nat-op : ∀ {Γ} (ds : Defs Γ) {E} {pa : SrcPath} (alg : Tm Γ E (LF∙ NAT (Bt int)) (Bt int)) → CIn (blockᴵ (kfold {at = pa} ds NAT alg))
         → ∀ {s a} → normal ds alg (envOf E) (sv-inr (sv-var 1)) ≡ just (sv-op s a) → s ∈ ops
  nat-op ds alg (_ , _ , _ , _ , _ , _ , _ , c) q = nf-opAt ds alg c (ok-inr ok-var) q

  -- ★★ (T3b S6b) the lent fold's: its block holds its algebra's code (the nil side's, `Image.Machine.bfoldᴵ`)
  lent-sum-op : ∀ {Γ} (ds : Defs Γ) {E b} {pa : SrcPath} {p : lentOn ≡ true}
                (alg : Tm Γ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int))
              → CIn (blockᴵ (kbfold {at = pa} ds (LIST b) p alg))
              → ∀ {s a} → normal ds alg (envOf (LF∙ (LIST b) (μt (LIST b)) ⊗t E)) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s a) → s ∈ ops
  lent-sum-op ds alg (_ , _ , (_ , _ , _ , _ , c) , _) q = nf-op ds alg c q

  -- ★★ (D798) the lent counter's: its cons layer's normal form (`MonoidInversion.NatAlg.consS`)
  lent-nat-op : ∀ {Γ} (ds : Defs Γ) {E} {pa : SrcPath} {p : lentOn ≡ true}
                (alg : Tm Γ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int))
              → CIn (blockᴵ (kbfold {at = pa} ds NAT p alg))
              → ∀ {s a} → normal ds alg (envOf (LF∙ NAT (μt NAT) ⊗t E)) (sv-inr (sv-var 1)) ≡ just (sv-op s a) → s ∈ ops
  lent-nat-op ds alg (_ , _ , (_ , _ , _ , _ , c) , _) q = nf-opAt ds alg c (ok-inr ok-var) q
