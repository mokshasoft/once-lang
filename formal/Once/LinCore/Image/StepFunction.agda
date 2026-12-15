-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.StepFunction (was `StepDet`, T4b) — plan 0.159 R2b (D673): ★ THE IMAGE STEP IS
-- DETERMINED. `stepF` is the image machine's step as a FUNCTION (a prim's
-- value computed for the image's prims, a SigOp's from its contract's
-- tree); `step-F`: every `StepI` from a configuration whose prim, if any,
-- is an image prim whose contract, if a SigOp's, calls nothing at its input
-- (`PrimOK`) lands where `stepF` says. So two steps from
-- one configuration land at one (`step-det`).
--
-- Why a function: Agda 2.8.0's unifier crashes (`__IMPOSSIBLE__`,
-- Unify.hs:656, as D506 met) splitting a `StepI` or a `Shuffle` whose
-- code is already a constructor — their indices hold computed types
-- (`top σ ⊳ Es`, `LF∙ F (μt F)`). Each lemma here splits ONE derivation
-- over variable indices.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; T; ret; call; halt)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV; primV; emitsV; haltsV; ffiV; callsV)
open import Once.Denotation.DenotTrace using (sigOpSemT)

module Once.LinCore.Image.StepFunction
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (internalSem)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.TypeEquality fmt using (eqT; eqT-ok; eqT-refl)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; swapV; bswap)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mmu; mfn; mnu; mct; mbase; mvF; tag; copy;
  szμ; szc; szν; c1; cω; cωᶜ; once-of; Lam)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Cfg; _∥_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; seeAt; tailˢ)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Insᴵ; _⨾_; end; case; ecase; halted; BSig; blockᴵ; topv;
  tr1; trω; ktro; ktrc; ktrf;
  unpair; pair; swap; unit; prim; untag; untag₁; tag₁; elend; eunlend; elift; efst; esnd; eout; eoutq; eapp; epop;
  eword; epair; call; icall; icallω; oncify; xchg; iobs; ccopy; ncopy; lcopy; cfree; nfree; open1; openω; nopen;
  copen; reclose; fopen; loop; stuck)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_; StepI; Shuffle; xg; shuffle-quiet; i-shuffle; i-xchg; i-prim; i-opend; i-case₁; i-case₂; i-ecase₁; i-ecase₂; i-call; i-ret; i-reti; i-loop; i-icall; i-oncify; i-icallω; i-iobs; i-ccopy; i-ncopy; i-lcopy; i-cfree; i-nfree; i-open1; i-nopen; i-reclose; i-recloseν; i-fopen; i-fopenν; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁; sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd; sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword; sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; Move; Leaf; OpPath; p-ret; p-call; p-halt; gives; er; ios; ios-weave; leaf-ios; ios-copy; r-move; r-leaf; r-∘; r-⊗; r-cata; r-cata-reuse; r-lend; r-iter; r-op; r-tmp; r-view; r-call; vw-case₁; vw-case₂; mv-id; mv-ρ; mv-ρ⁻; mv-λ; mv-λ⁻; mv-α; mv-α⁻; mv-swap; mv-inl; mv-inr; mv-dist₁; mv-dist₂; mv-clo; mv-const; lf-dup; lf-drop; lf-In; lf-Outμ; lf-copy; lf-lam; lf-lamω; lf-lamωᶜ; lf-unf; halted)
open import Once.LinCore.Image.PrimShallow fmt ans bw using (PrimG; pg-ρ; pg-ρ⁻; pg-λ; pg-λ⁻; pg-α; pg-α⁻; pg-swap; pg-inl; pg-inr;
  pg-dist; pg-In; pg-Outμ; pg-drop; pg-clo; pg-const; pg-op; pg-lam; pg-lamω; pg-lamωᶜ; pg-unf;
  Shallow; s-move; s-leaf; s-op; shallow; noView; noCall; PrimI; pi-g; pi-bsw)

------------------------------------------------------------------------
-- 1. Configurations, casts
------------------------------------------------------------------------

-- a configuration of the image machine, its shapes packed
Conf : Sh → Set
Conf T = Σ Sh λ sh → Σ Sh λ U → Codeᴵ sh U × Ret U T × Cfg sh × ℕ

conf : ∀ {T sh U} → Codeᴵ sh U → Ret U T → Cfg sh → ℕ → Conf T
conf c r m n = _ , _ , c , r , m , n

-- a value read at a type the step's code names (the rules' unification, as a check)
private
  castB : ∀ {A B} (b : Bool) → (b ≡ true → A ≡ B) → MV A → Maybe (MV B)
  castB true  f x = just (subst MV (f refl) x)
  castB false f x = nothing

cast : ∀ A B → MV A → Maybe (MV B)
cast A B = castB (eqT A B) (eqT-ok A B)

private
  subst-self : ∀ {A} (p : A ≡ A) (x : MV A) → subst MV p x ≡ x
  subst-self refl x = refl

  castB-refl : ∀ {A} (b : Bool) (e : b ≡ true) (f : b ≡ true → A ≡ A) (x : MV A) → castB b f x ≡ just x
  castB-refl true refl f x = cong just (subst-self (f refl) x)

cast-refl : ∀ A (x : MV A) → cast A A x ≡ just x
cast-refl A x = castB-refl (eqT A A) (eqT-refl A) (eqT-ok A A) x

------------------------------------------------------------------------
-- 2. The step as a function
------------------------------------------------------------------------

-- ★ an image prim's value and counter (a SigOp's is its contract's: `opStep`)
-- the braiding of `Bool`, the one case a prim (`BoolSwap.bswap`)
swapF : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → SwapV f g → MV (A ⊕t B) → ℕ → Maybe (MV C × ℕ)
swapF (sw _ _) (minl a) n = just (minr a , n)
swapF (sw _ _) (minr b) n = just (minl b , n)
{-# CATCHALL #-}
swapF s v n               = nothing

primF : ∀ {Γ} (ds : Defs Γ) {A B} → LTm Γ A B → MV A → ℕ → Maybe (MV B × ℕ)
primF ds lid v n                          = just (v , n)
primF ds ρl (mpair a u) n                 = just (a , n)
primF ds ρl⁻ a n                          = just (mpair a mone , n)
primF ds lul (mpair u a) n                = just (a , n)
primF ds lul⁻ a n                         = just (mpair mone a , n)
primF ds lassoc (mpair (mpair a b) c) n   = just (mpair a (mpair b c) , n)
primF ds lassoc⁻ (mpair a (mpair b c)) n  = just (mpair (mpair a b) c , n)
primF ds lswap (mpair a b) n              = just (mpair b a , n)
primF ds linl a n                         = just (minl a , n)
primF ds linr b n                         = just (minr b , n)
primF ds ldist (mpair x (minl a)) n       = just (minl (mpair x a) , n)
primF ds ldist (mpair x (minr b)) n       = just (minr (mpair x b) , n)
primF ds (lclo F p) x n                   = just (tag F x , n)
primF ds (lconst v) u n                   = just (mbase (lit v) , n)
primF ds dup v n                          = just (mpair v (proj₁ (copy v n)) , proj₁ (proj₂ (copy v n)))
primF ds drop v n                         = just (mone , n)
primF ds (lIn {F = F}) v n                = just (mmu (szμ F , n) v , suc n)
primF ds lOutμ (mmu i v) n                = just (v , n)
primF ds bcopy u n                        = just (mone , n)
primF ds (llam {X = X} b γ) x n           = just (mfn (szc X , n) (c1 ds b γ) x , suc n)
primF ds (llamω {X = X} b γ) x n          = just (mfn (szc X , n) (cω ds b γ) x , suc n)
primF ds (llamωᶜ {X = X} b₀ γ) x n        = just (mfn (szc X , n) (cωᶜ ds b₀ γ) x , suc n)
primF ds (lunf {F = F} {S}) p n           = just (mnu (szν F S , n) p , suc n)
primF ds (lcase f g) v n                  = swapF (swapV f g) v n
{-# CATCHALL #-}
primF ds g v n                            = nothing

-- a SigOp's step: its contract's tree a value, or a halt
opStep : ∀ {X Z Es B S U} → (X → MV B) → T X → Codeᴵ (Es ∣ B ∷ S) U → Ret U Z → Slots Es → Stk S → ℕ → Maybe (Conf Z)
opStep f (ret y)      k r es os n = just (conf k r (es ∥ f y ∷ˢ os) n)
opStep f (halt o a)   k r es os n = just (conf halted r (es ∥ os) n)
opStep f (call o a c) k r es os n = nothing

primOut : ∀ {Z Es B S U} → Codeᴵ (Es ∣ B ∷ S) U → Ret U Z → Slots Es → Stk S → MV B × ℕ → Conf Z
primOut k r es os (w , n′) = conf k r (es ∥ w ∷ˢ os) n′

primStep : ∀ {Γ} (ds : Defs Γ) {Z Es A B S U} → LTm Γ A B → Codeᴵ (Es ∣ B ∷ S) U → Ret U Z → Slots Es → MV A → Stk S → ℕ
         → Maybe (Conf Z)
primStep ds (lop s) k r es x os n = opStep (mvF (scod s)) (opF s (toF (sdom s) (er x))) k r es os n
{-# CATCHALL #-}
primStep ds g k r es v os n = Data.Maybe.map (primOut k r es os) (primF ds g v n)

-- parts of a value whose type has one constructor
fstOf : ∀ {A B} → MV (A ⊗t B) → MV A
fstOf (mpair a b) = a

sndOf : ∀ {A B} → MV (A ⊗t B) → MV B
sndOf (mpair a b) = b

outOf : ∀ {F} → MV (μt F) → MV (LF∙ F (μt F))
outOf (mmu i v) = v

ctOf : ∀ {l X} → MV (Ct l X) → MV X
ctOf (mct x) = x

baseOf : ∀ {b} → MV (Bt b) → ⟦ b ⟧b
baseOf (mbase x) = x

-- a cell's contents, read at the type the code names
openF : ∀ {C} X → MV C → Maybe (MV X)
openF X (mfn {X = X′} i lam x)  = cast X′ X x
openF X (mnu {F = F} {S} i p)   = cast (Coalg F S ⊗t S) X p
{-# CATCHALL #-}
openF X c                       = nothing

-- a fresh cell like `c` around `x′` (its code words `c`'s)
recloseF : ∀ {C X} → MV C → MV X → ℕ → Maybe (MV C)
recloseF {X = X} (mfn {X = X′} i lam x) x′ n = Data.Maybe.map (mfn (szc X′ , n) lam) (cast X X′ x′)
recloseF {X = X} (mnu {F = F} {S} i p) x′ n  = Data.Maybe.map (mnu (szν F S , n)) (cast X (Coalg F S ⊗t S) x′)
{-# CATCHALL #-}
recloseF c x′ n                              = nothing

-- a call through a viewed many-use closure, a copy of a viewed cell
icallωF : ∀ {Z Es g A B S U} → MV (Fn many g A B) → Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U → Ret U Z
        → Slots (Fn many g A B ∷ Es) → MV A → Stk S → ℕ → Maybe (Conf Z)
icallωF (mfn i lam x) k r es a os n = just (conf (blockᴵ (trω lam)) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ a ∷ˢ []ˢ) n)

ccopyF : ∀ {Z C Es S U} → MV C → Codeᴵ (C ∷ Es ∣ C ∷ S) U → Ret U Z → Slots (C ∷ Es) → Stk S → ℕ → Maybe (Conf Z)
ccopyF (mfn {X = X} i lam x) k r es os n =
  just (conf (blockᴵ (ktrc X _)) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n)
ccopyF (mnu {F = F} {S} i p) k r es os n =
  just (conf (blockᴵ (ktrc (Coalg F S ⊗t S) _)) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n)
{-# CATCHALL #-}
ccopyF c k r es os n = nothing

cfreeF : ∀ {Z C Es S U} → MV C → Codeᴵ (Es ∣ One ∷ S) U → Ret U Z → Slots Es → Stk S → ℕ → Maybe (Conf Z)
cfreeF c@(mfn {X = X} i lam x) k r es os n = just (conf (blockᴵ (ktrf X _)) (frm {t = nothing} k es os r) ([]ᵉ ∥ c ∷ˢ []ˢ) n)
cfreeF c@(mnu {F = F} {S} i p) k r es os n =
  just (conf (blockᴵ (ktrf (Coalg F S ⊗t S) _)) (frm {t = nothing} k es os r) ([]ᵉ ∥ c ∷ˢ []ˢ) n)
{-# CATCHALL #-}
cfreeF c k r es os n = nothing

-- ★ one instruction's step
insF : ∀ {Z sh sh′ U} → Insᴵ sh sh′ → Codeᴵ sh′ U → Ret U Z → Cfg sh → ℕ → Maybe (Conf Z)
insF unpair k r (es ∥ (mpair a b ∷ˢ os)) n = just (conf k r (es ∥ a ∷ˢ b ∷ˢ os) n)
insF pair k r (es ∥ (a ∷ˢ b ∷ˢ os)) n      = just (conf k r (es ∥ mpair a b ∷ˢ os) n)
insF swap k r (es ∥ (a ∷ˢ b ∷ˢ os)) n      = just (conf k r (es ∥ b ∷ˢ a ∷ˢ os) n)
insF unit k r (es ∥ os) n                  = just (conf k r (es ∥ mone ∷ˢ os) n)
insF (prim ds g) k r (es ∥ (v ∷ˢ os)) n    = primStep ds g k r es v os n
insF untag k r (es ∥ (mpair (mct x) a ∷ˢ os)) n = just (conf k r (es ∥ mpair x a ∷ˢ os) n)
insF untag₁ k r (es ∥ (mct x ∷ˢ os)) n     = just (conf k r (es ∥ x ∷ˢ os) n)
insF tag₁ k r (es ∥ (x ∷ˢ os)) n           = just (conf k r (es ∥ mct x ∷ˢ os) n)
insF elend k r (es ∥ (mpair x a ∷ˢ os)) n  = just (conf k r (ln (see es) x es ∥ a ∷ˢ os) n)
insF eunlend k r (ln e x es ∥ (w ∷ˢ os)) n = just (conf k r (es ∥ mpair x w ∷ˢ os) n)
insF eunlend k r (vw _ _ ∥ os) n           = nothing
insF elift k r (es ∥ os) n                 = just (conf k r (vw mone es ∥ os) n)
insF efst k r (es ∥ os) n                  = just (conf k r (vw (fstOf (see es)) es ∥ os) n)
insF esnd k r (es ∥ os) n                  = just (conf k r (vw (sndOf (see es)) es ∥ os) n)
insF eout k r (es ∥ os) n                  = just (conf k r (vw (outOf (see es)) es ∥ os) n)
insF eoutq k r (es ∥ os) n                 = just (conf k r (vw (outOf (see es)) es ∥ os) n)
insF eapp k r (es ∥ os) n                  = just (conf k r (vw (ctOf (see es)) es ∥ os) n)
insF epop k r (vw e es ∥ os) n             = just (conf k r (es ∥ os) n)
insF epop k r (ln e x es ∥ os) n           = nothing
insF eword k r (es ∥ (u ∷ˢ os)) n          = just (conf k r (es ∥ mbase (baseOf (see es)) ∷ˢ os) n)
insF (epair p q) k r (es ∥ os) n           = just (conf k r (vw (mpair (see es) (sndOf (seeAt q (tailˢ es)))) es ∥ os) n)
insF (call {σ = σ} κ) k r (es ∥ (a ∷ˢ os)) n =
  just (conf (blockᴵ κ) (frm k es os r) (topv (BSig.top σ) es ∥ a ∷ˢ []ˢ) n)
insF icall k r (es ∥ (mpair (mfn i lam x) a ∷ˢ os)) n =
  just (conf (blockᴵ (tr1 lam)) (frm {t = nothing} k es os r) ([]ᵉ ∥ mpair (mfn i lam x) a ∷ˢ []ˢ) n)
insF icallω k r (es ∥ (a ∷ˢ os)) n         = icallωF (see es) k r es a os n
insF oncify k r (es ∥ (mpair (mfn i lam x) a ∷ˢ os)) n = just (conf k r (es ∥ mpair (mfn i (once-of lam) x) a ∷ˢ os) n)
insF (xchg e) k r (es ∥ (mmu i v ∷ˢ a ∷ˢ os)) n =
  just (conf k r (es ∥ mmu i (subst MV (sym e) a) ∷ˢ subst MV e v ∷ˢ os) n)
insF (iobs ds {F = F}) k r (es ∥ (mnu {S = S} i p ∷ˢ os)) n =
  just (conf (blockᴵ (ktro ε F S)) (frm {t = nothing} k es os r) ([]ᵉ ∥ mnu i p ∷ˢ []ˢ) n)
insF ccopy k r (es ∥ (u ∷ˢ os)) n          = ccopyF (see es) k r es os n
insF ncopy k r (es ∥ (u ∷ˢ os)) n          = ccopyF (see es) k r es os n
insF (lcopy l) k r (es ∥ (u ∷ˢ os)) n      =
  just (conf k r (es ∥ proj₁ (copy (see es) n) ∷ˢ os) (proj₁ (proj₂ (copy (see es) n))))
insF cfree k r (es ∥ (c ∷ˢ os)) n          = cfreeF c k r es os n
insF nfree k r (es ∥ (c ∷ˢ os)) n          = cfreeF c k r es os n
insF (open1 {X = X}) k r (es ∥ (mpair (mfn {X = X′} i lam x) a ∷ˢ os)) n =
  Data.Maybe.map (λ x′ → conf k r (es ∥ mpair x′ a ∷ˢ os) n) (cast X′ X x)
insF (openω {X = X}) k r (es ∥ os) n       = Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n) (openF X (see es))
insF (nopen {S = S}) k r (es ∥ (c ∷ˢ os)) n = Data.Maybe.map (λ p → conf k r (es ∥ p ∷ˢ os) n) (openF _ c)
insF (copen {X = X}) k r (es ∥ os) n       = Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n) (openF X (see es))
insF reclose k r (es ∥ (x′ ∷ˢ os)) n       =
  Data.Maybe.map (λ c → conf k r (es ∥ c ∷ˢ os) (suc n)) (recloseF (see es) x′ n)
insF (fopen {X = X}) k r (es ∥ (c ∷ˢ os)) n = Data.Maybe.map (λ x′ → conf k r (es ∥ x′ ∷ˢ os) n) (openF X c)
insF (loop {cnt = cn} body) k r m n        = just (conf body (case k (loop {cnt = cn} body ⨾ k) ∷ⁱ r) m n)
insF stuck k r m n                         = nothing

-- a branch on the viewed sum
ecaseF : ∀ {Z E₁ E₂ Es S U} → Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U → Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U → Ret U Z
       → MV (E₁ ⊕t E₂) → Slots ((E₁ ⊕t E₂) ∷ Es) → Stk S → ℕ → Maybe (Conf Z)
ecaseF c₁ c₂ r (minl e) es os n = just (conf c₁ r (vw e es ∥ os) n)
ecaseF c₁ c₂ r (minr e) es os n = just (conf c₂ r (vw e es ∥ os) n)

-- ★ THE IMAGE'S STEP, AS A FUNCTION
stepF : ∀ {Z sh U} → Codeᴵ sh U → Ret U Z → Cfg sh → ℕ → Maybe (Conf Z)
stepF end []ʳ m n                                = nothing
stepF end (frm k es os r) (e′ ∥ (b ∷ˢ []ˢ)) n    = just (conf k r (es ∥ b ∷ˢ os) n)
stepF end (k ∷ⁱ r) m n                           = just (conf k r m n)
stepF (ins ⨾ k) r m n                            = insF ins k r m n
stepF (case c₁ c₂) r (es ∥ (minl a ∷ˢ os)) n     = just (conf c₁ r (es ∥ a ∷ˢ os) n)
stepF (case c₁ c₂) r (es ∥ (minr b ∷ˢ os)) n     = just (conf c₂ r (es ∥ b ∷ˢ os) n)
stepF (ecase c₁ c₂) r (es ∥ os) n                = ecaseF c₁ c₂ r (see es) es os n
stepF halted r m n                               = nothing

------------------------------------------------------------------------
-- 3. Every step is the function's
------------------------------------------------------------------------

-- a contract's tree that calls nothing (a pure SigOp's, or one the run met answering nothing)
NotCall : ∀ {X} → T X → Set
NotCall (call o a c) = ⊥
{-# CATCHALL #-}
NotCall t = ⊤

-- a SigOp prim, at its input: its contract calls nothing
OpOK : ∀ {Γ A B} → LTm Γ A B → MV A → Set
OpOK (lop s) x = NotCall (opF s (toF (sdom s) (er x)))
{-# CATCHALL #-}
OpOK g v = ⊤

-- ★ the step's prim, if it starts with one, is an image prim, and a SigOp's contract calls nothing at its input
PrimOK : ∀ {sh U} → Codeᴵ sh U → Cfg sh → Set
PrimOK (prim ds g ⨾ k) (es ∥ (v ∷ˢ os)) = PrimI g × OpOK g v
{-# CATCHALL #-}
PrimOK _ _ = ⊤

-- ★ the compiler's own SigOp (D676): its contract's tree is a value, calling nothing

private
  opStep-F : ∀ {X Z Es B S U} {f : X → MV B} {tr t y} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Z} {es os n}
           → NotCall tr → OpPath tr t (inj₁ y) → opStep f tr k r es os n ≡ just (conf k r (es ∥ f y ∷ˢ os) n)
  opStep-F nc p-ret      = refl
  opStep-F () (p-call _)

  opStep-H : ∀ {X Z Es B S U} {f : X → MV B} {tr t} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Z} {es os n}
           → NotCall tr → OpPath tr t (inj₂ halted) → opStep f tr k r es os n ≡ just (conf halted r (es ∥ os) n)
  opStep-H nc p-halt     = refl
  opStep-H () (p-call _)

  move-F : ∀ {Γ} {ds : Defs Γ} {A B} {f : LTm Γ A B} {v w n} → Move f v w → primF ds f v n ≡ just (w , n)
  move-F mv-id    = refl
  move-F mv-ρ     = refl
  move-F mv-ρ⁻    = refl
  move-F mv-λ     = refl
  move-F mv-λ⁻    = refl
  move-F mv-α     = refl
  move-F mv-α⁻    = refl
  move-F mv-swap  = refl
  move-F mv-inl   = refl
  move-F mv-inr   = refl
  move-F mv-dist₁ = refl
  move-F mv-dist₂ = refl
  move-F mv-clo   = refl
  move-F mv-const = refl

  leaf-F : ∀ {Γ} {ds : Defs Γ} {A B} {f : LTm Γ A B} {v n w n′ t} → Leaf ds f mone v n w n′ t → primF ds f v n ≡ just (w , n′)
  leaf-F lf-dup   = refl
  leaf-F lf-drop  = refl
  leaf-F lf-In    = refl
  leaf-F lf-Outμ  = refl
  leaf-F lf-copy  = refl
  leaf-F lf-lam   = refl
  leaf-F lf-lamω  = refl
  leaf-F lf-lamωᶜ = refl
  leaf-F lf-unf   = refl

  NotLop : ∀ {Γ A B} → LTm Γ A B → Set
  NotLop (lop s) = ⊥
  {-# CATCHALL #-}
  NotLop g = ⊤

  shF : ∀ {Γ} {ds : Defs Γ} {A B} {g : LTm Γ A B} {v n w n′} → NotLop g → Shallow ds g mone v n w n′
      → primF ds g v n ≡ just (w , n′)
  shF nl (s-move m) = move-F m
  shF nl (s-leaf l) = leaf-F l
  shF () (s-op o)

  -- the braiding of a sum: its run a case's view, then an injection
  bsw-F : ∀ {Γ} {ds : Defs Γ} {v : MV (One ⊕t One)} {n w n′ t}
        → Run ds (bswap {Γ} {One}) mone v n (gives w n′) t → primF ds bswap v n ≡ just (w , n′)
  bsw-F (r-tmp r _ _)        = bsw-F r
  bsw-F (r-view vw-case₁ r)  = shF tt (shallow pg-inr r)
  bsw-F (r-view vw-case₂ r)  = shF tt (shallow pg-inl r)
  bsw-F (r-move ())
  bsw-F (r-leaf ())
  bsw-F (r-call () _)

-- ★ an image prim's step
prim-step-F : ∀ {Γ} {ds : Defs Γ} {Z Es A B S U} {g : LTm Γ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Z} {es v os n w n′ t}
            → PrimI g × OpOK g v → Run ds g mone v n (gives w n′) t → primStep ds g k r es v os n ≡ just (primOut k r es os (w , n′))
prim-step-F {ds = ds} {g = lop s} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} (pi-g p@pg-op , nc) rn = at (shallow p rn)
  where
    at : ∀ {w n′} → Shallow ds (lop s) mone v n w n′ → primStep ds (lop s) k r es v os n ≡ just (primOut k r es os (w , n′))
    at (s-move ())
    at (s-leaf ())
    at (s-op o) = opStep-F nc o
prim-step-F (pi-g p@pg-ρ , _)     r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-ρ⁻ , _)    r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-λ , _)     r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-λ⁻ , _)    r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-α , _)     r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-α⁻ , _)    r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-swap , _)  r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-inl , _)   r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-inr , _)   r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-dist , _)  r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-In , _)    r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-Outμ , _)  r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-drop , _)  r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-clo , _)   r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-const , _) r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-lam , _)   r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-lamω , _)  r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-lamωᶜ , _) r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-g p@pg-unf , _)   r = cong (Data.Maybe.map (primOut _ _ _ _)) (shF tt (shallow p r))
prim-step-F (pi-bsw , _)         r = cong (Data.Maybe.map (primOut _ _ _ _)) (bsw-F r)

-- ★ a shuffle's step
shuffle-F : ∀ {Z sh sh′ U} {ins : Insᴵ sh sh′} {k : Codeᴵ sh′ U} {r : Ret U Z} {m m′ n t}
          → Shuffle ins m m′ t → insF ins k r m n ≡ just (conf k r m′ n)
shuffle-F sh-unpair  = refl
shuffle-F sh-pair    = refl
shuffle-F sh-swap    = refl
shuffle-F sh-unit    = refl
shuffle-F sh-untag   = refl
shuffle-F sh-untag₁  = refl
shuffle-F sh-tag₁    = refl
shuffle-F sh-elend   = refl
shuffle-F sh-eunlend = refl
shuffle-F sh-elift   = refl
shuffle-F {k = k} {r} {n = n} (sh-efst {es = es} {os} p) = cong (λ z → just (conf k r (vw (fstOf z) es ∥ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-esnd {es = es} {os} p) = cong (λ z → just (conf k r (vw (sndOf z) es ∥ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-epair {es = es} {os} p) =
  cong (λ z → just (conf k r (vw (mpair (see es) (sndOf z)) es ∥ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-eout {es = es} {os} p)  = cong (λ z → just (conf k r (vw (outOf z) es ∥ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-eoutq {es = es} {os} p) = cong (λ z → just (conf k r (vw (outOf z) es ∥ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-eapp {es = es} {os} p)  = cong (λ z → just (conf k r (vw (ctOf z) es ∥ os) n)) p
shuffle-F sh-epop    = refl
shuffle-F {k = k} {r} {n = n} (sh-eword {es = es} {os} p) = cong (λ z → just (conf k r (es ∥ mbase (baseOf z) ∷ˢ os) n)) p
shuffle-F {k = k} {r} {n = n} (sh-openω {X = X} {x = x} {es = es} {os} p) =
  trans (cong (λ z → Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n) (openF X z)) p)
        (cong (Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n)) (cast-refl X x))
shuffle-F {k = k} {r} {n = n} (sh-copen {X = X} {x = x} {es = es} {os} p) =
  trans (cong (λ z → Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n) (openF X z)) p)
        (cong (Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n)) (cast-refl X x))
shuffle-F {k = k} {r} {n = n} (sh-copenν {F = F} {S} {p = q} {es = es} {os} p) =
  trans (cong (λ z → Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n) (openF (Coalg F S ⊗t S) z)) p)
        (cong (Data.Maybe.map (λ x′ → conf k r (vw x′ es ∥ os) n)) (cast-refl (Coalg F S ⊗t S) q))

private
  ecase₁-F : ∀ {Z E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
             {r : Ret U Z} {e es os n}
           → see es ≡ minl e → stepF (ecase c₁ c₂) r (es ∥ os) n ≡ just (conf c₁ r (vw e es ∥ os) n)
  ecase₁-F {c₁ = c₁} {c₂} {r} {es = es} {os} {n} eq = cong (λ z → ecaseF c₁ c₂ r z es os n) eq

  ecase₂-F : ∀ {Z E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
             {r : Ret U Z} {e es os n}
           → see es ≡ minr e → stepF (ecase c₁ c₂) r (es ∥ os) n ≡ just (conf c₂ r (vw e es ∥ os) n)
  ecase₂-F {c₁ = c₁} {c₂} {r} {es = es} {os} {n} eq = cong (λ z → ecaseF c₁ c₂ r z es os n) eq

  icallω-F : ∀ {Z Es g X A B S U} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U} {r : Ret U Z} {lam : Lam many g X A B} {i x}
               {es : Slots (Fn many g A B ∷ Es)} {a} {os : Stk S} {n}
           → see es ≡ mfn i lam x
           → stepF (icallω ⨾ k) r (es ∥ a ∷ˢ os) n
             ≡ just (conf (blockᴵ (trω lam)) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ a ∷ˢ []ˢ) n)
  icallω-F {k = k} {r} {es = es} {a} {os} {n} eq = cong (λ z → icallωF z k r es a os n) eq

  ccopy-F : ∀ {Z Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U Z} {lam : Lam kd g X A B}
              {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
          → see es ≡ mfn i lam x
          → stepF (ccopy ⨾ k) r (es ∥ mone ∷ˢ os) n
            ≡ just (conf (blockᴵ (ktrc X (Fn kd g A B))) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n)
  ccopy-F {k = k} {r} {es = es} {os} {n} eq = cong (λ z → ccopyF z k r es os n) eq

  ncopy-F : ∀ {Z Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U Z} {i} {p : MV (Coalg F S ⊗t S)}
              {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
          → see es ≡ mnu i p
          → stepF (ncopy ⨾ k) r (es ∥ mone ∷ˢ os) n
            ≡ just (conf (blockᴵ (ktrc (Coalg F S ⊗t S) (Nu F))) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n)
  ncopy-F {k = k} {r} {es = es} {os} {n} eq = cong (λ z → ccopyF z k r es os n) eq

  open1-F : ∀ {Z Es g X A B S U} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) U} {r : Ret U Z} {es i} {lam : Lam once g X A B} {x a os n}
          → stepF (open1 ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n ≡ just (conf k r (es ∥ mpair x a ∷ˢ os) n)
  open1-F {X = X} {k = k} {r} {es} {x = x} {a} {os} {n} =
    cong (Data.Maybe.map (λ x′ → conf k r (es ∥ mpair x′ a ∷ˢ os) n)) (cast-refl X x)

  nopen-F : ∀ {Z Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U Z} {es i} {p : MV (Coalg F S ⊗t S)} {os n}
          → stepF (nopen ⨾ k) r (es ∥ mnu i p ∷ˢ os) n ≡ just (conf k r (es ∥ p ∷ˢ os) n)
  nopen-F {F = F} {S} {k = k} {r} {es} {p = p} {os} {n} =
    cong (Data.Maybe.map (λ p′ → conf k r (es ∥ p′ ∷ˢ os) n)) (cast-refl (Coalg F S ⊗t S) p)

  fopen-F : ∀ {Z Es kd g X A B S U} {k : Codeᴵ (Es ∣ X ∷ S) U} {r : Ret U Z} {es i} {lam : Lam kd g X A B} {x : MV X} {os n}
          → stepF (fopen ⨾ k) r (es ∥ mfn i lam x ∷ˢ os) n ≡ just (conf k r (es ∥ x ∷ˢ os) n)
  fopen-F {X = X} {k = k} {r} {es} {x = x} {os} {n} =
    cong (Data.Maybe.map (λ x′ → conf k r (es ∥ x′ ∷ˢ os) n)) (cast-refl X x)

  fopenν-F : ∀ {Z Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U Z} {es i} {p : MV (Coalg F S ⊗t S)} {os n}
           → stepF (fopen ⨾ k) r (es ∥ mnu i p ∷ˢ os) n ≡ just (conf k r (es ∥ p ∷ˢ os) n)
  fopenν-F {F = F} {S} {k = k} {r} {es} {p = p} {os} {n} =
    cong (Data.Maybe.map (λ p′ → conf k r (es ∥ p′ ∷ˢ os) n)) (cast-refl (Coalg F S ⊗t S) p)

  reclose-F : ∀ {Z Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U Z}
                {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os n}
            → see es ≡ mfn i lam x
            → stepF (reclose ⨾ k) r (es ∥ x′ ∷ˢ os) n ≡ just (conf k r (es ∥ mfn (szc X , n) lam x′ ∷ˢ os) (suc n))
  reclose-F {X = X} {k = k} {r} {lam} {es = es} {x′} {os} {n} eq =
    trans (cong (λ z → Data.Maybe.map (λ c → conf k r (es ∥ c ∷ˢ os) (suc n)) (recloseF z x′ n)) eq)
          (cong (λ z → Data.Maybe.map (λ c → conf k r (es ∥ c ∷ˢ os) (suc n)) (Data.Maybe.map (mfn (szc X , n) lam) z))
                (cast-refl X x′))

  recloseν-F : ∀ {Z Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U Z} {i} {p : MV (Coalg F S ⊗t S)}
                 {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os n}
             → see es ≡ mnu i p
             → stepF (reclose ⨾ k) r (es ∥ p′ ∷ˢ os) n ≡ just (conf k r (es ∥ mnu (szν F S , n) p′ ∷ˢ os) (suc n))
  recloseν-F {F = F} {S} {k = k} {r} {es = es} {p′} {os} {n} eq =
    trans (cong (λ z → Data.Maybe.map (λ c → conf k r (es ∥ c ∷ˢ os) (suc n)) (recloseF z p′ n)) eq)
          (cong (λ z → Data.Maybe.map (λ c → conf k r (es ∥ c ∷ˢ os) (suc n)) (Data.Maybe.map (mnu (szν F S , n)) z))
                (cast-refl (Coalg F S ⊗t S) p′))

  opend-F : ∀ {Γ} {ds : Defs Γ} {Z Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U Z} {es}
              {x : MV ⌜ sdom s ⌝} {os n t}
          → PrimI {Γ = Γ} (lop s {E = One}) × OpOK {Γ = Γ} (lop s) x → OpPath (opF s (toF (sdom s) (er x))) t (inj₂ halted)
          → stepF (prim ds (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n ≡ just (conf halted r (es ∥ os) n)
  opend-F (pg , nc) q = opStep-H nc q

-- ★ EVERY IMAGE STEP IS THE FUNCTION'S (where its prim is an image prim)
step-F : ∀ {Z sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U Z} {m n t} {c′ : Codeᴵ sh′ U′} {r′ m′ n′}
       → PrimOK c m → StepI c r m n t c′ r′ m′ n′ → stepF c r m n ≡ just (conf c′ r′ m′ n′)
step-F p (i-shuffle s)   = shuffle-F s
step-F p (i-xchg xg)     = refl
step-F p (i-prim rn)     = prim-step-F p rn
step-F p (i-opend {ds = ds} {x = x} q) = opend-F {ds = ds} {x = x} p q
step-F p i-case₁         = refl
step-F p i-case₂         = refl
step-F p (i-ecase₁ eq)   = ecase₁-F eq
step-F p (i-ecase₂ eq)   = ecase₂-F eq
step-F p i-call          = refl
step-F p i-ret           = refl
step-F p i-reti          = refl
step-F p i-loop          = refl
step-F p i-icall         = refl
step-F p i-oncify        = refl
step-F p (i-icallω eq)   = icallω-F eq
step-F p i-iobs          = refl
step-F p (i-ccopy eq)    = ccopy-F eq
step-F p (i-ncopy eq)    = ncopy-F eq
step-F p (i-lcopy pk)    = refl
step-F p i-cfree         = refl
step-F p i-nfree         = refl
step-F p (i-open1 {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n}) =
  open1-F {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n}
step-F p (i-nopen {k = k} {r = r} {es = es} {i = i} {p = q} {os = os} {n = n}) =
  nopen-F {k = k} {r = r} {es = es} {i = i} {p = q} {os = os} {n = n}
step-F p (i-reclose {k = k} {r = r} {lam = lam} {es = es} {x′ = x′} {os = os} {n = n} eq) =
  reclose-F {k = k} {r = r} {lam = lam} {es = es} {x′ = x′} {os = os} {n = n} eq
step-F p (i-recloseν {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} eq) =
  recloseν-F {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} eq
step-F p (i-fopen {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n}) =
  fopen-F {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n}
step-F p (i-fopenν {k = k} {r = r} {es = es} {i = i} {p = q} {os = os} {n = n}) =
  fopenν-F {k = k} {r = r} {es = es} {i = i} {p = q} {os = os} {n = n}

-- ★ THE IMAGE STEP IS DETERMINED
step-det : ∀ {Z sh U sh₁ U₁ sh₂ U₂} {c : Codeᴵ sh U} {r : Ret U Z} {m n t₁ t₂}
             {c₁ : Codeᴵ sh₁ U₁} {r₁ m₁ n₁} {c₂ : Codeᴵ sh₂ U₂} {r₂ m₂ n₂}
         → PrimOK c m → StepI c r m n t₁ c₁ r₁ m₁ n₁ → StepI c r m n t₂ c₂ r₂ m₂ n₂ → conf c₁ r₁ m₁ n₁ ≡ conf c₂ r₂ m₂ n₂
step-det p s₁ s₂ = just-inj (trans (sym (step-F p s₁)) (step-F p s₂))
  where
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

------------------------------------------------------------------------
-- 4. A SigOp's step that shows the world nothing calls nothing
------------------------------------------------------------------------

-- ★ a contract path giving a value with no event to show: the tree calls nothing
path-nc : ∀ {X} {tr : T X} {t y} → OpPath tr t (inj₁ y) → ios t ≡ [] → NotCall tr
path-nc p-ret      e = tt
path-nc (p-call p) ()

-- ★ so a prim's run giving a value with nothing to show: its SigOp, if one, calls nothing at its input
run-opOK : ∀ {Γ} {ds : Defs Γ} {A B} {g : LTm Γ A B} {v n w n′ t} → PrimI g → Run ds g mone v n (gives w n′) t → ios t ≡ []
         → OpOK g v
run-opOK (pi-g pg-ρ)     r e = tt
run-opOK (pi-g pg-ρ⁻)    r e = tt
run-opOK (pi-g pg-λ)     r e = tt
run-opOK (pi-g pg-λ⁻)    r e = tt
run-opOK (pi-g pg-α)     r e = tt
run-opOK (pi-g pg-α⁻)    r e = tt
run-opOK (pi-g pg-swap)  r e = tt
run-opOK (pi-g pg-inl)   r e = tt
run-opOK (pi-g pg-inr)   r e = tt
run-opOK (pi-g pg-dist)  r e = tt
run-opOK (pi-g pg-In)    r e = tt
run-opOK (pi-g pg-Outμ)  r e = tt
run-opOK (pi-g pg-drop)  r e = tt
run-opOK (pi-g pg-clo)   r e = tt
run-opOK (pi-g pg-const) r e = tt
run-opOK (pi-g pg-lam)   r e = tt
run-opOK (pi-g pg-lamω)  r e = tt
run-opOK (pi-g pg-lamωᶜ) r e = tt
run-opOK (pi-g pg-unf)   r e = tt
run-opOK pi-bsw          r e = tt
run-opOK {Γ = Γ} {ds = ds} {g = lop s} {v = x} {n = n} (pi-g pg-op) r e = go r e
  where
    -- a run of a SigOp giving a value: its path, temporaries woven in
    go : ∀ {w n′ t} → Run ds (lop s) mone x n (gives w n′) t → ios t ≡ [] → OpOK {Γ = Γ} (lop s) x
    go (r-op q) e         = path-nc q e
    go (r-tmp r w′ q) e   = go r (trans (sym (ios-weave w′)) e)
    go (r-view () _) e
    go (r-call () _) e

------------------------------------------------------------------------
-- 5. ★ A step that does not halt shows the world nothing (D680)
------------------------------------------------------------------------

private
  -- a value-giving path of a tree that calls nothing: no event
  path-ios : ∀ {X} {tr : T X} {t y} → NotCall tr → OpPath tr t (inj₁ y) → ios t ≡ []
  path-ios nc p-ret      = refl
  path-ios () (p-call _)

-- a generator's run giving a value, its SigOp (if one) calling nothing at its input: no event
primG-ios : ∀ {Γ} {ds : Defs Γ} {A B} {g : LTm Γ A B} {v n w n′ t} → PrimG g → OpOK g v → Run ds g mone v n (gives w n′) t
          → ios t ≡ []
primG-ios p ok (r-move m)     = refl
primG-ios p ok (r-leaf l)     = leaf-ios l
primG-ios p ok (r-op q)       = path-ios ok q
primG-ios p ok (r-tmp r w q)  = trans (ios-weave w) (primG-ios p ok r)
primG-ios p ok (r-view v _)   = ⊥-elim (noView p v)
primG-ios p ok (r-call c _)   = ⊥-elim (noCall p c)
primG-ios () ok (r-∘ _ _)
primG-ios () ok (r-⊗ _ _)
primG-ios () ok (r-cata _ _ _)
primG-ios () ok (r-cata-reuse _ _)
primG-ios () ok (r-lend _)
primG-ios () ok (r-iter _ _)

-- the braiding of `Bool`: a view, then an injection
bsw-ios : ∀ {Γ} {ds : Defs Γ} {v : MV (One ⊕t One)} {n w n′ t} → Run ds (bswap {Γ} {One}) mone v n (gives w n′) t → ios t ≡ []
bsw-ios (r-tmp r w q)       = trans (ios-weave w) (bsw-ios r)
bsw-ios (r-view vw-case₁ r) = primG-ios pg-inr tt r
bsw-ios (r-view vw-case₂ r) = primG-ios pg-inl tt r
bsw-ios (r-move ())
bsw-ios (r-leaf ())
bsw-ios (r-call () _)

-- ★ an image prim's run giving a value, its SigOp (if one) calling nothing at its input: no event
prim-ios : ∀ {Γ} {ds : Defs Γ} {A B} {g : LTm Γ A B} {v n w n′ t} → PrimI g → OpOK g v → Run ds g mone v n (gives w n′) t
         → ios t ≡ []
prim-ios (pi-g p) ok r = primG-ios p ok r
prim-ios pi-bsw   ok r = bsw-ios r

-- ★ under `PrimOK`, a step that does not halt shows the world nothing
step-ios : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
         → PrimOK c m → StepI c r m n t c′ r′ m′ n′ → (c′ ≡ halted → ⊥) → ios t ≡ []
step-ios ok (i-shuffle s) nh                    = shuffle-quiet s
step-ios (pg , oo) (i-prim r) nh                = prim-ios pg oo r
step-ios ok (i-opend q) nh                      = ⊥-elim (nh refl)
step-ios ok (i-lcopy {es = es} {n = n} q) nh    = ios-copy (see es) n
step-ios ok (i-xchg _) nh                       = refl
step-ios ok i-case₁ nh                          = refl
step-ios ok i-case₂ nh                          = refl
step-ios ok (i-ecase₁ _) nh                     = refl
step-ios ok (i-ecase₂ _) nh                     = refl
step-ios ok i-call nh                           = refl
step-ios ok i-ret nh                            = refl
step-ios ok i-reti nh                           = refl
step-ios ok i-loop nh                           = refl
step-ios ok i-icall nh                          = refl
step-ios ok i-oncify nh                         = refl
step-ios ok (i-icallω _) nh                     = refl
step-ios ok i-iobs nh                           = refl
step-ios ok (i-ccopy _) nh                      = refl
step-ios ok (i-ncopy _) nh                      = refl
step-ios ok i-cfree nh                          = refl
step-ios ok i-nfree nh                          = refl
step-ios ok i-open1 nh                          = refl
step-ios ok i-nopen nh                          = refl
step-ios ok (i-reclose _) nh                    = refl
step-ios ok (i-recloseν _) nh                   = refl
step-ios ok i-fopen nh                          = refl
step-ios ok i-fopenν nh                         = refl
