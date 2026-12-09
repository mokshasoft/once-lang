-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LinearCF — plan 0.157 S2 step 3 (D6, D500): ★ a program the
-- linearity checker passes is bridged to a core term that copies nothing.
--
--   linear-cf : Linear.sites lc e ≡ [] → CopyFree.CF lc (FromExpr.Lq rs e)
--
-- No warning ⇔ `Linear₀` (`Linearity.Linear.linear?`) ⇒ the bridge names no `dup` or
-- `bcopy` of cells and no closure owning cells at a lent-called type. By
-- induction beside `Lq`, clause for clause; each place the bridge may copy is
-- a site of the checker:
--   * the split: a `dup` exactly where both shares hold a variable (`sharedIx`);
--   * a read copies out only at a type without cells (`keepRd`'s `flatRd`);
--   * a fork's projections: `splitP` copies exactly where `ov` says;
--   * a closure owning its environment: the checker's `cloSite`, `heldSite`, `mapSite`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.LinearCF (fmt : TargetNum) where

open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_; T)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Once.LinCore.Core.LentFold.Layer fmt using (shapeL)
open import Relation.Nullary using (yes; no; Dec)
import Data.Fin

import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty; _⇒[_]_)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_; _+ᵘ_; _*ᵘ_; zeroUsage; _⊑ᵘ_; _⊑∷_; singleUse)
open import Once.Spec.Sub using (_<:_)
open import Once.Context using (_⊔ᵘ_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block)
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (dropl)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; ⟪⌊⌋⟫-flat; grade)
open import Once.IRTy using (⌊_⌋; ⌊wk₀⌋)
import Once.IRTy as I
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
open import Once.Arith.SigOp.Builders using (numInfo; i2f-info; value-info; arrow-info)
open import Once.Spec.Theory using (Has; Sym)
import Once.Spec.Theory as Th
open import Once.Surface.CoerceIR using (VoidFree; voidFree?; erase-eq)
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.Spec.Sub using (sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Context using (⊑ᵘ-refl)
open import Once.Surface.Map
open import Once.Surface.Syntax

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Bridge.Expr.Translate fmt
open import Once.LinCore.Bridge.Expr.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; rt; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B; PUse; []; _∷_; zeroP; _+ᵖ_; ⊑none; ⊑just; _⊑ᵖ_;
         ⊑ᵖ-+ˡ; ⊑ᵖ-+ʳ; ⊑ᵖ-trans; ⊑ᵖ-hdw; hdP; tlP; PC; here; inL; inR; plug; pathAt; agree-hd0)
open import Once.LinCore.Linearity.Linear fmt
open import Once.LinCore.Linearity.CopyFree fmt
open import Once.LinCore.Bridge.Expr.Routing fmt using (cpC; cf-rt; cf-mv)

------------------------------------------------------------------------
-- 1. Empty site lists.
------------------------------------------------------------------------

++-[] : ∀ {X : Set} (xs : List X) {ys : List X} → xs ++ ys ≡ [] → xs ≡ [] × ys ≡ []
++-[] []      e = refl , e
++-[] (_ ∷ _) ()

map-[] : ∀ (xs : List ℕ) → map suc xs ≡ [] → xs ≡ []
map-[] []      _ = refl
map-[] (_ ∷ _) ()

site-[] : ∀ k (vs : List ℕ) → site k vs ≡ [] → vs ≡ []
site-[] k []      _ = refl
site-[] k (_ ∷ _) ()

ifNil : ∀ (b : Bool) {xs : List ℕ} → (if b then 0 ∷ [] else []) ++ xs ≡ [] → T (not b) × xs ≡ []
ifNil true  ()
ifNil false e = tt , e

ifSite : ∀ (b : Bool) {k} {xs} → (if b then site k xs else []) ≡ [] → T (not b) ⊎ xs ≡ []
ifSite true  {k} {xs} e = inj₂ (site-[] k xs e)
ifSite false          e = inj₁ tt

ifHeld : ∀ (b : Bool) {x : Site} → (if b then x ∷ [] else []) ≡ [] → T (not b)
ifHeld true  ()
ifHeld false e = tt

------------------------------------------------------------------------
-- 2. Types without cells.
------------------------------------------------------------------------

flatC : ∀ {m} (A : Ty m) → T (flat? A) → NC (ty A)
flatC ST.Unit       _ = tt
flatC ST.Void       _ = tt
flatC ST.Int        _ = tt
flatC ST.Float      _ = tt
flatC (A ST.* B)    f = nc-∨ (flatC A (proj₁ (T-∧ f))) (flatC B (proj₂ (T-∧ f)))
flatC (A ST.+ B)    f = nc-∨ (flatC A (proj₁ (T-∧ f))) (flatC B (proj₂ (T-∧ f)))
flatC (A ⇒[ k ] B)  ()
flatC (ST.μ F)      ()
flatC (ST.ν F φ)    ()
flatC (ST.var i)    ()

-- the parts a use reaches have no cells (the checker's `capIxP`)
capP : ∀ {m n} {Γ : Ctx m n} (P : PUse Γ) → capIxP P ≡ [] → NC (Co⁺ Γ P)
capP []            _ = tt
capP (nothing ∷ P) e = capP P (map-[] _ e)
capP (just u ∷ P)  e =
  nc-∨ (capP P (map-[] _ (proj₂ (ifNil (not (flat? (rt u))) e)))) (flatC (rt u) (notnot (proj₁ (ifNil (not (flat? (rt u))) e))))

nc-zeroP : ∀ {m n} (Γ : Ctx m n) → NC (Co⁺ Γ zeroP)
nc-zeroP SC.∅          = tt
nc-zeroP (Γ SC.▸ A) = nc-zeroP Γ



------------------------------------------------------------------------
-- 3. The context's plumbing copies nothing; the split only where shared.
------------------------------------------------------------------------

-- ★ D521: the checker's split sites empty ⇒ the split's own word copies no cells
-- (`Linearity.Linear.sharedIxP` reads `ovl?`, which is the split word's `cpC` slot by slot)
split-nc : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → sharedIxP P Q ≡ [] → T (not (cpC (splitR Γ P Q)))
split-nc SC.∅          []            []            _ = tt
split-nc (Γ SC.▸ A) (nothing ∷ P) (nothing ∷ Q) e = split-nc Γ P Q (map-[] _ e)
split-nc (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q)  e = nc-∨ {cpC (splitR Γ P Q)} {false} (split-nc Γ P Q (map-[] _ e)) tt
split-nc (Γ SC.▸ A) (just u ∷ P)  (nothing ∷ Q) e = nc-∨ {cpC (splitR Γ P Q)} {false} (split-nc Γ P Q (map-[] _ e)) tt
split-nc (Γ SC.▸ A) (just u ∷ P)  (just v ∷ Q)  e =
  nc-∨ {cpC (splitR Γ P Q)} {cpC (spSR u v)} (split-nc Γ P Q (map-[] _ (proj₂ (ifNil (ovl? u v) e)))) (proj₁ (ifNil (ovl? u v) e))

module _ (lc : LTy → Bool) {L : Cx} where


  cf-cast : ∀ {E A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) {t : Tm L E A B} → CF lc t → CF lc (cast p q t)
  cf-cast refl refl c = c

------------------------------------------------------------------------
-- 4. The leaves: SigOps, references, numbers, conversions, structure maps.
------------------------------------------------------------------------

  cf-opL : ∀ {E A B} (si : SigOpInfo A B) → CF lc (opL {L} {E} si)
  cf-opL si = cf-cast (sym (⟪⌊⌋⟫-flat (SigOpInfo.baseA si))) (sym (⟪⌊⌋⟫-flat (SigOpInfo.conB si))) tt

  cf-numL : ∀ {E m A U k} (h : Has A U) (o : Sym U k) → CF lc (numL {L} {E} {m} {A} {U} {k} h o)
  cf-numL {E = E} {A = Th.int}   {k = Th.unary}   h o = cf-opL {E = E} (numInfo h o)
  cf-numL {E = E} {A = Th.int}   {k = Th.binary}  h o = cf-opL {E = E} (numInfo h o)
  cf-numL {E = E} {A = Th.int}   {k = Th.compare} h o = cf-opL {E = E} (numInfo h o)
  cf-numL {E = E} {A = Th.float} {k = Th.unary}   h o = cf-opL {E = E} (numInfo h o)
  cf-numL {E = E} {A = Th.float} {k = Th.binary}  h o = cf-opL {E = E} (numInfo h o)
  cf-numL {E = E} {A = Th.float} {k = Th.compare} h o = cf-opL {E = E} (numInfo h o)

  -- a conversion re-wraps closures as closures that READ them (`wrap`, D497): no copy
  cf-coeL : ∀ {m} {A B : Ty m} (p : A <: B) → CF lc (coeL {L} p)
  cf-coeL sub-void   = tt
  cf-coeL sub-unit   = tt
  cf-coeL sub-int    = tt
  cf-coeL sub-float  = tt
  cf-coeL (sub-arr {q = G.Zero} a b r) = cf-coeL b , tt
  cf-coeL (sub-arr {q = G.One}  a b r) = cf-coeL b , (tt , cf-coeL a)
  cf-coeL (sub-arr {q = G.Many} a b r) = cf-coeL b , (tt , cf-coeL a)
  cf-coeL (sub-* a b) = cf-coeL a , cf-coeL b
  cf-coeL (sub-+ a b) = (tt , cf-coeL a) , (tt , cf-coeL b)
  cf-coeL sub-μ      = tt
  cf-coeL (sub-ν _)  = tt
  cf-coeL sub-var    = tt

  cf-coeR : ∀ {m Z} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {t : LTm L Z (ty A)} → CF lc t → CF lc (coeR p d t)
  cf-coeR p (yes vf) c = cf-cast refl (cong ⟪_⟫ (erase-eq p vf)) c
  cf-coeR p (no _)   c = cf-coeL p , c

  cf-coeRd : ∀ {m X} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {t : Tm L X One (ty A)} → CF lc t → CF lc (coeRd p d t)
  cf-coeRd p (yes vf) c = cf-cast refl (cong ⟪_⟫ (erase-eq p vf)) c
  cf-coeRd p (no _)   c = cf-coeL p , c

  -- a SigOp's closure holds nothing (`One`)
  cf-sigL : (A : ST.Type) (name : CanonicalName) (c : IsConcrete A) → CF lc (sigL {L} A name c)
  cf-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.pureᶠ) ] Cod) name (con-fun bDom cCod) =
    (cf-opL (value-info name ST.b-Unit cCod) , _) , inj₂ tt
  cf-sigL (Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod) name (con-fun bDom cCod) =
    (cf-opL (arrow-info (G.mk-kind G.Zero G.eff) name ST.b-Unit cCod) , _) , inj₂ tt
  cf-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.actᶠ) ] Cod) name (con-fun bDom cCod) =
    (cf-opL (arrow-info (G.mk-kind G.Zero G.act) name ST.b-Unit cCod) , _) , inj₂ tt
  cf-sigL (Dom ⇒[ G.mk-kind G.One π ] Cod) name (con-fun bDom cCod) =
    (cf-opL (arrow-info (G.mk-kind G.One π) name bDom cCod) , _) , inj₂ tt
  cf-sigL (Dom ⇒[ G.mk-kind G.Many π ] Cod) name (con-fun bDom cCod) =
    (cf-opL (arrow-info (G.mk-kind G.Many π) name bDom cCod) , _) , inj₂ tt
  cf-sigL _ name (con-base (ST.b-var {i = ()} _))
  cf-sigL _ name (con-base ib@ST.b-Unit)      = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt
  cf-sigL _ name (con-base ib@ST.b-Void)      = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt
  cf-sigL _ name (con-base ib@ST.b-Int)       = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt
  cf-sigL _ name (con-base ib@ST.b-Float)     = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt
  cf-sigL _ name (con-base ib@(ST.b-* a b))   = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt
  cf-sigL _ name (con-base ib@(ST.b-+ a b))   = cf-opL {E = One} (value-info name ST.b-Unit ib) , tt

  -- ★ D522: a direct call moved along a coercion's equation copies what the call copies
  cf-fnCast : ∀ {g g′ X X′ Y Y′} (e : Fn many g X Y ≡ Fn many g′ X′ Y′) {t : LTm L X Y} → CF lc t → CF lc (fnCast e t)
  cf-fnCast refl c = c

  cf-callM : ∀ {g A B} (r : Maybe (Data.Product.Σ ℕ λ l → L ∋[ l ] sg once g One A B)) → CF lc (callM r)
  cf-callM (just (l , p)) = _
  cf-callM nothing        = _

  -- a reference's closure holds nothing (`One`)
  cf-refL : (rs : Rs L) → ∀ {m} (U : Ty m) (f : CanonicalName) → CF lc (refL rs U f)
  cf-refL rs (A ⇒[ G.mk-kind G.Zero π ] B) f = (cf-callM (rs f I.Unit ⌊ B ⌋ (grade π)) , _) , inj₂ tt
  cf-refL rs (A ⇒[ G.mk-kind G.One π ] B) f  = (cf-callM (rs f ⌊ A ⌋ ⌊ B ⌋ (grade π)) , _) , inj₂ tt
  cf-refL rs (A ⇒[ G.mk-kind G.Many π ] B) f = (cf-callM (rs f ⌊ A ⌋ ⌊ B ⌋ (grade π)) , _) , inj₂ tt
  cf-refL rs U@ST.Unit      f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@ST.Void      f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@(_ ST.* _)   f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@(_ ST.+ _)   f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@(ST.μ _)     f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@(ST.ν _ _)   f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@ST.Int       f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@ST.Float     f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt
  cf-refL rs U@(ST.var _)   f = cf-callM (rs f I.Unit ⌊ U ⌋ act) , tt

  -- a structure map: its suspended closures are the checker's `mapSite`
  cf-mapT : ∀ {m} {A B : Ty m} (mp : Map A B) → mapSite lc mp ≡ [] → CF lc (mapT {L} mp)
  cf-mapT mp-id         _ = tt
  cf-mapT mp-fst        _ = _
  cf-mapT mp-snd        _ = _
  cf-mapT mp-terminal   _ = tt
  cf-mapT mp-inl        _ = tt
  cf-mapT mp-inr        _ = tt
  cf-mapT mp-initial    _ = tt
  cf-mapT (mp-apply A B (G.fin G.pureᶠ)) _ = tt
  cf-mapT (mp-apply A B (G.fin G.actᶠ))  s = _ , inj₁ (ifHeld _ s)
  cf-mapT (mp-apply A B G.eff)          s = _ , inj₁ (ifHeld _ s)
  cf-mapT (mp-In F w)                   _ = cf-cast (sym (layerEq F w (ST.μ F))) refl tt
  cf-mapT (mp-Out F G.pureᶠ w)          _ = cf-cast refl (sym (layerEq F w (ST.ν F G.pureᶠ))) tt
  cf-mapT (mp-Out F G.actᶠ w)           s = (cf-cast refl (sym (layerEq F w (ST.ν F G.actᶠ))) tt , tt) , inj₁ (ifHeld _ s)
  cf-mapT mp-toFloat                    _ = cf-opL {E = One} i2f-info

------------------------------------------------------------------------
-- 5. Reads: they copy out only at types without cells.
------------------------------------------------------------------------


  -- navigating to a part, lent: no copy
  cf-navC : ∀ {m} {A B : Ty m} {X C : LTy} (pc : PC A B) {u : LU A} (s : plug pc ⊑ₗ u) {t : Tm L (ty B) X C}
          → CF lc t → CF lc (navC {L} pc s t)
  cf-navC here     ⊑w      c = c
  cf-navC (inL pc) ⊑w      c = cf-navC pc ⊑w c
  cf-navC (inL pc) (⊑L s)  c = cf-navC pc s c
  cf-navC (inL pc) (⊑LB s) c = cf-navC pc s c
  cf-navC (inR pc) ⊑w      c = cf-navC pc ⊑w c
  cf-navC (inR pc) (⊑R s)  c = cf-navC pc s c
  cf-navC (inR pc) (⊑RB s) c = cf-navC pc s c

  cf-lvNav : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} {X C : LTy} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
             (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) {t : Tm L (ty B) X C} → CF lc t → CF lc (lvNav {L} {Γ = Γ} i pc s t)
  cf-lvNav {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            c = cf-navC pc r c
  cf-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) c = cf-lvNav {Γ = Γ} i pc s c
  cf-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  c = cf-lvNav {Γ = Γ} i pc s c

  cf-Rp : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {X C : LTy} {e : Expr Γ Ψ A} (d : Pth e)
          (s : pathPU d ⊑ᵖ Φ) {t : Tm L (ty A) X C} → CF lc t → CF lc (Rp {L} {Γ = Γ} d s t)
  cf-Rp {Γ = Γ} d s c = cf-lvNav {Γ = Γ} (pvar d) (pcOf d) s c


  -- what the bridge reads in place is read at types without cells (`keepRd`)
  OnJust : ∀ {X : Set} → (X → Set) → Maybe X → Set
  OnJust P (just x) = P x
  OnJust P nothing  = ⊤

  Flat : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Set
  Flat d = T (flatRd d)

  kf : ∀ {X : Set} {P : X → Set} (b c : Bool) (x : X) → (T b → P x) → OnJust P (if b ∧ c then just x else nothing)
  kf true  true  x h = h tt
  kf true  false x h = tt
  kf false c     x h = tt

  keep-flat : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (c : Bool) (md : Maybe (Rd e))
            → OnJust Flat (keepRd c md)
  keep-flat c nothing  = tt
  keep-flat c (just d) = kf (flatRd d) (not (appRd d) ∨ c) d (λ t → t)

  ifOn : ∀ {X : Set} {P : X → Set} (b : Bool) {md : Maybe X} → OnJust P md → OnJust P (if b then md else nothing)
  ifOn true  h = h
  ifOn false h = tt

  rdw-flat : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → OnJust Flat (rdw? e)
  rdw-flat e = keep-flat false (rd? e)

  rdx-flat : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (P Q : PUse Γ) (e : Expr Γ Ψ A) → OnJust Flat (rdx? P Q e)
  rdx-flat P Q e = ifOn (sharedP? P Q) (keep-flat true (rd? e))

  rdl-flat : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {q′} (P : PUse Γ) (e : Expr (Γ SC.▸ A) (q′ ∷ Ψ) B)
           → OnJust Flat (rdl? P e)
  rdl-flat P e = ifOn (capCellsP? P) (keep-flat true (rd? e))

  -- ★ D522 (A1): the read a pair takes is flat
  PFlat : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} → Maybe (PairRd a b) → Set
  PFlat (just (pr-fst d))   = Flat d
  PFlat (just (pr-snd d p)) = Flat d
  PFlat nothing             = ⊤

  pfMap : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} (d : Rd b) (mp : Maybe (PRd d))
        → Flat d → PFlat {a = a} (Data.Maybe.map (pr-snd d) mp)
  pfMap d (just p) f = f
  pfMap d nothing  f = tt

  pfSnd : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} (md : Maybe (Rd b))
        → OnJust Flat md → PFlat {a = a} (prSnd md)
  pfSnd (just d) f = pfMap d (prd? d) f
  pfSnd nothing  f = tt

  pfFst : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} (b : Expr Γ Ψ₂ B) (md : Maybe (Rd a))
        → OnJust Flat md → PFlat (prFst b md)
  pfFst b (just d) f = f
  pfFst b nothing  f = pfSnd (rdw? b) (rdw-flat b)

  pair-flat : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) → PFlat (pairRd? a b)
  pair-flat a b = pfFst b (rdw? a) (rdw-flat a)


------------------------------------------------------------------------
-- 6. The closures and the fork's projections.
------------------------------------------------------------------------

  -- a closure owning its captures: at a lent-called type only if they have no cells
  cloC : ∀ {m n} {Γ : Ctx m n} (P : PUse Γ) (q : G.Quantity) (U : LTy)
       → cloSite lc P q false U ≡ [] → T (not (lc U)) ⊎ NC (Co⁺ Γ P)
  cloC P q U s = Data.Sum.map (λ t → t) (capP P) (ifSite (lc U) s)

  cf-lamOr : (rs : Rs L) → ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {A B : Ty m} {R : Set} (q : G.Quantity) (π : G.Purity)
             (b : LTm L (Co⁺ Γ P ⊗t ty A) (ty B)) (β : Blk b) (md : Maybe R)
             (rt : R → Tm L (Co⁺ Γ P ⊗t ty A) One (ty B)) (kt : ∀ d → Blk (rt d))
           → OnJust (λ d → CF lc (rt d)) md → CF lc b
           → cloSite lc P q (isJust md) (Fn many (grade π) (ty A) (ty B)) ≡ []
           → CF lc (lamOr rs π b β md rt kt)
  cf-lamOr rs {P = P} q π b β nothing  rt kt _  cb s = cb , cloC P q _ s
  cf-lamOr rs         q π b β (just d) rt kt cr cb s = _ , (cr , tt)

  cf-splitP : ∀ {E m} {A Af Ag : Ty m} {pf : Map A Af} {pg : Map A Ag} (p : IsPj pf) (q : IsPj pg)
            → T (not (ov p q)) → CF lc (splitP {L} {E = E} p q)
  cf-splitP (pj-id {A = A})  pj-id            t = flatC A (notnot t)
  cf-splitP pj-id            (pj-fst {A = X}) t = flatC X (notnot t) , tt
  cf-splitP pj-id            (pj-snd {B = Y}) t = flatC Y (notnot t) , tt
  cf-splitP (pj-fst {A = X}) pj-id            t = tt , (flatC X (notnot t) , tt)
  cf-splitP (pj-snd {B = Y}) pj-id            t = tt , (flatC Y (notnot t) , tt)
  cf-splitP (pj-fst {A = X}) pj-fst           t = flatC X (notnot t) , _
  cf-splitP (pj-snd {B = Y}) pj-snd           t = flatC Y (notnot t) , _
  cf-splitP pj-fst           pj-snd           t = tt
  cf-splitP pj-snd           pj-fst           t = tt

------------------------------------------------------------------------
-- 7. ★★ THE LEMMA, clause for clause the bridge.
------------------------------------------------------------------------

  module _ (rs : Rs L) where

    cf-bind0 : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) (h : hdP P ≡ nothing) → CF lc (bind0 rs {Γ = Γ} P h)
    cf-bind0 (nothing ∷ P) refl = tt

    cf-atEmpty : ∀ {m B} (P : PUse {m} SC.∅) {t : LTm L _ B} → CF lc t → CF lc (atEmpty rs P t)
    cf-atEmpty [] c = c

    cf-Lq : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → sites lc e ≡ [] → CF lc (Lq rs e)

    -- ★ D522 (c): the lent fold copies what its algebra's closure copies
    cf-foldOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)}
                (c : FDC f) → sitesFn lc f (cp? f) ≡ [] → CF lc (foldOf rs c)
    cf-foldOf (fdc (fc {F = F} {A = A} wf alg n)) s =
      tt , ((tt , tt) , (cf-cast (sym (shapeL n (ty A))) refl (cf-cast (layerEq F wf A) refl tt) , (tt , cf-atEmpty (pu alg) (cf-Lq alg s))))
    cf-foldOf (fdc-coe _ _ _ (fc {F = F} {A = A} wf alg n)) s =
      tt , ((tt , tt) , (cf-cast (sym (shapeL n (ty A))) refl (cf-cast (layerEq F wf A) refl tt) , (tt , cf-atEmpty (pu alg) (cf-Lq alg s))))

    -- ★ a read copies what its expression's sites allow (D522 (c): the fold's algebra is built as `Lq` builds it)
    cf-Rt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : Expr Γ Ψ A} (d : Rd e) (q : pu e ⊑ᵖ Φ)
          → T (flatRd d) → sites lc e ≡ [] → CF lc (Rt rs {Γ = Γ} d q)
    cf-Rt {Γ = Γ} {A = A} (rd-path d) q f s = cf-Rp {Γ = Γ} d (pthS {L = L} d q) (flatC A f)
    cf-Rt (rd-int z)      q f s = tt
    cf-Rt (rd-float d)    q f s = tt
    cf-Rt (rd-num h o d)  q f s = cf-numL h o , cf-Rt d q f s
    cf-Rt (rd-coe c d)    q f s = cf-coeRd c (voidFree? c) (cf-Rt d q f s)
    cf-Rt (rd-pair {a = a} {b = b} da db) q f s =
      (cf-Rt da (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q) (proj₁ (T-∧ f)) (proj₁ (++-[] (sites lc a) s))
       , cf-Rt db (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q) (proj₂ (T-∧ f)) (proj₁ (++-[] (sites lc b) (proj₂ (++-[] (sites lc a) s))))) , tt
    cf-Rt {Γ = Γ} (rd-app {f = g} {x = x} p d) q f s =
      cf-Rp {Γ = Γ} p (pthS {L = L} p (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu g) (pu x)) q)) tt
      , cf-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q) f (proj₁ (++-[] (sites lc x) (proj₂ (++-[] (sitesFn lc g (cp? g)) s))))
    cf-Rt {Γ = Γ} (rd-fold {f = g} {x = x} c (fa-path px)) q f s =
      cf-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (cf-foldOf c (proj₁ (++-[] (sitesFn lc g (cp? g)) s)))
    cf-Rt {Γ = Γ} (rd-fold {f = g} {x = x} c (fa-coe k vf h px)) q f s =
      cf-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (cf-foldOf c (proj₁ (++-[] (sitesFn lc g (cp? g)) s)))


    cf-lentS : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} {s : Expr Γ Ψs S} (d : Rd s) → T (flatRd d)
             → sites lc s ≡ [] → CF lc (lentS rs {Γ = Γ} {Φ = Φ} {s = s} d)
    cf-lentS {Γ = Γ} {Φ = Φ} {s = s} d f h = (cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (pu s) Φ)) , tt) , (cf-Rt d (⊑ᵖ-+ˡ (pu s) Φ) f h , tt)

    onRt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : Expr Γ Ψ A} (q : pu e ⊑ᵖ Φ) (md : Maybe (Rd e))
         → OnJust Flat md → sites lc e ≡ [] → OnJust (λ d → CF lc (Rt rs {Γ = Γ} d q)) md
    onRt q nothing  _ h = tt
    onRt q (just d) f h = cf-Rt d q f h


    -- ★ D522: β's body copies what its lambda's closure copies
    cf-atEmpty⊗ : ∀ {m A B} (P : PUse {m} SC.∅) {t : LTm L _ B} → CF lc t → CF lc (atEmpty⊗ rs {A = A} P t)
    cf-atEmpty⊗ [] c = c

    cf-orBody : ∀ {R : Set} {X A B} (π : G.Purity) {b : LTm L (X ⊗t A) B} {β : Blk b} (md : Maybe R)
                {rt : R → Tm L (X ⊗t A) One B} {kt : ∀ d → Blk (rt d)} → CF lc (lamOr rs π b β md rt kt) → CF lc (orBody rs b md rt)
    cf-orBody π nothing  c = proj₁ c
    cf-orBody π (just d) c = tt , ((tt , tt) , c)

    cf-pathRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → CF lc (pathRd rs {Γ = Γ} d)
    cf-pathRd {Γ = Γ} d = cf-mv lc (navR {d = false} (pcOf d)) , cf-mv lc (vatR {d = false} {Γ = Γ} (pvar d) (plug (pcOf d)))

    -- ★ D522: a lambda is not a path, so β's split is the application's own
    blNoPth : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → BL f → pth? f ≡ nothing
    blNoPth (bl-lam p e) = refl

    noPathSplit : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
                → pth? f ≡ nothing → appSite lc f x nothing ≡ [] → splitSiteP "the function and the argument of an application" (pu f) (pu x) ≡ []
    noPathSplit f x e s =
      Relation.Binary.PropositionalEquality.subst (λ m → (if isJust m ∧ isJust (rdx? (pu f) (pu x) x) then [] else splitSiteP "the function and the argument of an application" (pu f) (pu x)) ≡ []) e s

    cf-appS : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) {k}
            → CF lc (Lq rs f) → CF lc (Lq rs x) → splitSiteP k (pu f) (pu x) ≡ [] → CF lc (appS rs {Γ = Γ} f x)
    cf-appS {Γ = Γ} f x cf cx s = tt , ((cf , cx) , cf-rt lc (splitR Γ (pu f) (pu x)) (split-nc Γ (pu f) (pu x) (site-[] _ _ s)))

    cf-scrutA : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Ψs : Usage n} {S : Ty m} (s : Expr Γ Ψs S) (d : Maybe (Rd s)) {k}
              → OnJust Flat d → sites lc s ≡ []
              → (if isJust d then [] else splitSiteP k Φ (pu s)) ≡ [] → CF lc (scrutA rs {Γ = Γ} {Φ = Φ} s d)
    cf-scrutA {Γ = Γ} {Φ} s nothing  _ cs h = (tt , cf-Lq s cs) , cf-rt lc (splitR Γ Φ (pu s)) (split-nc Γ Φ (pu s) (site-[] _ _ h))
    cf-scrutA {Γ = Γ} {Φ} s (just d) f cs h = (cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ Φ (pu s))) , tt) , (cf-Rt d (⊑ᵖ-+ʳ Φ (pu s)) f cs , tt)

    cf-appR : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
              (p : Maybe (Pth f)) (d : Maybe (Rd x)) {k} → OnJust Flat d → CF lc (Lq rs f) → sites lc x ≡ []
            → (if isJust p ∧ isJust d then [] else splitSiteP k (pu f) (pu x)) ≡ [] → CF lc (appR rs {Γ = Γ} f x p d)
    cf-appR {Γ = Γ} f x (just p) (just d) fd cf cx h = tt , ((cf , tt) , cf-scrutA {Γ = Γ} {Φ = pu f} x (just d) {k = "_"} fd cx refl)
    cf-appR {Γ = Γ} f x (just p) nothing  fd cf cx h = cf-appS {Γ = Γ} f x cf (cf-Lq x cx) h
    cf-appR {Γ = Γ} f x nothing  md       fd cf cx h = cf-appS {Γ = Γ} f x cf (cf-Lq x cx) h

    cf-scrutL : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} (s : Expr Γ Ψs S) (d : Maybe (Rd s)) {k}
              → OnJust Flat d → sites lc s ≡ []
              → (if isJust d then [] else splitSiteP k (pu s) Φ) ≡ [] → CF lc (scrutL rs {Γ = Γ} {Φ = Φ} s d)
    cf-scrutL {Γ = Γ} {Φ = Φ} s nothing  _ cs h = (tt , cf-Lq s cs) , (tt , cf-rt lc (splitR Γ (pu s) Φ) (split-nc Γ (pu s) Φ (site-[] _ _ h)))
    cf-scrutL {Γ = Γ} {Φ = Φ} s (just d) f cs h = cf-lentS {Γ = Γ} {Φ = Φ} {s = s} d f cs

    cf-pairL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) (d : Maybe (PairRd a b)) {k}
             → PFlat d → sites lc a ≡ [] → sites lc b ≡ []
             → (if isJust d then [] else splitSiteP k (pu a) (pu b)) ≡ [] → CF lc (pairL rs {Γ = Γ} a b d)
    cf-pairL {Γ = Γ} a b nothing  _ ca cb h = (cf-Lq a ca , cf-Lq b cb) , cf-rt lc (splitR Γ (pu a) (pu b)) (split-nc Γ (pu a) (pu b) (site-[] _ _ h))
    cf-pairL {Γ = Γ} a b (just (pr-fst d)) f ca cb h = (tt , cf-Lq b cb) , (tt , cf-lentS {Γ = Γ} {Φ = pu b} {s = a} d f ca)
    cf-pairL {Γ = Γ} a b (just (pr-snd d p)) f ca cb h = (cf-Lq a ca , tt) , cf-scrutA {Γ = Γ} {Φ = pu a} b (just d) {k = "_"} f cb refl

    cf-forkS : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B C : Ty m} {π}
               (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many π ] B)) (g : Expr Γ Ψ₂ (A ⇒[ G.mk-kind G.Many π ] C))
               (a : Maybe (Arm f)) (b : Maybe (Arm g))
             → T (not (armK a (λ p → armK b (λ q → ov p q))))
             → ∀ {E} → CF lc (splitP {L} {E = E} (ArmD.pj (armOf rs f a)) (ArmD.pj (armOf rs g b)))
    cf-forkS {A = A} f g nothing                     nothing                     t {E} = cf-splitP {E = E} (pj-id {A = A}) (pj-id {A = A}) t
    cf-forkS {A = A} f g nothing                     (just (arm-map (pjl q)))    t {E} = cf-splitP {E = E} (pj-id {A = A}) q t
    cf-forkS {A = A} f g nothing                     (just (arm-comp h (pjl q))) t {E} = cf-splitP {E = E} (pj-id {A = A}) q t
    cf-forkS {A = A} f g (just (arm-map (pjl p)))    nothing                     t {E} = cf-splitP {E = E} p (pj-id {A = A}) t
    cf-forkS {A = A} f g (just (arm-map (pjl p)))    (just (arm-map (pjl q)))    t {E} = cf-splitP {E = E} p q t
    cf-forkS {A = A} f g (just (arm-map (pjl p)))    (just (arm-comp h (pjl q))) t {E} = cf-splitP {E = E} p q t
    cf-forkS {A = A} f g (just (arm-comp h (pjl p))) nothing                     t {E} = cf-splitP {E = E} p (pj-id {A = A}) t
    cf-forkS {A = A} f g (just (arm-comp h (pjl p))) (just (arm-map (pjl q)))    t {E} = cf-splitP {E = E} p q t
    cf-forkS {A = A} f g (just (arm-comp h (pjl p))) (just (arm-comp k (pjl q))) t {E} = cf-splitP {E = E} p q t

    cf-appD : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
              (c : Maybe (CD f)) → sitesFn lc f nothing ≡ [] → sites lc x ≡ [] → appSite lc f x nothing ≡ [] → CF lc (appD rs {Γ = Γ} f x c)
    cf-appβ : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
              (c : Maybe (BL f)) → sitesFn lc f nothing ≡ [] → sites lc x ≡ [] → appSite lc f x nothing ≡ [] → CF lc (appβ rs {Γ = Γ} f x c)
    cf-lamB : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)}
              (l : BL f) → sites lc f ≡ [] → CF lc (lamB rs {Γ = Γ} l)
    cf-appC : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
              (c : Maybe (CL f)) → sitesFn lc f nothing ≡ [] → sites lc x ≡ [] → appSite lc f x nothing ≡ [] → CF lc (appC rs {Γ = Γ} f x c)
    cf-appL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
              (c : Maybe (CP f)) → sitesFn lc f c ≡ [] → sites lc x ≡ [] → appSite lc f x c ≡ [] → CF lc (appL rs {Γ = Γ} f x c)
    cf-armOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many π ] B)) (a : Maybe (Arm f))
             → sites lc f ≡ [] → CF lc (ArmD.env (armOf rs f a)) × CF lc (ArmD.ap (armOf rs f a))

    -- a projection read along its path, or the projection of the whole
    cf-Lfst : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (fst' p)))
            → sites lc p ≡ [] → CF lc (Lfst rs p md)
    cf-Lfst p (just d) s = cf-pathRd d
    cf-Lfst p nothing  s = _ , cf-Lq p s

    cf-Lsnd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (snd' p)))
            → sites lc p ≡ [] → CF lc (Lsnd rs p md)
    cf-Lsnd p (just d) s = cf-pathRd d
    cf-Lsnd p nothing  s = _ , cf-Lq p s

    cf-Lmorph : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) (x : Expr Γ Ψ A) (md : Maybe (Pth (morph-app mp x)))
              → sites lc x ≡ [] → mapSite lc mp ≡ [] → CF lc (Lmorph rs mp x md)
    cf-Lmorph mp x (just d) a b = cf-pathRd d
    cf-Lmorph mp x nothing  a b = cf-mapT mp b , cf-Lq x a

    cf-armOf f nothing s = cf-Lq f s , tt
    cf-armOf _ (just (arm-map (pjl p))) s = tt , tt
    cf-armOf {Γ = Γ} (comp' h g) (just (arm-comp h (pjl p))) s =
      (cf-Lq h (proj₁ (++-[] (sites lc h) s)) , cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (pu h) (pu g)))) , tt

    cf-appL {Γ = Γ} f x nothing sf sx sa = cf-appD {Γ = Γ} f x (cd? f) sf sx sa
    cf-appL {Γ = Γ} (copair' f g) x (just (cp _ _)) sf sx sa =
      ((tt , ((cf-Lq f (proj₁ (++-[] (sites lc f) sf)) , cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (pu f) (pu g)))) , tt))
      , (tt , ((cf-Lq g (proj₂ (++-[] (sites lc f) sf)) , cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (pu f) (pu g)))) , tt)))
      , (tt , cf-scrutA {Γ = Γ} {Φ = pu f +ᵖ pu g} x (rdw? x) (rdw-flat x) sx sa)
    -- ★ D522: a definition called directly copies nothing the split does not
    cf-appC {Γ = Γ} {A = A} {B} f x (just (cl-def name)) sf sx sa =
      cf-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) , (tt , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) sa))))
    cf-appC {Γ = Γ} {A = A} {B} f x (just (cl-poly name _)) sf sx sa =
      cf-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) , (tt , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) sa))))
    cf-appC {Γ = Γ} {A = A} {B} f x (just (cl-coe name {A′} {B′} {π′} p vf _)) sf sx sa =
      cf-fnCast (cong ⟪_⟫ (erase-eq p vf)) (cf-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
      , (tt , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) sa))))
    cf-appC {Γ = Γ} {A = A} {B} f x (just (cl-coeC name {A′} {B′} {π′} p vf _)) sf sx sa =
      cf-fnCast (cong ⟪_⟫ (erase-eq p vf)) (cf-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
      , (tt , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) sa))))
    cf-appC {Γ = Γ} f x nothing sf sx sa = cf-appβ {Γ = Γ} f x (bl? f) sf sx sa

    -- ★ D522: a linked definition's closed lambda, β; a lambda, β
    cf-appD {Γ = Γ} f x (just (cd-β {e = e} l)) sf sx sa =
      cf-atEmpty⊗ (pu e) (cf-lamB l sf) , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) (noPathSplit f x refl sa))))
    cf-appD {Γ = Γ} f x nothing sf sx sa = cf-appC {Γ = Γ} f x (cl? f) sf sx sa

    cf-appβ {Γ = Γ} f x (just l) sf sx sa =
      cf-lamB l sf , ((tt , cf-Lq x sx) , proj₂ (proj₂ (cf-appS {Γ = Γ} f x (cf-Lq f sf) (cf-Lq x sx) (noPathSplit f x (blNoPth l) sa))))
    cf-appβ {Γ = Γ} f x nothing sf sx sa =
      cf-appR {Γ = Γ} f x (pth? f) (rdx? (pu f) (pu x) x) (rdx-flat (pu f) (pu x) x) (cf-Lq f sf) sx sa

    cf-lamB (bl-lam {q' = G.Zero} p e) s = proj₁ (cf-Lq (lam {π = G.pure} G.Many p e) s)
    cf-lamB (bl-lam {q' = G.One} p e)  s = cf-orBody G.pure (rdl? (tlP (pu e)) e) (cf-Lq (lam {π = G.pure} G.Many p e) s)
    cf-lamB (bl-lam {q' = G.Many} p e) s = cf-orBody G.pure (rdl? (tlP (pu e)) e) (cf-Lq (lam {π = G.pure} G.Many p e) s)

    cf-Lq {Γ = Γ} (var i) s = cf-mv lc (vatR {d = false} {Γ = Γ} i whole)
    cf-Lq {Γ = Γ} (lam {q' = G.Zero} G.Zero _ e) s =
      (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , (cf-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
      , cloC (tlP (pu e)) G.Zero _ (proj₂ (++-[] (sites lc e) s))
    cf-Lq {Γ = Γ} (lam {q' = G.Zero} G.One _ e) s =
      (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , (cf-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
      , cloC (tlP (pu e)) G.One _ (proj₂ (++-[] (sites lc e) s))
    cf-Lq {Γ = Γ} (lam {q' = G.Zero} G.Many _ e) s =
      (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , (cf-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
      , cloC (tlP (pu e)) G.Many _ (proj₂ (++-[] (sites lc e) s))
    cf-Lq {Γ = Γ} (lam {q' = G.One} {π = π} {A = A} {B = B} G.One _ e) s =
      cf-lamOr rs {Γ = Γ} {P = tlP (pu e)} {A = A} {B = B} G.One π (Lq rs e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk rs e) (k-bindP {Γ = Γ} (pu e)))
               (rdl? (tlP (pu e)) e) _ _ (onRt (⊑ᵖ-hdw (pu e)) (rdl? (tlP (pu e)) e) (rdl-flat (tlP (pu e)) e) (proj₁ (++-[] (sites lc e) s)))
               (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , cf-mv lc (bindR {d = false} {Γ = Γ} (pu e))) (proj₂ (++-[] (sites lc e) s))
    cf-Lq {Γ = Γ} (lam {q' = G.One} {π = π} {A = A} {B = B} G.Many _ e) s =
      cf-lamOr rs {Γ = Γ} {P = tlP (pu e)} {A = A} {B = B} G.Many π (Lq rs e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk rs e) (k-bindP {Γ = Γ} (pu e)))
               (rdl? (tlP (pu e)) e) _ _ (onRt (⊑ᵖ-hdw (pu e)) (rdl? (tlP (pu e)) e) (rdl-flat (tlP (pu e)) e) (proj₁ (++-[] (sites lc e) s)))
               (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , cf-mv lc (bindR {d = false} {Γ = Γ} (pu e))) (proj₂ (++-[] (sites lc e) s))
    cf-Lq {Γ = Γ} (lam {q' = G.Many} {π = π} {A = A} {B = B} G.Many _ e) s =
      cf-lamOr rs {Γ = Γ} {P = tlP (pu e)} {A = A} {B = B} G.Many π (Lq rs e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk rs e) (k-bindP {Γ = Γ} (pu e)))
               (rdl? (tlP (pu e)) e) _ _ (onRt (⊑ᵖ-hdw (pu e)) (rdl? (tlP (pu e)) e) (rdl-flat (tlP (pu e)) e) (proj₁ (++-[] (sites lc e) s)))
               (cf-Lq e (proj₁ (++-[] (sites lc e) s)) , cf-mv lc (bindR {d = false} {Γ = Γ} (pu e))) (proj₂ (++-[] (sites lc e) s))
    cf-Lq (app {q = G.Zero} f x) s = tt , ((cf-Lq f s , tt) , tt)
    cf-Lq {Γ = Γ} (app {q = G.One} f x) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , c) = ++-[] (sites lc x) r in
      tt , ((cf-Lq f a , cf-Lq x b) , cf-rt lc (splitR Γ (pu f) (pu x)) (split-nc Γ (pu f) (pu x) (site-[] _ _ c)))
    cf-Lq {Γ = Γ} (app {q = G.Many} f x) s =
      let (a , r) = ++-[] (sitesFn lc f (cp? f)) s ; (b , c) = ++-[] (sites lc x) r in
      cf-appL {Γ = Γ} f x (cp? f) a b c
    cf-Lq (effApp {q = G.Zero} f x) s =
      let (a , b) = ++-[] (sites lc f) s in
      ((tt , ((cf-Lq f a , tt) , tt)) , tt) , cloC (pu f) G.One _ b
    cf-Lq {Γ = Γ} (effApp {q = G.One} f x) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , r′) = ++-[] (sites lc x) r
          (c , d) = ++-[] (splitSiteP "the function and the argument of a suspended application" (pu f) (pu x)) r′ in
      ((tt , ((cf-Lq f a , cf-Lq x b) , cf-rt lc (splitR Γ (pu f) (pu x)) (split-nc Γ (pu f) (pu x) (site-[] _ _ c)))) , tt) , cloC (pu f +ᵖ pu x) G.One _ d
    cf-Lq {Γ = Γ} (effApp {q = G.Many} f x) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , r′) = ++-[] (sites lc x) r
          (c , d) = ++-[] (splitSiteP "the function and the argument of a suspended application" (pu f) (pu x)) r′ in
      ((tt , ((cf-Lq f a , cf-Lq x b) , cf-rt lc (splitR Γ (pu f) (pu x)) (split-nc Γ (pu f) (pu x) (site-[] _ _ c)))) , tt) , cloC (pu f +ᵖ pu x) G.One _ d
    cf-Lq {Γ = Γ} (pair a b) s =
      let (x₁ , r) = ++-[] (sites lc a) s ; (x₂ , x₃) = ++-[] (sites lc b) r in
      cf-pairL {Γ = Γ} a b (pairRd? a b) (pair-flat a b) x₁ x₂ x₃
    cf-Lq (fst' p) s = cf-Lfst p (pth? (fst' p)) s
    cf-Lq (snd' p) s = cf-Lsnd p (pth? (snd' p)) s
    cf-Lq (inl' a) s = tt , cf-Lq a s
    cf-Lq (inr' b) s = tt , cf-Lq b s
    cf-Lq {Γ = Γ} (case' s l r) h =
      let (a , h₁) = ++-[] (sites lc s) h ; (b , h₂) = ++-[] (sites lc l) h₁ ; (c , d) = ++-[] (sites lc r) h₂ in
      ((cf-Lq l b , (cf-mv lc (bindR {d = false} {Γ = Γ} (pu l)) , (cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (tlP (pu l)) (tlP (pu r)))) , tt)))
       , (cf-Lq r c , (cf-mv lc (bindR {d = false} {Γ = Γ} (pu r)) , (cf-mv lc (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (tlP (pu l)) (tlP (pu r)))) , tt))))
      , (tt , cf-scrutL {Γ = Γ} {Φ = tlP (pu l) +ᵖ tlP (pu r)} s (rdw? s) (rdw-flat s) a d)
    cf-Lq unit s = tt
    cf-Lq (absurd v) s = tt , cf-Lq v s
    cf-Lq {Γ = Γ} (let' {q = G.Zero} e1 e2) s = cf-Lq e2 s , cf-bind0 {Γ = Γ} (pu e2) (agree-hd0 (agree e2))
    cf-Lq {Γ = Γ} (let' {q = G.One} e1 e2) s =
      let (a , r) = ++-[] (sites lc e1) s ; (b , c) = ++-[] (sites lc e2) r in
      cf-Lq e2 b , (cf-mv lc (bindR {d = false} {Γ = Γ} (pu e2)) , ((tt , cf-Lq e1 a) , cf-rt lc (splitR Γ (tlP (pu e2)) (pu e1)) (split-nc Γ (tlP (pu e2)) (pu e1) (site-[] _ _ c))))
    cf-Lq {Γ = Γ} (let' {q = G.Many} e1 e2) s =
      let (a , r) = ++-[] (sites lc e1) s ; (b , c) = ++-[] (sites lc e2) r in
      cf-Lq e2 b , (cf-mv lc (bindR {d = false} {Γ = Γ} (pu e2)) , ((tt , cf-Lq e1 a) , cf-rt lc (splitR Γ (tlP (pu e2)) (pu e1)) (split-nc Γ (tlP (pu e2)) (pu e1) (site-[] _ _ c))))
    cf-Lq (int n) s = _
    cf-Lq (float d) s = _
    cf-Lq (num h o e) s = cf-numL h o , cf-Lq e s
    cf-Lq (coerce p f) s = cf-coeR p (voidFree? p) (cf-Lq f s)
    cf-Lq (sigOp {A = A} name c) s = cf-cast refl (cong ⟪_⟫ (sym (⌊wk₀⌋ A))) (cf-sigL A name c , tt)
    cf-Lq {A = A} (closure name) s = cf-refL rs A (bare name) , tt
    cf-Lq {A = A} (poly name _) s = cf-refL rs A (bare name) , tt
    cf-Lq {m = m} (closed e) s = cf-atEmpty {m = m} (pu e) (cf-Lq e s) , tt
    cf-Lq {Γ = Γ} (lift-morphism mp) s = (cf-mapT mp s , _) , inj₂ (nc-zeroP Γ)
    cf-Lq (morph-app mp x) s =
      let (a , b) = ++-[] (sites lc x) s in
      cf-Lmorph mp x (mpath? mp (pth? x)) a b
    cf-Lq {Γ = Γ} (comp' f g) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , c) = ++-[] (sites lc g) r in
      _ , ((cf-Lq f a , cf-Lq g b) , cf-rt lc (splitR Γ (pu f) (pu g)) (split-nc Γ (pu f) (pu g) (site-[] _ _ c)))
    cf-Lq {Γ = Γ} (copair' f g) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , c) = ++-[] (sites lc g) r in
      _ , ((cf-Lq f a , cf-Lq g b) , cf-rt lc (splitR Γ (pu f) (pu g)) (split-nc Γ (pu f) (pu g) (site-[] _ _ c)))
    cf-Lq {Γ = Γ} (fork' f g) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , r′) = ++-[] (sites lc g) r
          (c , d) = ++-[] (splitSiteP "the two arms of a fork" (pu f) (pu g)) r′
          ea = cf-armOf f (arm? f) a ; eb = cf-armOf g (arm? g) b in
      (((proj₂ ea , proj₂ eb) , cf-forkS f g (arm? f) (arm? g) (ifHeld _ d)) , (proj₁ ea , proj₁ eb))
      , cf-rt lc (splitR Γ (pu f) (pu g)) (split-nc Γ (pu f) (pu g) (site-[] _ _ c))
    cf-Lq (curry' f) s =
      let (a , r) = ++-[] (sites lc f) s ; (b , c) = ++-[] (heldSite lc _ _) r in
      ((_ , inj₁ (ifHeld _ c)) , inj₁ (ifHeld _ b)) , cf-Lq f a
    cf-Lq (cata {F = F} {A = A} wfF alg) s = cf-cast (layerEq F wfF A) refl tt , cf-Lq alg s
    cf-Lq (ana {F = F} {A = A} wfF coalg) s =
      let (a , r) = ++-[] (sites lc coalg) s ; (b , c) = ++-[] (heldSite lc _ _) r in
      ((ifHeld _ c , (cf-cast refl (cong (Fn many act (ty A)) (layerEq F wfF A)) tt , tt)) , inj₁ (ifHeld _ b)) , cf-Lq coalg a
    cf-Lq (loop round) s = tt , cf-Lq round s

    -- ★ D500: the checker's `Linear₀` (no warning) ⇒ the bridge copies nothing
    linear-cf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → sites lc e ≡ [] → CF lc (Lq rs e)
    linear-cf = cf-Lq
