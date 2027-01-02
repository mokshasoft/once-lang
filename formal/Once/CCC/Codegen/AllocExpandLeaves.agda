-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandLeaves — the allocator's expansion keeps the
-- LEAF POINTS (`CCC.Machine.LeafPoints`, plan 0.111 S4): a point of the
-- expansion is leaf when the primitive instruction it expands (`src`) is. An
-- expansion calls nothing and reserves nothing, and its own jumps stay in it:
-- its labels carry its site (`SiteL`). A direct call finds the expansion of
-- the entry the program's finds (`AllocExpandPc.ft-exp`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandLeaves {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt; ⊤)
open import Data.List.Base using ([]; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒<ᵇ; m+n∸m≡n; m≤n⇒m<n∨m≡n; +-suc; +-comm; +-identityʳ; +-assoc; <⇒≤)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open import Once.CCC.Label using (LabelId; module LabelId; e-fn)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-label; find-label-sound; find-fn; find-entry-sound)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off; off-suc; fl-exp; ft-exp; exp-view; ExpView; ev-alloc; ev-allocT; ev-free; ev-chain; ev-list; ev-start; ev-same; site-of)
open import Once.CCC.Codegen.AllocExpandEmitted {FS}
  using (From; from; fetch-inv; all-fetch; Gen; g-ctrl; gc-br; gc-jmp; gc-lbl; module Code)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Falls; Leaves; module Leaves; Words; wd-push; wd-pop)
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)

private
  just-of : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-of refl = refl

  just≢nothing : ∀ {X : Set} {x : X} → nothing ≡ just x → ⊥
  just≢nothing ()

  fetch-< : ∀ (xs : AbstractTrace) r {j} → fetch xs r ≡ just j → r < length xs
  fetch-< []       r       ()
  fetch-< (x ∷ xs) zero    e = s≤s z≤n
  fetch-< (x ∷ xs) (suc r) e = s≤s (fetch-< xs r e)

  -- a fetch from one instruction
  fetch-one : ∀ {i j : AbstractInstr} r → fetch (i ∷ []) r ≡ just j → i ≡ j
  fetch-one zero    refl = refl
  fetch-one (suc r) ()

  <ᵇ-true : ∀ {r n} → r < n → (r <ᵇ n) ≡ true
  <ᵇ-true {r} {n} lt = go (r <ᵇ n) (<⇒<ᵇ lt)
    where go : ∀ b → T b → b ≡ true
          go true _ = refl

  <ᵇ-past : ∀ n m → (n + m <ᵇ n) ≡ false
  <ᵇ-past zero    m = refl
  <ᵇ-past (suc n) m = <ᵇ-past n m

------------------------------------------------------------------------
-- The primitive instruction a point of the expansion expands
------------------------------------------------------------------------

module _ (C : Classes) where

  src    : ℕ → AbstractTrace → ℕ → ℕ
  src-at : Bool → ℕ → AbstractTrace → ℕ → ℕ
  src s []      k = k
  src s (x ∷ P) k = src-at (k <ᵇ length (expand-at C s x)) (suc s) P (k ∸ length (expand-at C s x))
  src-at true  s P k = 0
  src-at false s P k = suc (src s P k)

  private
    past : ∀ s x P m → src s (x ∷ P) (length (expand-at C s x) + m) ≡ suc (src (suc s) P m)
    past s x P m =
      trans (cong (λ b → src-at b (suc s) P (length (expand-at C s x) + m ∸ length (expand-at C s x))) (<ᵇ-past (length (expand-at C s x)) m))
            (cong (λ z → suc (src (suc s) P z)) (m+n∸m≡n (length (expand-at C s x)) m))

    here-of : ∀ s x P {r} → r < length (expand-at C s x) → src s (x ∷ P) r ≡ 0
    here-of s x P {r} lt = cong (λ b → src-at b (suc s) P (r ∸ length (expand-at C s x))) (<ᵇ-true lt)

    list-pos : ∀ o → 0 < length (list-code C o)
    list-pos (l-take _ _) = s≤s z≤n
    list-pos (l-give _ _) = s≤s z≤n
    list-pos (l-bump _ _) = s≤s z≤n
    list-pos (l-bumpt _ _) = s≤s z≤n
    list-pos l-fits = s≤s z≤n
    list-pos (l-room _) = s≤s z≤n
    list-pos (l-link _ _) = s≤s z≤n
    list-pos (l-next _ _) = s≤s z≤n

    pos : ∀ s x → 0 < length (expand-at C s x)
    pos s x = go (exp-view C s x)
      where
        go : ∀ {x} → ExpView C s x → 0 < length (expand-at C s x)
        go (ev-alloc d k) = s≤s z≤n
        go (ev-free k)    = s≤s z≤n
        go (ev-chain k _ _) = s≤s z≤n
        go (ev-allocT d k) = s≤s z≤n
        go (ev-list o e)  = subst (λ t → 0 < length t) (sym e) (list-pos o)
        go (ev-start b r) = s≤s z≤n
        go (ev-same e)    = subst (λ t → 0 < length t) (sym e) (s≤s z≤n)

  -- inside an instruction's expansion
  src-in : ∀ s P n r i → fetch P n ≡ just i → r < length (expand-at C (n + s) i) → src s P (off C s P n + r) ≡ n
  src-in s []      n       r i () lt
  src-in s (x ∷ P) zero    r i refl lt = here-of s x P lt
  src-in s (x ∷ P) (suc n) r i f    lt =
    trans (cong (src s (x ∷ P)) (+-assoc (length (expand-at C s x)) (off C (suc s) P n) r))
      (trans (past s x P (off C (suc s) P n + r))
             (cong suc (src-in (suc s) P n r i f (subst (λ z → r < length (expand-at C z i)) (sym (+-suc n s)) lt))))

  -- at an instruction's start, or the program's end
  src-off : ∀ s P n → n ≤ length P → src s P (off C s P n) ≡ n
  src-off s []      zero    le       = refl
  src-off s (x ∷ P) zero    le       = here-of s x P (pos s x)
  src-off s (x ∷ P) (suc n) (s≤s le) = trans (past s x P (off C (suc s) P n)) (cong suc (src-off (suc s) P n le))

  ------------------------------------------------------------------------
  -- An expansion's own labels carry its site
  ------------------------------------------------------------------------

  private
    Own : ℕ → AbstractInstr → Set
    Own s j = ∀ l → once-label-of j ≡ just l → SiteL l s

    heads-own : ∀ s c → All (Own s) (heads C c)
    heads-own s zero    = []
    heads-own s (suc c) = (λ _ ()) ∷ heads-own s c

    bump : ∀ s {l} → just (lb-bump s) ≡ just l → SiteL l s
    bump s e = 0 , z≤n , sym (just-of e)

    done : ∀ s {l} → just (lb-done s) ≡ just l → SiteL l s
    done s e = 1 , s≤s z≤n , sym (just-of e)

    list-own : ∀ s o → All (Own s) (list-code C o)
    list-own s (l-take _ _) = (λ _ ()) ∷ []
    list-own s (l-give _ _) = (λ _ ()) ∷ []
    list-own s (l-bump _ _) = (λ _ ()) ∷ []
    list-own s (l-bumpt _ _) = (λ _ ()) ∷ []
    list-own s l-fits = (λ _ ()) ∷ []
    list-own s (l-room _) = (λ _ ()) ∷ []
    list-own s (l-link _ _) = (λ _ ()) ∷ []
    list-own s (l-next _ _) = (λ _ ()) ∷ []

    own-view : ∀ s i → (expand-at C s i ≡ i ∷ []) ⊎ All (Own s) (expand-at C s i)
    own-view s i = go (exp-view C s i)
      where
        go : ∀ {i} → ExpView C s i → (expand-at C s i ≡ i ∷ []) ⊎ All (Own s) (expand-at C s i)
        go (ev-alloc d k) = inj₂ ( (λ _ ()) ∷ (λ _ → bump s) ∷ (λ _ ()) ∷ (λ _ ()) ∷ (λ _ → done s)
                                 ∷ (λ _ → bump s) ∷ (λ _ ()) ∷ (λ _ → done s) ∷ [])
        go (ev-free k)  = inj₂ ((λ _ ()) ∷ (λ _ ()) ∷ (λ _ ()) ∷ (λ _ ()) ∷ (λ _ ()) ∷ (λ _ ()) ∷ [])
        go (ev-chain k _ _) = inj₂ ((λ _ ()) ∷ (λ _ ()) ∷ [])
        go (ev-allocT d k) = inj₂ ( (λ _ ()) ∷ (λ _ → bump s) ∷ (λ _ ()) ∷ (λ _ ()) ∷ (λ _ → done s)
                                  ∷ (λ _ → bump s) ∷ (λ _ ()) ∷ (λ _ → done s) ∷ [])
        go (ev-list o e) = inj₂ (subst (All (Own s)) (sym e) (list-own s o))
        go (ev-start b r) = inj₂ ((λ _ ()) ∷ (λ _ ()) ∷ (λ _ ()) ∷ ++⁺ (heads-own s (count C)) ((λ _ ()) ∷ []))
        go (ev-same e)  = inj₁ e

    -- what does not fall through is the program's own
    falls-of : ∀ s i r {j} → fetch (expand-at C s i) r ≡ just j → Falls j → Falls i
    falls-of s i r {j} f fj = go (exp-view C s i) f
      where
        go : ∀ {i} → ExpView C s i → fetch (expand-at C s i) r ≡ just j → Falls i
        go (ev-alloc d k) _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-free k)    _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-chain k _ _) _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-allocT d k) _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-list o e)  _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-start b x) _ = (λ _ ()) , (λ _ ()) , (λ ())
        go (ev-same e)    f′ = subst Falls (sym (fetch-one r (subst (λ t → fetch t r ≡ just j) e f′))) fj

  ------------------------------------------------------------------------
  -- ★ The expansion's leaf points
  ------------------------------------------------------------------------

  module _ (small : 3 + count C ≤ rec-size) (in-range : ∀ k → cls C k < count C) (fits : ∀ k → k ≤ bsz C k)
           (A : ℕ) (P : AbstractTrace) (LF : Leaves A P) (mins : All AllocMinI P)
           (imgL : ∀ n i l → fetch P n ≡ just i → once-label-of i ≡ just l → ImgL l) where
    private
      module L = Leaves LF
      E = expand C P

      leafE : ℕ → Bool
      leafE k = L.leaf (src 0 P k)

      Fr : ℕ → AbstractInstr → Set
      Fr = From C 0 P

      point : ∀ {k j} (f : Fr k j) → src 0 P k ≡ From.n f
      point (from n i r fP fk fe) = trans (cong (src 0 P) fk) (src-in 0 P n r i fP (fetch-< (expand-at C (n + 0) i) r fe))

      leaf-at : ∀ {k j} (f : Fr k j) → leafE k ≡ L.leaf (From.n f)
      leaf-at f = cong L.leaf (point f)

      -- one of the program's own, or of the expansion's code
      pick : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j
      pick (from n i r fP fk fe) = go (Code.gen-of C small in-range fits (n + 0) i r (all-fetch P n mins fP) fe)
        where
          go : ∀ {j r} → ((r ≡ 0) × (j ≡ i) × Code.Kept C small in-range fits (n + 0) i) ⊎ Gen ⊤ j → (fetch P n ≡ just j) ⊎ Gen ⊤ j
          go (inj₁ (_ , refl , _)) = inj₁ fP
          go (inj₂ g)              = inj₂ g

      no-call : ∀ {j} → Gen ⊤ j → CallI j → ⊥
      no-call (g-ctrl _ (gc-br _ _)) ()
      no-call (g-ctrl _ (gc-jmp _)) ()
      no-call (g-ctrl _ (gc-lbl _)) ()

      fall : ∀ k j → fetch E k ≡ just j → Falls j → leafE (suc k) ≡ leafE k
      fall k j e fj = go (fetch-inv C 0 P k e)
        where
          go : Fr k j → leafE (suc k) ≡ leafE k
          go f@(from n i r fP fk fe) = trans same (sym (leaf-at f))
            where
              lt : r < length (expand-at C (n + 0) i)
              lt = fetch-< (expand-at C (n + 0) i) r fe
              same : L.leaf (src 0 P (suc k)) ≡ L.leaf n
              same = on (m≤n⇒m<n∨m≡n lt)
                where
                  up : suc k ≡ off C 0 P n + suc r
                  up = trans (cong suc fk) (sym (+-suc (off C 0 P n) r))
                  on : (suc r < length (expand-at C (n + 0) i)) ⊎ (suc r ≡ length (expand-at C (n + 0) i)) → L.leaf (src 0 P (suc k)) ≡ L.leaf n
                  on (inj₁ l) = cong L.leaf (trans (cong (src 0 P) up) (src-in 0 P n (suc r) i fP l))
                  on (inj₂ q) =
                    trans (cong L.leaf (trans (cong (src 0 P) (trans up (trans (cong (off C 0 P n +_) q) (sym (off-suc C 0 P n i fP)))))
                                              (src-off 0 P (suc n) (fetch-< P n fP))))
                          (L.lf-fall n i fP (falls-of (n + 0) i r fe fj))

      -- the program's own jump
      own-jump : ∀ {k j l q} (f : Fr k j) → fetch P (From.n f) ≡ just j → once-label-of j ≡ just l → find-label E l ≡ just q → leafE q ≡ leafE k
      own-jump {k} {j} {l} {q} f fP lb fl = go (find-label P l) refl
        where
          n = From.n f
          found : ∀ m → find-label P l ≡ m → Data.Maybe.Base.map (λ p → 0 + off C 0 P p) m ≡ just q
          found m e = trans (sym (cong (Data.Maybe.Base.map (λ p → 0 + off C 0 P p)) e)) (trans (sym (fl-exp C 0 P l 0 (imgL n j l fP lb))) fl)
          go : ∀ m → find-label P l ≡ m → leafE q ≡ leafE k
          go nothing  e = ⊥-elim (just≢nothing (found nothing e))
          go (just p) e =
            trans (cong L.leaf (trans (cong (src 0 P) (sym (just-of (found (just p) e))))
                                      (src-off 0 P p (<⇒≤ (fetch-< P p (find-label-sound P l p e))))))
                  (trans (L.lf-jump n j l p fP lb e) (sym (leaf-at f)))

      -- an expansion's jump stays in it
      gen-jump : ∀ {k j l q} (f : Fr k j) → SiteL l (From.n f + 0) → find-label E l ≡ just q → leafE q ≡ leafE k
      gen-jump {k} {j} {l} {q} f (b , bb , eq) fl = go (fetch-inv C 0 P q (find-label-sound E l q fl))
        where
          go : Fr q (instr-ctrl (c-label l)) → leafE q ≡ leafE k
          go f′@(from n′ i′ r′ fP′ fk′ fe′) = on (own-view (n′ + 0) i′)
            where
              on : (expand-at C (n′ + 0) i′ ≡ i′ ∷ []) ⊎ All (Own (n′ + 0)) (expand-at C (n′ + 0) i′) → leafE q ≡ leafE k
              on (inj₁ e) =
                ⊥-elim (imgL n′ (instr-ctrl (c-label l)) l
                          (trans fP′ (cong just (fetch-one r′ (subst (λ t → fetch t r′ ≡ just (instr-ctrl (c-label l))) e fe′)))) refl (cong LabelId.owner eq))
              on (inj₂ a) = at (all-fetch (expand-at C (n′ + 0) i′) r′ a fe′ l refl)
                where
                  at : SiteL l (n′ + 0) → leafE q ≡ leafE k
                  at (b′ , bb′ , eq′) =
                    trans (leaf-at f′)
                      (trans (cong L.leaf (trans (sym (+-identityʳ n′))
                               (trans (site-of C (n′ + 0) (From.n f + 0) b′ b bb′ bb (cong LabelId.idx (trans (sym eq′) eq))) (+-identityʳ (From.n f)))))
                             (sym (leaf-at f)))

      jump : ∀ k i l j → fetch E k ≡ just i → once-label-of i ≡ just l → find-label E l ≡ just j → leafE j ≡ leafE k
      jump k i l j e lb fl = go (fetch-inv C 0 P k e)
        where
          go : Fr k i → leafE j ≡ leafE k
          go f@(from n i′ r fP fk fe) = on (own-view (n + 0) i′)
            where
              on : (expand-at C (n + 0) i′ ≡ i′ ∷ []) ⊎ All (Own (n + 0)) (expand-at C (n + 0) i′) → leafE j ≡ leafE k
              on (inj₁ q) = own-jump f (trans fP (cong just (fetch-one r (subst (λ t → fetch t r ≡ just i) q fe)))) lb fl
              on (inj₂ a) = gen-jump f (all-fetch (expand-at C (n + 0) i′) r a fe l lb) fl

    no-gen-call : ∀ {i g} → FnCall i g → Gen ⊤ i → ⊥
    no-gen-call fc-fn  (g-ctrl _ ())
    no-gen-call fc-top (g-ctrl _ ())

    leaves : Leaves A E
    leaves = record
      { leaf     = leafE
      ; lf-entry = λ k m b e lk → let f = fetch-inv C 0 P k e in
                     entry f (pick f) m b refl (trans (sym (leaf-at f)) lk)
      ; lf-start = λ k b r e → let f = fetch-inv C 0 P k e in start f (pick f) b r refl
      ; lf-clos  = λ k e → let f = fetch-inv C 0 P k e in clos f (pick f) refl
      ; lf-fn    = λ k i g j e c l fe → let f = fetch-inv C 0 P k e in fn f (pick f) g c l fe
      ; lf-sigop = λ k si ext e → let f = fetch-inv C 0 P k e in sigop f (pick f) si ext refl
      ; lf-words = λ k i e w → let f = fetch-inv C 0 P k e in words f (pick f) w
      ; lf-fall  = fall
      ; lf-jump  = jump }
      where
        no-gen-words : ∀ {i} → Words i → Gen ⊤ i → ⊥
        no-gen-words (wd-push p-push) (g-ctrl _ ())
        no-gen-words (wd-push p-keep) (g-ctrl _ ())
        no-gen-words (wd-push p-at)   (g-ctrl _ ())
        no-gen-words (wd-pop r refl)  (g-ctrl _ ())
        words : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → Words j → leafE k ≡ true
        words f (inj₁ fP) w = trans (leaf-at f) (L.lf-words (From.n f) _ fP w)
        words f (inj₂ g)  w = ⊥-elim (no-gen-words w g)
        entry : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → ∀ m b → j ≡ instr-ctrl (c-entry m b) → L.leaf (From.n f) ≡ false → Multiple (suc A) (suc b)
        entry f (inj₁ fP)            m b refl lk = L.lf-entry (From.n f) m b fP lk
        entry f (inj₂ (g-ctrl _ ())) m b refl lk
        start : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → ∀ b r → j ≡ instr-ctrl (c-start b r) → (leafE k ≡ false) × Multiple (suc A) b
        start f (inj₁ fP)            b r refl = let (l , m) = L.lf-start (From.n f) b r fP in trans (leaf-at f) l , m
        start f (inj₂ (g-ctrl _ ())) b r refl
        clos : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → j ≡ instr-call-closure → leafE k ≡ false
        clos f (inj₁ fP) refl = trans (leaf-at f) (L.lf-clos (From.n f) fP)
        clos f (inj₂ g)  refl = ⊥-elim (no-call g tt)
        -- the entry a direct call finds is the expansion of the one the program's finds
        fn : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → ∀ g → FnCall j g → leafE k ≡ true
           → ∀ {t} → find-fn E g ≡ just t → leafE t ≡ true
        fn f (inj₂ gn) g c l fe = ⊥-elim (no-gen-call c gn)
        fn {k} f (inj₁ fP) g c l {t} fe = by (find-fn P g) refl
          where
            ex : ∀ {m} → find-fn P g ≡ m → find-fn E g ≡ Data.Maybe.Base.map (λ p → 0 + off C 0 P p) m
            ex e = trans (ft-exp C 0 P (e-fn g) 0) (cong (Data.Maybe.Base.map (λ p → 0 + off C 0 P p)) e)
            by : ∀ m → find-fn P g ≡ m → leafE t ≡ true
            by nothing   e = ⊥-elim (just≢nothing (trans (sym (ex e)) fe))
            by (just jP) e =
              trans (cong L.leaf (trans (cong (src 0 P) (just-of (trans (sym fe) (ex e))))
                                        (src-off 0 P jP (<⇒≤ (fetch-< P jP (proj₂ (find-entry-sound P (e-fn g) jP e)))))))
                    (L.lf-fn (From.n f) _ g jP fP c (trans (sym (leaf-at f)) l) e)
        sigop : ∀ {k j} (f : Fr k j) → (fetch P (From.n f) ≡ just j) ⊎ Gen ⊤ j → ∀ {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si)
              → j ≡ instr-sigop si → leafE k ≡ false
        sigop f (inj₁ fP) si ext refl = trans (leaf-at f) (L.lf-sigop (From.n f) si ext fP)
        sigop f (inj₂ ()) si ext refl

-- what holds of every label a program names, kind by kind
labels-of : ∀ {Q : LabelId → Set} {P : AbstractTrace}
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → Q m)
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-jmp m)) → Q m)
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-branch-tag-zero m)) → Q m)
           → (∀ n r z m → fetch P n ≡ just (instr-ctrl (c-branch-reg r z m)) → Q m)
           → ∀ n i l → fetch P n ≡ just i → once-label-of i ≡ just l → Q l
labels-of a b c d n (instr-ctrl (c-label m))           .m f refl = a n m f
labels-of a b c d n (instr-ctrl (c-jmp m))             .m f refl = b n m f
labels-of a b c d n (instr-ctrl (c-branch-tag-zero m)) .m f refl = c n m f
labels-of a b c d n (instr-ctrl (c-branch-reg r z m))  .m f refl = d n r z m f
labels-of a b c d n (instr-ctrl (c-entry _ _)) l f ()
labels-of a b c d n (instr-ctrl (c-ret _))     l f ()
labels-of a b c d n (instr-ctrl (c-call-fn _)) l f ()
labels-of a b c d n (instr-ctrl (c-start _ _)) l f ()
labels-of a b c d n (instr-ctrl c-leave)       l f ()
labels-of a b c d n (instr-load _ _)           l f ()
labels-of a b c d n (instr-store _ _)          l f ()
labels-of a b c d n instr-call-closure         l f ()
labels-of a b c d n (instr-sigop _)            l f ()
labels-of a b c d n instr-save-closure-reg     l f ()
labels-of a b c d n (instr-alloc-heap ar _)       l f ()
labels-of a b c d n (instr-reg-op _)           l f ()
labels-of a b c d n (instr-free-heap _)        l f ()
labels-of a b c d n (instr-free-chain _ _ _)       l f ()
labels-of a b c d n (instr-room _)             l f ()

-- every label an image names is no expansion's (as `ExpandSim` has it)
img-labels : ∀ {P : AbstractTrace}
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → ImgL m)
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-jmp m)) → ImgL m)
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-branch-tag-zero m)) → ImgL m)
           → (∀ n r z m → fetch P n ≡ just (instr-ctrl (c-branch-reg r z m)) → ImgL m)
           → ∀ n i l → fetch P n ≡ just i → once-label-of i ≡ just l → ImgL l
img-labels {P} = labels-of {ImgL} {P}
