-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocOutlineLeaves — THE LEAF POINTS OF AN OUTLINED PROGRAM
-- (`CCC.Machine.LeafPoints`, plan 0.111 S4) are its routines' points: the
-- allocation routines reserve no slot, call nothing, jump nowhere and end in a
-- return (`AllocExpand.outline`). Every other point is the program's own, a leaf
-- point exactly when it is one in the program (`d` on; the start, the jump over
-- the routines and the skip label as the program's start).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocOutlineLeaves {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _<ᵇ_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒<ᵇ; +-suc; +-assoc; +-comm; +-identityʳ; ≤-trans; m≤n+m; m+n∸m≡n; ≡⇒≡ᵇ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open import Once.CCC.Label using (LabelId; e-fn)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-label; find-fn)
open import Once.CCC.Codegen.AllocExpand using (site-call; site-none; prim-routines; skip-label)
open import Once.CCC.Machine.Footprint using (HeapOpView; heapOpView; ho-alloc; ho-free; ho-chain; ho-none)
open import Once.CCC.Codegen.AllocOutline {FS}
  using (RouI; ri-ae; ri-a; ri-r; ri-fe; ri-f; rou; site-same; NotR; rpos; rpos-at; module Out)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Falls; Leaves; Words; wd-push; wd-pop)
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)

private
  just-of : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-of refl = refl

  fetch-< : ∀ (xs : AbstractTrace) r {j} → fetch xs r ≡ just j → r < length xs
  fetch-< []       r       ()
  fetch-< (x ∷ xs) zero    e = s≤s z≤n
  fetch-< (x ∷ xs) (suc r) e = s≤s (fetch-< xs r e)

  <ᵇ-true : ∀ {r n} → r < n → (r <ᵇ n) ≡ true
  <ᵇ-true {r} {n} lt = go (r <ᵇ n) (<⇒<ᵇ lt)
    where go : ∀ b → T b → b ≡ true
          go true _ = refl

  <ᵇ-past : ∀ n m → (n + m <ᵇ n) ≡ false
  <ᵇ-past zero    m = refl
  <ᵇ-past (suc n) m = <ᵇ-past n m

  -- a routine's instruction that falls through is not the routines' last
  rou-next : ∀ ks j {i} → fetch (prim-routines ks) j ≡ just i → Falls i → suc j < length (prim-routines ks)
  rou-next []       j () fa
  rou-next (k ∷ ks) zero refl fa = s≤s (s≤s z≤n)
  rou-next (k ∷ ks) (suc zero) refl fa = s≤s (s≤s (s≤s z≤n))
  rou-next (k ∷ ks) (suc (suc zero)) refl fa = ⊥-elim (proj₁ (proj₂ fa) 0 refl)
  rou-next (k ∷ ks) (suc (suc (suc zero))) refl fa = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))
  rou-next (k ∷ ks) (suc (suc (suc (suc zero)))) refl fa = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
  rou-next (k ∷ ks) (suc (suc (suc (suc (suc zero))))) refl fa = ⊥-elim (proj₁ (proj₂ fa) 0 refl)
  rou-next (k ∷ ks) (suc (suc (suc (suc (suc (suc j)))))) e fa = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (rou-next ks j e fa))))))

  -- a routine's place is inside the routines: its six instructions
  rpos-in : ∀ ks k → k ∈ ks → 6 + rpos ks k ≤ length (prim-routines ks)
  rpos-in []        k ()
  rpos-in (k′ ∷ ks) k m = by (k′ ≡ᵇ k) refl m
    where
      by : ∀ c → (k′ ≡ᵇ k) ≡ c → k ∈ k′ ∷ ks → 6 + rpos-at c ks k ≤ length (prim-routines (k′ ∷ ks))
      by true  e m′         = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
      by false e (here p)   = ⊥-elim (subst T e (≡⇒≡ᵇ k′ k (sym p)))
      by false e (there m′) = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (rpos-in ks k m′))))))

  -- a step past a site is a step past what it calls
  falls-site : ∀ {i i′} → i ≡ site-call i′ → Falls i → Falls i′
  falls-site {i} {i′} e fa = go (heapOpView i′) e
    where go : ∀ {x} → HeapOpView x → i ≡ site-call x → Falls x
          go (ho-alloc r k) _  = (λ _ ()) , (λ _ ()) , (λ ())
          go (ho-free k)  _  = (λ _ ()) , (λ _ ()) , (λ ())
          go (ho-chain k _ _) _ = (λ _ ()) , (λ _ ()) , (λ ())
          go (ho-none h)  e′ = subst Falls (trans e′ (site-none h)) fa

  ol-call : ∀ {i l f} → i ≡ instr-ctrl (c-call-fn f) → once-label-of i ≡ just l → ⊥
  ol-call refl ()

module _ (ks : List ℕ) (b₀ rsv : ℕ) (T₀ : AbstractTrace) where
  open Out ks b₀ rsv T₀

  private
    size = length (prim-routines ks)

    -- the outlined program's leaf points: the routines', and off them the program's, `d` on
    -- (its start, the jump over the routines and the skip label are the program's start)
    rou-or : (ℕ → Bool) → Bool → ℕ → Bool
    rou-or lp true  j = true
    rou-or lp false j = lp (j ∸ size)

    lfo : (ℕ → Bool) → ℕ → Bool
    lfo lp zero          = lp 0
    lfo lp (suc zero)    = lp 0
    lfo lp (suc (suc j)) = rou-or lp (j <ᵇ size) j

    dd : ∀ j → d + j ≡ suc (suc (size + j))
    dd j = trans (cong (λ z → suc z + j) (length-++ (prim-routines ks))) (cong suc (trans (+-assoc size 1 j) (+-suc size j)))

    past : ∀ lp j → lfo lp (suc (suc (size + j))) ≡ lp j
    past lp j = trans (cong (λ c → rou-or lp c (size + j)) (<ᵇ-past size j)) (cong lp (m+n∸m≡n size j))

    own : ∀ lp j → lfo lp (d + j) ≡ lp j
    own lp j = trans (cong (lfo lp) (dd j)) (past lp j)

    rt : ∀ lp {c} j → c ≡ true → rou-or lp c j ≡ true
    rt lp j refl = refl

    on-rou : ∀ lp j → j < size → lfo lp (suc (suc j)) ≡ true
    on-rou lp j lt = rt lp j (<ᵇ-true lt)

    lab-pt : ∀ lp → lfo lp (suc (suc size)) ≡ lp 0
    lab-pt lp = trans (cong (λ z → lfo lp (suc (suc z))) (sym (+-identityʳ size))) (past lp 0)

    lab-next : ∀ lp → lfo lp (suc (suc (suc size))) ≡ lp 1
    lab-next lp = trans (cong (λ z → lfo lp (suc (suc z))) (+-comm 1 size)) (past lp 1)

    -- an own point's instruction, the program's
    own-i : ∀ {q i i′} → fetch T₀ q ≡ just i′ → i ≡ site-call i′ → (∀ f → i ≡ instr-ctrl (c-call-fn f) → ⊥) → fetch P (suc q) ≡ just i
    own-i ft ei nc′ = trans ft (cong just (site-same ei nc′))

    map-inv : ∀ {x : Maybe ℕ} {j} → Data.Maybe.Base.map (d +_) x ≡ just j → Σ ℕ λ j₀ → (x ≡ just j₀) × (j ≡ d + j₀)
    map-inv {just y}  refl = y , refl , refl
    map-inv {nothing} ()

    start-falls : Falls (instr-ctrl (c-start b₀ rsv))
    start-falls = (λ _ ()) , (λ _ ()) , (λ ())

    no-start : ∀ {b r} → RouI ks (instr-ctrl (c-start b r)) → ⊥
    no-start ()

    no-call : ∀ {i} → RouI ks i → CallI i → ⊥
    no-call (ri-ae _ _) ()
    no-call (ri-a _ _)  ()
    no-call ri-r        ()
    no-call (ri-fe _ _) ()
    no-call (ri-f _ _)  ()

    no-sigop : ∀ {X Y} {si : SigOpInfo X Y} → RouI ks (instr-sigop si) → ⊥
    no-sigop ()

    no-label : ∀ {i l} → RouI ks i → once-label-of i ≡ just l → ⊥
    no-label (ri-ae _ _) ()
    no-label (ri-a _ _)  ()
    no-label ri-r        ()
    no-label (ri-fe _ _) ()
    no-label (ri-f _ _)  ()

  -- ★ the outlined program's leaf points, from the program's: its sites call routines of `ks`,
  -- name no skip label and call no routine by name
  leaves : ∀ {A} → Leaves A P
         → (∀ q k → (Σ AbstractReg λ r → fetch T₀ q ≡ just (instr-alloc-heap r k)) ⊎ (fetch T₀ q ≡ just (instr-free-heap k)) → k ∈ ks)
         → (∀ q i m → fetch T₀ q ≡ just i → once-label-of i ≡ just m → ¬ skip-label ≡ m)
         → (∀ q i f → fetch T₀ q ≡ just i → FnCall i f → NotR (e-fn f))
         → Leaves A P′
  leaves {A} L sz nl nc = record
    { leaf     = lf
    ; lf-entry = λ k m b e l → entry k (where-P′ k _ e) m b refl l
    ; lf-start = λ k b r e → start k (where-P′ k _ e) b r refl
    ; lf-clos  = λ k e → clos k (where-P′ k _ e) refl
    ; lf-fn    = λ k i f j e c l fj → fn k (where-P′ k _ e) f j c l fj
    ; lf-words = λ k i e w → words k (where-P′ k _ e) w
    ; lf-sigop = λ k si ext e → sig k si ext (where-P′ k _ e) refl
    ; lf-fall  = λ k i e fa → fall k i (where-P′ k i e) fa
    ; lf-jump  = λ k i l j e ol fl → jump k i l j (where-P′ k i e) ol fl }
    where
      module L = Leaves L

      lf : ℕ → Bool
      lf = lfo L.leaf

      t≢f : true ≡ false → ⊥
      t≢f ()

      at-own : ∀ {k} q → k ≡ d + suc q → lf k ≡ L.leaf (suc q)
      at-own q e = trans (cong lf e) (own L.leaf (suc q))

      entry : ∀ k {i} → WhereP′ k i → ∀ m b → i ≡ instr-ctrl (c-entry m b) → lf k ≡ false → Multiple (suc A) (suc b)
      entry k (w-start _ refl)      m b () l
      entry k (w-jmp _ refl)        m b () l
      entry k (w-rou j refl f)      m b refl l = ⊥-elim (t≢f (trans (sym (on-rou L.leaf j (fetch-< (prim-routines ks) j f))) l))
      entry k (w-lab _ refl)        m b () l
      entry k (w-own q i′ pe ft ei) m b refl l = L.lf-entry (suc q) m b (own-i ft ei (λ f ())) (trans (sym (at-own q pe)) l)

      start : ∀ k {i} → WhereP′ k i → ∀ b r → i ≡ instr-ctrl (c-start b r) → (lf k ≡ false) × Multiple (suc A) b
      start k (w-start refl e)      b r e′ = L.lf-start 0 b r (cong just (trans (sym e) e′))
      start k (w-jmp _ refl)        b r ()
      start k (w-rou j _ f)         b r refl = ⊥-elim (no-start (rou ks j _ f))
      start k (w-lab _ refl)        b r ()
      start k (w-own q i′ pe ft ei) b r refl =
        let (lz , mu) = L.lf-start (suc q) b r (own-i ft ei (λ f ())) in trans (at-own q pe) lz , mu

      clos : ∀ k {i} → WhereP′ k i → i ≡ instr-call-closure → lf k ≡ false
      clos k (w-start _ refl)      ()
      clos k (w-jmp _ refl)        ()
      clos k (w-rou j _ f)         refl = ⊥-elim (no-call (rou ks j _ f) tt)
      clos k (w-lab _ refl)        ()
      clos k (w-own q i′ pe ft ei) refl = trans (at-own q pe) (L.lf-clos (suc q) (own-i ft ei (λ f ())))

      sig : ∀ k {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si) → ∀ {i} → WhereP′ k i → i ≡ instr-sigop si → lf k ≡ false
      sig k si ext (w-start _ refl)      ()
      sig k si ext (w-jmp _ refl)        ()
      sig k si ext (w-rou j _ f)         refl = ⊥-elim (no-sigop (rou ks j _ f))
      sig k si ext (w-lab _ refl)        ()
      sig k si ext (w-own q i′ pe ft ei) refl = trans (at-own q pe) (L.lf-sigop (suc q) si ext (own-i ft ei (λ f ())))

      -- a call at an own point: a routine's (a leaf point), or the program's, `d` on
      fn-own : ∀ {x i f j} → HeapOpView x → ∀ q → fetch T₀ q ≡ just x → FnCall i f → i ≡ site-call x
             → L.leaf (suc q) ≡ true → find-fn P′ f ≡ just j → lf j ≡ true
      fn-own (ho-alloc r k) q ft fc-fn refl l fj =
        trans (cong lf (just-of (trans (sym fj) (find-alloc k (sz q k (inj₁ (r , ft)))))))
              (on-rou L.leaf (rpos ks k) (≤-trans (s≤s (m≤n+m (rpos ks k) 5)) (rpos-in ks k (sz q k (inj₁ (r , ft))))))
      fn-own (ho-free k)  q ft fc-fn refl l fj =
        trans (cong lf (just-of (trans (sym fj) (find-free k (sz q k (inj₂ ft))))))
              (on-rou L.leaf (suc (suc (suc (rpos ks k))))
                      (≤-trans (s≤s (s≤s (s≤s (s≤s (m≤n+m (rpos ks k) 2))))) (rpos-in ks k (sz q k (inj₂ ft)))))
      fn-own (ho-chain k _ _) q ft fc-fn  () l fj
      fn-own (ho-alloc r k) q ft fc-top () l fj
      fn-own (ho-free k)  q ft fc-top () l fj
      fn-own (ho-chain k _ _) q ft fc-top () l fj
      fn-own {x} {i} {f} {j} (ho-none h) q ft c e l fj =
        let e₀ = trans ft (cong just (trans (sym (site-none h)) (sym e)))
            (j₀ , fj₀ , jd) = map-inv (trans (sym (find-entry-out (e-fn f) (nc q i f e₀ c))) fj)
        in trans (cong lf jd) (trans (own L.leaf j₀) (L.lf-fn (suc q) i f j₀ e₀ c l fj₀))

      callI : ∀ {i f} → FnCall i f → CallI i
      callI fc-fn  = tt
      callI fc-top = tt

      fn : ∀ k {i} → WhereP′ k i → ∀ f j → FnCall i f → lf k ≡ true → find-fn P′ f ≡ just j → lf j ≡ true
      fn k (w-start _ refl)      f j () l fj
      fn k (w-jmp _ refl)        f j () l fj
      fn k (w-rou q _ r)         f j c l fj = ⊥-elim (no-call (rou ks q _ r) (callI c))
      fn k (w-lab _ refl)        f j () l fj
      fn k (w-own q i′ pe ft ei) f j c l fj = fn-own (heapOpView i′) q ft c ei (trans (sym (at-own q pe)) l) fj

      no-words : ∀ {i} → Words i → RouI ks i → ⊥
      no-words (wd-push p-push) ()
      no-words (wd-push p-keep) ()
      no-words (wd-push p-at)   ()
      no-words (wd-pop r refl)  ()

      not-call : ∀ {i} → Words i → ∀ f → i ≡ instr-ctrl (c-call-fn f) → ⊥
      not-call (wd-push p-push) f ()
      not-call (wd-push p-keep) f ()
      not-call (wd-push p-at)   f ()
      not-call (wd-pop r refl)  f ()

      words : ∀ k {i} → WhereP′ k i → Words i → lf k ≡ true
      words k (w-start _ refl)      (wd-push ())
      words k (w-start _ refl)      (wd-pop r ())
      words k (w-jmp _ refl)        (wd-push ())
      words k (w-jmp _ refl)        (wd-pop r ())
      words k (w-rou q _ r)         w = ⊥-elim (no-words w (rou ks q _ r))
      words k (w-lab _ refl)        (wd-push ())
      words k (w-lab _ refl)        (wd-pop r ())
      words k (w-own q i′ pe ft ei) w =
        trans (at-own q pe) (L.lf-words (suc q) _ (trans ft (cong just (site-same ei (not-call w)))) w)

      fall : ∀ k i → WhereP′ k i → Falls i → lf (suc k) ≡ lf k
      fall k i (w-start refl _)       fa = refl
      fall k i (w-jmp _ refl)         fa = ⊥-elim (proj₁ fa _ refl)
      fall k i (w-rou j refl f)       fa =
        trans (on-rou L.leaf (suc j) (rou-next ks j f fa)) (sym (on-rou L.leaf j (fetch-< (prim-routines ks) j f)))
      fall k i (w-lab refl _)         fa = trans (lab-next L.leaf) (trans (L.lf-fall 0 _ refl start-falls) (sym (lab-pt L.leaf)))
      fall k i (w-own q i′ refl ft ei) fa =
        trans (cong lf (sym (+-suc d (suc q))))
              (trans (own L.leaf (suc (suc q))) (trans (L.lf-fall (suc q) i′ ft (falls-site ei fa)) (sym (own L.leaf (suc q)))))

      jump : ∀ k i l j → WhereP′ k i → once-label-of i ≡ just l → find-label P′ l ≡ just j → lf j ≡ lf k
      jump k i l j (w-start _ refl)      () fl
      jump k i l j (w-jmp refl refl)     refl fl = trans (cong lf (just-of (trans (sym fl) find-skip-label))) (lab-pt L.leaf)
      jump k i l j (w-rou q _ f)         ol fl = ⊥-elim (no-label (rou ks q _ f) ol)
      jump k i l j (w-lab refl refl)     refl fl = cong lf (just-of (trans (sym fl) find-skip-label))
      jump k i l j (w-own q i′ pe ft ei) ol fl =
        let ft′ = trans ft (cong just (site-same ei (λ f c → ol-call c ol)))
            (j₀ , fl₀ , jd) = map-inv (trans (sym (find-label-out l (nl q i l ft′ ol))) fl)
        in trans (cong lf jd) (trans (own L.leaf j₀) (trans (L.lf-jump (suc q) i l j₀ ft′ ol fl₀) (sym (at-own q pe))))
