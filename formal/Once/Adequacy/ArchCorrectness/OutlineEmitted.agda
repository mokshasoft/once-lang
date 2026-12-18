-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.OutlineEmitted — the outlined program is an
-- image the arch layer runs (D482, plan 0.146 §5 item 8 c).
--
-- What the arch layer reads of a program (`RunContext.Emitted`) holds of
-- `AllocExpand.outline ks P` when it holds of `P`, every size of `P`'s
-- allocations and frees is in `ks` (each at least one word) and no call of
-- `P`'s names a routine: the start stays at pc 0 alone; the routines' and the
-- called sites' instructions are the image's; a site's call finds its size's
-- routine, `P`'s own calls and code words their targets `d` on; a routine's
-- entry follows the jump over the routines or a return, `P`'s own entries their
-- own guards, `d` on.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.OutlineEmitted (o : CanonicalName) (FS : FrameSemantics)
  (slot-size : ℕ) (word-eq : frame-word FS ≡ slot-size) where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
import Data.Nat.Properties
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId; e-fn; e-thunk)
open import Once.CCC.Machine.FrameFree using (ImageI; CoveredI)
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.TagBound using (TagI)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-fn; find-thunk; find-entry)
open import Once.CCC.Machine.ZeroFlag using (Guard; ZfGuard; NoZf; Knows; zfBranch; after; forgets; guard-++)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted; module Emitted; GuardAt)
open import Once.CCC.Codegen.AllocExpand using (site-call; site-none; prim-routines; skip; skip-label)
open import Once.CCC.Machine.Footprint using (HeapOpView; heapOpView; ho-alloc; ho-free; ho-chain; ho-none)
import Once.CCC.Codegen.AllocOutlineLeaves
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.CCC.Codegen.AllocOutline {FS} using (site-same; NotR; RouI; rou; rou-guard; module Out)

private
  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  -- a called site: an allocation's or a free's call, or the instruction itself
  data Called : AbstractInstr → Set where
    c-alloc : ∀ {ar} k → Called (instr-alloc-heap ar k)
    c-free  : ∀ k → Called (instr-free-heap k)
    c-same  : ∀ {i} → site-call i ≡ i → Called i

  called : ∀ i → Called i
  called i = go (heapOpView i)
    where go : ∀ {j} → HeapOpView j → Called j
          go (ho-alloc ar k) = c-alloc k
          go (ho-free k)  = c-free k
          go (ho-chain k _ _) = c-same refl
          go (ho-none h)  = c-same (site-none h)

  image-site : ∀ i → ImageI i → ImageI (site-call i)
  image-site i im = go (called i) im
    where go : ∀ {j} → Called j → ImageI j → ImageI (site-call j)
          go (c-alloc k) _  = tt
          go (c-free k)  _  = tt
          go {j} (c-same s) im′ = subst ImageI (sym s) im′

  covered-site : ∀ i → CoveredI i → CoveredI (site-call i)
  covered-site i im = go (called i) im
    where go : ∀ {j} → Called j → CoveredI j → CoveredI (site-call j)
          go (c-alloc k) _  = tt
          go (c-free k)  _  = tt
          go {j} (c-same s) im′ = subst CoveredI (sym s) im′

  -- D765 continued: a site's call loads no tag
  tag-site : ∀ i → TagI i → TagI (site-call i)
  tag-site i t = go (called i) t
    where go : ∀ {j} → Called j → TagI j → TagI (site-call j)
          go (c-alloc k) _  = tt
          go (c-free k)  _  = tt
          go {j} (c-same s) t′ = subst TagI (sym s) t′

  min-site : ∀ i → AllocMinI i → AllocMinI (site-call i)
  min-site i am = go (called i) am
    where go : ∀ {j} → Called j → AllocMinI j → AllocMinI (site-call j)
          go (c-alloc k) _  = tt
          go (c-free k)  _  = tt
          go {j} (c-same s) am′ = subst AllocMinI (sym s) am′

module _ (ks : List ℕ) (b rsv : ℕ) (T : AbstractTrace) where
  open Out ks b rsv T

  module _ (em : Emitted P)
           (ks-pos : ∀ k → k ∈ ks → 1 ≤ k)
           (sz     : ∀ q k → (Σ AbstractReg λ ar → fetch T q ≡ just (instr-alloc-heap ar k)) ⊎ (fetch T q ≡ just (instr-free-heap k)) → k ∈ ks)
           (nc     : ∀ q i f → fetch T q ≡ just i → FnCall i f → NotR (e-fn f))
           (nl     : ∀ q i m → fetch T q ≡ just i → once-label-of i ≡ just m → ¬ skip-label ≡ m)
           where
    private
      module E = Emitted em

      rou-image : ∀ ks′ → All ImageI (prim-routines ks′)
      rou-image []        = []
      rou-image (k ∷ ks′) = tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ rou-image ks′

      rou-covered : ∀ ks′ → All CoveredI (prim-routines ks′)
      rou-covered []        = []
      rou-covered (k ∷ ks′) = tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ rou-covered ks′

      rou-tags : ∀ ks′ → All TagI (prim-routines ks′)
      rou-tags []        = []
      rou-tags (k ∷ ks′) = tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ rou-tags ks′

      rou-min : ∀ ks′ → (∀ k → k ∈ ks′ → 1 ≤ k) → All AllocMinI (prim-routines ks′)
      rou-min []        _ = []
      rou-min (k ∷ ks′) p = tt ∷ p k (Data.List.Relation.Unary.Any.here refl) ∷ tt ∷ tt ∷ p k (Data.List.Relation.Unary.Any.here refl) ∷ tt
                          ∷ rou-min ks′ (λ k′ m → p k′ (Data.List.Relation.Unary.Any.there m))

      tail-all : ∀ {Q : AbstractInstr → Set} → All Q P → All Q T
      tail-all (_ ∷ qs) = qs

      map-all : ∀ {Q : AbstractInstr → Set} → (∀ i → Q i → Q (site-call i)) → ∀ (xs : AbstractTrace) → All Q xs → All Q (map site-call xs)
      map-all f []       []       = []
      map-all f (x ∷ xs) (q ∷ qs) = f x q ∷ map-all f xs qs

      skip-all : ∀ {Q : AbstractInstr → Set} → Q (instr-ctrl (c-jmp skip-label)) → All Q (prim-routines ks) → Q (instr-ctrl (c-label skip-label))
               → All Q (skip ks)
      skip-all qj qr ql = qj ∷ Data.List.Relation.Unary.All.Properties.++⁺ qr (ql ∷ [])

    -- (decision B) a compare with 0 as a condition is the program's own: the routines have none, and a called site's
    -- call leaves as little known of the flags as the site did
    private
      rou-nozf : ∀ ks′ → All NoZf (prim-routines ks′)
      rou-nozf []        = []
      rou-nozf (k ∷ ks′) = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ rou-nozf ks′

      guard-site : ∀ z i {t} → Knows z (zfBranch i) → Guard (after z i) t → Guard z (site-call i ∷ t)
      guard-site z i {t} = go (called i)
        where
          moved : ∀ j j′ → after z j ≡ nothing → after z j′ ≡ nothing → Guard (after z j) t → Guard (after z j′) t
          moved j j′ e e′ = subst (λ m → Guard m t) (trans e (sym e′))

          go : ∀ {j} → Called j → Knows z (zfBranch j) → Guard (after z j) t → Guard z (site-call j ∷ t)
          go (c-alloc {ar} k) q g = tt , moved (instr-alloc-heap ar k) (site-call (instr-alloc-heap ar k)) (forgets (instr-alloc-heap ar k) refl (λ _ → refl) z) (forgets (site-call (instr-alloc-heap ar k)) refl (λ _ → refl) z) g
          go (c-free k)       q g = tt , moved (instr-free-heap k) (site-call (instr-free-heap k)) (forgets (instr-free-heap k) refl (λ _ → refl) z) (forgets (site-call (instr-free-heap k)) refl (λ _ → refl) z) g
          go {j} (c-same s)   q g = subst (λ x → Guard z (x ∷ t)) (sym s) (q , g)

      guard-map : ∀ z xs → Guard z xs → Guard z (map site-call xs)
      guard-map z []       g       = tt
      guard-map z (x ∷ xs) (q , g) = guard-site z x q (guard-map (after z x) xs g)

      zf : ZfGuard P′
      zf = tt , guard-++ nothing (skip ks) (map site-call T)
                  (skip-all {NoZf} refl (rou-nozf ks) refl) (guard-map nothing T (proj₂ E.em-zf))

    -- ★ the outlined program is emitted
    emitted : Emitted P′
    emitted = record
      { em-budget = E.em-budget
      ; em-zero   = E.em-zero
      ; em-start  = start
      ; em-image  = tt ∷ Data.List.Relation.Unary.All.Properties.++⁺ (skip-all tt (rou-image ks) tt) (map-all image-site T (tail-all E.em-image))
      ; em-covered = tt ∷ Data.List.Relation.Unary.All.Properties.++⁺ (skip-all tt (rou-covered ks) tt) (map-all covered-site T (tail-all E.em-covered))
      ; em-alloc  = tt ∷ Data.List.Relation.Unary.All.Properties.++⁺ (skip-all tt (rou-min ks ks-pos) tt) (map-all min-site T (tail-all E.em-alloc))
      ; em-tags   = tt ∷ Data.List.Relation.Unary.All.Properties.++⁺ (skip-all tt (rou-tags ks) tt) (map-all tag-site T (tail-all E.em-tags))
      ; em-calls  = calls
      ; em-code   = code
      ; em-guard  = guard
      ; em-leaves = Once.CCC.Codegen.AllocOutlineLeaves.leaves {FS} ks b rsv T E.em-leaves sz nl nc
      ; em-zf     = zf
      }
      where
        start : ∀ k b′ rsv → fetch P′ k ≡ just (instr-ctrl (c-start b′ rsv)) → k ≡ 0
        start k b′ rsv f = go (where-P′ k _ f)
          where go : WhereP′ k (instr-ctrl (c-start b′ rsv)) → k ≡ 0
                go (w-start e _)         = e
                go (w-jmp _ ())
                go (w-rou j _ r)         = ⊥-elim (no-start (rou ks j _ r))
                  where no-start : RouI ks (instr-ctrl (c-start b′ rsv)) → ⊥
                        no-start ()
                go (w-lab _ ())
                go (w-own q i′ _ ft ei)  =
                  ⊥-elim (Data.Nat.Properties.1+n≢0 (E.em-start (suc q) b′ rsv (trans ft (cong just (site-same ei (λ f ()))))))

        no-call : ∀ {i f} → FnCall i f → RouI ks i → ⊥
        no-call fc-fn  ()
        no-call fc-top ()

        calls : ∀ k i f → fetch P′ k ≡ just i → FnCall i f → Σ ℕ (λ j → find-fn P′ f ≡ just j)
        calls k i f fe c = go c (where-P′ k _ fe)
          where
            -- a call of the program's own
            own : ∀ q i′ {x} → FnCall x f → fetch T q ≡ just i′ → site-call i′ ≡ i′ → x ≡ site-call i′ → Σ ℕ (λ j → find-fn P′ f ≡ just j)
            own q i′ cx ft s ei =
              let e₀ = trans ft (cong just (trans (sym s) (sym ei)))
                  (j , fj) = E.em-calls (suc q) _ f e₀ cx
              in _ , trans (find-entry-out (e-fn f) (nc q _ f e₀ cx)) (cong (Data.Maybe.map (d +_)) fj)

            site : ∀ {x} q i′ → FnCall x f → Called i′ → fetch T q ≡ just i′ → x ≡ site-call i′ → Σ ℕ (λ j → find-fn P′ f ≡ just j)
            site q _ fc-fn  (c-alloc k′) ft refl = _ , find-alloc k′ (sz q k′ (inj₁ (_ , ft)))
            site q _ fc-fn  (c-free k′)  ft refl = _ , find-free k′ (sz q k′ (inj₂ ft))
            site q _ fc-top (c-alloc k′) ft ()
            site q _ fc-top (c-free k′)  ft ()
            site q i′ fc-fn  (c-same s)  ft ei   = own q i′ fc-fn ft s ei
            site q i′ fc-top (c-same s)  ft ei   = own q i′ fc-top ft s ei

            go : ∀ {x} → FnCall x f → WhereP′ k x → Σ ℕ (λ j → find-fn P′ f ≡ just j)
            go c (w-rou j _ r)       = ⊥-elim (no-call c (rou ks j _ r))
            go c (w-own q i′ _ ft ei) = site q i′ c (called i′) ft ei
            go fc-fn  (w-start _ ())
            go fc-fn  (w-jmp _ ())
            go fc-fn  (w-lab _ ())
            go fc-top (w-start _ ())
            go fc-top (w-jmp _ ())
            go fc-top (w-lab _ ())

        code : ∀ p (ℓ : LabelId) rd → fetch P′ p ≡ just (instr-load (s-code ℓ) rd) → Σ ℕ (λ j → find-thunk P′ ℓ ≡ just j)
        code p ℓ rd fe = go (where-P′ p _ fe)
          where
            go : WhereP′ p (instr-load (s-code ℓ) rd) → Σ ℕ (λ j → find-thunk P′ ℓ ≡ just j)
            go (w-start _ ())
            go (w-jmp _ ())
            go (w-rou j _ r) = ⊥-elim (no-code (rou ks j _ r))
              where no-code : RouI ks (instr-load (s-code ℓ) rd) → ⊥
                    no-code ()
            go (w-lab _ ())
            go (w-own q i′ _ ft ei) =
              let e₀ = site-same ei (λ f ())
                  (j , fj) = E.em-code (suc q) ℓ rd (trans ft (cong just e₀))
              in _ , trans (find-entry-out (e-thunk ℓ) (λ k → (λ ()) , (λ ()))) (cong (Data.Maybe.map (d +_)) fj)

        guard : GuardAt P′
        guard p ℓ bb fe = go (where-P′ p _ fe)
          where
            G : ℕ → Set
            G q = (Σ LabelId (λ m → fetch P′ q ≡ just (instr-ctrl (c-jmp m))))
                  ⊎ (Σ ℕ (λ b′ → fetch P′ q ≡ just (instr-ctrl (c-ret b′))))
                  ⊎ (fetch P′ q ≡ just (instr-ctrl c-leave))
            go : WhereP′ p (instr-ctrl (c-entry ℓ bb)) → Σ ℕ (λ q → (p ≡ suc q) × G q)
            go (w-start _ ())
            go (w-jmp _ ())
            go (w-rou j pj r) = rg (rou-guard ks j ℓ bb r)
              where
                rg : (j ≡ 0) ⊎ Σ ℕ (λ q → (j ≡ suc q) × fetch (prim-routines ks) q ≡ just (instr-ctrl (c-ret 0))) → Σ ℕ (λ q → (p ≡ suc q) × G q)
                rg (inj₁ refl)            = 1 , pj , inj₁ (skip-label , refl)
                rg (inj₂ (q , refl , fr)) = suc (suc q) , pj , inj₂ (inj₁ (0 , rou-at q _ fr))
            go (w-lab _ ())
            go (w-own q i′ pq ft ei) = own (E.em-guard (suc q) ℓ bb (trans ft (cong just (site-same ei (λ f ())))))
              where
                own : Σ ℕ (λ q₀ → (suc q ≡ suc q₀) × ((Σ LabelId (λ m → fetch P q₀ ≡ just (instr-ctrl (c-jmp m))))
                                                       ⊎ (Σ ℕ (λ b′ → fetch P q₀ ≡ just (instr-ctrl (c-ret b′))))
                                                       ⊎ (fetch P q₀ ≡ just (instr-ctrl c-leave))))
                    → Σ ℕ (λ q′ → (p ≡ suc q′) × G q′)
                own (zero , refl , inj₁ (m , ()))
                own (zero , refl , inj₂ (inj₁ (b′ , ())))
                own (zero , refl , inj₂ (inj₂ ()))
                own (suc q₀ , refl , g) =
                  d + suc q₀ , trans pq (+-suc′ d (suc q₀)) , lift g
                  where
                    +-suc′ : ∀ a c → a + suc c ≡ suc (a + c)
                    +-suc′ = Data.Nat.Properties.+-suc
                    at : ∀ {x} → fetch T q₀ ≡ just x → fetch P′ (d + suc q₀) ≡ just (site-call x)
                    at f = trans (fetch-out q₀) (cong (Data.Maybe.map site-call) f)
                    lift : _ → G (d + suc q₀)
                    lift (inj₁ (m , f))          = inj₁ (m , at f)
                    lift (inj₂ (inj₁ (b′ , f))) = inj₂ (inj₁ (b′ , at f))
                    lift (inj₂ (inj₂ f))         = inj₂ (inj₂ (at f))
