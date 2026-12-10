-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Trampolines (was `VShTramp`, T4b) — plan 0.159, D743 item 4 (the lowering's half of
-- `pv`): ★ THE TRAMPOLINES' SHAPE (`VCode.Compile.Lower.tramp`). A trampoline is one
-- straight code over its cell `c` and argument `as` (its parameters), a
-- block of fresh names `ns`: the cell's words loaded, the cell maybe freed,
-- the block called, a copy's cell rebuilt, the results returned. It has no
-- blocks; its one direct call is its own block's, of the key's widths.
--
-- `tfun-shape` reduces a trampoline's `Shape` to its body's, over the body's
-- names as VARIABLES (`c`, `as`, `ns`, their lengths): each kind's body
-- then needs only its loads' and stores' scoping. The block's call is the
-- hypothesis `CO` (`VShProg` supplies it from the callee's widths).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊓_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Shape.Trampolines (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (LF∙; Nu)
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; VCode; _⨾_; ret; vfree; vcall)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Check.Soundness fmt using (codeT; callI; callsC; allI; callOK)
open import Once.LinCore.VCode.Emit.Names fmt using (refl-ᵇ)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Sub; Closed)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-++ˡ)
open import Data.Maybe.Base using (just; nothing)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; sc-weak; closed-of; mem-++′; _⊆_; ⟨_⟩; _∈ₙ_; ∈h; ∈t; ∈-++ʳ; ∈ₙ-mem; mem-∈ₙ; ⊆-all; ⊆-[]; ⊆-++ˡ; ⊆-ins)
open import Once.LinCore.VCode.Shape.BlockFunction fmt ans bw {FS} using (argW)
open import Once.LinCore.VCode.Compile.Lower fmt bw
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges
import Once.LinCore.VCode.Emit.Vop

private
  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  here-m : ∀ x xs → memN x (x ∷ xs) ≡ true
  here-m x xs = subst (λ z → z ∨ memN x xs ≡ true) (sym (refl-ᵇ x)) refl

  there-m : ∀ n y xs → memN n xs ≡ true → memN n (y ∷ xs) ≡ true
  there-m n y xs m = ∨-r (Data.Nat._≡ᵇ_ n y) m

  len-freshV : ∀ n c → length (proj₁ (freshV n c)) ≡ n
  len-freshV zero    c = refl
  len-freshV (suc n) c = cong suc (len-freshV n (suc c))

  len-take : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (take a ns) ≡ a
  len-take a b ns q = trans (Data.List.Properties.length-take a ns)
                            (trans (cong (a ⊓_) q) (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m+n a b)))

  len-drop : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (drop a ns) ≡ b
  len-drop a b ns q = trans (Data.List.Properties.length-drop a ns) (trans (cong (_∸ a) q) (Data.Nat.Properties.m+n∸m≡n a b))

  ∧-t : ∀ {a} → a ≡ true → a ∧ true ≡ true
  ∧-t refl = refl

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

module T (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) where
  open Lowering U ncty using (seqI; tfun; tramp; recloseIs; nth; liveT; trampCm; trampFm)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)
  open Once.LinCore.VCode.Check.FromShape.P fmt {FS} ldConst k ro VP (Once.LinCore.VCode.Check.LivenessConverges.fix-ok fmt) using (Shape)

  -- (`Shape` in a record: injective, so never unfolded at an unknown function)
  record ShR (g : VFun ℕ) : Set where
    constructor ⟪_⟫
    field sh : Shape g

  S₀ : ℕ → List ℕ
  S₀ _ = []

  ----------------------------------------------------------------------
  -- straight code: plain instructions (no call, no sigop)
  ----------------------------------------------------------------------

  PlainI : VIns ℕ → Set
  PlainI i = callI VP i ≡ true × vopI i ≡ true

  pl-ldN : ∀ p o xs → All PlainI (ldN p o xs)
  pl-ldN p o []       = []
  pl-ldN p o (x ∷ xs) = (refl , refl) ∷ pl-ldN p (suc o) xs

  pl-stN : ∀ p o xs → All PlainI (stN p o xs)
  pl-stN p o []       = []
  pl-stN p o (x ∷ xs) = (refl , refl) ∷ pl-stN p (suc o) xs

  pl-++ : ∀ {is js} → All PlainI is → All PlainI js → All PlainI (is ++ js)
  pl-++ []       b = b
  pl-++ (p ∷ a) b = p ∷ pl-++ a b

  seqI-++ : ∀ is js c → seqI (is ++ js) c ≡ seqI is (seqI js c)
  seqI-++ []       js c = refl
  seqI-++ (i ∷ is) js c = cong (i ⨾_) (seqI-++ is js c)

  codeT-seq : ∀ is c → codeT [] (seqI is c) ≡ codeT [] c
  codeT-seq []       c = refl
  codeT-seq (i ∷ is) c = codeT-seq is c

  calls-seq : ∀ is c → All PlainI is → callsC VP (seqI is c) ≡ callsC VP c
  calls-seq []       c []             = refl
  calls-seq (i ∷ is) c ((p , _) ∷ ps) = trans (cong (_∧ callsC VP (seqI is c)) p) (calls-seq is c ps)

  allI-seq : ∀ is c → All PlainI is → allI vopI (seqI is c) ≡ allI vopI c
  allI-seq []       c []             = refl
  allI-seq (i ∷ is) c ((_ , v) ∷ ps) = trans (cong (_∧ allI vopI (seqI is c)) v) (allI-seq is c ps)

  -- loads from `p` define their names
  sc-ldN : ∀ p o xs D c → p ∈ₙ D → Sc S₀ (xs ++ D) c → Sc S₀ D (seqI (ldN p o xs) c)
  sc-ldN p o []       D c m s = s
  sc-ldN p o (x ∷ xs) D c m s =
    ⊆-all (m ∷ []) , sc-ldN p (suc o) xs (x ∷ D) c (∈t m) (sc-weak S₀ c sw s)
    where
      sw : ∀ n → memN n (x ∷ xs ++ D) ≡ true → memN n (xs ++ x ∷ D) ≡ true
      sw n q = ∈ₙ-mem (go (mem-∈ₙ n (x ∷ xs ++ D) q))
        where
          go : n ∈ₙ (x ∷ xs ++ D) → n ∈ₙ (xs ++ x ∷ D)
          go ∈h     = ∈-++ʳ xs ∈h
          go (∈t r) = side (mem-++′ n xs D (∈ₙ-mem r))
            where
              side : (memN n xs ≡ true) ⊎ (memN n D ≡ true) → n ∈ₙ (xs ++ x ∷ D)
              side (inj₁ a) = mem-∈ₙ n (xs ++ x ∷ D) (mem-++ˡ n xs (x ∷ D) a)
              side (inj₂ b) = ∈-++ʳ xs (∈t (mem-∈ₙ n D b))

  -- stores into `p` of names defined
  sc-stN : ∀ p o xs D c → p ∈ₙ D → xs ⊆ D → Sc S₀ D c → Sc S₀ D (seqI (stN p o xs) c)
  sc-stN p o []       D c m q s = s
  sc-stN p o (x ∷ xs) D c m ⟨ q ⟩ s =
    ⊆-all (m ∷ mem-∈ₙ x D (q x (∈ₙ-mem {x} {x ∷ xs} ∈h)) ∷ [])
    , sc-stN p (suc o) xs D c m ⟨ (λ n r → q n (∈ₙ-mem (∈t (mem-∈ₙ n xs r)))) ⟩ s

  ----------------------------------------------------------------------
  -- ★ a trampoline's shape from its body's, over its names as variables
  ----------------------------------------------------------------------

  BodyOK : ℕ → List ℕ → VCode ℕ → Set
  BodyOK c as cd = Sc S₀ (c ∷ as) cd × codeT [] cd ≡ true × callsC VP cd ≡ true × allI vopI cd ≡ true

  tfun-shape : ∀ j n (body : ℕ → List ℕ → List ℕ → VCode ℕ) m
             → (∀ c as ns → length as ≡ n → length ns ≡ m → BodyOK c as (body c as ns))
             → ShR (tfun j n body m)
  tfun-shape j n body m H =
    let as₀ = proj₁ (freshV n 1) ; ns₀ = proj₁ (freshV m (proj₂ (freshV n 1)))
        ok = H 0 as₀ ns₀ (len-freshV n 1) (len-freshV m (proj₂ (freshV n 1)))
    in ⟪ closed-of (tfun j n body m) S₀ (λ l ()) (proj₁ ok)
         , refl , ∧-t (proj₁ (proj₂ ok)) , ∧-t (proj₁ (proj₂ (proj₂ ok))) , ∧-t (proj₂ (proj₂ (proj₂ ok))) ⟫

  ----------------------------------------------------------------------
  -- ★ each kind's body
  ----------------------------------------------------------------------

  -- a load, a free, the call, its results returned (one-shot body; observation; free)
  body-ldF : ∀ j (c : ℕ) as (xs args rs : List ℕ) wF → args ⊆ (xs ++ c ∷ as)
           → callOK VP (nameOf j) args rs ≡ true
           → BodyOK c as (seqI (ldN c hdr xs ++ vfree c wF ∷ []) (vcall (nameOf j) args rs ⨾ ret rs))
  body-ldF j c as xs args rs wF ar co =
    subst (Sc S₀ (c ∷ as)) (sym (seqI-++ (ldN c hdr xs) (vfree c wF ∷ []) K))
          (sc-ldN c hdr xs (c ∷ as) (vfree c wF ⨾ K) ∈h
                  (⊆-all (∈-++ʳ xs ∈h ∷ []) , (ar , ⊆-++ˡ rs)))
    , codeT-seq is K
    , trans (calls-seq is K pl) (∧-t co)
    , trans (allI-seq is K pl) refl
    where
      K = vcall (nameOf j) args rs ⨾ ret rs
      is = ldN c hdr xs ++ vfree c wF ∷ []
      pl = pl-++ (pl-ldN c hdr xs) ((refl , refl) ∷ [])

  -- a load, the call, its results returned (many-use body)
  body-ld : ∀ j (c : ℕ) as (xs args rs : List ℕ) → args ⊆ (xs ++ c ∷ as)
          → callOK VP (nameOf j) args rs ≡ true
          → BodyOK c as (seqI (ldN c hdr xs) (vcall (nameOf j) args rs ⨾ ret rs))
  body-ld j c as xs args rs ar co =
    sc-ldN c hdr xs (c ∷ as) K ∈h (ar , ⊆-++ˡ rs)
    , codeT-seq (ldN c hdr xs) K
    , trans (calls-seq (ldN c hdr xs) K (pl-ldN c hdr xs)) (∧-t co)
    , trans (allI-seq (ldN c hdr xs) K (pl-ldN c hdr xs)) refl
    where
      K = vcall (nameOf j) args rs ⨾ ret rs

  -- a copy: the contents loaded, copied by the block, a fresh cell of the same code words
  pl-recl : ∀ c w rs qs → All PlainI (recloseIs c w rs qs)
  pl-recl c w rs qs = (refl , refl) ∷ (refl , refl) ∷ (refl , refl) ∷ (refl , refl) ∷ (refl , refl) ∷ (refl , refl)
                      ∷ (refl , refl) ∷ (refl , refl) ∷ (refl , refl) ∷ (refl , refl) ∷ pl-stN (nth qs 0) hdr rs

  sc-recl : ∀ c w rs qs E → c ∈ₙ E → rs ⊆ E → Sc S₀ E (seqI (recloseIs c w rs qs) (ret (nth qs 0 ∷ [])))
  sc-recl c w rs qs E mc ⟨ mr ⟩ =
    ⊆-[]
    , (⊆-all (∈h ∷ ∈h ∷ [])
    , (⊆-all (∈t mc ∷ [])
    , (⊆-all (∈t ∈h ∷ ∈h ∷ [])
    , (⊆-all (∈t (∈t mc) ∷ [])
    , (⊆-all (∈t (∈t ∈h) ∷ ∈h ∷ [])
    , (⊆-all (∈t (∈t (∈t mc)) ∷ [])
    , (⊆-all (∈t (∈t (∈t ∈h)) ∷ ∈h ∷ [])
    , (⊆-all (∈t (∈t (∈t (∈t mc))) ∷ [])
    , (⊆-all (∈t (∈t (∈t (∈t ∈h))) ∷ ∈h ∷ [])
    , sc-stN (nth qs 0) hdr rs E₄ (ret (nth qs 0 ∷ [])) (∈t (∈t (∈t (∈t ∈h))))
             ⟨ (λ n r → ∈ₙ-mem (∈t (∈t (∈t (∈t (∈t (mem-∈ₙ n E (mr n r)))))))) ⟩
             (⊆-all (∈t (∈t (∈t (∈t ∈h))) ∷ [])))))))))))
    where
      E₄ = nth qs 4 ∷ nth qs 3 ∷ nth qs 2 ∷ nth qs 1 ∷ nth qs 0 ∷ E

  body-copy : ∀ j (c : ℕ) as (xs rs qs : List ℕ) w
            → callOK VP (nameOf j) xs rs ≡ true
            → BodyOK c as (seqI (ldN c hdr xs) (vcall (nameOf j) xs rs ⨾ seqI (recloseIs c w rs qs) (ret (nth qs 0 ∷ []))))
  body-copy j c as xs rs qs w co =
    sc-ldN c hdr xs (c ∷ as) K ∈h
      (⊆-++ˡ xs , sc-recl c w rs qs (rs ++ xs ++ c ∷ as) (∈-++ʳ rs (∈-++ʳ xs ∈h)) (⊆-++ˡ rs))
    , trans (codeT-seq (ldN c hdr xs) K) (codeT-seq (recloseIs c w rs qs) (ret (nth qs 0 ∷ [])))
    , trans (calls-seq (ldN c hdr xs) K (pl-ldN c hdr xs))
            (∧-i co (calls-seq (recloseIs c w rs qs) (ret (nth qs 0 ∷ [])) (pl-recl c w rs qs)))
    , trans (allI-seq (ldN c hdr xs) K (pl-ldN c hdr xs)) (allI-seq (recloseIs c w rs qs) (ret (nth qs 0 ∷ [])) (pl-recl c w rs qs))
    where
      K = vcall (nameOf j) xs rs ⨾ seqI (recloseIs c w rs qs) (ret (nth qs 0 ∷ []))

  -- (G1) a flat contents' copy: loaded, a fresh cell of the same words, no call
  body-copyF : ∀ (c : ℕ) as (xs qs : List ℕ) w
             → BodyOK c as (seqI (ldN c hdr xs) (seqI (recloseIs c w xs qs) (ret (nth qs 0 ∷ []))))
  body-copyF c as xs qs w =
    sc-ldN c hdr xs (c ∷ as) K ∈h (sc-recl c w xs qs (xs ++ c ∷ as) (∈-++ʳ xs ∈h) (⊆-++ˡ xs))
    , trans (codeT-seq (ldN c hdr xs) K) (codeT-seq (recloseIs c w xs qs) (ret (nth qs 0 ∷ [])))
    , trans (calls-seq (ldN c hdr xs) K (pl-ldN c hdr xs)) (calls-seq (recloseIs c w xs qs) (ret (nth qs 0 ∷ [])) (pl-recl c w xs qs))
    , trans (allI-seq (ldN c hdr xs) K (pl-ldN c hdr xs)) (allI-seq (recloseIs c w xs qs) (ret (nth qs 0 ∷ [])) (pl-recl c w xs qs))
    where
      K = seqI (recloseIs c w xs qs) (ret (nth qs 0 ∷ []))

  -- (G1) a flat contents' free: loaded, the cell freed, nothing more
  body-freeF : ∀ (c : ℕ) as (xs : List ℕ) wF → BodyOK c as (seqI (ldN c hdr xs ++ vfree c wF ∷ []) (ret []))
  body-freeF c as xs wF =
    subst (Sc S₀ (c ∷ as)) (sym (seqI-++ (ldN c hdr xs) (vfree c wF ∷ []) (ret [])))
          (sc-ldN c hdr xs (c ∷ as) (vfree c wF ⨾ ret []) ∈h (⊆-all (∈-++ʳ xs ∈h ∷ []) , ⊆-[]))
    , codeT-seq is (ret [])
    , calls-seq is (ret []) pl
    , allI-seq is (ret []) pl
    where
      is = ldN c hdr xs ++ vfree c wF ∷ []
      pl = pl-++ (pl-ldN c hdr xs) ((refl , refl) ∷ [])

  ----------------------------------------------------------------------
  -- ★★ EVERY TRAMPOLINE, given its block's call of the key's widths passes (`CO`)
  ----------------------------------------------------------------------

  CallsBlock : ℕ → BSig → Set
  CallsBlock j σ = ∀ as rs → length as ≡ argW σ → length rs ≡ wsz (BSig.cod σ) → callOK VP (nameOf j) as rs ≡ true

  private
    ifAll : ∀ b {xs : List (VFun ℕ)} → All ShR xs → All ShR (if b then xs else [])
    ifAll true  a = a
    ifAll false a = []

    len-app : ∀ (xs ys : List ℕ) {a b} → length xs ≡ a → length ys ≡ b → length (xs ++ ys) ≡ a + b
    len-app xs ys refl refl = Data.List.Properties.length-++ xs

  tr-ok : ∀ {σ} j (κ : Key σ) → CallsBlock j σ → All ShR (tramp j κ)
  tr-ok j (kbody1 {X = X} {A = A} {B = B} ds b γ) CO =
    tfun-shape j (wsz A)
      (λ c as ns → seqI (ldN c hdr (take (wsz X) ns) ++ vfree c (hdr + wsz X) ∷ [])
                        (vcall (nameOf j) (take (wsz X) ns ++ as) (drop (wsz X) ns) ⨾ ret (drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns la ln → body-ldF j c as (take (wsz X) ns) (take (wsz X) ns ++ as) (drop (wsz X) ns) (hdr + wsz X)
                           (⊆-ins (take (wsz X) ns) c as)
                           (CO (take (wsz X) ns ++ as) (drop (wsz X) ns)
                               (len-app (take (wsz X) ns) as (len-take (wsz X) (wsz B) ns ln) la) (len-drop (wsz X) (wsz B) ns ln)))
    ∷ []
  tr-ok j (kbodyω {X = X} {A = A} {B = B} ds b γ) CO =
    tfun-shape j (wsz A)
      (λ c as ns → seqI (ldN c hdr (take (wsz X) ns))
                        (vcall (nameOf j) (take (wsz X) ns ++ as) (drop (wsz X) ns) ⨾ ret (drop (wsz X) ns)))
      (wsz X + wsz B)
      (λ c as ns la ln → body-ld j c as (take (wsz X) ns) (take (wsz X) ns ++ as) (drop (wsz X) ns)
                           (⊆-ins (take (wsz X) ns) c as)
                           (CO (take (wsz X) ns ++ as) (drop (wsz X) ns)
                               (len-app (take (wsz X) ns) as (len-take (wsz X) (wsz B) ns ln) la) (len-drop (wsz X) (wsz B) ns ln)))
    ∷ []
  tr-ok j (kobs ds F S) CO =
    tfun-shape j 0
      (λ c as ns → seqI (ldN c hdr (take (wsz (cty (F , S))) ns) ++ vfree c (hdr + wsz (cty (F , S))) ∷ [])
                        (vcall (nameOf j) (take (wsz (cty (F , S))) ns) (drop (wsz (cty (F , S))) ns) ⨾ ret (drop (wsz (cty (F , S))) ns)))
      (wsz (cty (F , S)) + wsz (LF∙ F (Nu F)))
      (λ c as ns la ln → body-ldF j c as (take (wsz (cty (F , S))) ns) (take (wsz (cty (F , S))) ns) (drop (wsz (cty (F , S))) ns)
                           (hdr + wsz (cty (F , S))) (⊆-++ˡ (take (wsz (cty (F , S))) ns))
                           (CO (take (wsz (cty (F , S))) ns) (drop (wsz (cty (F , S))) ns)
                               (len-take (wsz (cty (F , S))) (wsz (LF∙ F (Nu F))) ns ln) (len-drop (wsz (cty (F , S))) (wsz (LF∙ F (Nu F))) ns ln)))
    ∷ []
  tr-ok j (kcopy T₀) CO = ifAll (liveT j) (trC (flatK? (kcopy T₀)) ∷ [])
    where
    trC : ∀ m → ShR (trampCm j T₀ m)
    trC (just _) = tfun-shape j 0
      (λ c as ns → seqI (ldN c hdr (take (wsz T₀) ns))
                        (seqI (recloseIs c (wsz T₀) (take (wsz T₀) ns) (drop (wsz T₀) ns)) (ret (nth (drop (wsz T₀) ns) 0 ∷ []))))
      (wsz T₀ + 5)
      (λ c as ns la ln → body-copyF c as (take (wsz T₀) ns) (drop (wsz T₀) ns) (wsz T₀))
    trC nothing = tfun-shape j 0
      (λ c as ns → seqI (ldN c hdr (take (wsz T₀) ns))
                        (vcall (nameOf j) (take (wsz T₀) ns) (take (wsz T₀) (drop (wsz T₀) ns))
                         ⨾ seqI (recloseIs c (wsz T₀) (take (wsz T₀) (drop (wsz T₀) ns)) (drop (wsz T₀ + wsz T₀) ns))
                                (ret (nth (drop (wsz T₀ + wsz T₀) ns) 0 ∷ []))))
      (wsz T₀ + wsz T₀ + 5)
      (λ c as ns la ln → body-copy j c as (take (wsz T₀) ns) (take (wsz T₀) (drop (wsz T₀) ns)) (drop (wsz T₀ + wsz T₀) ns) (wsz T₀)
                           (CO (take (wsz T₀) ns) (take (wsz T₀) (drop (wsz T₀) ns))
                               (trans (len-take (wsz T₀) (wsz T₀ + 5) ns (trans ln (Data.Nat.Properties.+-assoc (wsz T₀) (wsz T₀) 5)))
                                      (sym (Data.Nat.Properties.+-identityʳ (wsz T₀))))
                               (len-take (wsz T₀) 5 (drop (wsz T₀) ns)
                                  (trans (Data.List.Properties.length-drop (wsz T₀) ns)
                                         (trans (cong (_∸ wsz T₀) (trans ln (Data.Nat.Properties.+-assoc (wsz T₀) (wsz T₀) 5)))
                                                (Data.Nat.Properties.m+n∸m≡n (wsz T₀) (wsz T₀ + 5)))))))
  tr-ok j (kfree T₀) CO = ifAll (liveT j) (trF (flatK? (kfree T₀)) ∷ [])
    where
    trF : ∀ m → ShR (trampFm j T₀ m)
    trF (just _) = tfun-shape j 0
      (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + wsz T₀) ∷ []) (ret []))
      (wsz T₀)
      (λ c as xs la lx → body-freeF c as xs (hdr + wsz T₀))
    trF nothing = tfun-shape j 0
      (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + wsz T₀) ∷ []) (vcall (nameOf j) xs [] ⨾ ret []))
      (wsz T₀)
      (λ c as xs la lx → body-ldF j c as xs xs [] (hdr + wsz T₀) (⊆-++ˡ xs) (CO xs [] lx refl))
  tr-ok j (kfold ds F alg)     CO = []
  tr-ok j (kbfold ds F q alg)  CO = []
  tr-ok j (ktr1 ds b γ)        CO = []
  tr-ok j (ktrω ds b γ)        CO = []
  tr-ok j (ktro ds F S)        CO = []
  tr-ok j (ktrc X C)           CO = []
  tr-ok j (ktrf X C)           CO = []

  -- ★★ as `Shape`s
  tr-shape : ∀ {σ} j (κ : Key σ) → CallsBlock j σ → All Shape (tramp j κ)
  tr-shape j κ CO = Data.List.Relation.Unary.All.map ShR.sh (tr-ok j κ CO)
