-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddrRun — D643 (plan 0.159): the three-address lowering of a chain
-- (`ThreeAddr.chainCode`) computes it. Generic over the arch: `ThreeAddrSem` is what the proof reads
-- of its machine. That is a state's registers (`get`), the registers a write lands in (`Dst`:
-- riscv64's `zero` ignores one), a run of a list of instructions (`Steps`), what a run keeps besides
-- the registers (`Same`), and one lemma per instruction. ★ `chain-run`: from a state whose operand
-- registers hold the chain's words, the code leaves the chain in `d`. It keeps every register but
-- `d` and the spare. riscv64 instantiates it.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddrRun where

open import Data.Nat using (ℕ)
open import Data.Integer using (+_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Unit using (⊤; tt)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
import Once.Spec.Word as OnceWord
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; Leaf; lword; limm)
open import Once.Arith.Machine.ChainSem using (leafW; opW; restW; chainW; LeafOK; RestOK; ChainOK)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr)

record ThreeAddrSem (A : ThreeAddrArch) : Set₁ where
  open ThreeAddrArch A
  field
    tn    : TargetNum
    S     : Set
    get   : S → Reg → ℕ
    Dst   : Reg → Set
    Same       : S → S → Set
    same-refl  : ∀ {s} → Same s s
    same-trans : ∀ {s₁ s₂ s₃} → Same s₁ s₂ → Same s₂ s₃ → Same s₁ s₃
    Steps    : S → List Ins → S → Set
    steps-[] : ∀ {s} → Steps s [] s
    steps-++ : ∀ {s₁ s₂ s₃ is js} → Steps s₁ is s₂ → Steps s₂ js s₃ → Steps s₁ (is ++ js) s₃
    eqR-true : ∀ {a b} → eqR a b ≡ true → a ≡ b
    -- each instruction writes `t` and keeps the other registers
    addR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (addR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊕_ (TargetNum.int-bits tn) (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    subR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (subR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊖_ (TargetNum.int-bits tn) (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    addN-step : ∀ s t a n → Dst t → Σ S (λ s′ → Steps s (addN t a n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊕_ (TargetNum.int-bits tn) (get s a) (OnceWord.Width.fromℤ (TargetNum.int-bits tn) (+ n)))
                × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    subN-step : ∀ s t a n → Dst t → Σ S (λ s′ → Steps s (subN t a n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊖_ (TargetNum.int-bits tn) (get s a) (OnceWord.Width.fromℤ (TargetNum.int-bits tn) (+ n)))
                × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    liN-step  : ∀ s t n → Dst t → Σ S (λ s′ → Steps s (liN t n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width.fromℤ (TargetNum.int-bits tn) (+ n)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    mvR-step  : ∀ s t a → Dst t → Σ S (λ s′ → Steps s (mvR t a ∷ []) s′
                × (get s′ t ≡ get s a) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)

module Run {A : ThreeAddrArch} (M : ThreeAddrSem A) where
  open ThreeAddrArch A
  open ThreeAddrSem M
  open ThreeAddr A using (nth; readsL; readsR; opOn; opsOn; mvIn; firstC; laterR; chainInto; chainCode)

  Kept : S → S → Reg → Set
  Kept s s′ t = ∀ r → eqR r t ≡ false → get s′ r ≡ get s r

  Into : S → S → List Ins → Reg → ℕ → Set
  Into s₀ s is t v = Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × Kept s₀ s′ t × Same s₀ s′)

  module I {s₀ s is t v} (x : Into s₀ s is t v) where
    post : S
    post = proj₁ x
    run : Steps s is post
    run = proj₁ (proj₂ x)
    wrote : get post t ≡ v
    wrote = proj₁ (proj₂ (proj₂ x))
    kept : Kept s₀ post t
    kept = proj₁ (proj₂ (proj₂ (proj₂ x)))
    same : Same s₀ post
    same = proj₂ (proj₂ (proj₂ (proj₂ x)))

  -- operand register `i` holds the word `lv i`
  LV : S → List Reg → (ℕ → ℕ) → ℕ → Set
  LV s rs lv i = get s (nth rs i) ≡ lv i

  NoSpare : List Reg → ℕ → Set
  NoSpare rs i = eqR (nth rs i) spare ≡ false

  private
    ∨-false : ∀ a b → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
    ∨-false false b e = refl , e
    ∨-false true  b ()

    mvJ : ∀ s t a b → Dst t → eqR a t ≡ b → Into s s (if b then [] else mvR t a ∷ []) t (get s a)
    mvJ s t a true  dt e = s , steps-[] , cong (get s) (sym (eqR-true e)) , (λ r _ → refl) , same-refl
    mvJ s t a false dt e = mvR-step s t a dt

  mvIn-run : ∀ s t a → Dst t → Into s s (mvIn t a) t (get s a)
  mvIn-run s t a dt = mvJ s t a (eqR a t) dt refl

  -- one operation, `t := a op l`, with `l`'s word read in `s`
  opOn-run : ∀ rs lv s t a o l → Dst t → LeafOK (LV s rs lv) l → Into s s (opOn rs t a (o , l) ∷ []) t (opW tn o (get s a) (leafW tn lv l))
  opOn-run rs lv s t a cadd (lword j) dt h =
    let x = addR-step s t a (nth rs j) dt
    in proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) (cong (OnceWord.Width._⊕_ (TargetNum.int-bits tn) (get s a)) h) , proj₂ (proj₂ (proj₂ x))
  opOn-run rs lv s t a csub (lword j) dt h =
    let x = subR-step s t a (nth rs j) dt
    in proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) (cong (OnceWord.Width._⊖_ (TargetNum.int-bits tn) (get s a)) h) , proj₂ (proj₂ (proj₂ x))
  opOn-run rs lv s t a cadd (limm n) dt h = addN-step s t a n dt
  opOn-run rs lv s t a csub (limm n) dt h = subN-step s t a n dt

  -- a leaf that does not read `t`, after a run that wrote only `t`
  leaf-kept : ∀ rs lv s₀ s t l → Kept s₀ s t → readsL rs t l ≡ false → LeafOK (LV s₀ rs lv) l → LeafOK (LV s rs lv) l
  leaf-kept rs lv s₀ s t (lword i) kp rl h = trans (kp (nth rs i) rl) h
  leaf-kept rs lv s₀ s t (limm n)  kp rl h = tt

  opsOn-run : ∀ rs lv s₀ s t os acc → Dst t → Same s₀ s → Kept s₀ s t → get s t ≡ acc
            → RestOK (LV s₀ rs lv) os → readsR rs t os ≡ false → Into s₀ s (opsOn rs t os) t (restW tn lv acc os)
  opsOn-run rs lv s₀ s t []             acc dt sm kp g _          _  = s , steps-[] , g , kp , sm
  opsOn-run rs lv s₀ s t ((o , l) ∷ os) acc dt sm kp g (hl , hos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      rl = proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)
      ros = proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)
      m₁ = opOn-run rs lv s t t o l dt (leaf-kept rs lv s₀ s t l kp rl hl)
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s₀ M₁.post t os (opW tn o acc (leafW tn lv l)) dt
             (same-trans sm M₁.same) (λ r e → trans (M₁.kept r e) (kp r e))
             (trans M₁.wrote (cong (λ x → opW tn o x (leafW tn lv l)) g)) hos ros
      module M₂ = I m₂

  -- the chain's first operand and its operations, into `t`
  firstC-run : ∀ rs lv s t f os → Dst t → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → laterR rs t f os ≡ false
             → Into s s (firstC rs t f os) t (chainW tn lv (chain f os))
  firstC-run rs lv s t (lword i) [] dt hf _ _ =
    let x = mvIn-run s t (nth rs i) dt
    in proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) hf , proj₂ (proj₂ (proj₂ x))
  firstC-run rs lv s t (lword i) ((o , l) ∷ os) dt hf (hl , hos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      m₁ = opOn-run rs lv s t (nth rs i) o l dt hl
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os (opW tn o (lv i) (leafW tn lv l)) dt M₁.same M₁.kept
             (trans M₁.wrote (cong (λ x → opW tn o x (leafW tn lv l)) hf)) hos rd
      module M₂ = I m₂
  firstC-run rs lv s t (limm n) os dt _ hos rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      m₁ = liN-step s t n dt
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os (leafW tn lv (limm n)) dt M₁.same M₁.kept M₁.wrote hos rd
      module M₂ = I m₂

  -- the chain into `t`, then `t` into `d`
  chainInto-run : ∀ rs lv s d t f os → Dst d → Dst t → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → laterR rs t f os ≡ false
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW tn lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os dd dt hf hos rd =
    M₂.post , steps-++ M₁.run M₂.run , trans M₂.wrote M₁.wrote , (λ r ed et → trans (M₂.kept r ed) (M₁.kept r et)) , same-trans M₁.same M₂.same
    where
      m₁ = firstC-run rs lv s t f os dt hf hos rd
      module M₁ = I m₁
      m₂ = mvIn-run M₁.post d t dd
      module M₂ = I m₂

  private
    leaf-nospare : ∀ rs l → LeafOK (NoSpare rs) l → readsL rs spare l ≡ false
    leaf-nospare rs (lword i) h = h
    leaf-nospare rs (limm n)  h = refl

    rest-nospare : ∀ rs os → RestOK (NoSpare rs) os → readsR rs spare os ≡ false
    rest-nospare rs []             _        = refl
    rest-nospare rs ((_ , l) ∷ os) (h , hs) = cong₂ _∨_ (leaf-nospare rs l h) (rest-nospare rs os hs)

    later-nospare : ∀ rs f os → RestOK (NoSpare rs) os → laterR rs spare f os ≡ false
    later-nospare rs (lword i) []       _  = refl
    later-nospare rs (lword i) (o ∷ os) hs = rest-nospare rs os (proj₂ hs)
    later-nospare rs (limm n)  os       hs = rest-nospare rs os hs

  -- ★ the lowering of a chain computes it
  chain-run : ∀ rs lv s d c → Dst d → Dst spare → ChainOK (LV s rs lv) c → ChainOK (NoSpare rs) c
    → Σ S (λ s′ → Steps s (chainCode rs d c) s′ × (get s′ d ≡ chainW tn lv c)
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → get s′ r ≡ get s r) × Same s s′)
  chain-run rs lv s d (chain f os) dd dsp (hf , hos) (_ , hns) = sw (laterR rs d f os) refl
    where
      sw : ∀ b → laterR rs d f os ≡ b
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW tn lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ = chainInto-run rs lv s d spare f os dd dsp hf hos (later-nospare rs f os hns)
      sw false e =
        let x = chainInto-run rs lv s d d f os dd dd hf hos e
        in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x)) , (λ r ed _ → proj₁ (proj₂ (proj₂ (proj₂ x))) r ed ed) , proj₂ (proj₂ (proj₂ (proj₂ x)))
