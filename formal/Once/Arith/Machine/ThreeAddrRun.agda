-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddrRun — D643 (plan 0.159): the three-address lowering of a chain
-- (`ThreeAddr.chainCode`) computes it. Generic over the arch: `ThreeAddrSem` is what the proof reads
-- of its machine. That is a state's registers (`get`), the registers a write lands in (`Dst`:
-- riscv64's `zero` ignores one), a run of a list of instructions (`Steps`), what a run keeps besides
-- the registers (`Same`), and one lemma per instruction. ★ `chain-run`: from a state whose operand
-- registers hold the chain's words, the code leaves the chain in `d`. It keeps every register but
-- `d`, the spare and the literal register `spareL` (D762: a `*`, and (prototype) a `/`, `%` or compare, by a
-- literal is formed there): riscv's ops write no other register, so no per-op clobber set.
-- riscv64 instantiates it.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddrRun where

open import Data.Nat.Base using (ℕ; suc; _<_)
open import Data.Integer.Base using (+_)
open import Data.Bool using (true; false; if_then_else_; _∨_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Once.Spec.Word as OnceWord
open import Once.Arith.Machine.Chain using (chain; cadd; csub; cmul; cdiv; crem; ccmp; lword; limm)
open import Once.Arith.CmpOp using (cmp-bit)
open import Once.Arith.Machine.ChainSem using (leafW; opW; restW; chainW; LeafOK; RestOK; ChainOK; leafW-below; opW-below)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr)

record ThreeAddrSem (A : ThreeAddrArch) : Set₁ where
  open ThreeAddrArch A
  field
    bits  : ℕ
    -- (decision 3) the width is at least a bit, so a chain's words stay words (`ChainSem.opW-below`)
    bits-wide : Σ ℕ (λ b → bits ≡ suc b)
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
                × (get s′ t ≡ OnceWord.Width._⊕_ bits (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    subR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (subR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊖_ bits (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    addN-step : ∀ s t a n → Dst t → Σ S (λ s′ → Steps s (addN t a n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊕_ bits (get s a) (OnceWord.Width.fromℤ bits (+ n)))
                × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    subN-step : ∀ s t a n → Dst t → Σ S (λ s′ → Steps s (subN t a n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊖_ bits (get s a) (OnceWord.Width.fromℤ bits (+ n)))
                × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    liN-step  : ∀ s t n → Dst t → Σ S (λ s′ → Steps s (liN t n ∷ []) s′
                × (get s′ t ≡ OnceWord.Width.fromℤ bits (+ n)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    mvR-step  : ∀ s t a → Dst t → Σ S (λ s′ → Steps s (mvR t a ∷ []) s′
                × (get s′ t ≡ get s a) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    mulR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (mulR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊗_ bits (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- (prototype, plan 0.165) `div`, `rem` (total: D055's `/ˢ`, `%ˢ`) and the compare's sequence, into `t`
    divR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (divR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._/ˢ_ bits (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    remR-step : ∀ s t a b → Dst t → Σ S (λ s′ → Steps s (remR t a b ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._%ˢ_ bits (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- (decision 3) on words (D397): `sub; seqz` and the signed compares read them at the width
    cmpR-step : ∀ s o t a b → Dst t → get s a < OnceWord.Width.modulus bits → get s b < OnceWord.Width.modulus bits → Σ S (λ s′ → Steps s (cmpR o t a b) s′
                × (get s′ t ≡ cmp-bit bits o (get s a) (get s b)) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- the literal register takes a write, and is not the spare
    dst-spareL   : Dst spareL
    spare-spareL : eqR spare spareL ≡ false

module Run {A : ThreeAddrArch} (M : ThreeAddrSem A) where
  open ThreeAddrArch A
  open ThreeAddrSem M
  open ThreeAddr A using (nth; readsL; readsR; opOn; opsOn; mvIn; firstC; laterR; chainInto; chainCode)

  -- the registers but `t` and the literal register, as in `s`
  Kept : S → S → Reg → Set
  Kept s s′ t = ∀ r → eqR r t ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r

  Into : S → S → List Ins → Reg → ℕ → Set
  Into s₀ s is t v = Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × Kept s₀ s′ t × Same s₀ s′)

  -- what one instruction's lemma gives (it writes `t` alone)
  One : S → List Ins → Reg → ℕ → Set
  One s is t v = Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)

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

  module O {s is t v} (x : One s is t v) where
    post : S
    post = proj₁ x
    run : Steps s is post
    run = proj₁ (proj₂ x)
    wrote : get post t ≡ v
    wrote = proj₁ (proj₂ (proj₂ x))
    kept : ∀ r → eqR r t ≡ false → get post r ≡ get s r
    kept = proj₁ (proj₂ (proj₂ (proj₂ x)))
    same : Same s post
    same = proj₂ (proj₂ (proj₂ (proj₂ x)))

  -- operand register `i` holds the word `lv i`, a word (D397: below the modulus)
  LV : S → List Reg → (ℕ → ℕ) → ℕ → Set
  LV s rs lv i = (get s (nth rs i) ≡ lv i) × (lv i < OnceWord.Width.modulus bits)

  -- a leaf's word is a word
  leafB : ∀ s rs lv l → LeafOK (LV s rs lv) l → leafW bits lv l < OnceWord.Width.modulus bits
  leafB s rs lv (lword i) h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (lword i) (proj₂ h)
  leafB s rs lv (limm n)  h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (limm n) tt

  -- the bound, carried over an equal word
  below≡ : ∀ {x y} → x ≡ y → y < OnceWord.Width.modulus bits → x < OnceWord.Width.modulus bits
  below≡ e h = subst (λ z → z < OnceWord.Width.modulus bits) (sym e) h

  NoSpare : List Reg → ℕ → Set
  NoSpare rs i = eqR (nth rs i) spare ≡ false

  -- D762: operand register `i` is not the literal register
  NoSpL : List Reg → ℕ → Set
  NoSpL rs i = eqR (nth rs i) spareL ≡ false

  private
    ∨-false : ∀ a b → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
    ∨-false false b e = refl , e
    ∨-false true  b ()

    -- one instruction, its word as `v′`
    one : ∀ {s is t v v′} → v ≡ v′ → One s is t v → Into s s is t v′
    one e x = O.post x , O.run x , trans (O.wrote x) e , (λ r et _ → O.kept x r et) , O.same x

    mvJ : ∀ s t a b → Dst t → eqR a t ≡ b → Into s s (if b then [] else mvR t a ∷ []) t (get s a)
    mvJ s t a true  dt e = s , steps-[] , cong (get s) (sym (eqR-true e)) , (λ r _ _ → refl) , same-refl
    mvJ s t a false dt e = one refl (mvR-step s t a dt)

  mvIn-run : ∀ s t a → Dst t → Into s s (mvIn t a) t (get s a)
  mvIn-run s t a dt = mvJ s t a (eqR a t) dt refl

  -- the literal into the literal register, then an op of `a` and it into `t`
  lit-op : ∀ s t a n (f : ℕ → ℕ → ℕ) {is} → Dst t → eqR a spareL ≡ false
         → (∀ s′ → get s′ a ≡ get s a → get s′ spareL ≡ OnceWord.Width.fromℤ bits (+ n) → One s′ is t (f (get s′ a) (get s′ spareL)))
         → Into s s (liN spareL n ∷ is) t (f (get s a) (OnceWord.Width.fromℤ bits (+ n)))
  lit-op s t a n f dt na k =
    let x₁ = liN-step s spareL n dst-spareL
        x₂ = k (O.post x₁) (O.kept x₁ a na) (O.wrote x₁)
    in O.post x₂ , steps-++ (O.run x₁) (O.run x₂)
      , trans (O.wrote x₂) (cong₂ f (O.kept x₁ a na) (O.wrote x₁))
      , (λ r et el → trans (O.kept x₂ r et) (O.kept x₁ r el)) , same-trans (O.same x₁) (O.same x₂)

  -- one operation, `t := a op l`, with `l`'s word read in `s` (`a` not the literal register)
  opOn-run : ∀ rs lv s t a o l → Dst t → eqR a spareL ≡ false → get s a < OnceWord.Width.modulus bits → LeafOK (LV s rs lv) l
           → Into s s (opOn rs t a (o , l)) t (opW bits o (get s a) (leafW bits lv l))
  opOn-run rs lv s t a cadd (lword j) dt na ba h = one (cong (OnceWord.Width._⊕_ bits (get s a)) (proj₁ h)) (addR-step s t a (nth rs j) dt)
  opOn-run rs lv s t a csub (lword j) dt na ba h = one (cong (OnceWord.Width._⊖_ bits (get s a)) (proj₁ h)) (subR-step s t a (nth rs j) dt)
  opOn-run rs lv s t a cmul (lword j) dt na ba h = one (cong (OnceWord.Width._⊗_ bits (get s a)) (proj₁ h)) (mulR-step s t a (nth rs j) dt)
  opOn-run rs lv s t a cadd (limm n)  dt na ba h = one refl (addN-step s t a n dt)
  opOn-run rs lv s t a csub (limm n)  dt na ba h = one refl (subN-step s t a n dt)
  opOn-run rs lv s t a cmul (limm n)  dt na ba h = lit-op s t a n (OnceWord.Width._⊗_ bits) dt na (λ s′ _ _ → mulR-step s′ t a spareL dt)
  opOn-run rs lv s t a cdiv (lword j) dt na ba h = one (cong (OnceWord.Width._/ˢ_ bits (get s a)) (proj₁ h)) (divR-step s t a (nth rs j) dt)
  opOn-run rs lv s t a crem (lword j) dt na ba h = one (cong (OnceWord.Width._%ˢ_ bits (get s a)) (proj₁ h)) (remR-step s t a (nth rs j) dt)
  opOn-run rs lv s t a cdiv (limm n)  dt na ba h = lit-op s t a n (OnceWord.Width._/ˢ_ bits) dt na (λ s′ _ _ → divR-step s′ t a spareL dt)
  opOn-run rs lv s t a crem (limm n)  dt na ba h = lit-op s t a n (OnceWord.Width._%ˢ_ bits) dt na (λ s′ _ _ → remR-step s′ t a spareL dt)
  opOn-run rs lv s t a (ccmp o) (lword j) dt na ba h = one (cong (cmp-bit bits o (get s a)) (proj₁ h)) (cmpR-step s o t a (nth rs j) dt ba (below≡ (proj₁ h) (proj₂ h)))
  opOn-run rs lv s t a (ccmp o) (limm n)  dt na ba h = lit-op s t a n (cmp-bit bits o) dt na (λ s′ ea el → cmpR-step s′ o t a spareL dt (below≡ ea ba) (below≡ el (leafB s rs lv (limm n) tt)))

  -- a leaf that does not read `t`, after a run that wrote only `t` and the literal register
  leaf-kept : ∀ rs lv s₀ s t l → Kept s₀ s t → readsL rs t l ≡ false → LeafOK (NoSpL rs) l → LeafOK (LV s₀ rs lv) l
            → LeafOK (LV s rs lv) l
  leaf-kept rs lv s₀ s t (lword i) kp rl nl h = trans (kp (nth rs i) rl nl) (proj₁ h) , proj₂ h
  leaf-kept rs lv s₀ s t (limm n)  kp rl nl h = tt

  opsOn-run : ∀ rs lv s₀ s t os acc → Dst t → eqR t spareL ≡ false → Same s₀ s → Kept s₀ s t → get s t ≡ acc
            → acc < OnceWord.Width.modulus bits
            → RestOK (LV s₀ rs lv) os → RestOK (NoSpL rs) os → readsR rs t os ≡ false
            → Into s₀ s (opsOn rs t os) t (restW bits lv acc os)
  opsOn-run rs lv s₀ s t []             acc dt tl sm kp g ab _          _          _  = s , steps-[] , g , kp , sm
  opsOn-run rs lv s₀ s t ((o , l) ∷ os) acc dt tl sm kp g ab (hl , hos) (nl , nos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      rl = proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)
      ros = proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)
      m₁ = opOn-run rs lv s t t o l dt tl (below≡ g ab) (leaf-kept rs lv s₀ s t l kp rl nl hl)
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s₀ M₁.post t os (opW bits o acc (leafW bits lv l)) dt tl
             (same-trans sm M₁.same) (λ r e el → trans (M₁.kept r e el) (kp r e el))
             (trans M₁.wrote (cong (λ x → opW bits o x (leafW bits lv l)) g))
             (opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o acc (leafW bits lv l) ab (leafB s₀ rs lv l hl)) hos nos ros
      module M₂ = I m₂

  -- the chain's first operand and its operations, into `t`
  firstC-run : ∀ rs lv s t f os → Dst t → eqR t spareL ≡ false → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os
             → LeafOK (NoSpL rs) f → RestOK (NoSpL rs) os → laterR rs t f os ≡ false
             → Into s s (firstC rs t f os) t (chainW bits lv (chain f os))
  firstC-run rs lv s t (lword i) [] dt tl hf _ _ _ _ =
    let x = mvIn-run s t (nth rs i) dt
    in proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) (proj₁ hf) , proj₂ (proj₂ (proj₂ x))
  firstC-run rs lv s t (lword i) ((o , l) ∷ os) dt tl hf (hl , hos) nf (nl , nos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      m₁ = opOn-run rs lv s t (nth rs i) o l dt nf (below≡ (proj₁ hf) (proj₂ hf)) hl
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os (opW bits o (lv i) (leafW bits lv l)) dt tl M₁.same M₁.kept
             (trans M₁.wrote (cong (λ x → opW bits o x (leafW bits lv l)) (proj₁ hf)))
             (opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o (lv i) (leafW bits lv l) (proj₂ hf) (leafB s rs lv l hl)) hos nos rd
      module M₂ = I m₂
  firstC-run rs lv s t (limm n) os dt tl _ hos _ nos rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      m₁ = one refl (liN-step s t n dt)
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os (leafW bits lv (limm n)) dt tl M₁.same M₁.kept M₁.wrote (leafB s rs lv (limm n) tt) hos nos rd
      module M₂ = I m₂

  -- the chain into `t`, then `t` into `d`
  chainInto-run : ∀ rs lv s d t f os → Dst d → Dst t → eqR t spareL ≡ false → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os
    → LeafOK (NoSpL rs) f → RestOK (NoSpL rs) os → laterR rs t f os ≡ false
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os dd dt tl hf hos nf nos rd =
    M₂.post , steps-++ M₁.run M₂.run , trans M₂.wrote M₁.wrote
      , (λ r ed et el → trans (M₂.kept r ed el) (M₁.kept r et el)) , same-trans M₁.same M₂.same
    where
      m₁ = firstC-run rs lv s t f os dt tl hf hos nf nos rd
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
  chain-run : ∀ rs lv s d c → Dst d → Dst spare → eqR d spareL ≡ false
    → ChainOK (LV s rs lv) c → ChainOK (NoSpare rs) c → ChainOK (NoSpL rs) c
    → Σ S (λ s′ → Steps s (chainCode rs d c) s′ × (get s′ d ≡ chainW bits lv c)
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
  chain-run rs lv s d (chain f os) dd dsp dl (hf , hos) (_ , hns) (nf , nos) = sw (laterR rs d f os) refl
    where
      sw : ∀ b → laterR rs d f os ≡ b
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ = chainInto-run rs lv s d spare f os dd dsp spare-spareL hf hos nf nos (later-nospare rs f os hns)
      sw false e =
        let x = chainInto-run rs lv s d d f os dd dd dl hf hos nf nos e
        in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x)) , (λ r ed _ el → proj₁ (proj₂ (proj₂ (proj₂ x))) r ed ed el) , proj₂ (proj₂ (proj₂ (proj₂ x)))
