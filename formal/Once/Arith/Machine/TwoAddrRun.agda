-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.TwoAddrRun — D643 (plan 0.159): the two-address lowering of a chain
-- (`TwoAddr.chainCode`) computes it. Generic over the arch: `TwoAddrSem` is what the proof reads of
-- its machine. That is a state's registers (`get`) and operands' words (`val`), a run of a list of
-- instructions (`Steps`), what a run keeps besides the registers (`Same`: the memory, …), and one
-- lemma each for `mov`, `add`, `sub` and `imul` (D762) into a register, and (prototype, plan 0.165) for the
-- arch's divide by a literal and its compare, each with the registers its code writes besides its target
-- (`clob`: the arch's data, stated once). ★ `chain-run`: from a state whose operands hold the chain's words,
-- the code leaves the chain (`ChainSem.chainW`) in `d`. It keeps every register but `d`, the spare and the
-- chain's ops' clobbers (`clobC`), and keeps what `Same` keeps. An operand must read neither the spare nor a
-- clobber; every divisor is a literal ≥ 1 (`safeL`) below the immediate bound. Each x86 instantiates it.
------------------------------------------------------------------------

module Once.Arith.Machine.TwoAddrRun where

open import Data.Nat using (ℕ; suc; zero; _<_)
import Data.Nat.Properties
open import Data.Integer.Base using (+_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Once.Spec.Word as OnceWord
import Once.Word
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; safeL; divL)
open import Once.Arith.Machine.ChainSem using (leafW; opW; restW; chainW; LeafOK; RestOK; ChainOK; LeafP; RestP; ChainP; Below; leafW-below; opW-below)
open import Once.Arith.CmpOp using (cmp-bit)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)

-- registers as lists: `r` one of `K`; operand `o` reads one of `K`
module Regs (A : TwoAddrArch) where
  open TwoAddrArch A

  inR : Reg → List Reg → Bool
  inR r []       = false
  inR r (x ∷ xs) = eqR r x ∨ inR r xs

  readsK : Opnd → List Reg → Bool
  readsK o []       = false
  readsK o (x ∷ xs) = readsO o x ∨ readsK o xs

  -- an operand that reads exactly register `b`
  readsK-eq : ∀ o b → (∀ x → readsO o x ≡ eqR b x) → ∀ K → readsK o K ≡ inR b K
  readsK-eq o b h []      = refl
  readsK-eq o b h (x ∷ K) = cong₂ _∨_ (h x) (readsK-eq o b h K)

  -- `divI`'s flag: the remainder (`true`) or the quotient
  divOp : Bool → COp
  divOp false = cdiv
  divOp true  = crem

record TwoAddrSem (A : TwoAddrArch) : Set₁ where
  open TwoAddrArch A
  open Regs A
  field
    bits  : ℕ
    -- (decision 3) the width is at least a bit, so a chain's words stay words (`ChainSem.opW-below`)
    bits-wide : Σ ℕ (λ b → bits ≡ suc b)
    S     : Set
    get   : S → Reg → ℕ
    val   : S → Opnd → Maybe ℕ
    Same       : S → S → Set
    same-refl  : ∀ {s} → Same s s
    same-trans : ∀ {s₁ s₂ s₃} → Same s₁ s₂ → Same s₂ s₃ → Same s₁ s₃
    Steps    : S → List Ins → S → Set
    steps-[] : ∀ {s} → Steps s [] s
    steps-++ : ∀ {s₁ s₂ s₃ is js} → Steps s₁ is s₂ → Steps s₂ js s₃ → Steps s₁ (is ++ js) s₃
    eqR-true   : ∀ {a b} → eqR a b ≡ true → a ≡ b
    regOf-just : ∀ {o r} → regOf o ≡ just r → o ≡ regO r
    val-reg : ∀ s r → val s (regO r) ≡ just (get s r)
    val-imm : ∀ s n → val s (immO n) ≡ just (OnceWord.Width.fromℤ bits (+ n))
    -- the operands whose word is the registers' and what `Same` keeps (x86: no `rip`-relative one)
    Stable   : Opnd → Set
    -- such an operand that reads none of `K` keeps its word through a run that keeps the registers outside `K`
    val-keep : ∀ {s s′} o K → Stable o → readsK o K ≡ false → Same s s′ → (∀ r′ → inR r′ K ≡ false → get s′ r′ ≡ get s r′)
             → val s′ o ≡ val s o
    -- ★ the registers an op's code into `t` writes besides `t` (x86: `idiv`'s fixed registers, `setcc`'s byte)
    clob : COp → Reg → List Reg
    mov-step : ∀ s t o v → val s o ≡ just v
             → Σ S (λ s′ → Steps s (movI (regO t) o ∷ []) s′ × (get s′ t ≡ v)
                         × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    add-step : ∀ s t o v → val s o ≡ just v
             → Σ S (λ s′ → Steps s (addI (regO t) o ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊕_ bits (get s t) v)
                         × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    sub-step : ∀ s t o v → val s o ≡ just v
             → Σ S (λ s′ → Steps s (subI (regO t) o ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊖_ bits (get s t) v)
                         × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    mul-step : ∀ s t o v → val s o ≡ just v
             → Σ S (λ s′ → Steps s (mulI t o ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊗_ bits (get s t) v)
                         × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    immOf-just : ∀ {o n} → immOf o ≡ just n → o ≡ immO n
    -- (plan 0.159 C11) the three-address forms: the answer in another register than its operand
    addR3-step : ∀ s t a b
               → Σ S (λ s′ → Steps s (addR3 t a b ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊕_ bits (get s a) (get s b))
                           × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    addN3-step : ∀ s t a k
               → Σ S (λ s′ → Steps s (addN3 t a k ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊕_ bits (get s a) (OnceWord.Width.fromℤ bits (+ k)))
                           × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    mulN3-step : ∀ s t a n
               → Σ S (λ s′ → Steps s (mulN3 t a n ∷ []) s′ × (get s′ t ≡ OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ n)))
                           × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- `t := a · n + k`, `n` a factor an address takes
    scaleN3-step : ∀ s t a n k → scaled n ≡ true
                 → Σ S (λ s′ → Steps s (scaleN3 t a n k ∷ []) s′
                             × (get s′ t ≡ OnceWord.Width._⊕_ bits (OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ n))) (OnceWord.Width.fromℤ bits (+ k)))
                             × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- `t := a + b + k`
    addRK3-step : ∀ s t a b k
                → Σ S (λ s′ → Steps s (addRK3 t a b k ∷ []) s′
                            × (get s′ t ≡ OnceWord.Width._⊕_ bits (OnceWord.Width._⊕_ bits (get s a) (get s b)) (OnceWord.Width.fromℤ bits (+ k)))
                            × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- `t := a / n` or `a % n`, `n` a literal ≥ 1 below the bound, of a word (D397)
    div-step : ∀ s t a k b → suc k < imm-bound → get s a < OnceWord.Width.modulus bits
             → Σ S (λ s′ → Steps s (divI t a (suc k) b) s′ × (get s′ t ≡ opW bits (divOp b) (get s a) (OnceWord.Width.fromℤ bits (+ suc k)))
                         × (∀ r → eqR r t ≡ false → inR r (clob (divOp b) t) ≡ false → get s′ r ≡ get s r) × Same s s′)
    -- (prototype) `t := (t o src)` as a 0/1 word
    -- (decision 3) on words (D397): a signed compare reads them at the width
    cmp-step : ∀ s t o src v → val s src ≡ just v → get s t < OnceWord.Width.modulus bits → v < OnceWord.Width.modulus bits
             → Σ S (λ s′ → Steps s (cmpI o t src) s′ × (get s′ t ≡ cmp-bit bits o (get s t) v)
                         × (∀ r → eqR r t ≡ false → inR r (clob (ccmp o) t) ≡ false → get s′ r ≡ get s r) × Same s s′)

module Run {A : TwoAddrArch} (M : TwoAddrSem A) where
  open TwoAddrArch A
  open Regs A
  open TwoAddrSem M
  open TwoAddr A using (nth; opnd; readsL; readsR; swap1; swap; movReg; movIn; Step; op; scale; sum; steps; addOn; sumOn; mulOn; opOn; stepOn; stepsOn; firstOn; chainInto; startsIn; past1; readLate; chainSwapped; chainCode)

  -- the registers but `t` and those of `K`, as in `s`
  Kept : S → S → Reg → List Reg → Set
  Kept s s′ t K = ∀ r → eqR r t ≡ false → inR r K ≡ false → get s′ r ≡ get s r

  -- a run of `is` from `s` that leaves `v` in `t`, the rest but `K` as in `s₀`
  Into : S → S → List Ins → Reg → List Reg → ℕ → Set
  Into s₀ s is t K v = Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × Kept s₀ s′ t K × Same s₀ s′)

  module I {s₀ s is t} (K : List Reg) {v} (x : Into s₀ s is t K v) where
    post : S
    post = proj₁ x
    run : Steps s is post
    run = proj₁ (proj₂ x)
    wrote : get post t ≡ v
    wrote = proj₁ (proj₂ (proj₂ x))
    kept : Kept s₀ post t K
    kept = proj₁ (proj₂ (proj₂ (proj₂ x)))
    same : Same s₀ post
    same = proj₂ (proj₂ (proj₂ (proj₂ x)))

  -- operand `i` is stable and holds the word `lv i`, a word (D397: below the modulus)
  LV : S → List Opnd → (ℕ → ℕ) → ℕ → Set
  LV s rs lv i = Stable (nth rs i) × (val s (nth rs i) ≡ just (lv i)) × (lv i < OnceWord.Width.modulus bits)

  -- a leaf's word is a word
  leafB : ∀ s rs lv l → LeafOK (LV s rs lv) l → leafW bits lv l < OnceWord.Width.modulus bits
  leafB s rs lv (lword i) h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (lword i) (proj₂ (proj₂ h))
  leafB s rs lv (limm n)  h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (limm n) tt

  -- operand `i` does not read the spare
  NoSpare : List Opnd → ℕ → Set
  NoSpare rs i = readsO (nth rs i) spare ≡ false

  -- operand `i` reads none of `K`
  NoClob : List Opnd → List Reg → ℕ → Set
  NoClob rs K i = readsK (nth rs i) K ≡ false

  -- the ops' clobbers, into `t`
  clobs : Reg → List (COp × Leaf) → List Reg
  clobs t []             = []
  clobs t ((o , _) ∷ os) = clob o t ++ clobs t os

  -- `K` covers the ops' clobbers
  Cov : List Reg → Reg → List (COp × Leaf) → Set
  Cov K t os = ∀ r → inR r K ≡ false → inR r (clobs t os) ≡ false

  private
    just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    ∨-false : ∀ a b → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
    ∨-false false b e = refl , e
    ∨-false true  b ()

    inR-++ : ∀ r xs ys → inR r (xs ++ ys) ≡ false → (inR r xs ≡ false) × (inR r ys ≡ false)
    inR-++ r []       ys e = refl , e
    inR-++ r (x ∷ xs) ys e =
      cong₂ _∨_ (proj₁ (∨-false (eqR r x) (inR r (xs ++ ys)) e)) (proj₁ (inR-++ r xs ys (proj₂ (∨-false (eqR r x) (inR r (xs ++ ys)) e))))
      , proj₂ (inR-++ r xs ys (proj₂ (∨-false (eqR r x) (inR r (xs ++ ys)) e)))

    -- a write of `t` alone, as an `Into` at any `K`
    wide : ∀ {s is t v} K → Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
         → Into s s is t K v
    wide K (s′ , st , w , kp , sm) = s′ , st , w , (λ r e _ → kp r e) , sm

    -- a write of `t` and of the op's clobbers, `K` covering them
    clobW : ∀ {s is t v} K C → (∀ r → inR r K ≡ false → inR r C ≡ false)
          → Σ S (λ s′ → Steps s is s′ × (get s′ t ≡ v) × (∀ r → eqR r t ≡ false → inR r C ≡ false → get s′ r ≡ get s r) × Same s s′)
          → Into s s is t K v
    clobW K C cv (s′ , st , w , kp , sm) = s′ , st , w , (λ r e c → kp r e (cv r c)) , sm

    movJ : ∀ s t K r o v b → eqR r t ≡ b → o ≡ regO r → val s o ≡ just v → Into s s (if b then [] else movI (regO t) o ∷ []) t K v
    movJ s t K r o v true  e oe ve =
      s , steps-[] , just-inj (trans (sym (val-reg s t)) (trans (cong (λ q → val s (regO q)) (sym (eqR-true e))) (trans (cong (val s) (sym oe)) ve)))
        , (λ r′ _ _ → refl) , same-refl
    movJ s t K r o v false e oe ve = wide K (mov-step s t o v ve)

    movReg-run : ∀ s t K (mr : Maybe Reg) o v → regOf o ≡ mr → val s o ≡ just v → Into s s (movReg t mr o) t K v
    movReg-run s t K (just r) o v e ve = movJ s t K r o v (eqR r t) refl (regOf-just e) ve
    movReg-run s t K nothing  o v e ve = wide K (mov-step s t o v ve)

  movIn-run : ∀ s t K o v → val s o ≡ just v → Into s s (movIn t o) t K v
  movIn-run s t K o v ve = movReg-run s t K (regOf o) o v refl ve

  opnd-val : ∀ s rs lv l → LeafOK (LV s rs lv) l → val s (opnd rs l) ≡ just (leafW bits lv l)
  opnd-val s rs lv (lword i) h = proj₁ (proj₂ h)
  opnd-val s rs lv (limm n)  _ = val-imm s n

  -- an operand that reads neither `t` nor `K`, after a run that wrote only those
  opnd-kept : ∀ rs lv s₀ s t K l → Same s₀ s → Kept s₀ s t K → readsL rs t l ≡ false → LeafOK (NoClob rs K) l
            → LeafOK (LV s₀ rs lv) l → val s (opnd rs l) ≡ just (leafW bits lv l)
  opnd-kept rs lv s₀ s t K (lword i) sm kp rl nc h =
    trans (val-keep (nth rs i) (t ∷ K) (proj₁ h) (cong₂ _∨_ rl nc) sm
             (λ r′ e → kp r′ (proj₁ (∨-false (eqR r′ t) (inR r′ K) e)) (proj₂ (∨-false (eqR r′ t) (inR r′ K) e))))
          (proj₁ (proj₂ h))
  opnd-kept rs lv s₀ s t K (limm n)  sm kp rl nc h = val-imm s n

  -- a first part from `s`, then the rest from where it left
  then : ∀ {s₀ s is js t K v w} → Same s₀ s → Kept s₀ s t K → (x : Into s s is t K v)
       → (Same s₀ (I.post K x) → Kept s₀ (I.post K x) t K → get (I.post K x) t ≡ v → Into s₀ (I.post K x) js t K w)
       → Into s₀ s (is ++ js) t K w
  then {K = K} sm kp x k =
    let y = k (same-trans sm (I.same K x)) (λ r e c → trans (I.kept K x r e c) (kp r e c)) (I.wrote K x)
    in I.post K y , steps-++ (I.run K x) (I.run K y) , I.wrote K y , I.kept K y , I.same K y

  ----------------------------------------------------------------------
  -- ★ how the operations are grouped into steps (`TwoAddr.steps`), the one place its cases are listed
  ----------------------------------------------------------------------

  data Merge : List (COp × Leaf) → List Step → Set where
    m-[]  : Merge [] []
    m-op  : ∀ {o l os ss} → Merge os ss → Merge ((o , l) ∷ os) (op o l ∷ ss)
    -- a product by a factor an address takes, alone or with the literal added to it
    m-sc  : ∀ {n os ss} → scaled n ≡ true → Merge os ss → Merge ((cmul , limm n) ∷ os) (scale n 0 ∷ ss)
    m-sca : ∀ {n k os ss} → scaled n ≡ true → Merge os ss → Merge ((cmul , limm n) ∷ (cadd , limm k) ∷ os) (scale n k ∷ ss)
    -- a sum and the literal added to it
    m-sum : ∀ {i k os ss} → Merge os ss → Merge ((cadd , lword i) ∷ (cadd , limm k) ∷ os) (sum i k ∷ ss)

  private
    mul-merge : ∀ n {os ss} b → scaled n ≡ b → Merge os ss → Merge ((cmul , limm n) ∷ os) ((if b then scale n 0 else op cmul (limm n)) ∷ ss)
    mul-merge n true  e m = m-sc e m
    mul-merge n false e m = m-op m

    mla-merge : ∀ n k {os ss} b → scaled n ≡ b → Merge os ss
              → Merge ((cmul , limm n) ∷ (cadd , limm k) ∷ os) (if b then scale n k ∷ ss else op cmul (limm n) ∷ op cadd (limm k) ∷ ss)
    mla-merge n k true  e m = m-sca e m
    mla-merge n k false e m = m-op (m-op m)

  merge : ∀ os → Merge os (steps os)
  merge []                                    = m-[]
  merge ((cadd , limm n) ∷ os)                = m-op (merge os)
  merge ((cadd , lword i) ∷ [])               = m-op m-[]
  merge ((cadd , lword i) ∷ (cadd , limm k) ∷ os)  = m-sum (merge os)
  merge ((cadd , lword i) ∷ (cadd , lword j) ∷ os) = m-op (merge ((cadd , lword j) ∷ os))
  merge ((cadd , lword i) ∷ (csub , l) ∷ os)  = m-op (merge ((csub , l) ∷ os))
  merge ((cadd , lword i) ∷ (cmul , l) ∷ os)  = m-op (merge ((cmul , l) ∷ os))
  merge ((cadd , lword i) ∷ (cdiv , l) ∷ os)  = m-op (merge ((cdiv , l) ∷ os))
  merge ((cadd , lword i) ∷ (crem , l) ∷ os)  = m-op (merge ((crem , l) ∷ os))
  merge ((cadd , lword i) ∷ (ccmp o , l) ∷ os) = m-op (merge ((ccmp o , l) ∷ os))
  merge ((csub , l) ∷ os)                     = m-op (merge os)
  merge ((cdiv , l) ∷ os)                     = m-op (merge os)
  merge ((crem , l) ∷ os)                     = m-op (merge os)
  merge ((ccmp o , l) ∷ os)                   = m-op (merge os)
  merge ((cmul , lword i) ∷ os)               = m-op (merge os)
  merge ((cmul , limm n) ∷ [])                = mul-merge n (scaled n) refl m-[]
  merge ((cmul , limm n) ∷ (cadd , limm k) ∷ os)  = mla-merge n k (scaled n) refl (merge os)
  merge ((cmul , limm n) ∷ (cadd , lword i) ∷ os) = mul-merge n (scaled n) refl (merge ((cadd , lword i) ∷ os))
  merge ((cmul , limm n) ∷ (csub , l) ∷ os)   = mul-merge n (scaled n) refl (merge ((csub , l) ∷ os))
  merge ((cmul , limm n) ∷ (cmul , l) ∷ os)   = mul-merge n (scaled n) refl (merge ((cmul , l) ∷ os))
  merge ((cmul , limm n) ∷ (cdiv , l) ∷ os)   = mul-merge n (scaled n) refl (merge ((cdiv , l) ∷ os))
  merge ((cmul , limm n) ∷ (crem , l) ∷ os)   = mul-merge n (scaled n) refl (merge ((crem , l) ∷ os))
  merge ((cmul , limm n) ∷ (ccmp o , l) ∷ os) = mul-merge n (scaled n) refl (merge ((ccmp o , l) ∷ os))

  ----------------------------------------------------------------------
  -- ★ one operation, from a register `a` into `t`
  ----------------------------------------------------------------------

  -- `s′` is `s` with `a`'s word in `t`
  Moved : S → S → Reg → Reg → Set
  Moved s s′ t a = Same s s′ × (get s′ t ≡ get s a) × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r)

  -- the operand holds the word, and still after a move of `a` into `t`
  Holds : S → Reg → Reg → Opnd → ℕ → Set
  Holds s t a o w = (val s o ≡ just w) × (∀ s′ → Moved s s′ t a → val s′ o ≡ just w)

  private
    Mod : ℕ
    Mod = OnceWord.Width.modulus bits

    by : ∀ K {s t v is js} b → (b ≡ true → Into s s is t K v) → (b ≡ false → Into s s js t K v) → Into s s (if b then is else js) t K v
    by K true  x y = x refl
    by K false x y = y refl

    -- in place (`a` is `t`), or moved into `t` first: then on from there
    moved : ∀ s t a K {js v} → (∀ s′ → Moved s s′ t a → Into s′ s′ js t K v) → Into s s (movIn t (regO a) ++ js) t K v
    moved s t a K k =
      let x = movIn-run s t [] (regO a) (get s a) (val-reg s a)
          y = k (I.post [] x) (I.same [] x , I.wrote [] x , λ r e → I.kept [] x r e refl)
      in I.post K y , steps-++ (I.run [] x) (I.run K y) , I.wrote K y
         , (λ r e c → trans (I.kept K y r e c) (I.kept [] x r e refl)) , same-trans (I.same [] x) (I.same K y)

    -- as `moved`, the move written out
    moved′ : ∀ s t a K {i v} → (∀ s′ → Moved s s′ t a → Into s′ s′ (i ∷ []) t K v) → Into s s (movI (regO t) (regO a) ∷ i ∷ []) t K v
    moved′ s t a K {i} k =
      let (s′ , st , w , kp , sm) = mov-step s t (regO a) (get s a) (val-reg s a)
          y = k s′ (sm , w , kp)
      in I.post K y , steps-++ {is = movI (regO t) (regO a) ∷ []} st (I.run K y) , I.wrote K y
         , (λ r e c → trans (I.kept K y r e c) (kp r e)) , same-trans sm (I.same K y)

    reg-word : ∀ s {o b w} → regOf o ≡ just b → val s o ≡ just w → get s b ≡ w
    reg-word s {o} {b} e v = just-inj (trans (sym (val-reg s b)) (trans (cong (val s) (sym (regOf-just e))) v))

    imm-word : ∀ s {o n w} → immOf o ≡ just n → val s o ≡ just w → OnceWord.Width.fromℤ bits (+ n) ≡ w
    imm-word s {o} {n} e v = just-inj (trans (sym (val-imm s n)) (trans (cong (val s) (sym (immOf-just e))) v))

    -- a write read at another word
    at : ∀ K {s is t v w} → v ≡ w → Into s s is t K v → Into s s is t K w
    at K e (s′ , st , g , kp , sm) = s′ , st , trans g e , kp , sm

  addOn-run : ∀ rs s t a K o w → Holds s t a o w → ∀ mr mn → regOf o ≡ mr → immOf o ≡ mn
            → Into s s (addOn rs t a o mr mn) t K (opW bits cadd (get s a) w)
  addOn-run rs s t a K o w (v , v′) mr mn er en = go mr mn er en
    where
      -- in place
      here′ : eqR a t ≡ true → Into s s (addI (regO t) o ∷ []) t K (opW bits cadd (get s a) w)
      here′ e = at K (cong (λ q → opW bits cadd (get s q) w) (sym (eqR-true e))) (wide K (add-step s t o w v))

      go : ∀ mr mn → regOf o ≡ mr → immOf o ≡ mn → Into s s (addOn rs t a o mr mn) t K (opW bits cadd (get s a) w)
      go (just b) mn       er en = by K (eqR a t) here′ (λ _ → at K (cong (opW bits cadd (get s a)) (reg-word s er v)) (wide K (addR3-step s t a b)))
      go nothing  (just k) er en = by K (eqR a t) here′ (λ _ → at K (cong (opW bits cadd (get s a)) (imm-word s en v)) (wide K (addN3-step s t a k)))
      go nothing  nothing  er en = by K (eqR a t) here′ (λ _ → moved′ s t a K (λ s′ m →
        at K (cong (λ q → opW bits cadd q w) (proj₁ (proj₂ m))) (wide K (add-step s′ t o w (v′ s′ m)))))

  private
    -- then the literal added in place
    plusK : ∀ K {s is t v} k → Into s s is t K v → Into s s (is ++ addI (regO t) (immO k) ∷ []) t K (opW bits cadd v (OnceWord.Width.fromℤ bits (+ k)))
    plusK K {s} {t = t} {v} k (s₁ , st₁ , w₁ , kp₁ , sm₁) =
      let (s₂ , st₂ , w₂ , kp₂ , sm₂) = add-step s₁ t (immO k) (OnceWord.Width.fromℤ bits (+ k)) (val-imm s₁ k)
      in s₂ , steps-++ st₁ st₂ , trans w₂ (cong (λ q → opW bits cadd q (OnceWord.Width.fromℤ bits (+ k))) w₁)
         , (λ r e c → trans (kp₂ r e) (kp₁ r e c)) , same-trans sm₁ sm₂

  -- `t := a + o + k`
  sumOn-run : ∀ rs s t a K o w k → Holds s t a o w → ∀ mr → regOf o ≡ mr
            → Into s s (sumOn rs t a o mr k) t K (opW bits cadd (opW bits cadd (get s a) w) (OnceWord.Width.fromℤ bits (+ k)))
  sumOn-run rs s t a K o w k (v , v′) (just b) er =
    by K (eqR a t)
      (λ e → plusK K k (at K (cong (λ q → opW bits cadd (get s q) w) (sym (eqR-true e))) (wide K (add-step s t o w v))))
      (λ _ → at K (cong (λ q → opW bits cadd (opW bits cadd (get s a) q) (OnceWord.Width.fromℤ bits (+ k))) (reg-word s er v)) (wide K (addRK3-step s t a b k)))
  sumOn-run rs s t a K o w k h nothing er = plusK K k (addOn-run rs s t a K o w h nothing (immOf o) er refl)

  mulOn-run : ∀ s t a K o w → Holds s t a o w → ∀ mn → immOf o ≡ mn → Into s s (mulOn t a o mn) t K (opW bits cmul (get s a) w)
  mulOn-run s t a K o w (v , v′) mn en = go mn en
    where
      here′ : eqR a t ≡ true → Into s s (mulI t o ∷ []) t K (opW bits cmul (get s a) w)
      here′ e = at K (cong (λ q → opW bits cmul (get s q) w) (sym (eqR-true e))) (wide K (mul-step s t o w v))

      go : ∀ mn → immOf o ≡ mn → Into s s (mulOn t a o mn) t K (opW bits cmul (get s a) w)
      go (just n) en = by K (eqR a t) here′ (λ _ → at K (cong (opW bits cmul (get s a)) (imm-word s en v)) (wide K (mulN3-step s t a n)))
      go nothing  en = by K (eqR a t) here′ (λ _ → moved′ s t a K (λ s′ m →
        at K (cong (λ q → opW bits cmul q w) (proj₁ (proj₂ m))) (wide K (mul-step s′ t o w (v′ s′ m)))))

  opOn-run : ∀ rs lv s t a K o l → Holds s t a (opnd rs l) (leafW bits lv l) → get s a < Mod → leafW bits lv l < Mod
           → safeL ((o , l) ∷ []) ≡ true → LeafP (λ _ → ⊤) (Below imm-bound) l → (∀ r → inR r K ≡ false → inR r (clob o t) ≡ false)
           → Into s s (opOn rs t a o l) t K (opW bits o (get s a) (leafW bits lv l))
  opOn-run rs lv s t a K cadd l h ga lb sf bl cv = addOn-run rs s t a K (opnd rs l) (leafW bits lv l) h _ _ refl refl
  opOn-run rs lv s t a K csub l h ga lb sf bl cv =
    moved s t a K (λ s′ m → at K (cong (λ q → opW bits csub q (leafW bits lv l)) (proj₁ (proj₂ m))) (wide K (sub-step s′ t (opnd rs l) (leafW bits lv l) (proj₂ h s′ m))))
  opOn-run rs lv s t a K cmul l h ga lb sf bl cv = mulOn-run s t a K (opnd rs l) (leafW bits lv l) h _ refl
  opOn-run rs lv s t a K cdiv (limm (suc k)) h ga lb sf bl cv = clobW K (clob cdiv t) cv (div-step s t a k false bl ga)
  opOn-run rs lv s t a K crem (limm (suc k)) h ga lb sf bl cv = clobW K (clob crem t) cv (div-step s t a k true bl ga)
  opOn-run rs lv s t a K cdiv (limm zero)    h ga lb () bl cv
  opOn-run rs lv s t a K crem (limm zero)    h ga lb () bl cv
  opOn-run rs lv s t a K cdiv (lword i)      h ga lb () bl cv
  opOn-run rs lv s t a K crem (lword i)      h ga lb () bl cv
  opOn-run rs lv s t a K (ccmp o) l h ga lb sf bl cv =
    moved s t a K (λ s′ m → at K (cong (λ q → opW bits (ccmp o) q (leafW bits lv l)) (proj₁ (proj₂ m)))
      (clobW K (clob (ccmp o) t) cv (cmp-step s′ t o (opnd rs l) (leafW bits lv l) (proj₂ h s′ m) (subst (_< Mod) (sym (proj₁ (proj₂ m))) ga) lb)))

  ----------------------------------------------------------------------
  -- ★ the steps: the first from a register `a`, the rest in place
  ----------------------------------------------------------------------

  private
    safe-split : ∀ o l os → safeL ((o , l) ∷ os) ≡ true → (safeL ((o , l) ∷ []) ≡ true) × (safeL os ≡ true)
    safe-split cadd     l              os e = refl , e
    safe-split csub     l              os e = refl , e
    safe-split cmul     l              os e = refl , e
    safe-split (ccmp o) l              os e = refl , e
    safe-split cdiv     (limm (suc k)) os e = refl , e
    safe-split crem     (limm (suc k)) os e = refl , e
    safe-split cdiv     (limm zero)    os ()
    safe-split crem     (limm zero)    os ()
    safe-split cdiv     (lword i)      os ()
    safe-split crem     (lword i)      os ()

    wordB : ∀ o {x y} → x < Mod → y < Mod → opW bits o x y < Mod
    wordB o {x} {y} a b = opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o x y a b

    litB : ∀ lv n → leafW bits lv (limm n) < Mod
    litB lv n = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (limm n) tt

    -- nothing added to a word
    add-0 : ∀ lv x → x < Mod → opW bits cadd x (leafW bits lv (limm 0)) ≡ x
    add-0 lv x lt =
      trans (cong (opW bits cadd x) (Once.Word.WidthLaws.norm-id bits (Data.Nat.Properties.≤-<-trans Data.Nat.z≤n lt)))
        (trans (cong (OnceWord.Width.norm bits) (Data.Nat.Properties.+-identityʳ x)) (Once.Word.WidthLaws.norm-id bits lt))

    -- the first operand of the steps left, in `s`
    HeadV : List Opnd → (ℕ → ℕ) → S → Reg → Reg → List (COp × Leaf) → Set
    HeadV rs lv s t a []             = ⊤
    HeadV rs lv s t a ((o , l) ∷ os) = Holds s t a (opnd rs l) (leafW bits lv l)

    -- what the operations left need of the state `s₀` and the registers written
    record Ops (rs : List Opnd) (lv : ℕ → ℕ) (s₀ : S) (t : Reg) (K : List Reg) (os : List (COp × Leaf)) : Set where
      constructor ops
      field
        words : RestOK (LV s₀ rs lv) os
        clear : RestOK (NoClob rs K) os
        safe  : safeL os ≡ true
        below : RestP (λ _ → ⊤) (Below imm-bound) os
        cov   : Cov K t os

    tailO : ∀ {rs lv s₀ t K o l os} → Ops rs lv s₀ t K ((o , l) ∷ os) → Ops rs lv s₀ t K os
    tailO {t = t} {o = o} {l} {os} (ops w c sf b cv) =
      ops (proj₂ w) (proj₂ c) (proj₂ (safe-split o l os sf)) (proj₂ b) (λ r e → proj₂ (inR-++ r (clob o t) (clobs t os) (cv r e)))

    covH : ∀ {rs lv s₀ t K o l os} → Ops rs lv s₀ t K ((o , l) ∷ os) → ∀ r → inR r K ≡ false → inR r (clob o t) ≡ false
    covH {t = t} {o = o} {os = os} p r e = proj₁ (inR-++ r (clob o t) (clobs t os) (Ops.cov p r e))

    -- a factor and what is added to it: one step
    scale-run : ∀ lv s t a K n k → scaled n ≡ true
              → Into s s (stepOn [] t a (scale n k)) t K (opW bits cadd (opW bits cmul (get s a) (leafW bits lv (limm n))) (leafW bits lv (limm k)))
    scale-run lv s t a K n k e = wide K (scaleN3-step s t a n k e)

  mutual
    from-run : ∀ rs lv s₀ s t a K {os st ss} → Merge os (st ∷ ss) → Same s₀ s → Kept s₀ s t K → get s a < Mod → HeadV rs lv s t a os
             → readsR rs t (past1 os) ≡ false → Ops rs lv s₀ t K os
             → Into s₀ s (stepOn rs t a st ++ stepsOn rs t ss) t K (restW bits lv (get s a) os)
    from-run rs lv s₀ s t a K (m-op {o} {l} {os} m) sm kp ga hv rd p =
      let x = opOn-run rs lv s t a K o l hv ga (leafB s₀ rs lv l (proj₁ (Ops.words p))) (proj₁ (safe-split o l os (Ops.safe p))) (proj₁ (Ops.below p)) (covH p)
      in then {K = K} sm kp x (λ sm′ kp′ g → stepsOn-run rs lv s₀ (I.post K x) t K m sm′ kp′ g (wordB o ga (leafB s₀ rs lv l (proj₁ (Ops.words p)))) rd (tailO p))
    from-run rs lv s₀ s t a K (m-sc {n} {os} e m) sm kp ga hv rd p =
      let x = at K (add-0 lv _ (wordB cmul ga (litB lv n))) (scale-run lv s t a K n 0 e)
      in then {K = K} sm kp x (λ sm′ kp′ g → stepsOn-run rs lv s₀ (I.post K x) t K m sm′ kp′ g (wordB cmul ga (litB lv n)) rd (tailO p))
    from-run rs lv s₀ s t a K (m-sca {n} {k} {os} e m) sm kp ga hv rd p =
      let x = scale-run lv s t a K n k e
      in then {K = K} sm kp x (λ sm′ kp′ g → stepsOn-run rs lv s₀ (I.post K x) t K m sm′ kp′ g
                                 (wordB cadd (wordB cmul ga (litB lv n)) (litB lv k)) rd (tailO (tailO p)))
    from-run rs lv s₀ s t a K (m-sum {i} {k} {os} m) sm kp ga hv rd p =
      let lb = leafB s₀ rs lv (lword i) (proj₁ (Ops.words p))
          x = sumOn-run rs s t a K (nth rs i) (lv i) k hv (regOf (nth rs i)) refl
      in then {K = K} sm kp x (λ sm′ kp′ g → stepsOn-run rs lv s₀ (I.post K x) t K m sm′ kp′ g
                                 (wordB cadd (wordB cadd ga lb) (litB lv k)) rd (tailO (tailO p)))

    stepsOn-run : ∀ rs lv s₀ s t K {os ss acc} → Merge os ss → Same s₀ s → Kept s₀ s t K → get s t ≡ acc → acc < Mod
                → readsR rs t os ≡ false → Ops rs lv s₀ t K os
                → Into s₀ s (stepsOn rs t ss) t K (restW bits lv acc os)
    stepsOn-run rs lv s₀ s t K {ss = []}     m-[] sm kp g ab rd p = s , steps-[] , g , kp , sm
    stepsOn-run rs lv s₀ s t K {os} {st ∷ ss} m   sm kp refl ab rd p =
      from-run rs lv s₀ s t t K m sm kp ab (head os rd p) (past os rd) p
      where
        head : ∀ os → readsR rs t os ≡ false → Ops rs lv s₀ t K os → HeadV rs lv s t t os
        head []             rd p = tt
        head ((o , l) ∷ os) rd p =
          let nr = proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)
              k = λ s′ (sm′ : Same s₀ s′) (kp′ : Kept s₀ s′ t K) → opnd-kept rs lv s₀ s′ t K l sm′ kp′ nr (proj₁ (Ops.clear p)) (proj₁ (Ops.words p))
          in k s sm kp , (λ s′ m → k s′ (same-trans sm (proj₁ m)) (λ r e c → trans (proj₂ (proj₂ m) r e) (kp r e c)))

        past : ∀ os → readsR rs t os ≡ false → readsR rs t (past1 os) ≡ false
        past []             rd = refl
        past ((o , l) ∷ os) rd = proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)

  -- `t` is read by no operation past the one that reads before `t` is written: the first, where the chain starts in `t`
  Late : List Opnd → Reg → Maybe Reg → List (COp × Leaf) → Set
  Late rs t mr os = readsR rs t (if startsIn t mr then past1 os else os) ≡ false

  private
    past-rd : ∀ rs t b os → readsR rs t (if b then past1 os else os) ≡ false → readsR rs t (past1 os) ≡ false
    past-rd rs t true  os             e = e
    past-rd rs t false []             e = refl
    past-rd rs t false ((o , l) ∷ os) e = proj₂ (∨-false (readsL rs t l) (readsR rs t os) e)

    -- every register as it was but `t`, which holds `a`'s word: an operand keeps its own, where `a` is `t` or it does not
    -- read `t`
    still : ∀ rs lv s s′ t a l b → eqR a t ≡ b → Moved s s′ t a → (b ≡ false → readsL rs t l ≡ false) → LeafOK (LV s rs lv) l
          → val s′ (opnd rs l) ≡ just (leafW bits lv l)
    still rs lv s s′ t a (limm n)  b     e m nr h = val-imm s′ n
    still rs lv s s′ t a (lword i) true  e m nr h =
      trans (val-keep (nth rs i) [] (proj₁ h) refl (proj₁ m) (λ r _ → all r (eqR r t) refl)) (proj₁ (proj₂ h))
      where
        all : ∀ r c → eqR r t ≡ c → get s′ r ≡ get s r
        all r true  c = trans (cong (get s′) (eqR-true c)) (trans (proj₁ (proj₂ m)) (cong (get s) (trans (eqR-true e) (sym (eqR-true c)))))
        all r false c = proj₂ (proj₂ m) r c
    still rs lv s s′ t a (lword i) false e m nr h =
      trans (val-keep (nth rs i) (t ∷ []) (proj₁ h) (cong₂ _∨_ (nr refl) refl) (proj₁ m)
               (λ r c → proj₂ (proj₂ m) r (proj₁ (∨-false (eqR r t) false c)))) (proj₁ (proj₂ h))

    first-head : ∀ rs lv s t a os → Late rs t (just a) os → RestOK (LV s rs lv) os → HeadV rs lv s t a os
    first-head rs lv s t a []             lt h = tt
    first-head rs lv s t a ((o , l) ∷ os) lt h =
      opnd-val s rs lv l (proj₁ h) , (λ s′ m → still rs lv s s′ t a l (eqR a t) refl m (nr (eqR a t) lt) (proj₁ h))
      where
        nr : ∀ b → readsR rs t (if b then os else (o , l) ∷ os) ≡ false → b ≡ false → readsL rs t l ≡ false
        nr false e _ = proj₁ (∨-false (readsL rs t l) (readsR rs t os) e)
        nr true  e ()

  firstOn-run : ∀ rs lv s t K f mr {os ss} → regOf (opnd rs f) ≡ mr → Merge os ss → LeafOK (LV s rs lv) f → Late rs t mr os
              → Ops rs lv s t K os → Into s s (firstOn rs t (opnd rs f) mr ss) t K (restW bits lv (leafW bits lv f) os)
  firstOn-run rs lv s t K f (just a) {ss = []} er m-[] hf lt p = movIn-run s t K (opnd rs f) (leafW bits lv f) (opnd-val s rs lv f hf)
  firstOn-run rs lv s t K f (just a) {os} {st ∷ ss} er m hf lt p =
    subst (λ w → Into s s (stepOn rs t a st ++ stepsOn rs t ss) t K (restW bits lv w os)) ew
      (from-run rs lv s s t a K m same-refl (λ _ _ _ → refl) (subst (_< Mod) (sym ew) (leafB s rs lv f hf))
         (first-head rs lv s t a os lt (Ops.words p)) (past-rd rs t (eqR a t) os lt) p)
    where
      ew : get s a ≡ leafW bits lv f
      ew = reg-word s er (opnd-val s rs lv f hf)
  firstOn-run rs lv s t K f nothing er m hf lt p =
    let x = movIn-run s t K (opnd rs f) (leafW bits lv f) (opnd-val s rs lv f hf)
    in then {K = K} same-refl (λ _ _ _ → refl) x (λ sm kp g → stepsOn-run rs lv s (I.post K x) t K m sm kp g (leafB s rs lv f hf) lt p)

  -- the chain into `t`, then `t` into `d`: the registers but `d`, `t` and the ops' clobbers kept
  chainInto-run : ∀ rs lv s d t f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → Late rs t (regOf (opnd rs f)) os
    → RestOK (NoClob rs (clobs t os)) os → safeL os ≡ true → RestP (λ _ → ⊤) (Below imm-bound) os
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → inR r (clobs t os) ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os hf hos rd nos sf bos =
    let K = clobs t os
        m₁ = firstOn-run rs lv s t K f (regOf (opnd rs f)) refl (merge os) hf rd (ops hos nos sf bos (λ r c → c))
        m₂ = movIn-run (I.post K m₁) d K (regO t) (get (I.post K m₁) t) (val-reg (I.post K m₁) t)
    in I.post K m₂ , steps-++ (I.run K m₁) (I.run K m₂) , trans (I.wrote K m₂) (I.wrote K m₁)
       , (λ r ed et c → trans (I.kept K m₂ r ed c) (I.kept K m₁ r et c)) , same-trans (I.same K m₁) (I.same K m₂)

  private
    leaf-nospare : ∀ rs l → LeafOK (NoSpare rs) l → readsL rs spare l ≡ false
    leaf-nospare rs (lword i) h = h
    leaf-nospare rs (limm n)  h = refl

    rest-nospare : ∀ rs os → RestOK (NoSpare rs) os → readsR rs spare os ≡ false
    rest-nospare rs []             _        = refl
    rest-nospare rs ((_ , l) ∷ os) (h , hs) = cong₂ _∨_ (leaf-nospare rs l h) (rest-nospare rs os hs)

    late-nospare : ∀ rs t b os → readsR rs t os ≡ false → readsR rs t (if b then past1 os else os) ≡ false
    late-nospare rs t false os e = e
    late-nospare rs t true  os e = past-rd rs t false os e

  -- the target register: the spare when `d` is read once it is written
  tgt : List Opnd → Reg → Leaf → List (COp × Leaf) → Reg
  tgt rs d f os = if readLate rs d f os then spare else d

  chainSwapped-run : ∀ rs lv s d f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → RestOK (NoSpare rs) os
    → RestOK (NoClob rs (clobs (tgt rs d f os) os)) os → safeL os ≡ true → RestP (λ _ → ⊤) (Below imm-bound) os
    → Σ S (λ s′ → Steps s (chainSwapped rs d (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → inR r (clobs (tgt rs d f os) os) ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainSwapped-run rs lv s d f os hf hos hns = sw (readLate rs d f os) refl
    where
      sw : ∀ b → readLate rs d f os ≡ b → RestOK (NoClob rs (clobs (if b then spare else d) os)) os → safeL os ≡ true
         → RestP (λ _ → ⊤) (Below imm-bound) os
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → inR r (clobs (if b then spare else d) os) ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ nos sf bos = chainInto-run rs lv s d spare f os hf hos (late-nospare rs spare (startsIn spare (regOf (opnd rs f))) os (rest-nospare rs os hns)) nos sf bos
      sw false e nos sf bos =
        let x = chainInto-run rs lv s d d f os hf hos e nos sf bos
        in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x)) , (λ r ed _ c → proj₁ (proj₂ (proj₂ (proj₂ x))) r ed ed c) , proj₂ (proj₂ (proj₂ (proj₂ x)))

  private
    -- a commutative op
    Comm : COp → Set
    Comm o = ∀ x y → opW bits o x y ≡ opW bits o y x

    ⊕-comm : Comm cadd
    ⊕-comm x y = cong (OnceWord.Width.norm bits) (Data.Nat.Properties.+-comm x y)

    ⊗-comm : Comm cmul
    ⊗-comm x y = cong (OnceWord.Width.norm bits) (Data.Nat.Properties.*-comm x y)

    swap-if-val : ∀ lv o → Comm o → ∀ b f l → chainW bits lv (if b then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ []))
                                              ≡ chainW bits lv (chain f ((o , l) ∷ []))
    swap-if-val lv o cm true  f l = cm (leafW bits lv l) (leafW bits lv f)
    swap-if-val lv o cm false f l = refl

    swap-if-ok : ∀ P Q o b f l → ChainP P Q (chain f ((o , l) ∷ []))
               → ChainP P Q (if b then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ []))
    swap-if-ok P Q o true  f l (hf , hl , _) = hl , hf , tt
    swap-if-ok P Q o false f l h             = h

    swap1-val : ∀ rs d lv o → Comm o → ∀ f l → chainW bits lv (swap1 rs d o f l) ≡ chainW bits lv (chain f ((o , l) ∷ []))
    swap1-val rs d lv o cm f l = swap-if-val lv o cm (readsL rs d l ∧ not (readsL rs d f)) f l

    swap1-ok : ∀ rs d P Q o f l → ChainP P Q (chain f ((o , l) ∷ [])) → ChainP P Q (swap1 rs d o f l)
    swap1-ok rs d P Q o f l = swap-if-ok P Q o (readsL rs d l ∧ not (readsL rs d f)) f l

    -- a single op that is no divide is safe whatever its leaf
    swap-if-safe : ∀ o → (∀ x → safeL ((o , x) ∷ []) ≡ true) → ∀ b f l
                 → safeL (Chain.rest (if b then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ []))) ≡ true
    swap-if-safe o h true  f l = h f
    swap-if-safe o h false f l = h l

  -- the swap computes the same and reads the same words
  swap-val : ∀ rs d lv c → chainW bits lv (swap rs d c) ≡ chainW bits lv c
  swap-val rs d lv (chain f [])                         = refl
  swap-val rs d lv (chain f ((cadd , l) ∷ []))          = swap1-val rs d lv cadd ⊕-comm f l
  swap-val rs d lv (chain f ((cadd , l) ∷ x ∷ xs))      = refl
  swap-val rs d lv (chain f ((csub , l) ∷ xs))          = refl
  swap-val rs d lv (chain f ((cmul , l) ∷ []))          = swap1-val rs d lv cmul ⊗-comm f l
  swap-val rs d lv (chain f ((cmul , l) ∷ x ∷ xs))      = refl
  swap-val rs d lv (chain f ((cdiv , l) ∷ xs))          = refl
  swap-val rs d lv (chain f ((crem , l) ∷ xs))          = refl
  swap-val rs d lv (chain f ((ccmp o , l) ∷ xs))        = refl

  swap-ok : ∀ rs d P Q c → ChainP P Q c → ChainP P Q (swap rs d c)
  swap-ok rs d P Q (chain f [])                    h = h
  swap-ok rs d P Q (chain f ((cadd , l) ∷ []))     h = swap1-ok rs d P Q cadd f l h
  swap-ok rs d P Q (chain f ((cadd , l) ∷ x ∷ xs)) h = h
  swap-ok rs d P Q (chain f ((csub , l) ∷ xs))     h = h
  swap-ok rs d P Q (chain f ((cmul , l) ∷ []))     h = swap1-ok rs d P Q cmul f l h
  swap-ok rs d P Q (chain f ((cmul , l) ∷ x ∷ xs)) h = h
  swap-ok rs d P Q (chain f ((cdiv , l) ∷ xs))     h = h
  swap-ok rs d P Q (chain f ((crem , l) ∷ xs))     h = h
  swap-ok rs d P Q (chain f ((ccmp o , l) ∷ xs))   h = h

  swap-safe : ∀ rs d c → safeL (Chain.rest c) ≡ true → safeL (Chain.rest (swap rs d c)) ≡ true
  swap-safe rs d (chain f [])                    h = h
  swap-safe rs d (chain f ((cadd , l) ∷ []))     h = swap-if-safe cadd (λ _ → refl) (readsL rs d l ∧ not (readsL rs d f)) f l
  swap-safe rs d (chain f ((cadd , l) ∷ x ∷ xs)) h = h
  swap-safe rs d (chain f ((csub , l) ∷ xs))     h = h
  swap-safe rs d (chain f ((cmul , l) ∷ []))     h = swap-if-safe cmul (λ _ → refl) (readsL rs d l ∧ not (readsL rs d f)) f l
  swap-safe rs d (chain f ((cmul , l) ∷ x ∷ xs)) h = h
  swap-safe rs d (chain f ((cdiv , l) ∷ xs))     h = h
  swap-safe rs d (chain f ((crem , l) ∷ xs))     h = h
  swap-safe rs d (chain f ((ccmp o , l) ∷ xs))   h = h

  -- (decision b) the swap keeps whether the chain divides (it swaps a lone `+` or `*` alone)
  private
    swap-if-div : ∀ o → (∀ x → divL ((o , x) ∷ []) ≡ false) → ∀ b f l
                → divL (Chain.rest (if b then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ []))) ≡ divL ((o , l) ∷ [])
    swap-if-div o h true  f l = trans (h f) (sym (h l))
    swap-if-div o h false f l = refl

  swap-div : ∀ rs d c → divL (Chain.rest (swap rs d c)) ≡ divL (Chain.rest c)
  swap-div rs d (chain f [])                    = refl
  swap-div rs d (chain f ((cadd , l) ∷ []))     = swap-if-div cadd (λ _ → refl) (readsL rs d l ∧ not (readsL rs d f)) f l
  swap-div rs d (chain f ((cadd , l) ∷ x ∷ xs)) = refl
  swap-div rs d (chain f ((csub , l) ∷ xs))     = refl
  swap-div rs d (chain f ((cmul , l) ∷ []))     = swap-if-div cmul (λ _ → refl) (readsL rs d l ∧ not (readsL rs d f)) f l
  swap-div rs d (chain f ((cmul , l) ∷ x ∷ xs)) = refl
  swap-div rs d (chain f ((cdiv , l) ∷ xs))     = refl
  swap-div rs d (chain f ((crem , l) ∷ xs))     = refl
  swap-div rs d (chain f ((ccmp o , l) ∷ xs))   = refl

  -- ★ the registers a chain's code writes besides `d` and the spare: its ops' clobbers, into its target
  clobC : List Opnd → Reg → Chain → List Reg
  clobC rs d c = clobs (tgt rs d (Chain.first (swap rs d c)) (Chain.rest (swap rs d c))) (Chain.rest (swap rs d c))

  -- ★ the lowering of a chain computes it
  chain-run : ∀ rs lv s d c → ChainOK (LV s rs lv) c → ChainOK (NoSpare rs) c → ChainOK (NoClob rs (clobC rs d c)) c
    → safeL (Chain.rest c) ≡ true → ChainP (λ _ → ⊤) (Below imm-bound) c
    → Σ S (λ s′ → Steps s (chainCode rs d c) s′ × (get s′ d ≡ chainW bits lv c)
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → inR r (clobC rs d c) ≡ false → get s′ r ≡ get s r) × Same s s′)
  chain-run rs lv s d c hv hn hc sf hb =
    let c′ = swap rs d c
        hv′ = swap-ok rs d (LV s rs lv) (λ _ → ⊤) c hv
        hn′ = swap-ok rs d (NoSpare rs) (λ _ → ⊤) c hn
        hc′ = swap-ok rs d (NoClob rs (clobC rs d c)) (λ _ → ⊤) c hc
        hb′ = swap-ok rs d (λ _ → ⊤) (Below imm-bound) c hb
        x = chainSwapped-run rs lv s d (Chain.first c′) (Chain.rest c′) (proj₁ hv′) (proj₂ hv′) (proj₂ hn′) (proj₂ hc′) (swap-safe rs d c sf) (proj₂ hb′)
    in proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) (swap-val rs d lv c) , proj₂ (proj₂ (proj₂ x))
