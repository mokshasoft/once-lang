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
    -- (prototype) `t := t / n` or `t % n`, `n` a literal ≥ 1 below the bound
    div-step : ∀ s t k b → suc k < imm-bound
             → Σ S (λ s′ → Steps s (divI t (suc k) b) s′ × (get s′ t ≡ opW bits (divOp b) (get s t) (OnceWord.Width.fromℤ bits (+ suc k)))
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
  open TwoAddr A using (nth; opnd; readsL; readsR; swap1; swap; movReg; movIn; opsCode; chainInto; chainSwapped; chainCode)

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

  mutual
    opsCode-run : ∀ rs lv s₀ s t K os acc → Same s₀ s → Kept s₀ s t K → get s t ≡ acc → acc < OnceWord.Width.modulus bits
                → RestOK (LV s₀ rs lv) os → RestOK (NoClob rs K) os → readsR rs t os ≡ false → safeL os ≡ true
                → RestP (λ _ → ⊤) (Below imm-bound) os → Cov K t os
                → Into s₀ s (opsCode rs t os) t K (restW bits lv acc os)
    opsCode-run rs lv s₀ s t K [] acc sm kp g ab _ _ _ _ _ _ = s , steps-[] , g , kp , sm
    opsCode-run rs lv s₀ s t K ((cadd , l) ∷ os) acc sm kp g ab (hl , hos) (nl , nos) rd sf (_ , bos) cv =
      opsCode-tail rs lv s₀ s t K cadd l os acc sm kp g ab (leafB s₀ rs lv l hl)
        (wide K (add-step s t (opnd rs l) (leafW bits lv l) (opnd-kept rs lv s₀ s t K l sm kp (proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)) nl hl)))
        hos nos (proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)) sf bos (λ r c → proj₂ (inR-++ r (clob cadd t) (clobs t os) (cv r c)))
    opsCode-run rs lv s₀ s t K ((csub , l) ∷ os) acc sm kp g ab (hl , hos) (nl , nos) rd sf (_ , bos) cv =
      opsCode-tail rs lv s₀ s t K csub l os acc sm kp g ab (leafB s₀ rs lv l hl)
        (wide K (sub-step s t (opnd rs l) (leafW bits lv l) (opnd-kept rs lv s₀ s t K l sm kp (proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)) nl hl)))
        hos nos (proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)) sf bos (λ r c → proj₂ (inR-++ r (clob csub t) (clobs t os) (cv r c)))
    opsCode-run rs lv s₀ s t K ((cmul , l) ∷ os) acc sm kp g ab (hl , hos) (nl , nos) rd sf (_ , bos) cv =
      opsCode-tail rs lv s₀ s t K cmul l os acc sm kp g ab (leafB s₀ rs lv l hl)
        (wide K (mul-step s t (opnd rs l) (leafW bits lv l) (opnd-kept rs lv s₀ s t K l sm kp (proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)) nl hl)))
        hos nos (proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)) sf bos (λ r c → proj₂ (inR-++ r (clob cmul t) (clobs t os) (cv r c)))
    opsCode-run rs lv s₀ s t K ((cdiv , limm zero) ∷ os) acc sm kp g ab hos nos rd () bos cv
    opsCode-run rs lv s₀ s t K ((crem , limm zero) ∷ os) acc sm kp g ab hos nos rd () bos cv
    opsCode-run rs lv s₀ s t K ((cdiv , lword i) ∷ os) acc sm kp g ab hos nos rd () bos cv
    opsCode-run rs lv s₀ s t K ((crem , lword i) ∷ os) acc sm kp g ab hos nos rd () bos cv
    opsCode-run rs lv s₀ s t K ((cdiv , limm (suc k)) ∷ os) acc sm kp g ab (hl , hos) (_ , nos) rd sf (bk , bos) cv =
      opsCode-tail rs lv s₀ s t K cdiv (limm (suc k)) os acc sm kp g ab (leafB s₀ rs lv (limm (suc k)) hl)
        (clobW K (clob cdiv t) (λ r c → proj₁ (inR-++ r (clob cdiv t) (clobs t os) (cv r c))) (div-step s t k false bk))
        hos nos rd sf bos (λ r c → proj₂ (inR-++ r (clob cdiv t) (clobs t os) (cv r c)))
    opsCode-run rs lv s₀ s t K ((crem , limm (suc k)) ∷ os) acc sm kp g ab (hl , hos) (_ , nos) rd sf (bk , bos) cv =
      opsCode-tail rs lv s₀ s t K crem (limm (suc k)) os acc sm kp g ab (leafB s₀ rs lv (limm (suc k)) hl)
        (clobW K (clob crem t) (λ r c → proj₁ (inR-++ r (clob crem t) (clobs t os) (cv r c))) (div-step s t k true bk))
        hos nos rd sf bos (λ r c → proj₂ (inR-++ r (clob crem t) (clobs t os) (cv r c)))
    opsCode-run rs lv s₀ s t K ((ccmp o , l) ∷ os) acc sm kp g ab (hl , hos) (nl , nos) rd sf (_ , bos) cv =
      opsCode-tail rs lv s₀ s t K (ccmp o) l os acc sm kp g ab (leafB s₀ rs lv l hl)
        (clobW K (clob (ccmp o) t) (λ r c → proj₁ (inR-++ r (clob (ccmp o) t) (clobs t os) (cv r c)))
          (cmp-step s t o (opnd rs l) (leafW bits lv l) (opnd-kept rs lv s₀ s t K l sm kp (proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)) nl hl)
            (subst (λ x → x < OnceWord.Width.modulus bits) (sym g) ab) (leafB s₀ rs lv l hl)))
        hos nos (proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)) sf bos (λ r c → proj₂ (inR-++ r (clob (ccmp o) t) (clobs t os) (cv r c)))

    -- the head op's code, then the rest's
    opsCode-tail : ∀ rs lv s₀ s t K o l os acc {is} → Same s₀ s → Kept s₀ s t K → get s t ≡ acc
                 → acc < OnceWord.Width.modulus bits → leafW bits lv l < OnceWord.Width.modulus bits
                 → Into s s is t K (opW bits o (get s t) (leafW bits lv l))
                 → RestOK (LV s₀ rs lv) os → RestOK (NoClob rs K) os → readsR rs t os ≡ false → safeL os ≡ true
                 → RestP (λ _ → ⊤) (Below imm-bound) os → Cov K t os
                 → Into s₀ s (is ++ opsCode rs t os) t K (restW bits lv (opW bits o acc (leafW bits lv l)) os)
    opsCode-tail rs lv s₀ s t K o l os acc sm kp g ab lb x hos nos rd sf bos cv =
      then {K = K} sm kp x (λ sm′ kp′ g′ → opsCode-run rs lv s₀ (I.post K x) t K os (opW bits o acc (leafW bits lv l)) sm′ kp′
                                     (trans g′ (cong (λ y → opW bits o y (leafW bits lv l)) g))
                                     (opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o acc (leafW bits lv l) ab lb) hos nos rd sf bos cv)

  -- the chain into `t`, then `t` into `d`: the registers but `d`, `t` and the ops' clobbers kept
  chainInto-run : ∀ rs lv s d t f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → readsR rs t os ≡ false
    → RestOK (NoClob rs (clobs t os)) os → safeL os ≡ true → RestP (λ _ → ⊤) (Below imm-bound) os
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → inR r (clobs t os) ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os hf hos rd nos sf bos =
    I.post K m₃ , steps-++ (I.run K m₁) (steps-++ (I.run K m₂) (I.run K m₃)) , trans (I.wrote K m₃) (I.wrote K m₂)
      , (λ r ed et c → trans (I.kept K m₃ r ed c) (I.kept K m₂ r et c)) , same-trans (I.same K m₂) (I.same K m₃)
    where
      K = clobs t os
      m₁ = movIn-run s t K (opnd rs f) (leafW bits lv f) (opnd-val s rs lv f hf)
      m₂ = opsCode-run rs lv s (I.post K m₁) t K os (leafW bits lv f) (I.same K m₁) (I.kept K m₁) (I.wrote K m₁) (leafB s rs lv f hf) hos nos rd sf bos (λ r c → c)
      m₃ = movIn-run (I.post K m₂) d K (regO t) (get (I.post K m₂) t) (val-reg (I.post K m₂) t)

  private
    leaf-nospare : ∀ rs l → LeafOK (NoSpare rs) l → readsL rs spare l ≡ false
    leaf-nospare rs (lword i) h = h
    leaf-nospare rs (limm n)  h = refl

    rest-nospare : ∀ rs os → RestOK (NoSpare rs) os → readsR rs spare os ≡ false
    rest-nospare rs []             _        = refl
    rest-nospare rs ((_ , l) ∷ os) (h , hs) = cong₂ _∨_ (leaf-nospare rs l h) (rest-nospare rs os hs)

  -- the target register: the spare when a later operand reads `d`
  tgt : List Opnd → Reg → List (COp × Leaf) → Reg
  tgt rs d os = if readsR rs d os then spare else d

  chainSwapped-run : ∀ rs lv s d f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → RestOK (NoSpare rs) os
    → RestOK (NoClob rs (clobs (tgt rs d os) os)) os → safeL os ≡ true → RestP (λ _ → ⊤) (Below imm-bound) os
    → Σ S (λ s′ → Steps s (chainSwapped rs d (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → inR r (clobs (tgt rs d os) os) ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainSwapped-run rs lv s d f os hf hos hns = sw (readsR rs d os) refl
    where
      sw : ∀ b → readsR rs d os ≡ b → RestOK (NoClob rs (clobs (if b then spare else d) os)) os → safeL os ≡ true
         → RestP (λ _ → ⊤) (Below imm-bound) os
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → inR r (clobs (if b then spare else d) os) ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ nos sf bos = chainInto-run rs lv s d spare f os hf hos (rest-nospare rs os hns) nos sf bos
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
  clobC rs d c = clobs (tgt rs d (Chain.rest (swap rs d c))) (Chain.rest (swap rs d c))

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
