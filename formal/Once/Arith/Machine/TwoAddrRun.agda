-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.TwoAddrRun — D643 (plan 0.159): the two-address lowering of a chain
-- (`TwoAddr.chainCode`) computes it. Generic over the arch: `TwoAddrSem` is what the proof reads of
-- its machine. That is a state's registers (`get`) and operands' words (`val`), a run of a list of
-- instructions (`Steps`), what a run keeps besides the registers (`Same`: the memory, …), and one
-- lemma each for `mov`, `add`, `sub` and `imul` (D762) into a register. ★ `chain-run`: from a state whose operands
-- hold the chain's words, the code leaves the chain (`ChainSem.chainW`) in `d`. It keeps every
-- register but `d` and the spare, and keeps what `Same` keeps. An operand must not read the spare.
-- Each x86 instantiates it.
------------------------------------------------------------------------

module Once.Arith.Machine.TwoAddrRun where

open import Data.Nat using (ℕ)
import Data.Nat.Properties
open import Data.Integer.Base using (+_)
open import Data.Bool using (true; false; if_then_else_; _∨_; _∧_; not)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans)
import Once.Spec.Word as OnceWord
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; cmul; Leaf; lword; limm)
open import Once.Arith.Machine.ChainSem using (leafW; opW; restW; chainW; LeafOK; RestOK; ChainOK)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)

record TwoAddrSem (A : TwoAddrArch) : Set₁ where
  open TwoAddrArch A
  field
    bits  : ℕ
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
    -- such an operand that does not read `r` keeps its word through a run that keeps the other registers
    val-keep : ∀ {s s′} o r → Stable o → readsO o r ≡ false → Same s s′ → (∀ r′ → eqR r′ r ≡ false → get s′ r′ ≡ get s r′)
             → val s′ o ≡ val s o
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

module Run {A : TwoAddrArch} (M : TwoAddrSem A) where
  open TwoAddrArch A
  open TwoAddrSem M
  open TwoAddr A using (nth; opnd; readsL; readsR; swap1; swap; movReg; movIn; opsCode; chainInto; chainSwapped; chainCode)


  -- the registers but `t`, as in `s`
  Kept : S → S → Reg → Set
  Kept s s′ t = ∀ r → eqR r t ≡ false → get s′ r ≡ get s r

  -- a run of `is` from `s` that leaves `v` in `t`, the rest as in `s₀`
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

  -- operand `i` is stable and holds the word `lv i`
  LV : S → List Opnd → (ℕ → ℕ) → ℕ → Set
  LV s rs lv i = Stable (nth rs i) × (val s (nth rs i) ≡ just (lv i))

  -- operand `i` does not read the spare
  NoSpare : List Opnd → ℕ → Set
  NoSpare rs i = readsO (nth rs i) spare ≡ false

  private
    just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    ∨-false : ∀ a b → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
    ∨-false false b e = refl , e
    ∨-false true  b ()

    movJ : ∀ s t r o v b → eqR r t ≡ b → o ≡ regO r → val s o ≡ just v → Into s s (if b then [] else movI (regO t) o ∷ []) t v
    movJ s t r o v true  e oe ve =
      s , steps-[] , just-inj (trans (sym (val-reg s t)) (trans (cong (λ q → val s (regO q)) (sym (eqR-true e))) (trans (cong (val s) (sym oe)) ve)))
        , (λ r′ _ → refl) , same-refl
    movJ s t r o v false e oe ve = mov-step s t o v ve

    movReg-run : ∀ s t (mr : Maybe Reg) o v → regOf o ≡ mr → val s o ≡ just v → Into s s (movReg t mr o) t v
    movReg-run s t (just r) o v e ve = movJ s t r o v (eqR r t) refl (regOf-just e) ve
    movReg-run s t nothing  o v e ve = mov-step s t o v ve

  movIn-run : ∀ s t o v → val s o ≡ just v → Into s s (movIn t o) t v
  movIn-run s t o v ve = movReg-run s t (regOf o) o v refl ve

  opnd-val : ∀ s rs lv l → LeafOK (LV s rs lv) l → val s (opnd rs l) ≡ just (leafW bits lv l)
  opnd-val s rs lv (lword i) h = proj₂ h
  opnd-val s rs lv (limm n)  _ = val-imm s n

  -- an operand that does not read `t`, after a run that wrote only `t`
  opnd-kept : ∀ rs lv s₀ s t l → Same s₀ s → Kept s₀ s t → readsL rs t l ≡ false → LeafOK (LV s₀ rs lv) l
            → val s (opnd rs l) ≡ just (leafW bits lv l)
  opnd-kept rs lv s₀ s t (lword i) sm kp rl h = trans (val-keep (nth rs i) t (proj₁ h) rl sm kp) (proj₂ h)
  opnd-kept rs lv s₀ s t (limm n)  sm kp rl h = val-imm s n

  private
    opIns : COp → Reg → Opnd → Ins
    opIns cadd t o = addI (regO t) o
    opIns csub t o = subI (regO t) o
    opIns cmul t o = mulI t o

    op-step : ∀ s t (o : COp) opd v → val s opd ≡ just v → Into s s (opIns o t opd ∷ []) t (opW bits o (get s t) v)
    op-step s t cadd opd v e = add-step s t opd v e
    op-step s t csub opd v e = sub-step s t opd v e
    op-step s t cmul opd v e = mul-step s t opd v e

  opsCode-run : ∀ rs lv s₀ s t os acc → Same s₀ s → Kept s₀ s t → get s t ≡ acc
              → RestOK (LV s₀ rs lv) os → readsR rs t os ≡ false → Into s₀ s (opsCode rs t os) t (restW bits lv acc os)
  opsCode-cons : ∀ rs lv s₀ s t o l os acc → Same s₀ s → Kept s₀ s t → get s t ≡ acc
               → LeafOK (LV s₀ rs lv) l → RestOK (LV s₀ rs lv) os → (readsL rs t l ∨ readsR rs t os) ≡ false
               → Into s₀ s (opIns o t (opnd rs l) ∷ opsCode rs t os) t (restW bits lv (opW bits o acc (leafW bits lv l)) os)

  opsCode-run rs lv s₀ s t []               acc sm kp g _         _  = s , steps-[] , g , kp , sm
  opsCode-run rs lv s₀ s t ((cadd , l) ∷ os) acc sm kp g (hl , hos) rd = opsCode-cons rs lv s₀ s t cadd l os acc sm kp g hl hos rd
  opsCode-run rs lv s₀ s t ((csub , l) ∷ os) acc sm kp g (hl , hos) rd = opsCode-cons rs lv s₀ s t csub l os acc sm kp g hl hos rd
  opsCode-run rs lv s₀ s t ((cmul , l) ∷ os) acc sm kp g (hl , hos) rd = opsCode-cons rs lv s₀ s t cmul l os acc sm kp g hl hos rd

  opsCode-cons rs lv s₀ s t o l os acc sm kp g hl hos rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      rl = proj₁ (∨-false (readsL rs t l) (readsR rs t os) rd)
      ros = proj₂ (∨-false (readsL rs t l) (readsR rs t os) rd)
      m₁ = op-step s t o (opnd rs l) (leafW bits lv l) (opnd-kept rs lv s₀ s t l sm kp rl hl)
      module M₁ = I m₁
      m₂ = opsCode-run rs lv s₀ M₁.post t os (opW bits o acc (leafW bits lv l))
             (same-trans sm M₁.same) (λ r e → trans (M₁.kept r e) (kp r e))
             (trans M₁.wrote (cong (λ x → opW bits o x (leafW bits lv l)) g)) hos ros
      module M₂ = I m₂

  -- the chain into `t`, then `t` into `d`: the registers but `d` and `t` kept
  chainInto-run : ∀ rs lv s d t f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → readsR rs t os ≡ false
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os hf hos rd =
    M₃.post , steps-++ M₁.run (steps-++ M₂.run M₃.run) , trans M₃.wrote M₂.wrote
      , (λ r ed et → trans (M₃.kept r ed) (M₂.kept r et)) , same-trans M₂.same M₃.same
    where
      m₁ = movIn-run s t (opnd rs f) (leafW bits lv f) (opnd-val s rs lv f hf)
      module M₁ = I m₁
      m₂ = opsCode-run rs lv s M₁.post t os (leafW bits lv f) M₁.same M₁.kept M₁.wrote hos rd
      module M₂ = I m₂
      m₃ = movIn-run M₂.post d (regO t) (get M₂.post t) (val-reg M₂.post t)
      module M₃ = I m₃

  private
    leaf-nospare : ∀ rs l → LeafOK (NoSpare rs) l → readsL rs spare l ≡ false
    leaf-nospare rs (lword i) h = h
    leaf-nospare rs (limm n)  h = refl

    rest-nospare : ∀ rs os → RestOK (NoSpare rs) os → readsR rs spare os ≡ false
    rest-nospare rs []             _        = refl
    rest-nospare rs ((_ , l) ∷ os) (h , hs) = cong₂ _∨_ (leaf-nospare rs l h) (rest-nospare rs os hs)

  -- the target register: the spare when a later operand reads `d`
  chainSwapped-run : ∀ rs lv s d f os → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os → RestOK (NoSpare rs) os
    → Σ S (λ s′ → Steps s (chainSwapped rs d (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainSwapped-run rs lv s d f os hf hos hns = sw (readsR rs d os) refl
    where
      sw : ∀ b → readsR rs d os ≡ b
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ = chainInto-run rs lv s d spare f os hf hos (rest-nospare rs os hns)
      sw false e =
        let x = chainInto-run rs lv s d d f os hf hos e
        in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x)) , (λ r ed _ → proj₁ (proj₂ (proj₂ (proj₂ x))) r ed ed) , proj₂ (proj₂ (proj₂ (proj₂ x)))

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

    swap-if-ok : ∀ P o b f l → ChainOK P (chain f ((o , l) ∷ []))
               → ChainOK P (if b then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ []))
    swap-if-ok P o true  f l (hf , hl , _) = hl , hf , tt
    swap-if-ok P o false f l h             = h

    swap1-val : ∀ rs d lv o → Comm o → ∀ f l → chainW bits lv (swap1 rs d o f l) ≡ chainW bits lv (chain f ((o , l) ∷ []))
    swap1-val rs d lv o cm f l = swap-if-val lv o cm (readsL rs d l ∧ not (readsL rs d f)) f l

    swap1-ok : ∀ rs d P o f l → ChainOK P (chain f ((o , l) ∷ [])) → ChainOK P (swap1 rs d o f l)
    swap1-ok rs d P o f l = swap-if-ok P o (readsL rs d l ∧ not (readsL rs d f)) f l

  -- the swap computes the same and reads the same words
  swap-val : ∀ rs d lv c → chainW bits lv (swap rs d c) ≡ chainW bits lv c
  swap-val rs d lv (chain f [])                         = refl
  swap-val rs d lv (chain f ((cadd , l) ∷ []))          = swap1-val rs d lv cadd ⊕-comm f l
  swap-val rs d lv (chain f ((cadd , l) ∷ x ∷ xs))      = refl
  swap-val rs d lv (chain f ((csub , l) ∷ xs))          = refl
  swap-val rs d lv (chain f ((cmul , l) ∷ []))          = swap1-val rs d lv cmul ⊗-comm f l
  swap-val rs d lv (chain f ((cmul , l) ∷ x ∷ xs))      = refl

  swap-ok : ∀ rs d P c → ChainOK P c → ChainOK P (swap rs d c)
  swap-ok rs d P (chain f [])                    h = h
  swap-ok rs d P (chain f ((cadd , l) ∷ []))     h = swap1-ok rs d P cadd f l h
  swap-ok rs d P (chain f ((cadd , l) ∷ x ∷ xs)) h = h
  swap-ok rs d P (chain f ((csub , l) ∷ xs))     h = h
  swap-ok rs d P (chain f ((cmul , l) ∷ []))     h = swap1-ok rs d P cmul f l h
  swap-ok rs d P (chain f ((cmul , l) ∷ x ∷ xs)) h = h

  -- ★ the lowering of a chain computes it
  chain-run : ∀ rs lv s d c → ChainOK (LV s rs lv) c → ChainOK (NoSpare rs) c
    → Σ S (λ s′ → Steps s (chainCode rs d c) s′ × (get s′ d ≡ chainW bits lv c)
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → get s′ r ≡ get s r) × Same s s′)
  chain-run rs lv s d c hv hn =
    proj₁ x , proj₁ (proj₂ x) , trans (proj₁ (proj₂ (proj₂ x))) (swap-val rs d lv c) , proj₂ (proj₂ (proj₂ x))
    where
      c′ = swap rs d c
      hv′ = swap-ok rs d (LV s rs lv) c hv
      hn′ = swap-ok rs d (NoSpare rs) c hn
      x = chainSwapped-run rs lv s d (Chain.first c′) (Chain.rest c′) (proj₁ hv′) (proj₂ hv′) (proj₂ hn′)
