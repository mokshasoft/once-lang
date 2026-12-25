-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddrRun — D643 (plan 0.159): the three-address lowering of a chain
-- (`ThreeAddr.chainCode`) computes it. Generic over the arch: `ThreeAddrSem` is what the proof reads
-- of its machine. That is a state's registers (`get`), the registers a write lands in (`Dst`:
-- riscv64's `zero` ignores one), a run of a list of instructions (`Steps`), what a run keeps besides
-- the registers (`Same`), and one lemma per instruction. ★ `chain-run`: from a state whose operands
-- (registers, or literals: plan 0.159 C11) hold the chain's words, the code leaves the chain in `d`. It keeps every register but
-- `d`, the spare and the literal register `spareL` (D762: a `*`, and (prototype) a `/`, `%` or compare, by a
-- literal is formed there): riscv's ops write no other register, so no per-op clobber set.
-- riscv64 instantiates it.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddrRun where

open import Data.Nat.Base using (ℕ; suc; _<_; _^_; _+_; _<ᵇ_)
open import Data.Nat.Properties using (+-comm)
open import Data.Integer.Base using (+_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Once.Spec.Word as OnceWord
open import Once.Arith.Machine.Chain using (chain; cadd; csub; cmul; cdiv; crem; ccmp; lword; limm)
open import Once.Arith.CmpOp using (cmp-bit)
open import Once.Arith.Machine.ChainSem using (leafW; opW; restW; chainW; LeafOK; RestOK; ChainOK; leafW-below; opW-below)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr; Factor; pow; pow+1; other; factor)
import Once.Arith.Machine.AddressWords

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
    -- (plan 0.159 C11) `t := a << k`, the low word of `a · 2^k`
    shlN-step : ∀ s t a k → Dst t → Σ S (λ s′ → Steps s (shlN t a k ∷ []) s′
                × (get s′ t ≡ OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ (2 ^ k))))
                × (∀ r → eqR r t ≡ false → get s′ r ≡ get s r) × Same s s′)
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

-- (plan 0.159 C11) a factor taken as a shift is its power, or its power and one more
factor-pow : ∀ n k → factor n ≡ pow k → n ≡ 2 ^ k
factor-pow 0 k ()
factor-pow 1 k ()
factor-pow 2 k refl = refl
factor-pow 3 k ()
factor-pow 4 k refl = refl
factor-pow 5 k ()
factor-pow 6 k ()
factor-pow 7 k ()
factor-pow 8 k refl = refl
factor-pow 9 k ()
factor-pow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))) k ()

factor-pow1 : ∀ n k → factor n ≡ pow+1 k → n ≡ suc (2 ^ k)
factor-pow1 0 k ()
factor-pow1 1 k ()
factor-pow1 2 k ()
factor-pow1 3 k refl = refl
factor-pow1 4 k ()
factor-pow1 5 k refl = refl
factor-pow1 6 k ()
factor-pow1 7 k ()
factor-pow1 8 k ()
factor-pow1 9 k refl = refl
factor-pow1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))) k ()

module Run {A : ThreeAddrArch} (M : ThreeAddrSem A) where
  open ThreeAddrArch A
  open ThreeAddrSem M
  open ThreeAddr A using (Opnd; rg; li; nth; opnd; readsO; readsR; opR; viaL; mulL; opN; opOn; opsOn; mvIn; firstC; laterR; chainInto; chainCode)
  private
    module AW = Once.Arith.Machine.AddressWords bits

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

  -- an operand's word: its register's, or the literal's (plan 0.159 C11)
  valO : S → Opnd → ℕ
  valO s (rg r) = get s r
  valO s (li n) = OnceWord.Width.fromℤ bits (+ n)

  -- operand `i` holds the word `lv i`, a word (D397: below the modulus)
  LV : S → List Opnd → (ℕ → ℕ) → ℕ → Set
  LV s rs lv i = (valO s (nth rs i) ≡ lv i) × (lv i < OnceWord.Width.modulus bits)

  -- a leaf's word is a word
  leafB : ∀ s rs lv l → LeafOK (LV s rs lv) l → leafW bits lv l < OnceWord.Width.modulus bits
  leafB s rs lv (lword i) h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (lword i) (proj₂ h)
  leafB s rs lv (limm n)  h = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) lv (limm n) tt

  -- a literal's word is a word
  litB : ∀ n → OnceWord.Width.fromℤ bits (+ n) < OnceWord.Width.modulus bits
  litB n = leafW-below bits (proj₁ bits-wide) (proj₂ bits-wide) (λ _ → 0) (limm n) tt

  -- the bound, carried over an equal word
  below≡ : ∀ {x y} → x ≡ y → y < OnceWord.Width.modulus bits → x < OnceWord.Width.modulus bits
  below≡ e h = subst (λ z → z < OnceWord.Width.modulus bits) (sym e) h

  -- a leaf's operand holds the leaf's word
  opnd-val : ∀ s rs lv l → LeafOK (LV s rs lv) l → valO s (opnd rs l) ≡ leafW bits lv l
  opnd-val s rs lv (lword i) h = proj₁ h
  opnd-val s rs lv (limm n)  h = refl

  NoSpare : List Opnd → ℕ → Set
  NoSpare rs i = readsO (nth rs i) spare ≡ false

  -- D762: operand `i` is not the literal register
  NoSpL : List Opnd → ℕ → Set
  NoSpL rs i = readsO (nth rs i) spareL ≡ false

  private
    ∨-false : ∀ a b → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
    ∨-false false b e = refl , e
    ∨-false true  b ()

    -- one instruction, its word as `v′`
    one : ∀ {s is t v v′} → v ≡ v′ → One s is t v → Into s s is t v′
    one e x = O.post x , O.run x , trans (O.wrote x) e , (λ r et _ → O.kept x r et) , O.same x

    into≡ : ∀ {s₀ s is t v v′} → v ≡ v′ → Into s₀ s is t v → Into s₀ s is t v′
    into≡ e x = I.post x , I.run x , trans (I.wrote x) e , I.kept x , I.same x

    pick : ∀ (b : Bool) {s₀ s xs ys t v} → Into s₀ s xs t v → Into s₀ s ys t v → Into s₀ s (if b then xs else ys) t v
    pick true  x y = x
    pick false x y = y

    mvJ : ∀ s t a b → Dst t → eqR a t ≡ b → Into s s (if b then [] else mvR t a ∷ []) t (get s a)
    mvJ s t a true  dt e = s , steps-[] , cong (get s) (sym (eqR-true e)) , (λ r _ _ → refl) , same-refl
    mvJ s t a false dt e = one refl (mvR-step s t a dt)

  mvIn-run : ∀ s t a → Dst t → Into s s (mvIn t a) t (get s a)
  mvIn-run s t a dt = mvJ s t a (eqR a t) dt refl

  -- `t := a ∘ b`, of registers
  opR-run : ∀ s t a o b → Dst t → get s a < OnceWord.Width.modulus bits → get s b < OnceWord.Width.modulus bits
          → One s (opR t a o b) t (opW bits o (get s a) (get s b))
  opR-run s t a cadd     b dt ba bb = addR-step s t a b dt
  opR-run s t a csub     b dt ba bb = subR-step s t a b dt
  opR-run s t a cmul     b dt ba bb = mulR-step s t a b dt
  opR-run s t a cdiv     b dt ba bb = divR-step s t a b dt
  opR-run s t a crem     b dt ba bb = remR-step s t a b dt
  opR-run s t a (ccmp o) b dt ba bb = cmpR-step s o t a b dt ba bb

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

  -- …`b` a literal formed first
  viaL-run : ∀ s t a o n → Dst t → eqR a spareL ≡ false → get s a < OnceWord.Width.modulus bits
           → Into s s (viaL t a o n) t (opW bits o (get s a) (OnceWord.Width.fromℤ bits (+ n)))
  viaL-run s t a o n dt na ba =
    lit-op s t a n (opW bits o) dt na (λ s′ ea el → opR-run s′ t a o spareL dt (below≡ ea ba) (below≡ el (litB n)))

  -- `a · (2^k + 1)` as `a · 2^k + a`
  private
    shift-add : ∀ x p → OnceWord.Width._⊕_ bits (OnceWord.Width._⊗_ bits x (OnceWord.Width.norm bits p)) x
                      ≡ OnceWord.Width._⊗_ bits x (OnceWord.Width.norm bits (suc p))
    shift-add x p = trans (cong (OnceWord.Width.norm bits) (+-comm (OnceWord.Width._⊗_ bits x (OnceWord.Width.norm bits p)) x)) (AW.scale-form x p)

  -- a `*` by a literal: a shift, a shift and an add, or the literal formed first
  mulL-run : ∀ s t a n f → factor n ≡ f → Dst t → eqR a spareL ≡ false → get s a < OnceWord.Width.modulus bits
           → Into s s (mulL t a n f) t (OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ n)))
  mulL-run s t a n (pow k) e dt na ba =
    one (cong (λ m → OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ m))) (sym (factor-pow n k e))) (shlN-step s t a k dt)
  mulL-run s t a n (pow+1 k) e dt na ba =
    let x₁ = shlN-step s spareL a k dst-spareL
        x₂ = addR-step (O.post x₁) t spareL a dt
    in O.post x₂ , steps-++ (O.run x₁) (O.run x₂)
      , trans (O.wrote x₂) (trans (cong₂ (OnceWord.Width._⊕_ bits) (O.wrote x₁) (O.kept x₁ a na))
                (trans (shift-add (get s a) (2 ^ k))
                  (cong (λ m → OnceWord.Width._⊗_ bits (get s a) (OnceWord.Width.fromℤ bits (+ m))) (sym (factor-pow1 n k e)))))
      , (λ r et el → trans (O.kept x₂ r et) (O.kept x₁ r el)) , same-trans (O.same x₁) (O.same x₂)
  mulL-run s t a n other e dt na ba = viaL-run s t a cmul n dt na ba

  -- an op by a literal: the immediate form when it fits, else the literal formed first
  opN-run : ∀ s t a o n → Dst t → eqR a spareL ≡ false → get s a < OnceWord.Width.modulus bits
          → Into s s (opN t a o n) t (opW bits o (get s a) (OnceWord.Width.fromℤ bits (+ n)))
  opN-run s t a cadd     n dt na ba = pick (n <ᵇ imm-bound) (one refl (addN-step s t a n dt)) (viaL-run s t a cadd n dt na ba)
  opN-run s t a csub     n dt na ba = pick (n <ᵇ imm-bound) (one refl (subN-step s t a n dt)) (viaL-run s t a csub n dt na ba)
  opN-run s t a cmul     n dt na ba = mulL-run s t a n (factor n) refl dt na ba
  opN-run s t a cdiv     n dt na ba = viaL-run s t a cdiv n dt na ba
  opN-run s t a crem     n dt na ba = viaL-run s t a crem n dt na ba
  opN-run s t a (ccmp o) n dt na ba = viaL-run s t a (ccmp o) n dt na ba

  -- one operation, `t := a op b`, `b` a register or a literal (`a` not the literal register)
  opOn-run : ∀ s t a o b → Dst t → eqR a spareL ≡ false → get s a < OnceWord.Width.modulus bits → valO s b < OnceWord.Width.modulus bits
           → Into s s (opOn t a o b) t (opW bits o (get s a) (valO s b))
  opOn-run s t a o (rg b) dt na ba bb = one refl (opR-run s t a o b dt ba bb)
  opOn-run s t a o (li n) dt na ba bb = opN-run s t a o n dt na ba

  -- an operand that reads neither `t` nor the literal register, after a run that wrote only those
  valO-kept : ∀ {s₀ s t} o → readsO o t ≡ false → readsO o spareL ≡ false → Kept s₀ s t → valO s o ≡ valO s₀ o
  valO-kept (rg r) rt rl kp = kp r rt rl
  valO-kept (li n) rt rl kp = refl

  leaf-nsl : ∀ rs l → LeafOK (NoSpL rs) l → readsO (opnd rs l) spareL ≡ false
  leaf-nsl rs (lword i) h = h
  leaf-nsl rs (limm n)  h = refl

  -- a leaf that does not read `t`, after a run that wrote only `t` and the literal register
  leaf-kept : ∀ rs lv s₀ s t l → Kept s₀ s t → readsO (opnd rs l) t ≡ false → LeafOK (NoSpL rs) l → LeafOK (LV s₀ rs lv) l
            → valO s (opnd rs l) ≡ leafW bits lv l
  leaf-kept rs lv s₀ s t l kp rl nl h = trans (valO-kept (opnd rs l) rl (leaf-nsl rs l nl) kp) (opnd-val s₀ rs lv l h)

  opsOn-run : ∀ rs lv s₀ s t os acc → Dst t → eqR t spareL ≡ false → Same s₀ s → Kept s₀ s t → get s t ≡ acc
            → acc < OnceWord.Width.modulus bits
            → RestOK (LV s₀ rs lv) os → RestOK (NoSpL rs) os → readsR rs t os ≡ false
            → Into s₀ s (opsOn rs t os) t (restW bits lv acc os)
  opsOn-run rs lv s₀ s t []             acc dt tl sm kp g ab _          _          _  = s , steps-[] , g , kp , sm
  opsOn-run rs lv s₀ s t ((o , l) ∷ os) acc dt tl sm kp g ab (hl , hos) (nl , nos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      rl = proj₁ (∨-false (readsO (opnd rs l) t) (readsR rs t os) rd)
      ros = proj₂ (∨-false (readsO (opnd rs l) t) (readsR rs t os) rd)
      lk = leaf-kept rs lv s₀ s t l kp rl nl hl
      m₁ = into≡ (cong₂ (opW bits o) g lk)
             (opOn-run s t t o (opnd rs l) dt tl (below≡ g ab) (below≡ lk (leafB s₀ rs lv l hl)))
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s₀ M₁.post t os (opW bits o acc (leafW bits lv l)) dt tl
             (same-trans sm M₁.same) (λ r e el → trans (M₁.kept r e el) (kp r e el))
             M₁.wrote
             (opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o acc (leafW bits lv l) ab (leafB s₀ rs lv l hl)) hos nos ros
      module M₂ = I m₂

  -- the chain's first operand (its word `v`) and its operations, into `t`
  firstC-run : ∀ rs lv s t x v os → Dst t → eqR t spareL ≡ false → valO s x ≡ v → v < OnceWord.Width.modulus bits
             → readsO x spareL ≡ false → RestOK (LV s rs lv) os → RestOK (NoSpL rs) os → laterR rs t x os ≡ false
             → Into s s (firstC rs t x os) t (restW bits lv v os)
  firstC-run rs lv s t (rg a) v [] dt tl ex bv nx _ _ _ = into≡ ex (mvIn-run s t a dt)
  firstC-run rs lv s t (rg a) v ((o , l) ∷ os) dt tl ex bv nx (hl , hos) (nl , nos) rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      ov = opnd-val s rs lv l hl
      m₁ = into≡ (cong₂ (opW bits o) ex ov)
             (opOn-run s t a o (opnd rs l) dt nx (below≡ ex bv) (below≡ ov (leafB s rs lv l hl)))
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os (opW bits o v (leafW bits lv l)) dt tl M₁.same M₁.kept M₁.wrote
             (opW-below bits (proj₁ bits-wide) (proj₂ bits-wide) o v (leafW bits lv l) bv (leafB s rs lv l hl)) hos nos rd
      module M₂ = I m₂
  firstC-run rs lv s t (li n) v os dt tl ex bv nx hos nos rd =
    M₂.post , steps-++ M₁.run M₂.run , M₂.wrote , M₂.kept , M₂.same
    where
      m₁ = one ex (liN-step s t n dt)
      module M₁ = I m₁
      m₂ = opsOn-run rs lv s M₁.post t os v dt tl M₁.same M₁.kept M₁.wrote bv hos nos rd
      module M₂ = I m₂

  -- the chain into `t`, then `t` into `d`
  chainInto-run : ∀ rs lv s d t f os → Dst d → Dst t → eqR t spareL ≡ false → LeafOK (LV s rs lv) f → RestOK (LV s rs lv) os
    → LeafOK (NoSpL rs) f → RestOK (NoSpL rs) os → laterR rs t (opnd rs f) os ≡ false
    → Σ S (λ s′ → Steps s (chainInto rs d t (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                × (∀ r → eqR r d ≡ false → eqR r t ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
  chainInto-run rs lv s d t f os dd dt tl hf hos nf nos rd =
    M₂.post , steps-++ M₁.run M₂.run , trans M₂.wrote M₁.wrote
      , (λ r ed et el → trans (M₂.kept r ed el) (M₁.kept r et el)) , same-trans M₁.same M₂.same
    where
      m₁ = firstC-run rs lv s t (opnd rs f) (leafW bits lv f) os dt tl (opnd-val s rs lv f hf) (leafB s rs lv f hf) (leaf-nsl rs f nf) hos nos rd
      module M₁ = I m₁
      m₂ = mvIn-run M₁.post d t dd
      module M₂ = I m₂

  private
    leaf-nospare : ∀ rs l → LeafOK (NoSpare rs) l → readsO (opnd rs l) spare ≡ false
    leaf-nospare rs (lword i) h = h
    leaf-nospare rs (limm n)  h = refl

    rest-nospare : ∀ rs os → RestOK (NoSpare rs) os → readsR rs spare os ≡ false
    rest-nospare rs []             _        = refl
    rest-nospare rs ((_ , l) ∷ os) (h , hs) = cong₂ _∨_ (leaf-nospare rs l h) (rest-nospare rs os hs)

    later-nospare : ∀ rs x os → RestOK (NoSpare rs) os → laterR rs spare x os ≡ false
    later-nospare rs (rg a) []       _  = refl
    later-nospare rs (rg a) (o ∷ os) hs = rest-nospare rs os (proj₂ hs)
    later-nospare rs (li n) os       hs = rest-nospare rs os hs

  -- ★ the lowering of a chain computes it
  chain-run : ∀ rs lv s d c → Dst d → Dst spare → eqR d spareL ≡ false
    → ChainOK (LV s rs lv) c → ChainOK (NoSpare rs) c → ChainOK (NoSpL rs) c
    → Σ S (λ s′ → Steps s (chainCode rs d c) s′ × (get s′ d ≡ chainW bits lv c)
                × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
  chain-run rs lv s d (chain f os) dd dsp dl (hf , hos) (_ , hns) (nf , nos) = sw (laterR rs d (opnd rs f) os) refl
    where
      sw : ∀ b → laterR rs d (opnd rs f) os ≡ b
         → Σ S (λ s′ → Steps s (chainInto rs d (if b then spare else d) (chain f os)) s′ × (get s′ d ≡ chainW bits lv (chain f os))
                     × (∀ r → eqR r d ≡ false → eqR r spare ≡ false → eqR r spareL ≡ false → get s′ r ≡ get s r) × Same s s′)
      sw true  _ = chainInto-run rs lv s d spare f os dd dsp spare-spareL hf hos nf nos (later-nospare rs (opnd rs f) os hns)
      sw false e =
        let x = chainInto-run rs lv s d d f os dd dd dl hf hos nf nos e
        in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x)) , (λ r ed _ el → proj₁ (proj₂ (proj₂ (proj₂ x))) r ed ed el) , proj₂ (proj₂ (proj₂ (proj₂ x)))
