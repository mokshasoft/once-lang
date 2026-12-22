-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.Image.Worded — plan 0.159 arm 2 B (A5): ★ EVERY INTEGER A CONFIGURATION HOLDS IS A WORD.
--
-- `Once.Spec.Word`: "the carrier is ℕ, a value in [0, 2^bits)". The core keeps it so:
-- - a literal is `fromℤ`;
-- - an op's answer is `norm`ed or `fromℤ` (a comparison's 0/1 is a word, as `0 < int-bits`);
-- - a world's answer is read at the target (`Boundary.atTarget`);
-- - everything else only moves words.
--
-- So `Wd` (the pointwise predicate `wordAt`, `Core.Values.PwAt`'s word condition) holds of what a run gives
-- (`worded`), and of every configuration and saved frame, step by step (`wd-stepI`), as `Image.Sized` does for sizes.
-- `Image.HoldsImage.InvI` carries it, so a fold's tree is a tree of words (`Shape.OwedArmLands`, once `worded-owed`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.Image.Worded
  (fmt : TargetNum)
  (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

import Data.Nat.Base
open import Data.Nat.Base using (zero; suc; _<_; _≤_; _^_; _*_; z≤n; s≤s; _≡ᵇ_)
open import Data.Nat.Properties using (n<1+n; m^n>0; *-monoʳ-≤; ≡ᵇ⇒≡)
open import Data.Nat.DivMod using (m%n%n≡m%n; m<n⇒m%n≡m)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
import Data.Bool.Base
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (just; nothing)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym; trans; cong)
open import Once.Spec.Word using (Carrier)
import Once.Spec.Word
import Once.Spec.Type
import Once.IR.Semantics.Value
import Once.Spec.Bool
open import Once.Spec.Type using (b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+; Int; _*_; _+_; Unit)
open import Once.IR.Semantics.Trace using (T; ret; call; halt; resT)
open import Once.Res using (returns; stopped; mapRes)
open import Once.IR.Semantics.Boundary using (atTarget)
open import Once.SigOp.Info using (SigOpSem; SigOpInfo; module SigOpInfo; blockV; primV; emitsV; haltsV; ffiV; callsV)
open import Once.Arith.Machine.IR using (MArithIR; alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; ai2f; acmp; afcmp; shape-as-type; numtype-as-type)
open import Once.Arith.Machine.Shape using (InputShape; shape-int; shape-pair; Path; here-int; here-flt; go-fst; go-snd)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.SigOp.BlockSem using (block-semM; block-semP; readLeafM)
open import Once.Arith.Prim using (ArithPrim; primSem; p-add; p-sub; p-mul; p-div; p-mod; p-neg; p-fadd; p-fsub; p-fmul; p-fdiv; p-i2f; p-fneg; p-fcmp; p-cmp)
open import Once.Arith.CmpOp using (cmp-bit; fcmp-bit)
open import Once.Denotation.DenotTrace using (sigOpT; sigOpSemT)
open import Once.LinCore.Core.FlatTypes using (int; float; ⟦_⟧b; Lit; FTy; funit; fvoid; fw; _f*_; _f+_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Image.Configurations fmt bw using (Stk; Slots; see; Cfg; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; topv; _⊳_)
open import Once.LinCore.Image.Run fmt ans bw
open import Once.LinCore.Image.Pointwise fmt ans bw using (PwE; PwS; PwC; PwR; pw-see; pw-seen; pw-shuffle)

module W = Once.Spec.Word.Width (TargetNum.int-bits fmt)

------------------------------------------------------------------------
-- 1. A word, and the words the ops give
------------------------------------------------------------------------

-- ★ a word: `norm` keeps it (`VCode.Arm.Recursion.Range.InR`, the same proposition)
InW : ℕ → Set
InW u = W.norm u ≡ u

norm-w : ∀ x → InW (W.norm x)
norm-w x = m%n%n≡m%n x W.modulus

fromℤ-w : ∀ z → InW (W.fromℤ z)
fromℤ-w (+ n)      = norm-w n
fromℤ-w (-[1+ n ]) = norm-w _

below-w : ∀ {x} → x < W.modulus → InW x
below-w lt = m<n⇒m%n≡m lt

zero-w : InW 0
zero-w = below-w (m^n>0 2 (TargetNum.int-bits fmt))

-- (a width of at least one bit: 1 < 2 ^ bits)
one-w : InW 1
one-w = below-w (go (TargetNum.int-bits fmt) (TargetNum.int-bits-pos fmt))
  where
    go : ∀ b → 0 < b → 1 < 2 ^ b
    go (suc b) _ = *-monoʳ-≤ 2 (m^n>0 2 b)

negOne-w : InW W.negOne
negOne-w = below-w (go W.modulus (m^n>0 2 (TargetNum.int-bits fmt)))
  where
    go : ∀ m → 0 < m → m Data.Nat.Base.∸ 1 < m
    go (suc k) _ = n<1+n k

if-w : ∀ c {x y} → InW x → InW y → InW (if c then x else y)
if-w true  px py = px
if-w false px py = py

-- (the `intMin` branch: taken only when the operand is `intMin`, a word as the operand is)
intMin-w : ∀ {a} c → InW a → (a ≡ᵇ W.intMin) ∧ c ≡ true → InW W.intMin
intMin-w {a} c ra q = subst InW (≡ᵇ⇒≡ a W.intMin (∧-l q)) ra
  where
    ∧-l : ∀ {x y} → x ∧ y ≡ true → Data.Bool.Base.T x
    ∧-l {true} _ = tt

div-w : ∀ a b → InW a → InW (W._/ˢ_ a b)
div-w a b ra = if-w (b ≡ᵇ 0) negOne-w (by ((a ≡ᵇ W.intMin) ∧ (b ≡ᵇ W.negOne)) refl)
  where
    by : ∀ c → (a ≡ᵇ W.intMin) ∧ (b ≡ᵇ W.negOne) ≡ c → InW (if c then W.intMin else W.fromℤ (W.tdivℤ (W.toℤ a) (W.toℤ b)))
    by true  q = intMin-w (b ≡ᵇ W.negOne) ra q
    by false _ = fromℤ-w (W.tdivℤ (W.toℤ a) (W.toℤ b))

mod-w : ∀ a b → InW a → InW (W._%ˢ_ a b)
mod-w a b ra = if-w (b ≡ᵇ 0) ra (if-w ((a ≡ᵇ W.intMin) ∧ (b ≡ᵇ W.negOne)) zero-w (fromℤ-w (W.tmodℤ (W.toℤ a) (W.toℤ b))))

bit-w : ∀ c → InW (if c then 1 else 0)
bit-w c = if-w c one-w zero-w

------------------------------------------------------------------------
-- 2. Words in values: a word condition per base, flat, at a Spec type, in a core value
------------------------------------------------------------------------

wAtb : ∀ {b} → ⟦ b ⟧b → Set
wAtb {int}   u = InW u
wAtb {float} _ = ⊤

wAtlit : ∀ {b} (v : Lit b) → wAtb (lit v)
wAtlit {int}   z = fromℤ-w z
wAtlit {float} _ = tt

-- ★ the pointwise predicate: every word a value holds (no condition at a cell)
wordAt : PwAt
wordAt = record { atμ = λ F i P → P ; atfn = λ i c P → P ; atν = λ F S i P → P
                ; unμ = λ p → p ; unfn = λ p → p ; unν = λ p → p
                ; atb = wAtb ; atlit = wAtlit }

Wd : ∀ {A} → MV A → Set
Wd = Pw wordAt

-- a flat value's words
WdF : ∀ a → ⟦ a ⟧f → Set
WdF funit    _        = ⊤
WdF fvoid    ()
WdF (fw b)   x        = wAtb {b} x
WdF (a f* b) (x , y)  = WdF a x × WdF b y
WdF (a f+ b) (inj₁ x) = WdF a x
WdF (a f+ b) (inj₂ y) = WdF b y

-- a Spec value's words, at its base evidence
WV : ∀ {A} → Once.Spec.Type.Base Once.Spec.Type.∅ₖ A → Once.IR.Semantics.Value.⟦_⟧ Carrier Carrier A → Set
WV (b-var {i = ()} _)
WV b-Unit    _        = ⊤
WV b-Void    ()
WV b-Int     u        = InW u
WV b-Float   _        = ⊤
WV (b-* a b) (x , y)  = WV a x × WV b y
WV (b-+ a b) (inj₁ x) = WV a x
WV (b-+ a b) (inj₂ y) = WV b y

wd-mvF : ∀ a (y : ⟦ a ⟧f) → WdF a y → Wd (mvF a y)
wd-mvF funit    y        w        = tt
wd-mvF fvoid    ()
wd-mvF (fw int)   y      w        = w
wd-mvF (fw float) y      w        = tt
wd-mvF (a f* b) (x , y)  (wx , wy) = wd-mvF a x wx , wd-mvF b y wy
wd-mvF (a f+ b) (inj₁ x) w        = wd-mvF a x w
wd-mvF (a f+ b) (inj₂ y) w        = wd-mvF b y w

wd-toF : ∀ a (x : MV ⌜ a ⌝) → Wd x → WdF a (toF a (er x))
wd-toF funit      x           w         = tt
wd-toF fvoid      ()
wd-toF (fw int)   (mbase u)   w         = w
wd-toF (fw float) (mbase u)   w         = tt
wd-toF (a f* b)   (mpair x y) (wx , wy) = wd-toF a x wx , wd-toF b y wy
wd-toF (a f+ b)   (minl x)    w         = wd-toF a x w
wd-toF (a f+ b)   (minr y)    w         = wd-toF b y w

wv-toV : ∀ {A} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (y : ⟦ flat b ⟧f) → WdF (flat b) y → WV b (toV b y)
wv-toV (b-var {i = ()} _)
wv-toV b-Unit    y        w         = tt
wv-toV b-Void    ()
wv-toV b-Int     y        w         = w
wv-toV b-Float   y        w         = tt
wv-toV (b-* a b) (x , y)  (wx , wy) = wv-toV a x wx , wv-toV b y wy
wv-toV (b-+ a b) (inj₁ x) w         = wv-toV a x w
wv-toV (b-+ a b) (inj₂ y) w         = wv-toV b y w

wd-fromV : ∀ {A} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) v → WV b v → WdF (flat b) (fromV b v)
wd-fromV (b-var {i = ()} _)
wd-fromV b-Unit    v        w         = tt
wd-fromV b-Void    ()
wd-fromV b-Int     v        w         = w
wd-fromV b-Float   v        w         = tt
wd-fromV (b-* a b) (x , y)  (wx , wy) = wd-fromV a x wx , wd-fromV b y wy
wd-fromV (b-+ a b) (inj₁ x) w         = wd-fromV a x w
wd-fromV (b-+ a b) (inj₂ y) w         = wd-fromV b y w

-- a world's answer, read at the target, is words
wv-at : ∀ {A} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) v → WV b (atTarget fmt A v)
wv-at (b-var {i = ()} _)
wv-at b-Unit    v        = tt
wv-at b-Void    ()
wv-at b-Int     v        = norm-w v
wv-at b-Float   v        = tt
wv-at (b-* a b) (x , y)  = wv-at a x , wv-at b y
wv-at (b-+ a b) (inj₁ x) = wv-at a x
wv-at (b-+ a b) (inj₂ y) = wv-at b y

------------------------------------------------------------------------
-- 3. ★ Every answer of an op is words, when its argument is
------------------------------------------------------------------------

-- every answer a computation can return has `P`
Ans : ∀ {X : Set} → (X → Set) → T X → Set
Ans P (ret x)      = P x
Ans P (call o a k) = ∀ y → Ans P (k y)
Ans P (halt o a)   = ⊤

ans-fmap : ∀ {X Y : Set} {P : Y → Set} (f : X → Y) (m : T X) → Ans (λ x → P (f x)) m → Ans P (fmapT f m)
ans-fmap f (ret x)      a = a
ans-fmap f (call o x k) a = λ y → ans-fmap f (k y) (a y)
ans-fmap f (halt o x)   a = tt

ans-path : ∀ {X : Set} {P : X → Set} (m : T X) {t y} → Ans P m → OpPath m t (inj₁ y) → P y
ans-path (ret x)      a p-ret      = a
ans-path (call o x k) a (p-call p) = ans-path (k _) (a _) p

-- an arith block's int answer, at an argument of words
wd-path : ∀ {sh} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ (shape-as-type sh)) (p : Path sh NInt) inp → WV b inp → InW (readLeafM p inp)
wd-path {shape-int}       b-Int     here-int   inp w        = w
wd-path {shape-pair s s′} (b-* a b) (go-fst p) (x , y) (wx , wy) = wd-path a p x wx
wd-path {shape-pair s s′} (b-* a b) (go-snd p) (x , y) (wx , wy) = wd-path b p y wy

wd-block : ∀ {sh} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ (shape-as-type sh)) (e : MArithIR sh NInt) inp → WV b inp
         → InW (block-semM e fmt inp)
wd-block b (alit z)      inp w = fromℤ-w z
wd-block b (ainput p)    inp w = wd-path b p inp w
wd-block b (aadd x y)    inp w = norm-w _
wd-block b (asub x y)    inp w = norm-w _
wd-block b (amul x y)    inp w = norm-w _
wd-block b (adiv x y)    inp w = div-w (block-semM x fmt inp) (block-semM y fmt inp) (wd-block b x inp w)
wd-block b (amod x y)    inp w = mod-w (block-semM x fmt inp) (block-semM y fmt inp) (wd-block b x inp w)
wd-block b (aneg x)      inp w = norm-w _
wd-block b (acmp o x y)  inp w = bit-w _
wd-block b (afcmp o x y) inp w = bit-w _

ans-mono : ∀ {X : Set} {P Q : X → Set} (f : ∀ x → P x → Q x) (m : T X) → Ans P m → Ans Q m
ans-mono f (ret x)      a = f x a
ans-mono f (call o x k) a = λ y → ans-mono f (k y) (a y)
ans-mono f (halt o x)   a = tt

ans-res : ∀ {B} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B) r → Ans (WV b) (resT (mapRes (atTarget fmt B) r))
ans-res b (returns x) = wv-at b x
ans-res b stopped     = tt

wv-bool : ∀ (u : Once.IR.Semantics.Value.⟦_⟧ᵍ Carrier Carrier (Unit {0} + Unit)) → WV (b-+ b-Unit b-Unit) (Once.IR.Semantics.Value.eraseᵍ Carrier Carrier {B = Unit {0} + Unit} u)
wv-bool (inj₁ _) = tt
wv-bool (inj₂ _) = tt

-- a primitive's answer
wd-prim : ∀ {A B} (p : ArithPrim A B) (a : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B) v
        → WV a v → WV b (Once.IR.Semantics.Value.eraseᵍ Carrier Carrier (primSem p fmt v))
wd-prim p-add  (b-* b-Int b-Int) b-Int (x , y) w = norm-w _
wd-prim p-sub  (b-* b-Int b-Int) b-Int (x , y) w = norm-w _
wd-prim p-mul  (b-* b-Int b-Int) b-Int (x , y) w = norm-w _
wd-prim p-div  (b-* b-Int b-Int) b-Int (x , y) (wx , _) = div-w x y wx
wd-prim p-mod  (b-* b-Int b-Int) b-Int (x , y) (wx , _) = mod-w x y wx
wd-prim p-neg  b-Int b-Int x w = norm-w _
wd-prim p-fadd a b-Float v w = tt
wd-prim p-fsub a b-Float v w = tt
wd-prim p-fmul a b-Float v w = tt
wd-prim p-fdiv a b-Float v w = tt
wd-prim p-i2f  a b-Float v w = tt
wd-prim p-fneg a b-Float v w = tt
wd-prim (p-fcmp h o) (b-* b-Float b-Float) (b-+ b-Unit b-Unit) (x , y) w = wv-bool (primSem (p-fcmp h o) fmt (x , y))
wd-prim (p-cmp o)    (b-* b-Int b-Int)     (b-+ b-Unit b-Unit) (x , y) w = wv-bool (primSem (p-cmp o) fmt (x , y))

-- a block's answer
wd-blockV : ∀ {sh n} (e : MArithIR sh n) (a : Once.Spec.Type.Base Once.Spec.Type.∅ₖ (shape-as-type sh)) (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ (numtype-as-type n)) v
          → WV a v → WV b (Once.IR.Semantics.Value.eraseᵍ Carrier Carrier (block-semP e fmt v))
wd-blockV {n = NInt}   e a b-Int   v w = wd-block a e v w
wd-blockV {n = NFloat} e a b-Float v w = tt

-- ★ every answer of an op's contract is words, at an argument of words
sem-ans : ∀ {A B} (si : SigOpInfo A B) (e : SigOpSem A B) v → WV (SigOpInfo.baseA si) v → Ans (WV (SigOpInfo.conB si)) (sigOpSemT fmt ans si e v)
sem-ans si (blockV e refl refl) v w = wd-blockV e (SigOpInfo.baseA si) (SigOpInfo.conB si) v w
sem-ans si (primV p)            v w = wd-prim p (SigOpInfo.baseA si) (SigOpInfo.conB si) v w
sem-ans si (emitsV refl)        v w = λ _ → unitW (SigOpInfo.conB si)
  where
    unitW : (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Unit) → WV b tt
    unitW b-Unit = tt
sem-ans si (haltsV refl)        v w = tt
sem-ans {A} {B} si ffiV         v w = ans-res (SigOpInfo.conB si) (ans (SigOpInfo.name si) A B v)
sem-ans si callsV               v w = λ y → wv-at (SigOpInfo.conB si) y

-- ★ so an op's run, at an argument of words, gives words
wd-op : ∀ s (x : MV ⌜ sdom s ⌝) {t y} → Wd x → OpPath (opF s (toF (sdom s) (er x))) t (inj₁ y) → Wd (mvF (scod s) y)
wd-op s x w p =
  wd-mvF (scod s) _
    (ans-path (opF s (toF (sdom s) (er x)))
       (ans-fmap (fromV (SigOpInfo.conB (Sig.info s)))
          (sigOpT fmt ans (Sig.info s) (toV (SigOpInfo.baseA (Sig.info s)) (toF (sdom s) (er x))))
          (ans-mono (wd-fromV (SigOpInfo.conB (Sig.info s)))
             (sigOpT fmt ans (Sig.info s) (toV (SigOpInfo.baseA (Sig.info s)) (toF (sdom s) (er x))))
             (sem-ans (Sig.info s) (SigOpInfo.sem (Sig.info s)) (toV (SigOpInfo.baseA (Sig.info s)) (toF (sdom s) (er x)))
                (wv-toV (SigOpInfo.baseA (Sig.info s)) (toF (sdom s) (er x)) (wd-toF (sdom s) x w)))))
       p)

------------------------------------------------------------------------
-- 4. ★ A run keeps words (as `Events.Semantics.sized` keeps sizes)
------------------------------------------------------------------------

-- a copy holds the words it copied
wd-copy : ∀ {A} (v : MV A) n → Wd v → Wd (proj₁ (copy v n))
wd-copy mone        n w        = tt
wd-copy (mpair a b) n (wa , wb) = wd-copy a n wa , wd-copy b (proj₁ (proj₂ (copy a n))) wb
wd-copy (minl a)    n w        = wd-copy a n w
wd-copy (minr b)    n w        = wd-copy b n w
wd-copy (mbase x)   n w        = w
wd-copy (mmu i v)   n w        = wd-copy v n w
wd-copy (mct x)     n w        = wd-copy x n w
wd-copy (mfn i c x) n w        = wd-copy x n w
wd-copy (mnu i p)   n w        = wd-copy p n w

wd-leaf : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → Wd e → Wd v → Wd w
wd-leaf (lf-dup {v = v} {n}) se sv = sv , wd-copy v n sv
wd-leaf lf-drop se sv = tt
wd-leaf lf-In se sv = sv
wd-leaf lf-Outμ se sv = sv
wd-leaf (lf-copy {e = e} {n}) se sv = wd-copy e n se
wd-leaf lf-lam se sv = sv
wd-leaf lf-lamω se sv = sv
wd-leaf lf-lamωᶜ se sv = sv
wd-leaf lf-unf se sp = sp

worded : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Run ds f e v n (gives w n′) t → Wd e → Wd v → Wd w
worded-map : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n y n′ t}
           → RunMap ds F alg e G x n (gives y n′) t → Wd e → Wd x → Wd y
worded-mapB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n y n′ t}
            → RunMapB ds F p alg e G x n (gives y n′) t → Wd e → Wd x → Wd y

worded (r-move π) se sv = pw-mv wordAt π sv
worded (r-∘ rg (go-on rf)) se sv = worded rf se (worded rg se sv)
worded (r-⊗ rf (go-on (fm-gives rg))) se (sa , sc) = (worded rf se sa , worded rg se sc)
worded (r-leaf l) se sv = wd-leaf l se sv
worded (r-view vw r) se sv = let (se′ , sv′) = pw-view wordAt vw se sv in worded r se′ sv′
worded (r-call c r) se sv = let (se′ , sv′) = pw-call wordAt c se sv in worded r se′ sv′
worded (r-cata w rm (go-on ra)) se sv = worded ra se (worded-map rm se sv)
worded (r-cata-reuse rm (go-on (fm-gives rg))) se sv = worded rg se (worded-map rm se sv)
worded (r-bcata rm (go-on ra)) (sv , se) _ = worded ra (sv , se) (worded-mapB rm se sv)
worded (r-lend (fm-gives r)) se (sx , sa) = (sx , worded r (se , sx) sa)
worded (r-op {s = s} {x = x} p) se sv = wd-op s x sv p
worded (r-iter r (go-on done)) se sv = worded r se sv
worded (r-iter r (go-on (again rn))) se sv = worded rn se (worded r se sv)
worded (r-tmp r w p) se sv = worded r se sv

worded-map (m-id r) se sx = worded r se sx
worded-map m-one se sx = sx
worded-map m-b se sx = sx
worded-map m-μ se sx = sx
worded-map (m-inl (fm-gives r)) se sx = worded-map r se sx
worded-map (m-inr (fm-gives r)) se sx = worded-map r se sx
worded-map (m-pair r (go-on (fm-gives r′))) se (sx , sx′) = (worded-map r se sx , worded-map r′ se sx′)

worded-mapB (b-id r) se sx = worded r (sx , se) tt
worded-mapB b-one se sx = tt
worded-mapB b-b se sx = sx
worded-mapB b-μ se sx = tt
worded-mapB (b-inl (fm-gives r)) se sx = worded-mapB r se sx
worded-mapB (b-inr (fm-gives r)) se sx = worded-mapB r se sx
worded-mapB (b-pair r (go-on (fm-gives r′))) se (sx , sx′) = (worded-mapB r se sx , worded-mapB r′ se sx′)

------------------------------------------------------------------------
-- 5. ★ On the image: every word a configuration and its saved frames hold, step by step (as `Image.Sized`)
------------------------------------------------------------------------

WdE : ∀ {Es} → Slots Es → Set
WdE = PwE wordAt

WdC : ∀ {sh} → Cfg sh → Set
WdC = PwC wordAt

WdR : ∀ {U T} → Ret U T → Set
WdR = PwR wordAt

wd-subst : ∀ {A B} (e : A ≡ B) (x : MV A) → Wd x → Wd (subst MV e x)
wd-subst refl x w = w

wd-xchg : ∀ {F L} {e : LF∙ F (μt F) ≡ L} {x x′ : MV (μt F)} {a a′ : MV L} → Xchg e x a x′ a′ → Wd x → Wd a → Wd x′ × Wd a′
wd-xchg {e = e} (xg {v = v} {w = w}) wv wa = wd-subst (sym e) w wa , wd-subst e v wv

wd-topv : ∀ t {Es} (es : Slots (t ⊳ Es)) → WdE es → WdE (topv t es)
wd-topv nothing  es w = tt
wd-topv (just E) es w = pw-see wordAt es w , tt

-- the start: nothing held
wd-start : WdC start
wd-start = (tt , tt) , (tt , tt)

-- ★ a step keeps every held word
wd-stepI : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
         → StepI c r m n t c′ r′ m′ n′ → WdC m → WdR r → WdC m′ × WdR r′
wd-stepI (i-shuffle s) c wr = pw-shuffle wordAt s c , wr
wd-stepI (i-xchg g) (we , (wa , (wb , wo))) wr = (we , (proj₁ (wd-xchg g wa wb) , (proj₂ (wd-xchg g wa wb) , wo))) , wr
wd-stepI (i-prim run) (we , (wv , wo)) wr = (we , (worded run tt wv , wo)) , wr
wd-stepI (i-opend _) (we , (_ , wo)) wr = (we , wo) , wr
wd-stepI i-oncify c wr = c , wr
wd-stepI i-case₁ c wr = c , wr
wd-stepI i-case₂ c wr = c , wr
wd-stepI (i-ecase₁ {es = es} eq) (we , wo) wr = ((pw-seen wordAt {es = es} eq we , we) , wo) , wr
wd-stepI (i-ecase₂ {es = es} eq) (we , wo) wr = ((pw-seen wordAt {es = es} eq we , we) , wo) , wr
wd-stepI (i-call {es = es}) (we , (wa , wo)) wr = (wd-topv _ es we , (wa , tt)) , (we , (wo , wr))
wd-stepI i-ret (_ , (wb , _)) (we , (wo , wr)) = (we , (wb , wo)) , wr
wd-stepI i-reti c wr = c , wr
wd-stepI i-loop c wr = c , wr
wd-stepI i-icall (we , (wf , wo)) wr = (tt , (wf , tt)) , (we , (wo , wr))
wd-stepI (i-icallω {es = es} _) (we , (wa , wo)) wr = ((pw-see wordAt es we , tt) , (wa , tt)) , (we , (wo , wr))
wd-stepI i-iobs (we , (wn , wo)) wr = (tt , (wn , tt)) , (we , (wo , wr))
wd-stepI (i-ccopy {es = es} _) (we , (_ , wo)) wr = ((pw-see wordAt es we , tt) , (tt , tt)) , (we , (wo , wr))
wd-stepI (i-lcopy {es = es} {n = n} _) (we , (_ , wo)) wr = (we , (wd-copy (see es) n (pw-see wordAt es we) , wo)) , wr
wd-stepI (i-ncopy {es = es} _) (we , (_ , wo)) wr = ((pw-see wordAt es we , tt) , (tt , tt)) , (we , (wo , wr))
wd-stepI i-cfree (we , (wf , wo)) wr = (tt , (wf , tt)) , (we , (wo , wr))
wd-stepI i-nfree (we , (wn , wo)) wr = (tt , (wn , tt)) , (we , (wo , wr))
wd-stepI i-open1 (we , ((wx , wa) , wo)) wr = (we , ((wx , wa) , wo)) , wr
wd-stepI i-nopen (we , (wp , wo)) wr = (we , (wp , wo)) , wr
wd-stepI (i-reclose _) (we , (wx , wo)) wr = (we , (wx , wo)) , wr
wd-stepI (i-recloseν _) (we , (wp , wo)) wr = (we , (wp , wo)) , wr
wd-stepI i-fopen (we , (wx , wo)) wr = (we , (wx , wo)) , wr
wd-stepI i-fopenν (we , (wp , wo)) wr = (we , (wp , wo)) , wr
