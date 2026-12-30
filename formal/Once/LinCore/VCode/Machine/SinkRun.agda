-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.SinkRun — plan 0.159 ana B4: ★ A SUNK BLOCK RUNS AS ITS LOWERING (`Compile.Sink.sinkC`).
-- A word SigOp (`Compile.WordSig.wordSig`) runs by its value, the memory as it was (`Step.wordRun`), so moved past a
-- straight instruction that neither reads its answer nor writes its operands (`Sink.passK`) the two runs meet again
-- two steps on with the same memory and environments pointwise equal (`swap`). Over the block's stretch before its
-- first call, the sunk code and the code as lowered are such runs (`sink-run`), their residues moved along.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
import Data.Bool
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; module LocState; decodeWs)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (module SigOpInfo; EffectShape; Pure; Emits; Halts; Answers; effect)
import Once.Spec.Type
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Machine.SinkRun (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; VFun; module Step; module Machine; _⨾_; vop)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig; pureB; wordsB; regB)
import Once.LinCore.VCode.Machine.SinkStep
open import Once.LinCore.VCode.Compile.Sink fmt using (Kind; k-pure; k-no; kindI; passK; anyIn; callI; loadI)
import Data.Nat.Properties

t≢f : true ≡ false → ⊥
t≢f ()

∧-l : ∀ a b → (a ∧ b) ≡ true → a ≡ true
∧-l true b q = refl

∧-r : ∀ a b → (a ∧ b) ≡ true → b ≡ true
∧-r true b q = q

-- names: one list's in another's
ᵇ-eq : ∀ m n → (m ≡ᵇ n) ≡ true → m ≡ n
ᵇ-eq m n q = Data.Nat.Properties.≡ᵇ⇒≡ m n (subst (λ b → Data.Bool.T b) (sym q) _)

any-in : ∀ x xs ys → memN x xs ≡ true → memN x ys ≡ true → anyIn xs ys ≡ true
any-in x (z ∷ zs) ys p q = go (x ≡ᵇ z) refl p
  where
    or-t : ∀ a → (a ∨ true) ≡ true
    or-t false = refl
    or-t true  = refl
    go : (b : Bool) → (x ≡ᵇ z) ≡ b → (b ∨ memN x zs) ≡ true → (memN z ys ∨ anyIn zs ys) ≡ true
    go true  e _ = cong (λ v → v ∨ anyIn zs ys) (subst (λ w → memN w ys ≡ true) (ᵇ-eq x z e) q)
    go false e r = trans (cong (memN z ys ∨_) (any-in x zs ys r q)) (or-t (memN z ys))

-- (`anyIn xs ys ≡ false`: no name of `ys` is one of `xs`)
none-in : ∀ x xs ys → anyIn xs ys ≡ false → memN x ys ≡ true → memN x xs ≡ false
none-in x xs ys n q = go (memN x xs) refl
  where
    go : (b : Bool) → memN x xs ≡ b → memN x xs ≡ false
    go false e = e
    go true  e = ⊥-elim (t≢f (trans (sym (any-in x xs ys e q)) n))

not-t : ∀ b → not b ≡ true → b ≡ false
not-t false q = refl

-- ★ what a word SigOp passing `j` is kept by (`Sink.passK`)
record Passes (i j : VIns ℕ) : Set where
  constructor passes
  field
    du : anyIn (defI i) (useI j) ≡ false
    ud : anyIn (defI j) (useI i) ≡ false
    dd : anyIn (defI j) (defI i) ≡ false
    nc : callI j ≡ false
    nl : loadI j ≡ false

passes-of : ∀ i j → passK k-pure i j ≡ true → Passes i j
passes-of i j q =
  let A = anyIn (defI i) (useI j) ; B = anyIn (defI j) (useI i) ; C = anyIn (defI j) (defI i) ; D = callI j ; E = loadI j
      q₁ = ∧-r (not A) (not B ∧ not C ∧ not D ∧ not E) q
      q₂ = ∧-r (not B) (not C ∧ not D ∧ not E) q₁
      q₃ = ∧-r (not C) (not D ∧ not E) q₂
  in passes (not-t A (∧-l (not A) _ q)) (not-t B (∧-l (not B) _ q₁)) (not-t C (∧-l (not C) _ q₂))
            (not-t D (∧-l (not D) (not E) q₃)) (not-t E (∧-r (not D) (not E) q₃))

module SR {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; W; set; sets; gets; stepI; faultM;
                                                pureS; wordsA; regA; kind; pureW; vopRun; wordRun; opRun; wAns)
  open FlatMachine {FS} using (present)
  open Once.LinCore.VCode.Machine.SinkStep.SS fmt {FS} ldConst using (Agree; agree; frameI; ptI; memI; sets-pt; sets-miss; gets-agree)

  halted : Mem → Bool
  halted m = LocState.halted (Mem.loc m)

  fault-halts : ∀ m → halted (faultM m) ≡ true
  fault-halts m = refl

  ----------------------------------------------------------------------
  -- the word SigOp, by `Compile.WordSig`
  ----------------------------------------------------------------------

  pure-eq : ∀ {B} (x : EffectShape B) → pureB x ≡ pureS x
  pure-eq Pure        = refl
  pure-eq (Emits q)   = refl
  pure-eq (Halts q)   = refl
  pure-eq Answers     = refl

  words-eq : ∀ {A} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) → wordsB b ≡ wordsA b
  words-eq (Once.Spec.Type.b-var {i = ()} _)
  words-eq Once.Spec.Type.b-Unit    = refl
  words-eq Once.Spec.Type.b-Void    = refl
  words-eq Once.Spec.Type.b-Int     = refl
  words-eq Once.Spec.Type.b-Float   = refl
  words-eq (Once.Spec.Type.b-* l r) = cong₂∧ (words-eq l) (words-eq r)
    where
      cong₂∧ : ∀ {a b c d} → a ≡ b → c ≡ d → (a ∧ c) ≡ (b ∧ d)
      cong₂∧ refl refl = refl
  words-eq (Once.Spec.Type.b-+ l r) = refl

  reg-eq : ∀ {A} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) → regB b ≡ regA (kind b)
  reg-eq (Once.Spec.Type.b-var {i = ()} _)
  reg-eq Once.Spec.Type.b-Unit    = refl
  reg-eq Once.Spec.Type.b-Void    = refl
  reg-eq Once.Spec.Type.b-Int     = refl
  reg-eq Once.Spec.Type.b-Float   = refl
  reg-eq (Once.Spec.Type.b-* l r) = refl
  reg-eq (Once.Spec.Type.b-+ l r) = refl

  word-pure : ∀ s → wordSig s ≡ true → pureW s ≡ true
  word-pure s q =
    trans (sym (cong₃ (pure-eq (effect (Sig.info s))) (words-eq (SigOpInfo.baseA (Sig.info s))) (reg-eq (SigOpInfo.conB (Sig.info s))))) q
    where
      cong₃ : ∀ {a b c d e f} → a ≡ b → c ≡ d → e ≡ f → (a ∧ c ∧ e) ≡ (b ∧ d ∧ f)
      cong₃ refl refl refl = refl

  word-run : ∀ s ws r m → pureW s ≡ true → vopRun s ws r m ≡ wordRun s ws m
  word-run s ws r m q = cong (λ b → if b then wordRun s ws m else opRun s ws r m) q

  -- ★ a word SigOp's step that does not halt: its operands' words, its answer bound, the memory as it was
  record WordStep (s : Sig) (as rs : List ℕ) (e : Env) (m : Mem) : Set where
    constructor wstep
    field
      ws  : List W
      gq  : gets e as ≡ just ws
      ev  : proj₁ (stepI (vop s as rs) e m) ≡ sets e rs (wAns s ws ∷ [])
      mv  : proj₂ (stepI (vop s as rs) e m) ≡ m

  word-step : ∀ s as rs e m → wordSig s ≡ true → halted (proj₂ (stepI (vop s as rs) e m)) ≡ false → WordStep s as rs e m
  word-step s as rs e m w h = go (gets e as) refl
    where
      K : List W → Env × Mem
      K ws = sets e rs (proj₁ (vopRun s ws (length rs) m)) , proj₂ (vopRun s ws (length rs) m)

      pr : ∀ ws → (b : Bool) → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ b
         → halted (proj₂ (K ws)) ≡ false → proj₂ (K ws) ≡ m
      pr ws true  pq hk = trans (cong (λ r → proj₂ r) (word-run s ws (length rs) m (word-pure s w)))
                                (cong (λ b → if b then m else faultM m) pq)
      pr ws false pq hk = ⊥-elim (t≢f (trans (sym (cong (λ b → halted (if b then m else faultM m)) pq))
                                       (trans (cong (λ r → halted (proj₂ r)) (sym (word-run s ws (length rs) m (word-pure s w)))) hk)))

      go : (g : Maybe (List W)) → gets e as ≡ g → WordStep s as rs e m
      go nothing   q = ⊥-elim (t≢f (trans (sym (fault-halts m))
                                    (trans (cong (λ g → halted (proj₂ (maybe′ K (e , faultM m) g))) (sym q)) h)))
      go (just ws) q =
        let st : stepI (vop s as rs) e m ≡ K ws
            st = cong (maybe′ K (e , faultM m)) q
        in wstep ws q
             (trans (cong proj₁ st) (cong (λ r → sets e rs (proj₁ r)) (word-run s ws (length rs) m (word-pure s w))))
             (trans (cong proj₂ st) (pr ws _ refl (trans (cong (λ r → halted (proj₂ r)) (sym st)) h)))

  -- a word SigOp's step at operands found and decoded
  word-eq : ∀ s as rs e m ws → wordSig s ≡ true → gets e as ≡ just ws
          → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
          → stepI (vop s as rs) e m ≡ (sets e rs (wAns s ws ∷ []) , m)
  word-eq s as rs e m ws w gq pq =
    trans (cong (maybe′ (λ ws′ → sets e rs (proj₁ (vopRun s ws′ (length rs) m)) , proj₂ (vopRun s ws′ (length rs) m)) (e , faultM m)) gq)
          (trans (cong (λ r → sets e rs (proj₁ r) , proj₂ r) (word-run s ws (length rs) m (word-pure s w)))
                 (cong (λ b → sets e rs (wAns s ws ∷ []) , (if b then m else faultM m)) pq))

  -- the decode a word SigOp's step that does not halt found
  word-present : ∀ s as rs e m → (w : wordSig s ≡ true) → (st : halted (proj₂ (stepI (vop s as rs) e m)) ≡ false)
               → present (decodeWs (SigOpInfo.baseA (Sig.info s)) (WordStep.ws (word-step s as rs e m w st))) ≡ true
  word-present s as rs e m w st = go _ refl
    where
      W′ = word-step s as rs e m w st
      ws = WordStep.ws W′
      go : (b : Bool) → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ b → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
      go true  q = q
      go false q = ⊥-elim (t≢f (trans (sym (fault-halts m))
        (trans (cong (λ b → halted (if b then m else faultM m)) (sym q))
          (trans (cong (λ r → halted (proj₂ r)) (sym (word-run s ws (length rs) m (word-pure s w))))
            (trans (cong (λ g → halted (proj₂ (maybe′ (λ ws′ → sets e rs (proj₁ (vopRun s ws′ (length rs) m)) , proj₂ (vopRun s ws′ (length rs) m)) (e , faultM m) g)))
                         (sym (WordStep.gq W′))) st)))))

  -- ★ a word SigOp `i` and an instruction `j` it passes, in either order: the same memory, the environments pointwise
  swapI : ∀ s as rs j e m → (w : wordSig s ≡ true) → Passes (vop s as rs) j → (st : halted (proj₂ (stepI (vop s as rs) e m)) ≡ false)
        → (proj₂ (stepI (vop s as rs) (proj₁ (stepI j e m)) (proj₂ (stepI j e m)))
             ≡ proj₂ (stepI j (proj₁ (stepI (vop s as rs) e m)) (proj₂ (stepI (vop s as rs) e m))))
        × (∀ y → proj₁ (stepI j (proj₁ (stepI (vop s as rs) e m)) (proj₂ (stepI (vop s as rs) e m))) y
                 ≡ proj₁ (stepI (vop s as rs) (proj₁ (stepI j e m)) (proj₂ (stepI j e m))) y)
  swapI s as rs j e m w (passes du ud dd nc nl) st = mem-eq , env-eq
    where
      i = vop s as rs
      W′ = word-step s as rs e m w st
      ws = WordStep.ws W′
      v = wAns s ws ∷ []
      e₁ = proj₁ (stepI i e m)
      m₁ = proj₂ (stepI i e m)
      e₁′ = proj₁ (stepI j e m)
      m₁′ = proj₂ (stepI j e m)

      -- `j` reads none of `i`'s answers
      A : Agree (useI j) e₁ e
      A = agree (λ x xin → trans (cong (λ f → f x) (WordStep.ev W′)) (sets-miss e rs v x (none-in x rs (useI j) du xin)))

      -- `j` writes none of `i`'s operands
      gq′ : gets e₁′ as ≡ just ws
      gq′ = trans (gets-agree as (agree (λ x xin → frameI j e m x (none-in x (defI j) as ud xin)))) (WordStep.gq W′)

      real : stepI i e₁′ m₁′ ≡ (sets e₁′ rs v , m₁′)
      real = word-eq s as rs e₁′ m₁′ ws w gq′ (word-present s as rs e m w st)

      mem-eq : proj₂ (stepI i e₁′ m₁′) ≡ proj₂ (stepI j e₁ m₁)
      mem-eq = trans (cong proj₂ real) (sym (trans (cong (λ m′ → proj₂ (stepI j e₁ m′)) (WordStep.mv W′)) (memI j e₁ e m A)))

      e₁-miss : ∀ y → memN y rs ≡ false → e₁ y ≡ e y
      e₁-miss y q = trans (cong (λ f → f y) (WordStep.ev W′)) (sets-miss e rs v y q)

      env-at : ∀ y → (b : Bool) → memN y rs ≡ b → proj₁ (stepI j e₁ m₁) y ≡ proj₁ (stepI i e₁′ m₁′) y
      env-at y true  q =
        let nd = none-in y (defI j) rs dd q
        in trans (frameI j e₁ m₁ y nd)
             (trans (cong (λ f → f y) (WordStep.ev W′))
               (trans (sym (sets-pt e₁′ e rs v y (frameI j e m y nd))) (sym (cong (λ r → proj₁ r y) real))))
      env-at y false q =
        trans (cong (λ m′ → proj₁ (stepI j e₁ m′) y) (WordStep.mv W′))
          (trans (ptI j e₁ e m A y (e₁-miss y q))
            (trans (sym (sets-miss e₁′ rs v y q)) (sym (cong (λ r → proj₁ r y) real))))

      env-eq : ∀ y → proj₁ (stepI j e₁ m₁) y ≡ proj₁ (stepI i e₁′ m₁′) y
      env-eq y = env-at y (memN y rs) refl
