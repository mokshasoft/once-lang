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

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<_; s≤s; z≤n)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
import Data.Bool
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; module LocState; decodeWs; in-memory?)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (module SigOpInfo; EffectShape; Pure; Emits; Halts; Answers; effect)
import Once.Spec.Type
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Machine.SinkRun (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; VFun; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallt; vcallc;
                                          vpush; vpop; vpushz; vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig; pureB; wordsB; regB)
import Once.LinCore.VCode.Machine.SinkStep
open import Once.LinCore.VCode.Machine.Straight fmt using (Straight; module Straight; Headed; hd-call; hd-callt; hd-callc; hd-straight; headed)
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.VCode.Compile.Sink fmt using (Kind; k-pure; k-no; pureK; kindI; passK; anyIn; callI; loadI; place; placeIf; hops; keeps; trades; constI; sinkC)
import Data.List.Base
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
  open Once.LinCore.VCode.Machine.SinkStep.SS fmt {FS} ldConst using (Agree; agree; agree-hd; frameI; ptI; memI; sets-pt; sets-miss; gets-agree)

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

  -- ★ the stretch before a block's first call: its instructions, which the machine steps by `stepI`
  sl : VCode ℕ → ℕ
  sl (i ⨾ c) = if callI i then 0 else suc (sl c)
  sl (jmp l as)          = 0
  sl (brt t l₀ a₀ l₁ a₁) = 0
  sl (ret xs)            = 0
  sl leave               = 0

  sl-cons : ∀ i c → callI i ≡ false → sl (i ⨾ c) ≡ suc (sl c)
  sl-cons i c q = cong (λ b → if b then 0 else suc (sl c)) q

  -- a code's head a SigOp's (`Trace.Residue.ResL` reads it)
  vopI : VIns ℕ → Bool
  vopI (vop s as rs) = true
  {-# CATCHALL #-}
  vopI i             = false

  vopHd : VCode ℕ → Bool
  vopHd (i ⨾ c)             = vopI i
  vopHd (jmp l as)          = false
  vopHd (brt t l₀ a₀ l₁ a₁) = false
  vopHd (ret xs)            = false
  vopHd leave               = false

  HdOK : VCode ℕ → VCode ℕ → Set
  HdOK c₁ c₂ = vopHd c₂ ≡ true → vopHd c₁ ≡ true

  st-of : ∀ {j} → Headed j → callI j ≡ false → Straight j
  st-of hd-call         ()
  st-of hd-callt        ()
  st-of hd-callc        ()
  st-of (hd-straight s) q = s

  ----------------------------------------------------------------------
  -- what sinks: a word SigOp (`Sink.kindI`)
  ----------------------------------------------------------------------

  record VopW (i : VIns ℕ) : Set where
    constructor vopw
    field
      {s}    : Sig
      {as rs} : List ℕ
      eq     : i ≡ vop s as rs
      w      : wordSig s ≡ true

  kn : k-no ≡ k-pure → ⊥
  kn ()

  pure-vop : ∀ i → kindI i ≡ k-pure → VopW i
  pure-vop (vop s as rs) q = go (wordSig s) refl
    where
      go : (b : Bool) → wordSig s ≡ b → VopW (vop s as rs)
      go true  e = vopw refl e
      go false e = ⊥-elim (kn (trans (sym (cong pureK e)) q))
  pure-vop (vmov d s)     ()
  pure-vop (vld d p k)    ()
  pure-vop (vst p k s)    ()
  pure-vop (vaddr d p k)  ()
  pure-vop (valloc d k)   ()
  pure-vop (vfree p k)    ()
  pure-vop (vfreec f l k) ()
  pure-vop (vpush s)      ()
  pure-vop (vpop d)       ()
  pure-vop (vpushz p k)   ()
  pure-vop (vtake d k)    ()
  pure-vop (vgive s k)    ()
  pure-vop (vbump d k)    ()
  pure-vop (vbumpt d k)   ()
  pure-vop vfits          ()
  pure-vop (vroom n)      ()
  pure-vop (vkeep s)      ()
  pure-vop (vlit d v)     ()
  pure-vop (vtag d t)     ()
  pure-vop (vcode d ℓ)    ()
  pure-vop (vnz d s)      ()
  pure-vop (vz d s)       ()
  pure-vop (vcall f as rs)    ()
  pure-vop (vcallt f as rs)   ()
  pure-vop (vcallc c w as rs) ()

  pass-pure : ∀ i j → passK (kindI i) i j ≡ true → kindI i ≡ k-pure
  pass-pure i j q = go (kindI i) refl
    where
      go : (k : Kind) → kindI i ≡ k → kindI i ≡ k-pure
      go k-pure e = e
      go k-no   e = ⊥-elim (t≢f (trans (sym q) (cong (λ k → passK k i j) e)))

  pass-of : ∀ i j → passK (kindI i) i j ≡ true → Passes i j
  pass-of i j q = passes-of i j (trans (cong (λ k → passK k i j) (sym (pass-pure i j q))) q)

  pure-hd : ∀ i c → kindI i ≡ k-pure → vopHd (i ⨾ c) ≡ true
  pure-hd i c q = subst (λ x → vopHd (x ⨾ c) ≡ true) (sym (VopW.eq (pure-vop i q))) refl

  ----------------------------------------------------------------------
  -- ★ THE RUNS
  ----------------------------------------------------------------------

  module Run (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; running; tr-0; tr-step; frozens; ResI; ResL; ResOp; LoadOK; AnsExV)

    hd : VState → Bool
    hd σ = halted (VState.vmem σ)

    -- two states equal but for their environments, pointwise equal
    record Same (σ τ : VState) : Set where
      constructor same
      field
        s-fr : VState.frame τ ≡ VState.frame σ
        s-bl : VState.blocks τ ≡ VState.blocks σ
        s-cd : VState.code τ ≡ VState.code σ
        s-mm : VState.vmem τ ≡ VState.vmem σ
        s-st : VState.stack τ ≡ VState.stack σ
        s-en : ∀ y → VState.env σ y ≡ VState.env τ y

    same-trans : ∀ {σ τ υ} → Same σ τ → Same τ υ → Same σ υ
    same-trans (same a b c d e f) (same a′ b′ c′ d′ e′ f′) = same (trans a′ a) (trans b′ b) (trans c′ c) (trans d′ d) (trans e′ e) (λ y → trans (f y) (f′ y))

    -- ★ the two codes' runs `n` steps on, from states equal but for their environments
    -- (a record: its uses compare by name, never by the runs it unfolds to)
    record Eqv (n : ℕ) (c₁ c₂ : VCode ℕ) : Set where
      constructor eqv
      field
        run : ∀ b bl e e′ m st → (∀ y → e y ≡ e′ y) → hd (stepsS P n (vstate b bl c₁ e m st)) ≡ false
            → Same (stepsS P n (vstate b bl c₁ e m st)) (stepsS P n (vstate b bl c₂ e′ m st))
              × (Tr n (vstate b bl c₁ e m st) → Tr n (vstate b bl c₂ e′ m st))

    eqv-0 : ∀ c → Eqv 0 c c
    eqv-0 c = eqv λ b bl e e′ m st q h → same refl refl refl refl refl q , λ t → tr-0

    eqv-trans : ∀ n c₁ c₂ c₃ → Eqv n c₁ c₂ → Eqv n c₂ c₃ → Eqv n c₁ c₃
    eqv-trans n c₁ c₂ c₃ E₁ E₂ = eqv λ b bl e e′ m st q h →
      let r₁ = Eqv.run E₁ b bl e e m st (λ y → refl) h
          h₂ = trans (cong halted (Same.s-mm (proj₁ r₁))) h
          r₂ = Eqv.run E₂ b bl e e′ m st q h₂
      in same-trans (proj₁ r₁) (proj₁ r₂) , λ t → proj₂ r₂ (proj₂ r₁ t)

    -- a halted state stays
    unhalt : ∀ n σ → hd (stepsS P n σ) ≡ false → hd σ ≡ false
    unhalt n σ h = go (hd σ) refl
      where
        go : (b : Bool) → hd σ ≡ b → hd σ ≡ false
        go false q = q
        go true  q = ⊥-elim (t≢f (trans (sym q) (trans (cong hd (sym (frozens n σ q))) h)))

    -- ★ one straight step
    step1 : ∀ j c b bl e m st → callI j ≡ false → halted m ≡ false
          → stepS P (vstate b bl (j ⨾ c) e m st) ≡ vstate b bl c (proj₁ (stepI j e m)) (proj₂ (stepI j e m)) st
    step1 j c b bl e m st nc hm =
      trans (Straight.steps (st-of (headed j) nc) Data.Nat._≟_ ldConst fr P b bl c e m st)
            (cong (λ h → if h then vstate b bl (j ⨾ c) e m st else vstate b bl c (proj₁ (stepI j e m)) (proj₂ (stepI j e m)) st) hm)

    ----------------------------------------------------------------------
    -- residues moved
    ----------------------------------------------------------------------

    -- (a load's: the code after it not a SigOp's)
    resl-no : ∀ p j c e m → vopHd c ≡ false → ResL p j c e m
    resl-no p j (vmov d s ⨾ c)        e m q = tt
    resl-no p j (vld d p′ k ⨾ c)      e m q = tt
    resl-no p j (vst p′ k s ⨾ c)      e m q = tt
    resl-no p j (vaddr d p′ k ⨾ c)    e m q = tt
    resl-no p j (valloc d k ⨾ c)      e m q = tt
    resl-no p j (vfree p′ k ⨾ c)      e m q = tt
    resl-no p j (vfreec f l k ⨾ c)    e m q = tt
    resl-no p j (vpush s ⨾ c)         e m q = tt
    resl-no p j (vpop d ⨾ c)          e m q = tt
    resl-no p j (vpushz p′ k ⨾ c)     e m q = tt
    resl-no p j (vtake d k ⨾ c)       e m q = tt
    resl-no p j (vgive s k ⨾ c)       e m q = tt
    resl-no p j (vbump d k ⨾ c)       e m q = tt
    resl-no p j (vbumpt d k ⨾ c)      e m q = tt
    resl-no p j (vfits ⨾ c)           e m q = tt
    resl-no p j (vroom n ⨾ c)         e m q = tt
    resl-no p j (vkeep s ⨾ c)         e m q = tt
    resl-no p j (vlit d v ⨾ c)        e m q = tt
    resl-no p j (vtag d t ⨾ c)        e m q = tt
    resl-no p j (vcode d ℓ ⨾ c)       e m q = tt
    resl-no p j (vop s as rs ⨾ c)     e m ()
    resl-no p j (vnz d s ⨾ c)         e m q = tt
    resl-no p j (vz d s ⨾ c)          e m q = tt
    resl-no p j (vcall f as rs ⨾ c)   e m q = tt
    resl-no p j (vcallt f as rs ⨾ c)  e m q = tt
    resl-no p j (vcallc x w as rs ⨾ c) e m q = tt
    resl-no p j (jmp l as)            e m q = tt
    resl-no p j (brt t l₀ a₀ l₁ a₁)   e m q = tt
    resl-no p j (ret xs)              e m q = tt
    resl-no p j leave                 e m q = tt

    resl-move : ∀ p j c₁ c₂ e e′ m → HdOK c₁ c₂ → e p ≡ e′ p → ResL p j c₁ e m → ResL p j c₂ e′ m
    resl-move p j c₁ c₂ e e′ m hk pq r = go₂ (vopHd c₂) refl
      where
        go₁ : ∀ c → vopHd c ≡ true → ResL p j c e m → LoadOK e m p j
        go₁ (vop s as rs ⨾ c) q r′ = r′
        go₂ : (b : Bool) → vopHd c₂ ≡ b → ResL p j c₂ e′ m
        go₂ false q = resl-no p j c₂ e′ m q
        go₂ true  q = go₃ c₂ q (λ {x} ep → go₁ c₁ (hk q) r (trans pq ep))
          where
            go₃ : ∀ c → vopHd c ≡ true → LoadOK e′ m p j → ResL p j c e′ m
            go₃ (vop s as rs ⨾ c) q′ l = l

    -- ★ an instruction's residue, at environments agreeing at its operands, the code after it by `HdOK`
    res-move : ∀ x c₁ c₂ e e′ m → callI x ≡ false → (loadI x ≡ true → HdOK c₁ c₂) → Agree (useI x) e e′ → ResI x c₁ e m → ResI x c₂ e′ m
    res-move (vop s as rs)  c₁ c₂ e e′ m nc hk a r = λ g → r (trans (gets-agree as a) g)
    res-move (vld d p k)    c₁ c₂ e e′ m nc hk a r = resl-move p k c₁ c₂ e e′ m (hk refl) (agree-hd a) r
    res-move (vmov d s)     c₁ c₂ e e′ m nc hk a r = tt
    res-move (vst p k s)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vaddr d p k)  c₁ c₂ e e′ m nc hk a r = tt
    res-move (valloc d k)   c₁ c₂ e e′ m nc hk a r = tt
    res-move (vfree p k)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vfreec f l k) c₁ c₂ e e′ m nc hk a r = tt
    res-move (vpush s)      c₁ c₂ e e′ m nc hk a r = tt
    res-move (vpop d)       c₁ c₂ e e′ m nc hk a r = tt
    res-move (vpushz p k)   c₁ c₂ e e′ m nc hk a r = tt
    res-move (vtake d k)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vgive s k)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vbump d k)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vbumpt d k)   c₁ c₂ e e′ m nc hk a r = tt
    res-move vfits          c₁ c₂ e e′ m nc hk a r = tt
    res-move (vroom n)      c₁ c₂ e e′ m nc hk a r = tt
    res-move (vkeep s)      c₁ c₂ e e′ m nc hk a r = tt
    res-move (vlit d v)     c₁ c₂ e e′ m nc hk a r = tt
    res-move (vtag d t)     c₁ c₂ e e′ m nc hk a r = tt
    res-move (vcode d ℓ)    c₁ c₂ e e′ m nc hk a r = tt
    res-move (vnz d s)      c₁ c₂ e e′ m nc hk a r = tt
    res-move (vz d s)       c₁ c₂ e e′ m nc hk a r = tt
    res-move (vcall f as rs)    c₁ c₂ e e′ m () hk a r
    res-move (vcallt f as rs)   c₁ c₂ e e′ m () hk a r
    res-move (vcallc x w as rs) c₁ c₂ e e′ m () hk a r

    -- a word SigOp's answer is a register's: it asks nothing of the memory
    reg-mem : ∀ {B} (b : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B) → regB b ≡ true → in-memory? B ≡ false
    reg-mem (Once.Spec.Type.b-var {i = ()} _)
    reg-mem Once.Spec.Type.b-Int     q = refl
    reg-mem Once.Spec.Type.b-Float   q = refl
    reg-mem Once.Spec.Type.b-Unit    ()
    reg-mem Once.Spec.Type.b-Void    ()
    reg-mem (Once.Spec.Type.b-* l r) ()
    reg-mem (Once.Spec.Type.b-+ l r) ()

    ans-word : ∀ s ws m → wordSig s ≡ true → AnsExV s ws m
    ans-word s ws m w im =
      ⊥-elim (t≢f (trans (sym im) (reg-mem (SigOpInfo.conB (Sig.info s))
        (∧-r (wordsB (SigOpInfo.baseA (Sig.info s))) (regB (SigOpInfo.conB (Sig.info s)))
          (∧-r (pureB (effect (Sig.info s))) (wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regB (SigOpInfo.conB (Sig.info s))) w)))))

    eqv-at : ∀ {n n′ c₁ c₂} → n ≡ n′ → Eqv n c₁ c₂ → Eqv n′ c₁ c₂
    eqv-at refl E = E

    -- ★ one instruction ahead of both
    eqv-cons′ : ∀ n x c₁ c₂ → callI x ≡ false → (loadI x ≡ true → HdOK c₁ c₂) → Eqv n c₁ c₂ → ∀ b bl e e′ m st → (∀ y → e y ≡ e′ y)
              → hd (stepsS P (suc n) (vstate b bl (x ⨾ c₁) e m st)) ≡ false
              → Same (stepsS P (suc n) (vstate b bl (x ⨾ c₁) e m st)) (stepsS P (suc n) (vstate b bl (x ⨾ c₂) e′ m st))
                × (Tr (suc n) (vstate b bl (x ⨾ c₁) e m st) → Tr (suc n) (vstate b bl (x ⨾ c₂) e′ m st))
    eqv-cons′ n x c₁ c₂ nc hk E b bl e e′ m st q hf =
        subst₂ (λ σ τ → Same (stepsS P n σ) (stepsS P n τ)) (sym sv) (sym sr) (proj₁ r)
      , λ t → tr-step (λ run → res-move x c₁ c₂ e e′ m nc hk A (t 0 (s≤s z≤n) run))
                      (subst (Tr n) (sym sr) (proj₂ r (subst (Tr n) sv (λ j lt → t (suc j) (s≤s lt)))))
      where
        hm = unhalt (suc n) (vstate b bl (x ⨾ c₁) e m st) hf
        A : Agree (useI x) e e′
        A = agree (λ y _ → q y)
        sv : stepS P (vstate b bl (x ⨾ c₁) e m st) ≡ vstate b bl c₁ (proj₁ (stepI x e m)) (proj₂ (stepI x e m)) st
        sv = step1 x c₁ b bl e m st nc hm
        sr : stepS P (vstate b bl (x ⨾ c₂) e′ m st) ≡ vstate b bl c₂ (proj₁ (stepI x e′ m)) (proj₂ (stepI x e m)) st
        sr = trans (step1 x c₂ b bl e′ m st nc hm) (cong (λ mm → vstate b bl c₂ (proj₁ (stepI x e′ m)) mm st) (sym (memI x e e′ m A)))
        r = Eqv.run E b bl (proj₁ (stepI x e m)) (proj₁ (stepI x e′ m)) (proj₂ (stepI x e m)) st (λ y → ptI x e e′ m A y (q y))
              (subst (λ σ → hd (stepsS P n σ) ≡ false) sv hf)

    eqv-cons : ∀ n x c₁ c₂ → callI x ≡ false → (loadI x ≡ true → HdOK c₁ c₂) → Eqv n c₁ c₂ → Eqv (suc n) (x ⨾ c₁) (x ⨾ c₂)
    eqv-cons n x c₁ c₂ nc hk E = eqv λ b bl e e′ m st q hf → eqv-cons′ n x c₁ c₂ nc hk E b bl e e′ m st q hf

    -- ★ the same code, its stretch
    eqv-refl : ∀ c → Eqv (sl c) c c
    eqv-refl (i ⨾ c) = go (callI i) refl
      where
        go : (b : Bool) → callI i ≡ b → Eqv (sl (i ⨾ c)) (i ⨾ c) (i ⨾ c)
        go true  q = eqv-at (sym (cong (λ b → if b then 0 else suc (sl c)) q)) (eqv-0 (i ⨾ c))
        go false q = eqv-at (sym (sl-cons i c q)) (eqv-cons (sl c) i c c q (λ _ h → h) (eqv-refl c))
    eqv-refl (jmp l as)          = eqv-0 _
    eqv-refl (brt t l₀ a₀ l₁ a₁) = eqv-0 _
    eqv-refl (ret xs)            = eqv-0 _
    eqv-refl leave               = eqv-0 _

    -- ★ a word SigOp and an instruction it passes, swapped: two steps, then the same code
    eqv-swap′ : ∀ s as rs j c → wordSig s ≡ true → Passes (vop s as rs) j → ∀ b bl e e′ m st → (∀ y → e y ≡ e′ y)
              → hd (stepsS P (suc (suc (sl c))) (vstate b bl (vop s as rs ⨾ j ⨾ c) e m st)) ≡ false
              → Same (stepsS P (suc (suc (sl c))) (vstate b bl (vop s as rs ⨾ j ⨾ c) e m st)) (stepsS P (suc (suc (sl c))) (vstate b bl (j ⨾ vop s as rs ⨾ c) e′ m st))
                × (Tr (suc (suc (sl c))) (vstate b bl (vop s as rs ⨾ j ⨾ c) e m st) → Tr (suc (suc (sl c))) (vstate b bl (j ⨾ vop s as rs ⨾ c) e′ m st))
    eqv-swap′ s as rs j c w ps b bl e e′ m st q hf = S , T
      where
        i = vop s as rs
        nc = Passes.nc ps
        σv = vstate b bl (i ⨾ j ⨾ c) e m st
        σr = vstate b bl (j ⨾ i ⨾ c) e′ m st
        hm = unhalt (suc (suc (sl c))) σv hf
        e₁ = proj₁ (stepI i e m)
        m₁ = proj₂ (stepI i e m)
        sv1 = step1 i (j ⨾ c) b bl e m st refl hm
        hf₁ : hd (stepsS P (suc (sl c)) (vstate b bl (j ⨾ c) e₁ m₁ st)) ≡ false
        hf₁ = subst (λ σ → hd (stepsS P (suc (sl c)) σ) ≡ false) sv1 hf
        hm₁ = unhalt (suc (sl c)) (vstate b bl (j ⨾ c) e₁ m₁ st) hf₁
        e₂ = proj₁ (stepI j e₁ m₁)
        m₂ = proj₂ (stepI j e₁ m₁)
        sv2 = step1 j c b bl e₁ m₁ st nc hm₁
        hf₂ : hd (stepsS P (sl c) (vstate b bl c e₂ m₂ st)) ≡ false
        hf₂ = subst (λ σ → hd (stepsS P (sl c) σ) ≡ false) sv2 hf₁
        hm₂ = unhalt (sl c) (vstate b bl c e₂ m₂ st) hf₂
        WSv = word-step s as rs e m w hm₁
        SW = swapI s as rs j e m w ps hm₁
        eˢ = proj₁ (stepI j e m)
        mˢ = proj₂ (stepI j e m)
        Aj : Agree (useI j) e′ e
        Aj = agree (λ y _ → sym (q y))
        eʳ₁ = proj₁ (stepI j e′ m)
        mʳ₁ = proj₂ (stepI j e′ m)
        mq₁ : mʳ₁ ≡ mˢ
        mq₁ = memI j e′ e m Aj
        eq₁ : ∀ y → eʳ₁ y ≡ eˢ y
        eq₁ y = ptI j e′ e m Aj y (sym (q y))
        hˢ : halted (proj₂ (stepI i eˢ mˢ)) ≡ false
        hˢ = trans (cong halted (proj₁ SW)) hm₂
        WS = word-step s as rs eˢ mˢ w hˢ
        hmʳ₁ : halted mʳ₁ ≡ false
        hmʳ₁ = trans (cong halted mq₁) (trans (cong halted (sym (WordStep.mv WS))) hˢ)
        sr1 = step1 j (i ⨾ c) b bl e′ m st nc hm
        sr2 = step1 i c b bl eʳ₁ mʳ₁ st refl hmʳ₁
        Ai : Agree (useI i) eʳ₁ eˢ
        Ai = agree (λ y _ → eq₁ y)
        eʳ₂ = proj₁ (stepI i eʳ₁ mʳ₁)
        mq₂ : proj₂ (stepI i eʳ₁ mʳ₁) ≡ m₂
        mq₂ = trans (cong (λ mm → proj₂ (stepI i eʳ₁ mm)) mq₁) (trans (memI i eʳ₁ eˢ mˢ Ai) (proj₁ SW))
        eq₂ : ∀ y → e₂ y ≡ eʳ₂ y
        eq₂ y = trans (proj₂ SW y) (sym (trans (cong (λ mm → proj₁ (stepI i eʳ₁ mm) y) mq₁) (ptI i eʳ₁ eˢ mˢ Ai y (eq₁ y))))
        R = Eqv.run (eqv-refl c) b bl e₂ eʳ₂ m₂ st eq₂ hf₂
        two-v : stepS P (stepS P σv) ≡ vstate b bl c e₂ m₂ st
        two-v = trans (cong (stepS P) sv1) sv2
        two-r : stepS P (stepS P σr) ≡ vstate b bl c eʳ₂ m₂ st
        two-r = trans (cong (stepS P) sr1) (trans sr2 (cong (λ mm → vstate b bl c eʳ₂ mm st) mq₂))
        S : Same (stepsS P (suc (suc (sl c))) σv) (stepsS P (suc (suc (sl c))) σr)
        S = subst₂ (λ x y → Same (stepsS P (sl c) x) (stepsS P (sl c) y)) (sym two-v) (sym two-r) (proj₁ R)
        -- `j` read none of `i`'s answers; `j` wrote none of `i`'s operands
        Aj′ : Agree (useI j) e₁ e′
        Aj′ = agree (λ y yin → trans (cong (λ f → f y) (WordStep.ev WSv))
                                 (trans (sets-miss e rs _ y (none-in y rs (useI j) (Passes.du ps) yin)) (q y)))
        gas : gets eʳ₁ as ≡ gets e as
        gas = gets-agree as (agree (λ x xin → trans (eq₁ x) (frameI j e m x (none-in x (defI j) as (Passes.ud ps) xin))))
        T : Tr (suc (suc (sl c))) σv → Tr (suc (suc (sl c))) σr
        T t = tr-step r0 (tr-step r1 rest)
          where
            t0 = t 0 (s≤s z≤n)
            t1 = t 1 (s≤s (s≤s z≤n))
            tv2 : Tr (sl c) (vstate b bl c e₂ m₂ st)
            tv2 = subst (Tr (sl c)) two-v (λ k lt → t (suc (suc k)) (s≤s (s≤s lt)))
            rest : Tr (sl c) (stepS P (stepS P σr))
            rest = subst (Tr (sl c)) (sym two-r) (proj₂ R tv2)
            r0 : VResR σr
            r0 run = res-move j c (i ⨾ c) e₁ e′ m nc (λ l → ⊥-elim (t≢f (trans (sym l) (Passes.nl ps)))) Aj′
                       (subst (λ mm → ResI j c e₁ mm) (WordStep.mv WSv) (subst VResR sv1 t1 hm₁))
            r1 : VResR (stepS P σr)
            r1 = subst VResR (sym sr1) (λ run {ws′} g → ans-word s ws′ mʳ₁ w , proj₂ (t0 hm (trans (sym gas) g)))

    eqv-swap : ∀ s as rs j c → wordSig s ≡ true → Passes (vop s as rs) j
             → Eqv (suc (suc (sl c))) (vop s as rs ⨾ j ⨾ c) (j ⨾ vop s as rs ⨾ c)
    eqv-swap s as rs j c w ps = eqv λ b bl e e′ m st q hf → eqv-swap′ s as rs j c w ps b bl e e′ m st q hf
