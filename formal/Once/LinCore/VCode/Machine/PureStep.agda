-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.PureStep — plan 0.159 ana B4: ★ WHAT A SINKING INSTRUCTION DOES, a constant or a word SigOp
-- (`Compile.Sink.kindI`): its words (`words`) written at its names (`eff`), the memory's role registers aside
-- (`pure-step`), where its argument has words that decode (`Ready`). An instruction it passes (`Compile.Sink.passK`) steps
-- alike before and after it (`comm`); so do the pending ones in order (`runD`, `comm-D`), and one of them runs first where
-- it passes those before it (`runD-pop`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool
open import Data.Bool using (Bool; true; false; if_then_else_; not; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Once.Spec.Type as ST
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.SigOp.Info using (module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers)

module Once.LinCore.VCode.Machine.PureStep (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.Sink fmt using (Kind; k-pure; k-no; kindI; pureK; anyIn; callI; loadI; constI; passK)
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig; pureB; wordsB; regB)
import Once.LinCore.VCode.Machine.RegsOff fmt as RegsOff
import Once.LinCore.VCode.Machine.SinkStep fmt as SinkStep

------------------------------------------------------------------------
-- 1. ★ names apart: what passing says
------------------------------------------------------------------------

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  e = refl
  ∧₁ false ()

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

  not-t : ∀ b → not b ≡ true → b ≡ false
  not-t false _ = refl
  not-t true  ()

-- no name in both
Apart : List ℕ → List ℕ → Set
Apart xs ys = ∀ x → memN x xs ≡ true → memN x ys ≡ false

apart : ∀ xs ys → anyIn xs ys ≡ false → Apart xs ys
apart []       ys q x ()
apart (z ∷ xs) ys q x m = go (x ≡ᵇ z) refl m
  where
    go : ∀ b → (x ≡ᵇ z) ≡ b → (b ∨ memN x xs) ≡ true → memN x ys ≡ false
    go true  e _  = subst (λ n → memN n ys ≡ false) (sym (Data.Nat.Properties.≡ᵇ⇒≡ x z (subst Data.Bool.T (sym e) tt))) (SinkStep.∨-l (memN z ys) (anyIn xs ys) q)
    go false _ m′ = apart xs ys (SinkStep.∨-r (memN z ys) (anyIn xs ys) q) x m′

-- an instruction of these uses and definitions, apart from `i`'s
record Dj (i : VIns ℕ) (U D : List ℕ) : Set where
  constructor dj
  field
    d-u : Apart (defI i) U
    u-d : Apart D (useI i)
    d-d : Apart D (defI i)

past-dj : ∀ {i j} → passK (kindI i) i j ≡ true → Dj i (useI j) (defI j)
past-dj {i} {j} = go (kindI i)
  where
    A = anyIn (defI i) (useI j)
    B = anyIn (defI j) (useI i)
    C = anyIn (defI j) (defI i)
    go : ∀ k → passK k i j ≡ true → Dj i (useI j) (defI j)
    go k-pure q = dj (apart (defI i) (useI j) (not-t A (∧₁ (not A) q)))
                     (apart (defI j) (useI i) (not-t B (∧₁ (not B) (∧₂ (not A) q))))
                     (apart (defI j) (defI i) (not-t C (∧₁ (not C) (∧₂ (not B) (∧₂ (not A) q)))))
    go k-no   ()

module PS {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (litW : ∀ {b} → Lit b → StoredValue FS) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open RegsOff.RO {FS} ldConst using (Off; off; running; same)
  open SinkStep.SS {FS} ldConst
  open FlatMachine {FS} using (present)

  -- a word SigOp's run is a value
  word-pureW : ∀ s → wordSig s ≡ true → pureW s ≡ true
  word-pureW s q = cong₂ _∧_ (pe (effect (Sig.info s)) (∧₁ (pureB (effect (Sig.info s))) q))
                     (cong₂ _∧_ (wb (SigOpInfo.baseA (Sig.info s)) (∧₁ (wordsB (SigOpInfo.baseA (Sig.info s))) (∧₂ (pureB (effect (Sig.info s))) q)))
                                (rb (SigOpInfo.conB (Sig.info s)) (∧₂ (wordsB (SigOpInfo.baseA (Sig.info s))) (∧₂ (pureB (effect (Sig.info s))) q))))
    where
      pe : ∀ {B} (x : EffectShape B) → pureB x ≡ true → pureS x ≡ true
      pe Pure      _ = refl
      pe (Emits _) ()
      pe (Halts _) ()
      pe Answers   ()
      wb : ∀ {A} (b : ST.Base ST.∅ₖ A) → wordsB b ≡ true → wordsA b ≡ true
      wb (ST.b-var {i = ()} _)
      wb ST.b-Unit    _ = refl
      wb ST.b-Void    ()
      wb ST.b-Int     _ = refl
      wb ST.b-Float   _ = refl
      wb (ST.b-* l r) e = cong₂ _∧_ (wb l (∧₁ (wordsB l) e)) (wb r (∧₂ (wordsB l) e))
      wb (ST.b-+ _ _) ()
      rb : ∀ {A} (b : ST.Base ST.∅ₖ A) → regB b ≡ true → regA (kind b) ≡ true
      rb (ST.b-var {i = ()} _)
      rb ST.b-Unit    ()
      rb ST.b-Void    ()
      rb ST.b-Int     _ = refl
      rb ST.b-Float   _ = refl
      rb (ST.b-* _ _) ()
      rb (ST.b-+ _ _) ()

  ----------------------------------------------------------------------
  -- 2. ★ ITS WORDS
  ----------------------------------------------------------------------

  words : VIns ℕ → Env → List W
  words (vlit d v)    e = litW v ∷ []
  words (vtag d t)    e = SV-Tag t ∷ []
  words (vcode d ℓ)   e = SV-Code ℓ ∷ []
  words (vop s as rs) e = maybe′ (λ ws → wAns s ws ∷ []) [] (gets e as)
  {-# CATCHALL #-}
  words i             e = []

  eff : VIns ℕ → Env → Env
  eff i e = sets e (defI i) (words i e)

  Decodes : Sig → List W → Set
  Decodes s ws = present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true

  Ready : VIns ℕ → Env → Set
  Ready (vop s as rs) e = Σ (List W) λ ws → gets e as ≡ just ws × Decodes s ws
  {-# CATCHALL #-}
  Ready i             e = ⊤

  words-agree : ∀ i {e e′} → Agree (useI i) e e′ → words i e ≡ words i e′
  words-agree (vop s as rs)      a = cong (maybe′ (λ ws → wAns s ws ∷ []) []) (gets-agree as a)
  words-agree (vlit d v)         a = refl
  words-agree (vtag d t)         a = refl
  words-agree (vcode d ℓ)        a = refl
  words-agree (vmov _ _)         a = refl
  words-agree (vld _ _ _)        a = refl
  words-agree (vst _ _ _)        a = refl
  words-agree (vaddr _ _ _)      a = refl
  words-agree (valloc _ _)       a = refl
  words-agree (vfree _ _)        a = refl
  words-agree (vfreec _ _ _)     a = refl
  words-agree (vpush _)          a = refl
  words-agree (vpop _)           a = refl
  words-agree (vpushz _ _)       a = refl
  words-agree (vtake _ _)        a = refl
  words-agree (vgive _ _)        a = refl
  words-agree (vbump _ _)        a = refl
  words-agree (vbumpt _ _)       a = refl
  words-agree vfits              a = refl
  words-agree (vroom _)          a = refl
  words-agree (vkeep _)          a = refl
  words-agree (vnz _ _)          a = refl
  words-agree (vz _ _)           a = refl
  words-agree (vcall _ _ _)      a = refl
  words-agree (vcallt _ _ _)     a = refl
  words-agree (vcallc _ _ _ _)   a = refl

  ready-agree : ∀ i {e e′} → Agree (useI i) e e′ → Ready i e → Ready i e′
  ready-agree (vop s as rs)      a (ws , g , d) = ws , trans (sym (gets-agree as a)) g , d
  ready-agree (vlit d v)         a r = tt
  ready-agree (vtag d t)         a r = tt
  ready-agree (vcode d ℓ)        a r = tt
  ready-agree (vmov _ _)         a r = tt
  ready-agree (vld _ _ _)        a r = tt
  ready-agree (vst _ _ _)        a r = tt
  ready-agree (vaddr _ _ _)      a r = tt
  ready-agree (valloc _ _)       a r = tt
  ready-agree (vfree _ _)        a r = tt
  ready-agree (vfreec _ _ _)     a r = tt
  ready-agree (vpush _)          a r = tt
  ready-agree (vpop _)           a r = tt
  ready-agree (vpushz _ _)       a r = tt
  ready-agree (vtake _ _)        a r = tt
  ready-agree (vgive _ _)        a r = tt
  ready-agree (vbump _ _)        a r = tt
  ready-agree (vbumpt _ _)       a r = tt
  ready-agree vfits              a r = tt
  ready-agree (vroom _)          a r = tt
  ready-agree (vkeep _)          a r = tt
  ready-agree (vnz _ _)          a r = tt
  ready-agree (vz _ _)           a r = tt
  ready-agree (vcall _ _ _)      a r = tt
  ready-agree (vcallt _ _ _)     a r = tt
  ready-agree (vcallc _ _ _ _)   a r = tt

  -- ★ its step: its words at its names, the memory's registers aside
  record Eff (i : VIns ℕ) (e : Env) (m : Mem) : Set where
    constructor ef
    field
      e-env : proj₁ (stepI i e m) ≡ eff i e
      e-off : Off m (proj₂ (stepI i e m))

  pure-step : (∀ {b} (v : Lit b) m → run (ldConst v) m ≡ withO (litW v) m)
            → ∀ i e m → kindI i ≡ k-pure → Ready i e → Eff i e m
  pure-step L (vlit d v)    e m@(mem s al) k r = ef (cong (λ z → set e d (outOf z)) (L v m)) (subst (Off m) (sym (L v m)) same)
  pure-step L (vtag d t)    e (mem s al) k r = ef refl same
  pure-step L (vcode d ℓ)   e (mem s al) k r = ef refl same
  pure-step L (vop s as rs) e m k (ws , g , dc) = ef (trans (cong proj₁ st) (sym ef≡)) (subst (Off m) (sym (cong proj₂ st)) same)
    where
      pw : pureW s ≡ true
      pw = word-pureW s (kd (wordSig s) k)
        where
          kd : ∀ b → pureK b ≡ k-pure → b ≡ true
          kd true  _ = refl
          kd false ()
      R : List W → List W × Mem
      R xs = vopRun s xs (length rs) m
      is-word : R ws ≡ (wAns s ws ∷ [] , m)
      is-word = trans (cong (λ b → if b then wordRun s ws m else opRun s ws (length rs) m) pw) (cong (λ b → wAns s ws ∷ [] , (if b then m else faultM m)) dc)
      st : stepI (vop s as rs) e m ≡ (sets e rs (wAns s ws ∷ []) , m)
      st = trans (cong (maybe′ (λ xs → sets e rs (proj₁ (R xs)) , proj₂ (R xs)) (e , faultM m)) g) (cong (λ q → sets e rs (proj₁ q) , proj₂ q) is-word)
      ef≡ : eff (vop s as rs) e ≡ sets e rs (wAns s ws ∷ [])
      ef≡ = cong (λ mx → sets e rs (maybe′ (λ xs → wAns s xs ∷ []) [] mx)) g
  pure-step L (vmov _ _) e m () r
  pure-step L (vld _ _ _) e m () r
  pure-step L (vst _ _ _) e m () r
  pure-step L (vaddr _ _ _) e m () r
  pure-step L (valloc _ _) e m () r
  pure-step L (vfree _ _) e m () r
  pure-step L (vfreec _ _ _) e m () r
  pure-step L (vpush _) e m () r
  pure-step L (vpop _) e m () r
  pure-step L (vpushz _ _) e m () r
  pure-step L (vtake _ _) e m () r
  pure-step L (vgive _ _) e m () r
  pure-step L (vbump _ _) e m () r
  pure-step L (vbumpt _ _) e m () r
  pure-step L vfits e m () r
  pure-step L (vroom _) e m () r
  pure-step L (vkeep _) e m () r
  pure-step L (vnz _ _) e m () r
  pure-step L (vz _ _) e m () r
  pure-step L (vcall _ _ _) e m () r
  pure-step L (vcallt _ _ _) e m () r
  pure-step L (vcallc _ _ _ _) e m () r

  ----------------------------------------------------------------------
  -- 3. ★ IT COMMUTES WITH WHAT IT PASSES
  ----------------------------------------------------------------------

  -- pointwise equal
  _≗_ : Env → Env → Set
  e ≗ e′ = ∀ y → e y ≡ e′ y

  ≗-agree : ∀ {xs e e′} → e ≗ e′ → Agree xs e e′
  ≗-agree q = agree (λ x _ → q x)

  -- a map of the names that reads `U` and writes `D`
  record Act (F : Env → Env) (U D : List ℕ) : Set where
    field
      frame : ∀ e y → memN y D ≡ false → F e y ≡ e y
      pt    : ∀ e e′ → Agree U e e′ → ∀ y → e y ≡ e′ y → F e y ≡ F e′ y

    cong≗ : ∀ {e e′} → e ≗ e′ → F e ≗ F e′
    cong≗ {e} {e′} q y = pt e e′ (≗-agree q) y (q y)

    -- it keeps what it does not define
    keeps : ∀ xs e → Apart D xs → Agree xs (F e) e
    keeps xs e ap = agree (λ x m → frame e x (go x (memN x D) refl m))
      where
        go : ∀ x b → memN x D ≡ b → memN x xs ≡ true → memN x D ≡ false
        go x false q _ = q
        go x true  q m = ⊥-elim (t≢f (trans (sym m) (ap x q)))

  act-step : ∀ j m → Act (λ e → proj₁ (stepI j e m)) (useI j) (defI j)
  act-step j m = record { frame = λ e y q → frameI j e m y q ; pt = λ e e′ a y q → ptI j e e′ m a y q }

  act-eff : ∀ i → Act (eff i) (useI i) (defI i)
  act-eff i = record { frame = λ e y q → sets-miss e (defI i) (words i e) y q
                     ; pt = λ e e′ a y q → trans (cong (λ ws → sets e (defI i) ws y) (words-agree i a)) (sets-pt e e′ (defI i) (words i e′) y q) }

  comm : ∀ {F U D} → Act F U D → ∀ i → Dj i U D → ∀ e → F (eff i e) ≗ eff i (F e)
  comm {F} {U} {D} A i (dj du ud dd) e y = go (memN y (defI i)) refl
    where
      open Act A
      ws≡ : words i e ≡ words i (F e)
      ws≡ = sym (words-agree i (keeps (useI i) e ud))
      go : ∀ b → memN y (defI i) ≡ b → F (eff i e) y ≡ eff i (F e) y
      -- a name of `i`'s: `F` keeps it, and what `i` writes there
      go true  q = trans (frame (eff i e) y yD) (trans (cong (λ ws → sets e (defI i) ws y) ws≡) (sets-pt e (F e) (defI i) (words i (F e)) y (sym (frame e y yD))))
        where
          yD : memN y D ≡ false
          yD = by (memN y D) refl
            where
              by : ∀ b → memN y D ≡ b → memN y D ≡ false
              by false r = r
              by true  r = ⊥-elim (t≢f (trans (sym q) (dd y r)))
      -- another: `i` keeps it, and what `F` reads
      go false q = trans (pt (eff i e) e (Act.keeps (act-eff i) U e du) y (sets-miss e (defI i) (words i e) y q)) (sym (sets-miss (F e) (defI i) (words i (F e)) y q))

  ready-act : ∀ {F U D} → Act F U D → ∀ i → Dj i U D → ∀ e → Ready i e → Ready i (F e)
  ready-act A i (dj _ ud _) e = ready-agree i (agree {useI i} (λ x m → sym (Agree.at (Act.keeps A (useI i) e ud) x m)))

  ready-act⁻ : ∀ {F U D} → Act F U D → ∀ i → Dj i U D → ∀ e → Ready i (F e) → Ready i e
  ready-act⁻ A i (dj _ ud _) e = ready-agree i (Act.keeps A (useI i) e ud)

  ----------------------------------------------------------------------
  -- 4. ★ THE PENDING ONES, in order
  ----------------------------------------------------------------------

  runD : List (VIns ℕ) → Env → Env
  runD []      e = e
  runD (i ∷ D) e = runD D (eff i e)

  ReadyD : List (VIns ℕ) → Env → Set
  ReadyD []      e = ⊤
  ReadyD (i ∷ D) e = Ready i e × ReadyD D (eff i e)

  runD-cong : ∀ D {e e′} → e ≗ e′ → runD D e ≗ runD D e′
  runD-cong []      q = q
  runD-cong (i ∷ D) q = runD-cong D (Act.cong≗ (act-eff i) q)

  readyD-cong : ∀ D {e e′} → e ≗ e′ → ReadyD D e → ReadyD D e′
  readyD-cong []      q r       = tt
  readyD-cong (i ∷ D) q (r , s) = ready-agree i (≗-agree q) r , readyD-cong D (Act.cong≗ (act-eff i) q) s

  comm-D : ∀ {F U Df} → Act F U Df → ∀ D → All (λ d → Dj d U Df) D → ∀ e → F (runD D e) ≗ runD D (F e)
  comm-D A []      []       e y = refl
  comm-D A (i ∷ D) (p ∷ ps) e y = trans (comm-D A D ps (eff i e) y) (runD-cong D (comm A i p e) y)

  readyD-act : ∀ {F U Df} → Act F U Df → ∀ D → All (λ d → Dj d U Df) D → ∀ e → ReadyD D e → ReadyD D (F e)
  readyD-act A []      []       e r       = tt
  readyD-act A (i ∷ D) (p ∷ ps) e (r , s) = ready-act A i p e r , readyD-cong D (comm A i p e) (readyD-act A D ps (eff i e) s)

  -- a younger one joins last
  runD-++ : ∀ D D′ e → runD (D ++ D′) e ≡ runD D′ (runD D e)
  runD-++ []      D′ e = refl
  runD-++ (i ∷ D) D′ e = runD-++ D D′ (eff i e)

  readyD-++ : ∀ D D′ e → ReadyD D e → ReadyD D′ (runD D e) → ReadyD (D ++ D′) e
  readyD-++ []      D′ e r       s = s
  readyD-++ (i ∷ D) D′ e (r , q) s = r , readyD-++ D D′ (eff i e) q s

  readyD-l : ∀ D D′ e → ReadyD (D ++ D′) e → ReadyD D e
  readyD-l []      D′ e r       = tt
  readyD-l (i ∷ D) D′ e (r , q) = r , readyD-l D D′ (eff i e) q

  readyD-r : ∀ D D′ e → ReadyD (D ++ D′) e → ReadyD D′ (runD D e)
  readyD-r []      D′ e r       = r
  readyD-r (i ∷ D) D′ e (r , q) = readyD-r D D′ (eff i e) q

  -- ★ one leaves, first, past those before it
  module _ (D₁ : List (VIns ℕ)) (i : VIns ℕ) (D₂ : List (VIns ℕ)) (ps : All (λ d → Dj d (useI i) (defI i)) D₁) where
    -- it reads before them what it would after them
    pop-ready : ∀ e → ReadyD (D₁ ++ i ∷ D₂) e → Ready i e
    pop-ready e r = back D₁ ps e (proj₁ (readyD-r D₁ (i ∷ D₂) e r))
      where
        back : ∀ D → All (λ d → Dj d (useI i) (defI i)) D → ∀ e → Ready i (runD D e) → Ready i e
        back []      []       e q = q
        back (d ∷ D) (p ∷ ps) e q = ready-agree i (Act.keeps (act-eff d) (useI i) e (Dj.d-u p)) (back D ps (eff d e) q)

    runD-pop : ∀ e → runD (D₁ ++ i ∷ D₂) e ≗ runD (D₁ ++ D₂) (eff i e)
    runD-pop e y = trans (cong (λ f → f y) (runD-++ D₁ (i ∷ D₂) e))
                     (trans (runD-cong D₂ (comm-D (act-eff i) D₁ ps e) y) (sym (cong (λ f → f y) (runD-++ D₁ D₂ (eff i e)))))

    readyD-pop : ∀ e → ReadyD (D₁ ++ i ∷ D₂) e → ReadyD (D₁ ++ D₂) (eff i e)
    readyD-pop e r = readyD-++ D₁ D₂ (eff i e) (readyD-act (act-eff i) D₁ ps e (readyD-l D₁ (i ∷ D₂) e r))
                       (readyD-cong D₂ (comm-D (act-eff i) D₁ ps e) (proj₂ (readyD-r D₁ (i ∷ D₂) e r)))
