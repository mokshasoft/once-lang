-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StepLocal — plan 0.146 B1.4b (D436, step 3): the LOCAL step
-- theorem — an image step that stays in its root's code, against the flat
-- code at its point.
--
-- A root (the start code, a block) is lowered once at its frame
-- `φ = frameOf root`; its code lies in the program (`R`). At a path `s` into
-- it, `Here s m fs`: the flat pc is the point's address, the run has not
-- stopped, and the configuration `m` is in the frame (`CfgW`). Each step
-- whose next code is the path's successor moves `Here` along, by its
-- `LowerSim*` lemma, in the steps that lemma counts, keeping what `Keep`
-- says and the heap counter where the image's is.
--
-- The frame fits each step needs come from the frame itself: every code
-- inside the root reaches no further than the root (`sub-peak`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_)
open import Data.Nat.Properties using (+-comm; +-assoc; +-suc; ≤-refl; ≤-trans; m≤m⊔n; m≤n⊔m; m≤n+m)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++; ++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum using (_⊎_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (false; true)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)

module Once.LinCore.StepLocal
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; seeAt; tailˢ; Cfg; _∥_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open Univ using (tys; nus)
open import Once.LinCore.Layout fmt bw
open Frame using (EP; OP)
open import Once.LinCore.Lower fmt bw
open import Once.LinCore.MoveCode using (mvSS; mvSSd; mvPS; mvSP)
open import Once.LinCore.Live fmt bw using (LiveB)
open import Once.LinCore.LowerSimX fmt ans bw using (module SimX)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSim fmt ans bw
open import Once.LinCore.LowerSimD fmt ans bw using (module SimD)
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (Sub; whole; next; left; right; eleft; eright; body)
open import Once.LinCore.LowAt fmt ans bw using (Inside; in-trans; in-r; in-∷; module At)
open import Once.LinCore.PointAt fmt ans bw using (module Fetch)
import Once.LinCore.Moves

------------------------------------------------------------------------
-- 1. ★ A CODE INSIDE A ROOT REACHES NO FURTHER THAN THE ROOT.
------------------------------------------------------------------------

infix 4 _≤²_
_≤²_ : ℕ × ℕ → ℕ × ℕ → Set
x ≤² y = proj₁ x ≤ proj₁ y × proj₂ x ≤ proj₂ y

≤²-refl : ∀ {x} → x ≤² x
≤²-refl = ≤-refl , ≤-refl

≤²-trans : ∀ {x y z} → x ≤² y → y ≤² z → x ≤² z
≤²-trans (a , b) (c , d) = ≤-trans a c , ≤-trans b d

-- the three parts of `a ⊔² (b ⊔² c)`
private
  hd : ∀ a b c → a ≤ a ⊔ (b ⊔ c)
  hd a b c = m≤m⊔n a (b ⊔ c)

  md : ∀ a b c → b ≤ a ⊔ (b ⊔ c)
  md a b c = ≤-trans (m≤m⊔n b c) (m≤n⊔m a (b ⊔ c))

  tl′ : ∀ a b c → c ≤ a ⊔ (b ⊔ c)
  tl′ a b c = ≤-trans (m≤n⊔m b c) (m≤n⊔m a (b ⊔ c))

hd² : ∀ x y z → x ≤² x ⊔² y ⊔² z
hd² x y z = hd (proj₁ x) (proj₁ y) (proj₁ z) , hd (proj₂ x) (proj₂ y) (proj₂ z)

md² : ∀ x y z → y ≤² x ⊔² y ⊔² z
md² x y z = md (proj₁ x) (proj₁ y) (proj₁ z) , md (proj₂ x) (proj₂ y) (proj₂ z)

tl² : ∀ x y z → z ≤² x ⊔² y ⊔² z
tl² x y z = tl′ (proj₁ x) (proj₁ y) (proj₁ z) , tl′ (proj₂ x) (proj₂ y) (proj₂ z)

-- a code's shape is within its peak
at-peak : ∀ {sh T} (c : Codeᴵ sh T) → (envW sh , opW sh) ≤² peakC c
at-peak end           = ≤²-refl
at-peak (i ⨾ c)       = hd² _ (peakI i) (peakC c)
at-peak (case c₁ c₂)  = hd² _ (peakC c₁) (peakC c₂)
at-peak (ecase c₁ c₂) = hd² _ (peakC c₁) (peakC c₂)
at-peak halted        = ≤²-refl

-- ★ every path's code within the root's peak
sub-peak : ∀ {sh U sh′ U′} {root : Codeᴵ sh U} {c : Codeᴵ sh′ U′} → Sub root c → peakC c ≤² peakC root
sub-peak whole = ≤²-refl
sub-peak (next {s = s} {i = i} {k} p) = ≤²-trans (tl² (at s) (peakI i) (peakC k)) (sub-peak p)
sub-peak (left {Es} {A} {B} {S} {c₁ = c₁} {c₂} p) =
  ≤²-trans (md² (at (Es ∣ (A ⊕t B) ∷ S)) (peakC c₁) (peakC c₂)) (sub-peak p)
sub-peak (right {Es} {A} {B} {S} {c₁ = c₁} {c₂} p) =
  ≤²-trans (tl² (at (Es ∣ (A ⊕t B) ∷ S)) (peakC c₁) (peakC c₂)) (sub-peak p)
sub-peak (eleft {E₁} {E₂} {Es} {S} {c₁ = c₁} {c₂} p) =
  ≤²-trans (md² (at ((E₁ ⊕t E₂) ∷ Es ∣ S)) (peakC c₁) (peakC c₂)) (sub-peak p)
sub-peak (eright {E₁} {E₂} {Es} {S} {c₁ = c₁} {c₂} p) =
  ≤²-trans (tl² (at ((E₁ ⊕t E₂) ∷ Es ∣ S)) (peakC c₁) (peakC c₂)) (sub-peak p)
sub-peak (body {E} {Es} {A} {B} {S} {b = b} {k} p) =
  ≤²-trans (md² (at (E ∷ Es ∣ A ∷ S)) (peakC b) (peakC k)) (sub-peak p)

------------------------------------------------------------------------
-- 2. ★ HERE: at a path of a root, in its frame.
------------------------------------------------------------------------

module Loc {FS : FrameSemantics} (U : Univ)
           (ncty : ∀ {F S} → (F , S) ∈ nus U → cty (F , S) ∈ Univ.cts U)
           (ldConst : ∀ {b} → Lit b → AbstractInstr)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (prog : AbstractTrace)
           {sh₀ U₀} (root : Codeᴵ sh₀ U₀) (j : ℕ)
           (L₀ : At.Low U ncty ldConst (frameOf root) j root)
           (R : Inside prog (At.code U ncty ldConst (frameOf root) j L₀)) where

  φ : Frame
  φ = frameOf root

  open At U ncty ldConst φ j
  open SubLow using (L; ins)
  open Low using (lm; lfin; lcin)
  open Lowering U ncty ldConst
  open Rel {FS} U wordOf
  open Sim {FS} U wordOf
  open CfgW
  open Fetch {FS} using (in-seg)
  open SimD {FS} U wordOf using (case₁-sim; case₂-sim; ecase₁-sim; ecase₂-sim)
  open SimX {FS} U wordOf using (xchg-sim)
  open import Once.LinCore.Moves {FS} using (Seg; Seg-++ˡ; slot; Keep; Ran; RanW; Old; ran-refl; ranS; MovedS; module Keep; module Ran; BornAt)
  open Ran using (r-keep; r-pc; r-next; r-born; r-old; r-top)
  open Keep using (k-slots; k-halt)
  open FlatMachine {FS} using (FlatState; find-label; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem)
  open FlatStepsAPI {FS} using (FlatSteps; [])

  -- the code at a path, inside the program, at its prefix's length
  lowAt : ∀ {sh U′} {c : Codeᴵ sh U′} → Sub root c → Low c
  lowAt s = L (sub-low L₀ s)

  here-in : ∀ {sh U′} {c : Codeᴵ sh U′} (s : Sub root c) → Inside prog (code (lowAt s))
  here-in s = in-trans R (ins (sub-low L₀ s))

  -- opaque: its value is the length of the whole image's prefix, which a
  -- conversion check would otherwise compute (tens of seconds a time)
  opaque
    pos : ∀ {sh U′} {c : Codeᴵ sh U′} → Sub root c → ℕ
    pos s = length (proj₁ (here-in s))

  opaque
    unfolding pos
    pos-def : ∀ {sh U′} {c : Codeᴵ sh U′} (s : Sub root c) → pos s ≡ length (proj₁ (here-in s))
    pos-def s = refl

  -- ★ at a path, in the frame
  record Here {sh U′} {c : Codeᴵ sh U′} (s : Sub root c) (m : Cfg sh) (fs : FlatState) : Set where
    field
      h-pc  : fpc fs ≡ pos s
      h-run : LocState.halted (floc fs) ≡ false
      h-cfg : CfgW (heapMem (floc fs)) (slot fs) φ m
      -- the frame's reservation is its budget (D454's window; `Emitted.em-ret-budget`)
      h-slots : AllocState.frame-slots (falloc fs) ≡ fbudget φ
  open Here

  -- D454: every slot below the budget is inside the frame's window
  slots< : ∀ {fs : FlatState} → AllocState.frame-slots (falloc fs) ≡ fbudget φ → Data.Nat._<_ (budget φ) (AllocState.frame-slots (falloc fs))
  slots< e = subst (Data.Nat._<_ (budget φ)) (sym e) (Data.Nat.Properties.m<n⇒m<1+n (Data.Nat.Properties.n<1+n (budget φ)))

  seg-at : ∀ {sh U′} {c : Codeᴵ sh U′} (s : Sub root c) {m fs} → Here s m fs → Seg prog (fpc fs) (code (lowAt s))
  seg-at s H = subst (λ z → Seg prog z _) (sym (trans (h-pc H) (pos-def s))) (in-seg (here-in s))

  -- the frame holds every shape the root reaches
  fits : ∀ {sh U′} {c : Codeᴵ sh U′} → Sub root c → peakC c ≤² (EP φ , OP φ)
  fits s = sub-peak s

  shape-fits : ∀ {sh U′} {c : Codeᴵ sh U′} → Sub root c → envW sh ≤ EP φ × opW sh ≤ OP φ
  shape-fits {c = c} s = ≤²-trans (at-peak c) (fits s)

  ins-fits : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} → Sub root (i ⨾ k) → peakI i ≤² (EP φ , OP φ)
  ins-fits {sa} {i = i} {k} s = ≤²-trans (md² (at sa) (peakI i) (peakC k)) (fits s)

  -- a configuration of the next code's shape, in the frame
  cfgK : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} → Sub root (i ⨾ k)
       → ∀ {rd sm} {m : Cfg sb} → EnvW rd sm (Cfg.envs m) → StkW rd sm φ (Cfg.opds m) → CfgW rd sm φ m
  cfgK s ev st = record { c-env = ev ; c-stk = st ; c-efit = proj₁ (shape-fits (next s)) ; c-sfit = proj₂ (shape-fits (next s)) }

  ----------------------------------------------------------------------
  -- 3. ★ A STRAIGHT STEP: the instruction's code, then the next path.
  ----------------------------------------------------------------------

  -- the instruction's code at a path
  insC : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} → Sub root (i ⨾ k) → AbstractTrace
  insC {i = i} s = proj₁ (lowI φ j (lm (lowAt s)) i (proj₁ (lcin (lowAt s))))

  pos-next : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} (s : Sub root (i ⨾ k)) → pos (next s) ≡ pos s + length (insC s)
  pos-next s =
    let pR = proj₁ R ; pS = proj₁ (ins (sub-low L₀ s)) in
    trans (pos-def (next s)) (trans (length-++ pR) (trans (cong (length pR +_) (length-++ pS))
      (sym (trans (cong (_+ length (insC s)) (trans (pos-def s) (length-++ pR))) (+-assoc (length pR) (length pS) (length (insC s)))))))

  -- what a step's lemma gives: its steps, the next configuration, a straight run
  -- (D506: writing in place the old blocks `wl`)
  Gives′ : ∀ {s′} → (fs : FlatState) → ℕ → List ℕ → List ℕ → List ℕ → Cfg s′ → Set
  Gives′ fs N bl fl wl m′ = Σ FlatState λ fs′ → FlatSteps prog N fs fs′ × CfgW (heapMem (floc fs′)) (slot fs′) φ m′ × RanW N bl fl wl (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′

  Gives : ∀ {s′} → (fs : FlatState) → ℕ → List ℕ → List ℕ → Cfg s′ → Set
  Gives fs N bl fl = Gives′ fs N bl fl []

  -- what the local theorem gives
  Moved′ : ∀ {s′ V} {k : Codeᴵ s′ V} → Sub root k → FlatState → List ℕ → List ℕ → List ℕ → Cfg s′ → Set
  Moved′ s′ fs bl fl wl m′ = Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps prog N fs fs′ × Here s′ m′ fs′ × Keep fl fs fs′
                     × AllocState.next-heap-ref (falloc fs′) ≡ length bl + AllocState.next-heap-ref (falloc fs)
                     × BornAt bl (AllocState.next-heap-ref (falloc fs)) (AllocState.block-size (falloc fs′)) × Old (AllocState.next-heap-ref (falloc fs)) (wl ++ fl) fs fs′
                     × (∀ x → budget φ ≤ x → slot fs′ x ≡ slot fs x)

  Moved : ∀ {s′ V} {k : Codeᴵ s′ V} → Sub root k → FlatState → List ℕ → List ℕ → Cfg s′ → Set
  Moved s′ fs bl fl = Moved′ s′ fs bl fl []

  straight′ : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} (s : Sub root (i ⨾ k)) {m : Cfg sa} {m′ : Cfg sb} {fs} (H : Here s m fs)
            → (N : ℕ) (bl : List ℕ) {fl wl : List ℕ} → N ≡ length (insC s)
            → (Seg prog (fpc fs) (insC s) → LocState.halted (floc fs) ≡ false
               → budget φ ≤ AllocState.frame-slots (falloc fs) → CfgW (heapMem (floc fs)) (slot fs) φ m → Gives′ fs N bl fl wl m′)
            → Moved′ (next s) fs bl fl wl m′
  straight′ s {fs = fs} H N bl {fl} {wl} eN sim = finish (sim (Seg-++ˡ prog (fpc fs) (insC s) _ (seg-at s H)) (h-run H) Bf (h-cfg H))
    where
      -- B1.7b: the frame's regions are inside the reservation (its two save slots above them)
      Bf : budget φ ≤ AllocState.frame-slots (falloc fs)
      Bf = subst (budget φ ≤_) (sym (h-slots H))
             (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n (budget φ)) (Data.Nat.Properties.n≤1+n (suc (budget φ))))
      finish : Gives′ fs N bl fl wl _ → Moved′ (next s) fs bl fl wl _
      finish (fs′ , st , C′ , Rn) =
        N , fs′ , st ,
        record { h-pc  = trans (r-pc Rn) (trans (cong (N +_) (h-pc H)) (trans (+-comm N (pos s))
                           (trans (cong (pos s +_) eN) (sym (pos-next s)))))
               ; h-run = trans (k-halt (r-keep Rn)) (h-run H)
               ; h-cfg = C′ ; h-slots = trans (k-slots (r-keep Rn)) (h-slots H) }
        , r-keep Rn , r-next Rn , r-born Rn , r-old Rn , r-top Rn

  straight : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} (s : Sub root (i ⨾ k)) {m : Cfg sa} {m′ : Cfg sb} {fs} (H : Here s m fs)
           → (N : ℕ) (bl : List ℕ) {fl : List ℕ} → N ≡ length (insC s)
           → (Seg prog (fpc fs) (insC s) → LocState.halted (floc fs) ≡ false
              → budget φ ≤ AllocState.frame-slots (falloc fs) → CfgW (heapMem (floc fs)) (slot fs) φ m → Gives fs N bl fl m′)
           → Moved (next s) fs bl fl m′
  straight s H N bl {fl} eN sim = straight′ s H N bl {fl} {[]} eN sim

  -- an instruction with no code: the same state, the next configuration
  empty : ∀ {sa sb V} {i : Insᴵ sa sb} {k : Codeᴵ sb V} (s : Sub root (i ⨾ k)) {m : Cfg sa} {m′ : Cfg sb} {fs} (H : Here s m fs)
        → insC s ≡ []
        → (CfgW (heapMem (floc fs)) (slot fs) φ m → CfgW (heapMem (floc fs)) (slot fs) φ m′)
        → Moved (next s) fs [] [] m′
  empty s {fs = fs} H e f = straight s H 0 [] (sym (cong length e)) (λ _ _ _ C → fs , [] , f C , ran-refl)

  ----------------------------------------------------------------------
  -- 4. ★ THE STEPS WITH NO CODE.
  ----------------------------------------------------------------------

  private
    toB : ∀ {x} → x ≤ OP φ → x ≤ budget φ
    toB le = ≤-trans le (m≤n+m (OP φ) (EP φ))

  st-unpair : ∀ {Es A B S V} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) V} (s : Sub root (unpair ⨾ k))
                {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {fs}
            → Here s (es ∥ mpair a b ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ a ∷ˢ b ∷ˢ os)
  st-unpair s H = empty s H refl (λ C → cfgK s (c-env C) (unpair-W (toB (proj₂ (shape-fits (next s)))) (c-stk C)))

  st-pair : ∀ {Es A B S V} {k : Codeᴵ (Es ∣ (A ⊗t B) ∷ S) V} (s : Sub root (pair ⨾ k))
              {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {fs}
          → Here s (es ∥ a ∷ˢ b ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ mpair a b ∷ˢ os)
  st-pair s H = empty s H refl (λ C → cfgK s (c-env C) (pair-W (toB (c-sfit C)) (c-stk C)))

  st-unit : ∀ {Es S V} {k : Codeᴵ (Es ∣ One ∷ S) V} (s : Sub root (unit ⨾ k)) {es : Slots Es} {os : Stk S} {fs}
          → Here s (es ∥ os) fs → Moved (next s) fs [] [] (es ∥ mone ∷ˢ os)
  st-unit s H = empty s H refl (λ C → cfgK s (c-env C) (unit-W (c-stk C)))

  st-untag : ∀ {Es l X A S V} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) V} (s : Sub root (untag {l = l} ⨾ k))
               {es : Slots Es} {x : MV X} {a : MV A} {os : Stk S} {fs}
           → Here s (es ∥ mpair (mct x) a ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ mpair x a ∷ˢ os)
  st-untag s H = empty s H refl (λ C → cfgK s (c-env C) (untag-W (c-stk C)))

  -- ★ D480: a many-use cell retyped as a one-shot one (no code)
  st-oncify : ∀ {Es g X A B S V} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) V} (s : Sub root (oncify ⨾ k))
                {es : Slots Es} {i} {lam : Lam many g X A B} {x : MV X} {a : MV A} {os : Stk S} {fs}
            → Here s (es ∥ mpair (mfn i lam x) a ∷ˢ os) fs
            → Moved (next s) fs [] [] (es ∥ mpair (mfn i (once-of lam) x) a ∷ˢ os)
  st-oncify s H = empty s H refl (λ C → cfgK s (c-env C) (oncify-W (c-stk C)))

  st-untag₁ : ∀ {Es l X S V} {k : Codeᴵ (Es ∣ X ∷ S) V} (s : Sub root (untag₁ {l = l} ⨾ k))
                {es : Slots Es} {x : MV X} {os : Stk S} {fs}
            → Here s (es ∥ mct x ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ x ∷ˢ os)
  st-untag₁ s H = empty s H refl (λ C → cfgK s (c-env C) (untag₁-W (c-stk C)))

  st-tag₁ : ∀ {Es l X S V} {k : Codeᴵ (Es ∣ Ct l X ∷ S) V} (s : Sub root (tag₁ ⨾ k))
              {es : Slots Es} {x : MV X} {os : Stk S} {fs}
          → Here s (es ∥ x ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ mct x ∷ˢ os)
  st-tag₁ s H = empty s H refl (λ C → cfgK s (c-env C) (tag₁-W (c-stk C)))

  st-elift : ∀ {Es S V} {k : Codeᴵ (One ∷ Es ∣ S) V} (s : Sub root (elift ⨾ k)) {es : Slots Es} {os : Stk S} {fs}
           → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw mone es ∥ os)
  st-elift s H = empty s H refl (λ C → cfgK s (elift-W (c-env C)) (c-stk C))

  st-epop : ∀ {E Es S V} {k : Codeᴵ (Es ∣ S) V} (s : Sub root (epop ⨾ k)) {e : MV E} {es : Slots Es} {os : Stk S} {fs}
          → Here s (vw e es ∥ os) fs → Moved (next s) fs [] [] (es ∥ os)
  st-epop s H = empty s H refl (λ C → cfgK s (epop-W (c-env C)) (c-stk C))

  ----------------------------------------------------------------------
  -- 5. ★ THE MOVES, each by its `LowerSim` lemma.
  ----------------------------------------------------------------------

  private
    len-++3 : ∀ (x y z : AbstractTrace) → length (x ++ y ++ z) ≡ length x + (length y + length z)
    len-++3 x y z = trans (length-++ x) (cong (length x +_) (length-++ y))

    -- a view step's move, as a straight run
    viaS : ∀ {sb} {m′ : Cfg sb} {fs a b n} → b + n ≤ budget φ
         → Σ FlatState (λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} n) fs fs′
                                × CfgW (heapMem (floc fs′)) (slot fs′) φ m′ × MovedS fs fs′ a b n)
         → Gives fs (Once.LinCore.Moves.ln {FS} n) [] [] m′
    viaS bnd (fs′ , st , C′ , M) = fs′ , st , C′ , ranS M bnd

    -- a new view's buffer ends inside the environment region
    env-top : ∀ {x y e} → x + (y + e) ≤ EP φ → (e + y) + x ≤ budget φ
    env-top {x} {y} {e} le = ≤-trans (Data.Nat.Properties.≤-reflexive (trans (+-comm (e + y) x) (cong (x +_) (+-comm e y))))
                                     (≤-trans le (Data.Nat.Properties.m≤m+n (EP φ) (OP φ)))
      where import Data.Nat.Properties

    -- a word just below the stack's rest ends at it
    word-top : ∀ {S} → 1 + ws S ≤ OP φ → ((budget φ ∸ ws S) ∸ 1) + 1 ≤ budget φ
    word-top {S} fit = ≤-trans (Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.m∸n+n≡m
                                  (Data.Nat.Properties.m+n≤o⇒m≤o∸n 1 (≤-trans fit (m≤n+m (OP φ) (EP φ))))))
                         (Data.Nat.Properties.m∸n≤m (budget φ) (ws S))
      where import Data.Nat.Properties

  st-swap : ∀ {Es A B S V} {k : Codeᴵ (Es ∣ B ∷ A ∷ S) V} (s : Sub root (swap ⨾ k))
              {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {fs}
          → Here s (es ∥ a ∷ˢ b ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ b ∷ˢ a ∷ˢ os)
  st-swap {A = A} {B} {S} s {fs = fs} H =
    straight s H _ [] refl
      (λ sg h Bf C → swapMv-sim prog fs φ sg h Bf C (proj₂ (ins-fits s)))

  -- ★ D505/D506: the exchange — the node's block written in place (the run's written list)
  st-xchg : ∀ {Es F S V} {k : Codeᴵ (Es ∣ μt F ∷ LF∙ F (μt F) ∷ S) V} (s : Sub root (xchg refl ⨾ k))
              {es : Slots Es} {i} {v w : MV (LF∙ F (μt F))} {os : Stk S} {fs}
          → Here s (es ∥ mmu i v ∷ˢ w ∷ˢ os) fs
          → LiveB (falloc fs) (1 ⊔ wsz (LF∙ F (μt F))) i
          → serial i Data.Nat.< AllocState.next-heap-ref (falloc fs)
          → (∀ j → 1 ≤ cntE es j + (cnt v j + (cnt w j + cntS os j)) → ¬ serial j ≡ serial i)
          → Moved′ (next s) fs [] [] (serial i ∷ []) (es ∥ mmu i w ∷ˢ v ∷ˢ os)
  st-xchg {F = F} {S} s {fs = fs} H lv lt nd =
    let bot = Tp φ S ; wL = wsz (LF∙ F (μt F)) ; p = (bot ∸ wL) ∸ 1 ; sc = p ∸ wL in
    straight′ s H _ []
      (sym (cong suc (trans (length-++ (mvPS 0 sc wL))
                             (cong₂ _+_ (len-mvPS 0 sc wL)
                                        (trans (length-++ (mvSP (bot ∸ wL) 0 wL)) (cong₂ _+_ (len-mvSP (bot ∸ wL) 0 wL) (len-mvSS sc (bot ∸ wL) wL)))))))
      (λ sg h Bf C → xchg-sim prog fs φ sg h Bf C (proj₂ (ins-fits s)) lv lt nd)

  st-elend : ∀ {E Es X A S V} {k : Codeᴵ ((E ⊗t X) ∷ E ∷ Es ∣ A ∷ S) V} (s : Sub root (elend ⨾ k))
               {es : Slots (E ∷ Es)} {x : MV X} {a : MV A} {os : Stk S} {fs}
           → Here s (es ∥ mpair x a ∷ˢ os) fs → Moved (next s) fs [] [] (ln (see es) x es ∥ a ∷ˢ os)
  st-elend {E} {Es} {X} {A} {S} s {fs = fs} H =
    let e = ws Es ; wE = wsz E in
    straight s H _ []
      (sym (trans (length-++ (mvSS e (e + wE) wE) {mvSS (Tp φ ((X ⊗t A) ∷ S)) (e + wE + wE) (wsz X)})
                  (cong₂ _+_ (len-mvSS e (e + wE) wE) (len-mvSS (Tp φ ((X ⊗t A) ∷ S)) (e + wE + wE) (wsz X)))))
      (λ sg h Bf C → elend-sim prog fs φ sg h Bf C (proj₁ (shape-fits (next s))))

  st-eunlend : ∀ {E Es X B S V} {k : Codeᴵ (E ∷ Es ∣ (X ⊗t B) ∷ S) V} (s : Sub root (eunlend ⨾ k))
                 {e : MV E} {x : MV X} {es : Slots (E ∷ Es)} {w : MV B} {os : Stk S} {fs}
             → Here s (ln e x es ∥ w ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ mpair x w ∷ˢ os)
  st-eunlend {X = X} s {fs = fs} H =
    straight s H _ [] (sym (len-mvSS _ _ (wsz X)))
      (λ sg h Bf C → eunlend-sim prog fs φ sg h Bf C (proj₂ (shape-fits (next s))))

  -- ★ D520: a pair of views
  st-epair : ∀ {E Y X Es S V} {p} {q : (Y ⊗t E) ∈ Es} {k : Codeᴵ ((X ⊗t E) ∷ X ∷ Es ∣ S) V} (s : Sub root (epair p q ⨾ k))
               {es : Slots (X ∷ Es)} {os : Stk S} {e : MV E} {y : MV Y} {fs}
           → seeAt q (tailˢ es) ≡ mpair y e → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw (mpair (see es) e) es ∥ os)
  st-epair {E} {Y} {X} {Es} {q = q} s {fs = fs} eq H =
    straight s H _ []
      (sym (trans (length-++ (mvSS (ws Es) (ws Es + wsz X) (wsz X)) {mvSS (wsz Y + eoff q) (ws Es + wsz X + wsz X) (wsz E)})
                  (cong₂ _+_ (len-mvSS (ws Es) (ws Es + wsz X) (wsz X)) (len-mvSS (wsz Y + eoff q) (ws Es + wsz X + wsz X) (wsz E)))))
      (λ sg h Bf C → epair-sim prog fs φ q eq sg h Bf C (proj₁ (shape-fits (next s))))

  st-efst : ∀ {E₁ E₂ Es S V} {k : Codeᴵ (E₁ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S) V} (s : Sub root (efst ⨾ k))
              {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S} {e₁ : MV E₁} {e₂ : MV E₂} {fs}
          → see es ≡ mpair e₁ e₂ → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw e₁ es ∥ os)
  st-efst {E₁} {E₂} {Es} s {fs = fs} eq H =
    straight s H _ [] (sym (len-mvSS _ _ (wsz E₁)))
      (λ sg h Bf C → viaS (env-top {wsz E₁} {wsz (E₁ ⊗t E₂)} {ws Es} (proj₁ (shape-fits (next s)))) (efst-sim prog fs φ eq sg h Bf C (proj₁ (shape-fits (next s)))))

  st-esnd : ∀ {E₁ E₂ Es S V} {k : Codeᴵ (E₂ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S) V} (s : Sub root (esnd ⨾ k))
              {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S} {e₁ : MV E₁} {e₂ : MV E₂} {fs}
          → see es ≡ mpair e₁ e₂ → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw e₂ es ∥ os)
  st-esnd {E₁} {E₂} {Es} s {fs = fs} eq H =
    straight s H _ [] (sym (len-mvSS _ _ (wsz E₂)))
      (λ sg h Bf C → viaS (env-top {wsz E₂} {wsz (E₁ ⊗t E₂)} {ws Es} (proj₁ (shape-fits (next s)))) (esnd-sim prog fs φ eq sg h Bf C (proj₁ (shape-fits (next s)))))

  st-eapp : ∀ {l X Es S V} {k : Codeᴵ (X ∷ Ct l X ∷ Es ∣ S) V} (s : Sub root (eapp ⨾ k))
              {es : Slots (Ct l X ∷ Es)} {os : Stk S} {x : MV X} {fs}
          → see es ≡ mct x → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw x es ∥ os)
  st-eapp {l} {X} {Es} s {fs = fs} eq H =
    straight s H _ [] (sym (len-mvSS _ _ (wsz X)))
      (λ sg h Bf C → viaS (env-top {wsz X} {wsz X} {ws Es} (proj₁ (shape-fits (next s)))) (eapp-sim prog fs φ eq sg h Bf C (proj₁ (shape-fits (next s)))))

  st-eword : ∀ {b Es S V} {k : Codeᴵ (Bt b ∷ Es ∣ Bt b ∷ S) V} (s : Sub root (eword ⨾ k))
               {es : Slots (Bt b ∷ Es)} {os : Stk S} {x : ⟦ b ⟧b} {fs}
           → see es ≡ mbase x → Here s (es ∥ mone ∷ˢ os) fs → Moved (next s) fs [] [] (es ∥ mbase x ∷ˢ os)
  st-eword {S = S} s {fs = fs} eq H =
    straight s H _ [] refl
      (λ sg h Bf C → viaS (word-top {S} (proj₂ (shape-fits (next s)))) (eword-sim prog fs φ eq sg h Bf C (proj₂ (shape-fits (next s)))))

  st-eout : ∀ {F Es S V} {k : Codeᴵ (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S) V} (s : Sub root (eout ⨾ k))
              {es : Slots (μt F ∷ Es)} {os : Stk S} {i} {v : MV (LF∙ F (μt F))} {fs}
          → see es ≡ mmu i v → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw v es ∥ os)
  st-eout {F} s {fs = fs} eq H =
    straight s H _ [] (sym (cong suc (len-mvPS _ _ (wsz (LF∙ F (μt F))))))
      (λ sg h Bf C → eout-sim prog fs φ eq sg h Bf C (proj₁ (shape-fits (next s))))

  st-eoutq : ∀ {F Es S V} {k : Codeᴵ (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S) V} (s : Sub root (eoutq ⨾ k))
               {es : Slots (μt F ∷ Es)} {os : Stk S} {i} {v : MV (LF∙ F (μt F))} {fs}
           → see es ≡ mmu i v → Here s (es ∥ os) fs → Moved (next s) fs [] [] (vw v es ∥ os)
  st-eoutq {F} s {fs = fs} eq H =
    straight s H _ [] (sym (cong suc (len-mvPS _ _ (wsz (LF∙ F (μt F))))))
      (λ sg h Bf C → eout-sim prog fs φ eq sg h Bf C (proj₁ (shape-fits (next s))))

  ----------------------------------------------------------------------
  -- 6. ★ THE BRANCHES: the tag read; on 0 the jump to the left's label, on
  -- 1 the fall into the right's code.
  ----------------------------------------------------------------------

  -- every label of the program is found where it is (the image's:
  -- `LabelsI.image-label`)
  Labelled : Set
  Labelled = ∀ {l rest} (ins : Inside prog (instr-ctrl (c-label l) ∷ rest)) → find-label prog l ≡ just (length (proj₁ ins))

  private
    len-mvSSd : ∀ a b n → length (mvSSd a b n) ≡ Once.LinCore.Moves.ln {FS} n
    len-mvSSd a b zero    = refl
    len-mvSSd a b (suc n) = cong (λ z → suc (suc z)) (len-mvSSd a b n)

    -- the right's point: past the read and the right's move
    fall-pos : ∀ (pR pS : AbstractTrace) c₀ c₁ c₂ (MB : AbstractTrace)
             → length (pR ++ (pS ++ (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ [])))) ≡ length (pR ++ pS) + suc (suc (suc (length MB)))
    fall-pos pR pS c₀ c₁ c₂ MB =
      trans (cong length (sym (++-assoc pR pS (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ [])))))
        (trans (length-++ (pR ++ pS)) (cong (λ z → length (pR ++ pS) + suc (suc (suc z))) (cong length (++-identityʳ MB))))

    -- the left's point: past its label, and its move
    jump-pos : ∀ (pR pS : AbstractTrace) c₀ c₁ c₂ (MB p₂ Z : AbstractTrace)
             → length (pR ++ (pS ++ (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ (p₂ ++ Z)))))
               ≡ length ((pR ++ pS) ++ (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ p₂))) + length Z
    jump-pos pR pS c₀ c₁ c₂ MB p₂ Z =
      trans (cong length (sym (trans (++-assoc (pR ++ pS) (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ p₂)) Z)
              (trans (++-assoc pR pS (c₀ ∷ c₁ ∷ c₂ ∷ ((MB ++ p₂) ++ Z)))
                (cong (λ w → pR ++ (pS ++ (c₀ ∷ c₁ ∷ c₂ ∷ w))) (++-assoc MB p₂ Z))))))
        (length-++ ((pR ++ pS) ++ (c₀ ∷ c₁ ∷ c₂ ∷ (MB ++ p₂))))

    three : ∀ p n → p + suc (suc (suc n)) ≡ n + (3 + p)
    three p n = trans (+-comm p (suc (suc (suc n))))
                  (sym (trans (+-suc n (suc (suc p))) (cong suc (trans (+-suc n (suc p)) (cong suc (+-suc n p))))))

    past : ∀ q n → q + suc n ≡ n + suc q
    past q n = trans (+-suc q n) (trans (cong suc (+-comm q n)) (sym (+-suc n q)))

  st-case₂ : ∀ {Es A B S V} {c₁ : Codeᴵ (Es ∣ A ∷ S) V} {c₂ : Codeᴵ (Es ∣ B ∷ S) V} (s : Sub root (case c₁ c₂))
               {es : Slots Es} {b : MV B} {os : Stk S} {fs}
           → Here s (es ∥ minr {A = A} b ∷ˢ os) fs → Moved (right s) fs [] [] (es ∥ b ∷ˢ os)
  st-case₂ {Es} {A} {B} {S} s {fs = fs} H = fin (case₂-sim prog fs φ L₁ seg (h-run H) (h-cfg H) (slots< {fs} (h-slots H)))
    where
      L₁ = jl j (lm (lowAt s))
      t = Tp φ ((A ⊕t B) ∷ S)
      MB = mvSSd (suc t) (Tp φ S ∸ wsz B) (wsz B)
      seg = Seg-++ˡ prog (fpc fs) (lea-slot t ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁) ∷ MB) _ (seg-at s H)
      fin : _ → Moved (right s) fs [] [] _
      fin (fs′ , st , C′ , pc , K , nx , hp , tp) =
        _ , fs′ , st ,
        record { h-pc  = trans pc (trans (cong (λ z → Once.LinCore.Moves.ln {FS} (wsz B) + (3 + z)) (h-pc H))
                           (sym (trans (pos-def (right s)) (trans (fall-pos (proj₁ R) (proj₁ (ins (sub-low L₀ s))) _ _ _ MB)
                                  (trans (cong (λ z → z + suc (suc (suc (length MB)))) (sym (pos-def s)))
                                  (trans (cong (λ z → pos s + suc (suc (suc z))) (len-mvSSd (suc t) (Tp φ S ∸ wsz B) (wsz B)))
                                    (three (pos s) _)))))))
               ; h-run = trans (k-halt K) (h-run H) ; h-cfg = C′ ; h-slots = trans (k-slots K) (h-slots H) } ,
        K , nx , tt , (λ hl _ _ → cong (λ h → h hl) hp) , tp

  st-case₁ : ∀ {Es A B S V} {c₁ : Codeᴵ (Es ∣ A ∷ S) V} {c₂ : Codeᴵ (Es ∣ B ∷ S) V} → Labelled → ∀ (s : Sub root (case c₁ c₂))
               {es : Slots Es} {a : MV A} {os : Stk S} {fs}
           → Here s (es ∥ minl {B = B} a ∷ˢ os) fs → Moved (left s) fs [] [] (es ∥ a ∷ˢ os)
  st-case₁ {Es} {A} {B} {S} {c₁ = c₁} {c₂} lab s {fs = fs} H =
    fin (case₁-sim prog fs φ L₁ q seg (lab labIn) (Seg-++ˡ prog q (instr-ctrl (c-label L₁) ∷ MA) _ (in-seg labIn)) (h-run H) (h-cfg H) (slots< {fs} (h-slots H)))
    where
      m = lm (lowAt s) ; fin′ = lfin (lowAt s)
      L₁ = jl j m
      t = Tp φ ((A ⊕t B) ∷ S)
      MB = mvSSd (suc t) (Tp φ S ∸ wsz B) (wsz B)
      MA = mvSSd (suc t) (Tp φ S ∸ wsz A) (wsz A)
      l₂ = lowC φ j (suc m) fin′ c₂ (proj₂ (lcin (lowAt s)))
      l₁ = lowC φ j (proj₂ l₂) fin′ c₁ (proj₁ (lcin (lowAt s)))
      labIn : Inside prog (instr-ctrl (c-label L₁) ∷ MA ++ proj₁ l₁)
      labIn = in-trans (here-in s) (in-trans in-∷ (in-trans in-∷ (in-trans in-∷ (in-trans (in-r MB _) (in-r (proj₁ l₂) _)))))
      q = length (proj₁ labIn)
      seg = Seg-++ˡ prog (fpc fs) (lea-slot t ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁) ∷ []) _ (seg-at s H)
      fin : _ → Moved (left s) fs [] [] _
      fin (fs′ , st , C′ , pc , K , nx , hp , tp) =
        _ , fs′ , st ,
        record { h-pc  = trans pc (sym (trans (pos-def (left s)) (trans (jump-pos (proj₁ R) (proj₁ (ins (sub-low L₀ s))) _ _ _ MB (proj₁ l₂) (instr-ctrl (c-label L₁) ∷ MA))
                                         (trans (cong (λ z → q + suc z) (len-mvSSd (suc t) (Tp φ S ∸ wsz A) (wsz A))) (past q _)))))
               ; h-run = trans (k-halt K) (h-run H) ; h-cfg = C′ ; h-slots = trans (k-slots K) (h-slots H) } ,
        K , nx , tt , (λ hl _ _ → cong (λ h → h hl) hp) , tp

  st-ecase₂ : ∀ {E₁ E₂ Es S V} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) V} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) V}
                (s : Sub root (ecase c₁ c₂)) {es : Slots ((E₁ ⊕t E₂) ∷ Es)} {os : Stk S} {e₂ : MV E₂} {fs}
            → see es ≡ minr e₂ → Here s (es ∥ os) fs → Moved (eright s) fs [] [] (vw e₂ es ∥ os)
  st-ecase₂ {E₁} {E₂} {Es} s {fs = fs} eq H = fin (ecase₂-sim prog fs φ L₁ eq seg (h-run H) (h-cfg H) (proj₁ (shape-fits (eright s))) (slots< {fs} (h-slots H)))
    where
      L₁ = jl j (lm (lowAt s))
      e = ws Es ; nb = e + wsz (E₁ ⊕t E₂)
      MB = mvSS (suc e) nb (wsz E₂)
      seg = Seg-++ˡ prog (fpc fs) (lea-slot e ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁) ∷ MB) _ (seg-at s H)
      fin : _ → Moved (eright s) fs [] [] _
      fin (fs′ , st , C′ , pc , K , nx , hp , tp) =
        _ , fs′ , st ,
        record { h-pc  = trans pc (trans (cong (λ z → Once.LinCore.Moves.ln {FS} (wsz E₂) + (3 + z)) (h-pc H))
                           (sym (trans (pos-def (eright s)) (trans (fall-pos (proj₁ R) (proj₁ (ins (sub-low L₀ s))) _ _ _ MB)
                                  (trans (cong (λ z → z + suc (suc (suc (length MB)))) (sym (pos-def s)))
                                  (trans (cong (λ z → pos s + suc (suc (suc z))) (len-mvSS (suc e) nb (wsz E₂)))
                                    (three (pos s) _)))))))
               ; h-run = trans (k-halt K) (h-run H) ; h-cfg = C′ ; h-slots = trans (k-slots K) (h-slots H) } ,
        K , nx , tt , (λ hl _ _ → cong (λ h → h hl) hp) , tp

  st-ecase₁ : ∀ {E₁ E₂ Es S V} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) V} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) V}
              → Labelled → ∀ (s : Sub root (ecase c₁ c₂)) {es : Slots ((E₁ ⊕t E₂) ∷ Es)} {os : Stk S} {e₁ : MV E₁} {fs}
              → see es ≡ minl e₁ → Here s (es ∥ os) fs → Moved (eleft s) fs [] [] (vw e₁ es ∥ os)
  st-ecase₁ {E₁} {E₂} {Es} {c₁ = c₁} {c₂} lab s {fs = fs} eq H =
    fin (ecase₁-sim prog fs φ L₁ q eq seg (lab labIn) (Seg-++ˡ prog q (instr-ctrl (c-label L₁) ∷ MA) _ (in-seg labIn))
           (h-run H) (h-cfg H) (proj₁ (shape-fits (eleft s))) (slots< {fs} (h-slots H)))
    where
      m = lm (lowAt s) ; fin′ = lfin (lowAt s)
      L₁ = jl j m
      e = ws Es ; nb = e + wsz (E₁ ⊕t E₂)
      MB = mvSS (suc e) nb (wsz E₂)
      MA = mvSS (suc e) nb (wsz E₁)
      l₂ = lowC φ j (suc m) fin′ c₂ (proj₂ (lcin (lowAt s)))
      l₁ = lowC φ j (proj₂ l₂) fin′ c₁ (proj₁ (lcin (lowAt s)))
      labIn : Inside prog (instr-ctrl (c-label L₁) ∷ MA ++ proj₁ l₁)
      labIn = in-trans (here-in s) (in-trans in-∷ (in-trans in-∷ (in-trans in-∷ (in-trans (in-r MB _) (in-r (proj₁ l₂) _)))))
      q = length (proj₁ labIn)
      seg = Seg-++ˡ prog (fpc fs) (lea-slot e ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁) ∷ []) _ (seg-at s H)
      fin : _ → Moved (eleft s) fs [] [] _
      fin (fs′ , st , C′ , pc , K , nx , hp , tp) =
        _ , fs′ , st ,
        record { h-pc  = trans pc (sym (trans (pos-def (eleft s)) (trans (jump-pos (proj₁ R) (proj₁ (ins (sub-low L₀ s))) _ _ _ MB (proj₁ l₂) (instr-ctrl (c-label L₁) ∷ MA))
                                         (trans (cong (λ z → q + suc z) (len-mvSS (suc e) nb (wsz E₁))) (past q _)))))
               ; h-run = trans (k-halt K) (h-run H) ; h-cfg = C′ ; h-slots = trans (k-slots K) (h-slots H) } ,
        K , nx , tt , (λ hl _ _ → cong (λ h → h hl) hp) , tp
