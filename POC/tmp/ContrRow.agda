------------------------------------------------------------------------
-- tmp — E2 prototype (SPIKE-GENERIC-SYNTAX §7.5.3): a contraction's Knot
-- ROW, compiled from its left side, with its law and its typing.
--
-- A left side compiles to a case tree whose leaf is a typing rule's row:
--   · a node at depth 0 is a `CASE` (D497: a pattern with fresh variables
--     is a case — no existential, no equation); the payloads it opens
--     ride in the convoy, NEWEST FIRST;
--   · a metavariable at its own binders is a POSITION: a field of the
--     current payload, or of an opened one (`Pos`, typed by the field);
--   · the leaf is `prefix` (the metavariables no position reached: the
--     graph's value) then the conditions (`asPrems`) then the Ford target
--     `conclT (just s) rhs` — `RuleRow`'s, unchanged.
-- The walk is continuation-passing; a continuation is KRIPKE (it takes
-- the heads opened since, and lifts the positions it holds through them).
-- ⚠ PROTOTYPE GAP: a pattern UNDER A BINDER (D497's Ford) is not compiled
--   yet (`walkE`'s last clause drops it).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module tmp.ContrRow (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where

open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; ExF; mvi; node; _,ᶠ_; ⟨⟩; _∷ⁿᶠ_; Cond; fms; KCon )
open import DirectedHoTT.Spec.Contractions using ( Contr; lhs; rhs; sides )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( _,ₚ_; Lt; lt-z; lt-s )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⌜_⌝ᵗ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Shape; nthSh-ok; nthG-ok )
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Row )
open import DirectedHoTT.Lib.SynPat 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( module Pat )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KOK )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; kg; KPos; kpos )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( ⌜QSig⌝; ⌜QSig⌝-sub; ⊢⌜QSig⌝ )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( module Redₘ )
open import DirectedHoTT.Examples.Knot.NestIx 𝒮 wf using ( Stk; []ˢ; _,_∷ˢ_; StkOK; []ᵒ; ok∷; NC; NC-sub; ⊢NC )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( OAsg; _^ᵒ_; _≗ᵒ_ )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( prefix; prefix-sub; asPrems; dummy; fieldsᵒ; fieldsᵒ-sub )
-- the typing
open import DirectedHoTT.Prelude using ( subst )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ )
open import DirectedHoTT.Metatheory.Fundamental.Syntactic 𝒮 using ( ⟨_⟩ᵣ; subTm-var )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tag )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⊢tel )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.SynPat 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( look-nth )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K; KSig )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( ⊢tgt )
open import DirectedHoTT.Examples.Knot.NestIx 𝒮 wf using ( NCat; PS; PSV; PS-red; ⊢ncTgt; ⊢ncStk; ⊢ncMkC; ⊢psNil; ⊢psCons; ⊢psHd; ⊢psTl )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( MTy; OAsg⊢ )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( ⊢fieldsᵒ; ⊢dummy; okPrefixAt; okConds; ⊢X^ʷ )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- 1. Heads, and the convoy's stack of their shapes
------------------------------------------------------------------------

data Hd : Set where
  hd : (s : Srt) → KCon s → Hd

hFs : Hd → List (G.Field Srt)
hFs (hd s c) = kfields c

ltS : (s : Srt) → Lt (srtK s) 2
ltS ty = lt-z
ltS tm = lt-s lt-z

toStk : List Hd → Stk
toStk []            = []ˢ
toStk (hd s c ∷ hs) = srtK s , kshape c ∷ˢ toStk hs

toStk-ok : (hs : List Hd) → StkOK (toStk hs)
toStk-ok []            = []ᵒ
toStk-ok (hd s c ∷ hs) = ok∷ (ltS s) (nthSh-ok (nthG-ok KOK (kg s)) (KPos.pos (kpos c))) (toStk-ok hs)

-- the heads opened since
infix 4 _⊑_
data _⊑_ : List Hd → List Hd → Set where
  ⊑-refl : ∀ {hs} → hs ⊑ hs
  ⊑-push : ∀ {hs hs' h} → hs ⊑ hs' → hs ⊑ h ∷ hs'

⊑-trans : ∀ {hs hs' hs''} → hs ⊑ hs' → hs' ⊑ hs'' → hs ⊑ hs''
⊑-trans e ⊑-refl     = e
⊑-trans e (⊑-push f) = ⊑-push (⊑-trans e f)

------------------------------------------------------------------------
-- 2. Positions: where a metavariable's value is, typed by its field
------------------------------------------------------------------------

data Pos : List Hd → Meta → Set where
  fld : ∀ {h hs m} → fms (hFs h) ∋ᴹ m → Pos (h ∷ hs) m
  up  : ∀ {h hs m} → Pos hs m → Pos (h ∷ hs) m

wkP : ∀ {hs hs' m} → hs ⊑ hs' → Pos hs m → Pos hs' m
wkP ⊑-refl     π = π
wkP (⊑-push e) π = up (wkP e π)

-- the convoy at heads `h ∷ hs`: the target, alone at the head, else
-- paired with the stack of `hs`'s payloads
tgt stk : List Hd → RTm Δ → RTm Δ
tgt []      c = c
tgt (_ ∷ _) c = fst c
stk []      c = unit
stk (_ ∷ _) c = snd c

-- the convoy a case passes down: the current payload joins the stack
push : List Hd → RTm Δ → RTm Δ → RTm Δ
push hs p c = tgt hs c ,ₚ (p ,ₚ stk hs c)

-- reading a position off the stack, and off the payload and the convoy
readS : ∀ {hs m} → Pos hs m → RTm Δ → RTm Δ
readS {hs = h ∷ hs} (fld y) v = fieldsᵒ (hFs h) (fst v) y
readS               (up π)  v = readS π (snd v)

read : ∀ {h hs m} → Pos (h ∷ hs) m → RTm Δ → RTm Δ → RTm Δ
read {h = h}   (fld y) p c = fieldsᵒ (hFs h) p y
read {hs = hs} (up π)  p c = readS π (stk hs c)

-- their laws
tgt-sub : (σ : Sub Δ Θ) (hs : List Hd) (c : RTm Δ) → subTm σ (tgt hs c) ≡ tgt hs (subTm σ c)
tgt-sub σ []      c = refl
tgt-sub σ (_ ∷ _) c = refl

push-sub : (σ : Sub Δ Θ) (hs : List Hd) (p c : RTm Δ) → subTm σ (push hs p c) ≡ push hs (subTm σ p) (subTm σ c)
push-sub σ []      p c = refl
push-sub σ (_ ∷ _) p c = refl

readS-sub : ∀ {hs m} (σ : Sub Δ Θ) (π : Pos hs m) (v : RTm Δ) → subTm σ (readS π v) ≡ readS π (subTm σ v)
readS-sub {hs = h ∷ hs} σ (fld y) v = fieldsᵒ-sub σ (hFs h) (fst v) y
readS-sub               σ (up π)  v = readS-sub σ π (snd v)

read-sub : ∀ {h hs m} (σ : Sub Δ Θ) (π : Pos (h ∷ hs) m) (p c : RTm Δ) → subTm σ (read π p c) ≡ read π (subTm σ p) (subTm σ c)
read-sub {h = h}      σ (fld y) p c = fieldsᵒ-sub σ (hFs h) p y
read-sub {hs = _ ∷ _} σ (up π)  p c = readS-sub σ π (snd c)

------------------------------------------------------------------------
-- 3. ★ The row: a walk over the left side
------------------------------------------------------------------------

dummy-sub : (σ : Sub Δ Θ) (m : Meta) → subTm σ (dummy {Δ} m) ≡ dummy m
dummy-sub σ (mt ty b) = refl
dummy-sub σ (mt tm b) = refl
dummy-sub σ mn        = refl

-- a family over the metavariables, updated at one
upd : ∀ {Ψ : List Meta} {F : Meta → Set} {m} → Ψ ∋ᴹ m → F m → (∀ {m'} → Ψ ∋ᴹ m' → F m') → ∀ {m'} → Ψ ∋ᴹ m' → F m'
upd here      v a here      = v
upd here      v a (there y) = a (there y)
upd (there x) v a here      = a here
upd (there x) v a (there y) = upd x v (λ z → a (there z)) y

module _ {s : Srt} {Ψ : List Meta} (body : Ex Ψ s zero) (cs : List (Cond Ψ)) where

  -- what the walk has reached: a position per metavariable, or none
  Reach : List Hd → Set
  Reach hs = ∀ {m} → Ψ ∋ᴹ m → Maybe (Pos hs m)

  setR : ∀ {hs m} → Ψ ∋ᴹ m → Pos hs m → Reach hs → Reach hs
  setR x π a = upd x (just π) a

  wkM : ∀ {hs hs' m} → hs ⊑ hs' → Maybe (Pos hs m) → Maybe (Pos hs' m)
  wkM e nothing  = nothing
  wkM e (just π) = just (wkP e π)

  -- a metavariable's value: its position read, or a placeholder (the
  -- prefix binds it)
  rdM : ∀ {h hs m} → Maybe (Pos (h ∷ hs) m) → RTm Δ → RTm Δ → RTm Δ
  rdM {m = m} nothing  p c = dummy m
  rdM         (just π) p c = read π p c

  rdM-sub : ∀ {h hs m} (σ : Sub Δ Θ) (mπ : Maybe (Pos (h ∷ hs) m)) (p c : RTm Δ) →
            subTm σ (rdM mπ p c) ≡ rdM mπ (subTm σ p) (subTm σ c)
  rdM-sub {m = m} σ nothing  p c = dummy-sub σ m
  rdM-sub         σ (just π) p c = read-sub σ π p c

  -- the metavariables no position reached, in order
  record Unreached : Set where
    constructor _by_
    field
      ms : List Meta
      ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m

  unreached : ∀ {hs} → Reach hs → Unreached
  unreached {hs} a = go Ψ (λ x → x)
    where
      pick : ∀ {m} → (∀ {m'} → (m ∷ []) ∋ᴹ m' → Ψ ∋ᴹ m') → Maybe (Pos hs m) → Unreached → Unreached
      pick κ₀ (just _) u         = u
      pick κ₀ nothing  (ms by κ) = (_ ∷ ms) by λ { here → κ₀ here ; (there y) → κ y }
      go : (Ψ' : List Meta) → (∀ {m} → Ψ' ∋ᴹ m → Ψ ∋ᴹ m) → Unreached
      go []       κ₀ = [] by λ ()
      go (m ∷ Ψ') κ₀ = pick (λ { here → κ₀ here }) (a (κ₀ here)) (go Ψ' (λ y → κ₀ (there y)))

  -- ★ the leaf: a typing rule's row at the reached positions
  leafRow : (h : Hd) (hs : List Hd) → Reach (h ∷ hs) → Row
  leafRow h hs a = record
    { R     = λ q j p c → ⌜ prefix (ms Un) (ιᴹ Un) (asPrems cs) (just s) body j unit (tgt hs c) (θ p c) ⌝ᵗ
    ; R-sub = λ σ q j p c → prefix-sub σ (ms Un) (ιᴹ Un) (asPrems cs) (just s) body refl refl (tgt-sub σ hs c)
                              (λ {m} x → rdM-sub {m = m} σ (a x) p c) }
    where
      open Unreached
      Un = unreached a
      θ : RTm Δ → RTm Δ → OAsg Ψ Δ
      θ p c {m} x = rdM {m = m} (a x) p c

  -- ★ one case: at heads `h ∷ hs`, on the position `π`, against head
  --   `c'`; its row `r` runs at heads `hd s' c' ∷ h ∷ hs`
  module CaseAt (h : Hd) (hs : List Hd) (s' : Srt) (c' : KCon s') (r : Row) =
    Pat KOK ⌜QSig⌝ ⌜QSig⌝-sub ⊢⌜QSig⌝ Redₘ.J Redₘ.J-sub Redₘ.⊢J
        (NC (srtK s) (toStk (h ∷ hs))) (NC-sub (srtK s) (toStk (h ∷ hs)))
        (⊢NC (ltS s) (toStk-ok (h ∷ hs))) (srtK s') (kix c') r

  caseRow : (h : Hd) (hs : List Hd) (s' : Srt) (c' : KCon s') → Pos (h ∷ hs) (mt s' zero) → Row → Row
  caseRow h hs s' c' π r = record
    { R     = λ q j p c → P.CASE q j (read π p c) (push hs p c)
    ; R-sub = λ σ q j p c → trans (P.CASE-sub σ q j (read π p c) (push hs p c))
                                  (cong₂ (P.CASE (subTm σ q) (subTm σ j)) (read-sub σ π p c) (push-sub σ hs p c)) }
    where
      module P = CaseAt h hs s' c' r

  -- a Kripke continuation
  Cont : List Hd → Set₁
  Cont hs = ∀ {hs'} → hs ⊑ hs' → Reach hs' → Row

  walkF : ∀ {h hs fs} → (∀ {m} → fms fs ∋ᴹ m → Pos (h ∷ hs) m) → ExF Ψ zero fs → Cont (h ∷ hs) → Reach (h ∷ hs) → Row
  walkE : ∀ {h hs s' k} → Pos (h ∷ hs) (mt s' k) → Ex Ψ s' k → Cont (h ∷ hs) → Reach (h ∷ hs) → Row
  -- the rest of a level's fields, at the heads opened meanwhile
  restF : ∀ {h hs f fs} → (∀ {m} → fms (f ∷ fs) ∋ᴹ m → Pos (h ∷ hs) m) → ExF Ψ zero fs → Cont (h ∷ hs) → Cont (h ∷ hs)

  walkF π ⟨⟩ k a = k ⊑-refl a
  walkF π (_,ᶠ_ {b = zero}                     e es) k a = walkE (π here) e (restF π es k) a
  walkF π (_,ᶠ_ {b = suc zero}                 e es) k a = walkE (π here) e (restF π es k) a
  walkF π (_,ᶠ_ {b = suc (suc zero)}           e es) k a = walkE (π here) e (restF π es k) a
  walkF π (_,ᶠ_ {b = suc (suc (suc _))} {sm = ()} e es) k a
  walkF π (n ∷ⁿᶠ es) k a = walkF (λ y → π (there y)) es k a

  restF π es k {[]} () a
  restF π es k {h' ∷ hs'} e a = walkF (λ y → wkP e (π (there y))) es (λ e' → k (⊑-trans e e')) a

  walkE π (mvi x) k a = k ⊑-refl (setR x π a)
  walkE {h} {hs} {k = zero} π (node {s = s'} c' es) k a =
    caseRow h hs s' c' π
      (walkF {h = hd s' c'} {hs = h ∷ hs} fld es (λ e → k (⊑-trans (⊑-push ⊑-refl) e)) (λ x → wkM (⊑-push ⊑-refl) (a x)))
  walkE π e k a = k ⊑-refl a     -- ⚠ PROTOTYPE GAP (Ford), see the header

  leafK : ∀ {h₀ hs'} → h₀ ∷ [] ⊑ hs' → Reach hs' → Row
  leafK {hs' = []} () a
  leafK {hs' = h ∷ hs} e a = leafRow h hs a

-- ★ a contraction's row at its head
contrRow : ∀ {s} {c : KCon s} → Contr c → Row
contrRow {s} {c} r = walkF (rhs r) (sides r) {h = hd s c} {hs = []} fld (lhs r) (leafK (rhs r) (sides r)) (λ _ → nothing)

------------------------------------------------------------------------
-- 4. ★ The typing: the walk's, clause for clause
------------------------------------------------------------------------

hS : Hd → Srt
hS (hd s c) = s

hSh : Hd → Shape
hSh (hd s c) = kshape c

Jren : ∀ {Δ Θ} (ρ : Ren Δ Θ) → renTm ρ (Redₘ.J {Δ}) ≡ Redₘ.J
Jren ρ = trans (sym (subTm-var ρ Redₘ.J)) (Redₘ.J-sub ⟨ ρ ⟩ᵣ)

module Typed {s : Srt} where

  -- the convoy at heads `h ∷ hs`: the target at the head, else the
  -- target and the stack of `hs`
  CvOK : (h : Hd) (hs : List Hd) {Ξ : Ctx} → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → Set
  CvOK h []        {Ξ} j c = Ξ ⊢ c ∷ El (Redₘ.Cat ((tag (srtK s)) ,ₚ j))
  CvOK h hs@(_ ∷ _) {Ξ} j c = Ξ ⊢ c ∷ El (NCat (srtK s) (toStk hs) ((tag (srtK (hS h))) ,ₚ j))

  -- a row is well-typed at heads `h ∷ hs` (for `hs` non-empty, this IS
  -- the case's `RowOK`)
  RowOKH : Hd → List Hd → Row → Set
  RowOKH h hs r = {Ξ : Ctx} {q j p c : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
                  Ξ ⊢ p ∷ PayV (hSh h) ((tag (srtK (hS h))) ,ₚ j) (SI 2) (SD KSig) → CvOK h hs j c →
                  Ξ ⊢ Row.R r q j p c ∷ Desc Redₘ.J

  module _ {Ξ : Ctx} {j : RTm ⌊ Ξ ⌋} (dj : Ξ ⊢ j ∷ El ⌜Nat⌝) where

    ⊢readS : ∀ {hs m} (π : Pos hs m) {v : RTm ⌊ Ξ ⌋} → Ξ ⊢ v ∷ PSV (toStk hs) j → Ξ ⊢ readS π v ∷ MTy m j
    ⊢readS {hs = hd s' c' ∷ hs} (fld y) dv = ⊢fieldsᵒ dj (kfields c') (⊢psHd dv) y
    ⊢readS {hs = hd s' c' ∷ hs} (up π)  dv = ⊢readS π (⊢psTl dv)

    ⊢read : ∀ {h hs m} (π : Pos (h ∷ hs) m) {p c : RTm ⌊ Ξ ⌋} →
            Ξ ⊢ p ∷ PayV (hSh h) ((tag (srtK (hS h))) ,ₚ j) (SI 2) (SD KSig) → CvOK h hs j c → Ξ ⊢ read π p c ∷ MTy m j
    ⊢read {h = hd s' c'}                     (fld y) dp dc = ⊢fieldsᵒ dj (kfields c') dp y
    ⊢read {h = hd s' c'} {hs = h₁ ∷ hs}      (up π)  dp dc = ⊢readS π (⊢ncStk (srtK s) (srtK s') (toStk (h₁ ∷ hs)) dc)

    ⊢tgt' : ∀ {h hs} {c : RTm ⌊ Ξ ⌋} → CvOK h hs j c → Ξ ⊢ tgt hs c ∷ K (srtK s) j
    ⊢tgt' {h = hd s' c'} {[]}     dc = ⊢tgt {s = srtK s} dc
    ⊢tgt' {h = hd s' c'} {_ ∷ _}  dc = ⊢ncTgt (srtK s) (srtK s') _ dc

    -- the stack at heads `h ∷ hs`, as the code's value
    ⊢stk : ∀ {h hs} {c : RTm ⌊ Ξ ⌋} → CvOK h hs j c → Ξ ⊢ stk hs c ∷ El (PS (toStk hs) j)
    ⊢stk {hs = []}     dc = ⊢psNil
    ⊢stk {h = hd s' c'} {hs = h₁ ∷ hs} dc =
      ⊢conv (⊢ncStk (srtK s) (srtK s') (toStk (h₁ ∷ hs)) dc) (csymᵀ (red→≅ᵀ (PS-red (toStk (h₁ ∷ hs)) j)))

    -- ★ the convoy a case passes down
    ⊢push : ∀ {h hs s'} (c' : KCon s') {p c : RTm ⌊ Ξ ⌋} →
            Ξ ⊢ p ∷ PayV (hSh h) ((tag (srtK (hS h))) ,ₚ j) (SI 2) (SD KSig) → CvOK h hs j c →
            CvOK (hd s' c') (h ∷ hs) j (push hs p c)
    ⊢push {h = hd s₁ c₁} {hs} {s'} c' dp dc =
      ⊢ncMkC (srtK s) (srtK s') (toStk (hd s₁ c₁ ∷ hs)) (ltS s') (toStk-ok (hd s₁ c₁ ∷ hs)) dj (⊢tgt' {hs = hs} dc)
             (⊢psCons (toStk-ok hs) dj dp (⊢stk {hs = hs} dc))

module _ {s : Srt} {Ψ : List Meta} (body : Ex Ψ s zero) (cs : List (Cond Ψ)) where
  open Typed {s}

  -- ★ the leaf: `RuleRow`'s prefix typing, its tail the conditions'
  okLeaf : (h : Hd) (hs : List Hd) (a : Reach body cs (h ∷ hs)) → RowOKH h hs (leafRow body cs h hs a)
  okLeaf h hs a {Ξ} {q} {j} {p} {c} dq dj dp dc =
    ⊢tel Redₘ.⊢J
      (okPrefixAt Jren (λ Ξ' J G X → Ξ' ⊢ X ∷ K (srtK s) J) (⊢X^ʷ (just s))
                  (Unreached.ms Un) (Unreached.ιᴹ Un) (asPrems cs) (just s) body
                  (λ dJ dX dθ → okConds cs (just s) body dJ dX dθ) dj (⊢tgt' dj {hs = hs} dc) dθ)
    where
      Un = unreached body cs a
      dθ : OAsg⊢ Ξ j (λ {m} x → rdM body cs {m = m} (a x) p c)
      dθ {m} x = go (a x)
        where
          go : (mπ : Maybe (Pos (h ∷ hs) m)) → Ξ ⊢ rdM body cs mπ p c ∷ MTy m j
          go nothing  = ⊢dummy m dj
          go (just π) = ⊢read dj π dp dc

  -- ★ a case: `Pat`'s, at the head's shape (`look-nth`: the signature's
  --   shape at the head's tag IS its fields')
  okCase : (h : Hd) (hs : List Hd) (s' : Srt) (c' : KCon s') (π : Pos (h ∷ hs) (mt s' zero)) (r : Row) →
           RowOKH (hd s' c') (h ∷ hs) r → RowOKH h hs (caseRow body cs h hs s' c' π r)
  okCase h hs s' c' π r rok dq dj dp dc =
    P.⊢CASE (subst (λ sh → P.RowOK (srtK s') sh r) (sym (look-nth (kg s') (KPos.pos (kpos c')))) rok)
            (ltS s') dq dj (⊢read dj π dp dc) (⊢push dj c' dp dc)
    where
      module P = CaseAt body cs h hs s' c' r

  -- the walk
  OKL : List Hd → Row → Set
  OKL []       r = ⊤
  OKL (h ∷ hs) r = RowOKH h hs r

  OKK : (hs : List Hd) → Cont body cs hs → Set
  OKK hs k = ∀ {hs'} (e : hs ⊑ hs') (a : Reach body cs hs') → OKL hs' (k e a)

  okWalkF : ∀ {h hs fs} (π : ∀ {m} → fms fs ∋ᴹ m → Pos (h ∷ hs) m) (es : ExF Ψ zero fs) (k : Cont body cs (h ∷ hs)) →
            OKK (h ∷ hs) k → (a : Reach body cs (h ∷ hs)) → RowOKH h hs (walkF body cs π es k a)
  okWalkE : ∀ {h hs s' k'} (π : Pos (h ∷ hs) (mt s' k')) (e : Ex Ψ s' k') (k : Cont body cs (h ∷ hs)) →
            OKK (h ∷ hs) k → (a : Reach body cs (h ∷ hs)) → RowOKH h hs (walkE body cs π e k a)
  okRestF : ∀ {h hs f fs} (π : ∀ {m} → fms (f ∷ fs) ∋ᴹ m → Pos (h ∷ hs) m) (es : ExF Ψ zero fs) (k : Cont body cs (h ∷ hs)) →
            OKK (h ∷ hs) k → OKK (h ∷ hs) (restF body cs π es k)

  okWalkF π ⟨⟩ k ok a = ok ⊑-refl a
  okWalkF π (_,ᶠ_ {b = zero}                     e es) k ok a = okWalkE (π here) e (restF body cs π es k) (okRestF π es k ok) a
  okWalkF π (_,ᶠ_ {b = suc zero}                 e es) k ok a = okWalkE (π here) e (restF body cs π es k) (okRestF π es k ok) a
  okWalkF π (_,ᶠ_ {b = suc (suc zero)}           e es) k ok a = okWalkE (π here) e (restF body cs π es k) (okRestF π es k ok) a
  okWalkF π (_,ᶠ_ {b = suc (suc (suc _))} {sm = ()} e es) k ok a
  okWalkF π (n ∷ⁿᶠ es) k ok a = okWalkF (λ y → π (there y)) es k ok a

  okRestF π es k ok {[]} () a
  okRestF π es k ok {h' ∷ hs'} e a = okWalkF (λ y → wkP e (π (there y))) es (λ e' → k (⊑-trans e e')) (λ e' → ok (⊑-trans e e')) a

  okWalkE π (mvi x) k ok a = ok ⊑-refl (setR body cs x π a)
  okWalkE {h} {hs} {k' = zero} π (node {s = s'} c' es) k ok a =
    okCase h hs s' c' π _
      (okWalkF {h = hd s' c'} {hs = h ∷ hs} fld es (λ e → k (⊑-trans (⊑-push ⊑-refl) e)) (λ e → ok (⊑-trans (⊑-push ⊑-refl) e))
               (λ x → wkM body cs (⊑-push ⊑-refl) (a x)))
  okWalkE π e k ok a = ok ⊑-refl a

  okLeafK : ∀ {h₀} → OKK (h₀ ∷ []) (leafK body cs)
  okLeafK {hs' = []} () a
  okLeafK {hs' = h ∷ hs} e a = okLeaf h hs a

-- ★ every contraction's row is well-typed at its head
okContr : ∀ {s} {c : KCon s} (r : Contr c) → Typed.RowOKH {s} (hd s c) [] (contrRow r)
okContr {s} {c} r = okWalkF (rhs r) (sides r) fld (lhs r) (leafK (rhs r) (sides r)) (okLeafK (rhs r) (sides r)) (λ _ → nothing)
