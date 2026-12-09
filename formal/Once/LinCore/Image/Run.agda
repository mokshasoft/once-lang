-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.Run (was `ImageRun`, T4b) — plan 0.146 B1.4a: running an image.
--
-- A16's steps, with a RETURN STACK in place of the inlined continuation:
--
--   * `call κ` opens a frame (a temporary, D426, as A16's `enter`) and runs
--     κ's block, its continuation pushed; reaching `end` returns (the frame
--     closed, as A16's `leave`);
--   * a loop's round runs with its continuation pushed silently (no frame:
--     A16 expands it inline);
--   * the code-word instructions dispatch on the cell's `Lam` (or its ν's
--     contents): each calls the trampoline the cell names (D436), which
--     does the cell's part and calls the block, as the flat run does.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Sum.Base using (inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst; sym)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.Run
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T; call)
open Sg using (kd; dom; cod)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; tailˢ; seeAt; Cfg; _∥_; fsz)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top; dom; cod)

------------------------------------------------------------------------
-- 1. THE RETURN STACK: what runs when the current code ends.
------------------------------------------------------------------------

infixr 5 _∷ⁱ_
data Ret : Sh → Sh → Set where
  []ʳ  : ∀ {T} → Ret T T
  -- ★ a call's (D434): the caller's continuation and its configuration below
  -- the argument; the callee's frame closes when it is resumed
  frm  : ∀ {t Es B S U T} → Codeᴵ (t ⊳ Es ∣ B ∷ S) U → Slots (t ⊳ Es) → Stk S → Ret U T
       → Ret (t ⊳ [] ∣ B ∷ []) T
  -- a loop's: no frame
  _∷ⁱ_ : ∀ {sh U T} → Codeᴵ sh U → Ret U T → Ret sh T

------------------------------------------------------------------------
-- 2. ONE STEP.
------------------------------------------------------------------------
-- ★ D505: what an exchange does to a node and a layer: the node keeps its id, the layers trade places
-- (its own relation: the step's indices stay variables, which coverage over `StepI` needs)
data Xchg {F L} (e : LF∙ F (μt F) ≡ L) : MV (μt F) → MV L → MV (μt F) → MV L → Set where
  xg : ∀ {i} {v : MV (LF∙ F (μt F))} {w : MV L} → Xchg e (mmu i v) w (mmu i (subst MV (sym e) w)) (subst MV e v)


-- ★ D510 (a): THE SHUFFLES — the instructions that only rearrange the slots
-- and the stack: no cell built or freed, no call, the counter as it was; their
-- one event, if any, a viewed cell read (`eout`, `openω`). One rule
-- (`i-shuffle`), so a fact about steps states a shuffle once, from a fact about
-- `Shuffle` (`Image.Pointwise.pw-shuffle`: every pointwise predicate kept); the old
-- rules' names are pattern synonyms.
data Shuffle : ∀ {sh sh′} → Insᴵ sh sh′ → Cfg sh → Cfg sh′ → Trace → Set where
  sh-unpair  : ∀ {Es A B S} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S}
             → Shuffle unpair (es ∥ mpair a b ∷ˢ os) (es ∥ a ∷ˢ b ∷ˢ os) []
  sh-pair    : ∀ {Es A B S} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S}
             → Shuffle pair (es ∥ a ∷ˢ b ∷ˢ os) (es ∥ mpair a b ∷ˢ os) []
  sh-swap    : ∀ {Es A B S} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S}
             → Shuffle swap (es ∥ a ∷ˢ b ∷ˢ os) (es ∥ b ∷ˢ a ∷ˢ os) []
  sh-unit    : ∀ {Es S} {es : Slots Es} {os : Stk S} → Shuffle unit (es ∥ os) (es ∥ mone ∷ˢ os) []
  sh-untag   : ∀ {Es l X A S} {es : Slots Es} {x : MV X} {a : MV A} {os : Stk S}
             → Shuffle (untag {l = l}) (es ∥ mpair (mct x) a ∷ˢ os) (es ∥ mpair x a ∷ˢ os) []
  sh-untag₁  : ∀ {Es l X S} {es : Slots Es} {x : MV X} {os : Stk S}
             → Shuffle (untag₁ {l = l}) (es ∥ mct x ∷ˢ os) (es ∥ x ∷ˢ os) []
  sh-tag₁    : ∀ {Es l X S} {es : Slots Es} {x : MV X} {os : Stk S}
             → Shuffle (tag₁ {l = l}) (es ∥ x ∷ˢ os) (es ∥ mct x ∷ˢ os) []
  sh-elend   : ∀ {E Es X A S} {es : Slots (E ∷ Es)} {x : MV X} {a : MV A} {os : Stk S}
             → Shuffle elend (es ∥ mpair x a ∷ˢ os) (ln (see es) x es ∥ a ∷ˢ os) []
  sh-eunlend : ∀ {E Es X B S} {e : MV E} {es : Slots (E ∷ Es)} {x : MV X} {w : MV B} {os : Stk S}
             → Shuffle eunlend (ln e x es ∥ w ∷ˢ os) (es ∥ mpair x w ∷ˢ os) []
  sh-elift   : ∀ {Es S} {es : Slots Es} {os : Stk S} → Shuffle elift (es ∥ os) (vw mone es ∥ os) []
  sh-efst    : ∀ {E₁ E₂ Es S} {e₁ : MV E₁} {e₂ : MV E₂} {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S}
             → see es ≡ mpair e₁ e₂ → Shuffle efst (es ∥ os) (vw e₁ es ∥ os) []
  sh-esnd    : ∀ {E₁ E₂ Es S} {e₁ : MV E₁} {e₂ : MV E₂} {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S}
             → see es ≡ mpair e₁ e₂ → Shuffle esnd (es ∥ os) (vw e₂ es ∥ os) []
  -- ★ D520: a pair of views: the top view beside the second part of an entry below
  sh-epair   : ∀ {E Y X Es S} {p} {q : (Y ⊗t E) ∈ Es} {e : MV E} {y : MV Y} {es : Slots (X ∷ Es)} {os : Stk S}
             → seeAt q (tailˢ es) ≡ mpair y e → Shuffle (epair p q) (es ∥ os) (vw (mpair (see es) e) es ∥ os) []
  sh-eout    : ∀ {F Es S} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S}
             → see es ≡ mmu i v → Shuffle eout (es ∥ os) (vw v es ∥ os) (peek i ∷ [])
  sh-eoutq   : ∀ {F Es S} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S}
             → see es ≡ mmu i v → Shuffle eoutq (es ∥ os) (vw v es ∥ os) []
  sh-eapp    : ∀ {l X Es S} {x : MV X} {es : Slots (Ct l X ∷ Es)} {os : Stk S}
             → see es ≡ mct x → Shuffle eapp (es ∥ os) (vw x es ∥ os) []
  sh-epop    : ∀ {E Es S} {e : MV E} {es : Slots Es} {os : Stk S} → Shuffle epop (vw e es ∥ os) (es ∥ os) []
  sh-eword   : ∀ {b Es S} {x} {es : Slots (Bt b ∷ Es)} {os : Stk S}
             → see es ≡ mbase x → Shuffle eword (es ∥ mone ∷ˢ os) (es ∥ mbase x ∷ˢ os) []
  sh-openω   : ∀ {Es g X A B S} {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {os : Stk S}
             → see es ≡ mfn i lam x → Shuffle openω (es ∥ os) (vw x es ∥ os) (peek i ∷ [])
  sh-copen   : ∀ {Es kd g X A B S} {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S}
             → see es ≡ mfn i lam x → Shuffle copen (es ∥ os) (vw x es ∥ os) []
  sh-copenν  : ∀ {Es F S S′} {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {os : Stk S′}
             → see es ≡ mnu i p → Shuffle copen (es ∥ os) (vw p es ∥ os) []

data StepI {T : Sh} : ∀ {sh U sh′ U′} → Codeᴵ sh U → Ret U T → Cfg sh → ℕ → Trace
                    → Codeᴵ sh′ U′ → Ret U′ T → Cfg sh′ → ℕ → Set where
  -- ★ D510 (a): a SHUFFLE (`Shuffle`): slots and stack rearranged, the counter kept
  i-shuffle : ∀ {sh sh′ U} {ins : Insᴵ sh sh′} {k : Codeᴵ sh′ U} {r : Ret U T} {m m′ n t₀}
            → Shuffle ins m m′ t₀ → StepI (ins ⨾ k) r m n t₀ k r m′ n
  -- ★ D505: the exchange — the node keeps its id; no event
  i-xchg   : ∀ {Es F L S U} {e : LF∙ F (μt F) ≡ L} {k : Codeᴵ (Es ∣ μt F ∷ L ∷ S) U} {r : Ret U T} {es}
               {x x′ : MV (μt F)} {a a′ : MV L} {os n}
           → Xchg e x a x′ a′ → StepI (xchg e ⨾ k) r (es ∥ x ∷ˢ a ∷ˢ os) n [] k r (es ∥ x′ ∷ˢ a′ ∷ˢ os) n
  i-prim   : ∀ {Γ} {ds : Defs Γ} {Es A B S U} {g : LTm Γ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es v w os n n′ t}
           → Run ds g mone v n (gives w n′) t → StepI (prim ds g ⨾ k) r (es ∥ v ∷ˢ os) n t k r (es ∥ w ∷ˢ os) n′
  -- an op whose block HALTS: the image stops there (D448: a call left unanswered is not a halt)
  i-opend  : ∀ {Γ} {ds : Defs Γ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U T} {es}
               {x : MV ⌜ sdom s ⌝} {os n t}
           → OpPath (opF s (toF (sdom s) (er x))) t (inj₂ halted)
           → StepI (prim ds (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n t halted r (es ∥ os) n
  i-case₁  : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es a os n}
           → StepI (case c₁ c₂) r (es ∥ minl a ∷ˢ os) n [] c₁ r (es ∥ a ∷ˢ os) n
  i-case₂  : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es b os n}
           → StepI (case c₁ c₂) r (es ∥ minr b ∷ˢ os) n [] c₂ r (es ∥ b ∷ˢ os) n
  i-ecase₁ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
               {r : Ret U T} {e es os n}
           → see es ≡ minl e → StepI (ecase c₁ c₂) r (es ∥ os) n [] c₁ r (vw e es ∥ os) n
  i-ecase₂ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
               {r : Ret U T} {e es os n}
           → see es ≡ minr e → StepI (ecase c₁ c₂) r (es ∥ os) n [] c₂ r (vw e es ∥ os) n
  -- ★ a call opens a frame of its own (D434): the caller's top view and the
  -- argument; reaching the end of a block returns its result to the caller
  i-call   : ∀ {σ Es S U} {κ : Key σ} {k : Codeᴵ (top σ ⊳ Es ∣ cod σ ∷ S) U} {r : Ret U T}
               {es : Slots (top σ ⊳ Es)} {a : MV (dom σ)} {os : Stk S} {n}
           → StepI (call κ ⨾ k) r (es ∥ a ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ κ) (frm k es os r) (topv (top σ) es ∥ a ∷ˢ []ˢ) n
  i-ret    : ∀ {t Es B S U} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots (t ⊳ Es)} {os : Stk S}
               {e′ : Slots (t ⊳ [])} {b : MV B} {n}
           → StepI end (frm k es os r) (e′ ∥ b ∷ˢ []ˢ) n (tmp (tdel fsz) ∷ []) k r (es ∥ b ∷ˢ os) n
  i-reti   : ∀ {sh U} {k : Codeᴵ sh U} {r : Ret U T} {m n}
           → StepI end (k ∷ⁱ r) m n [] k r m n
  -- ★ the loop: the round, then what it says
  i-loop   : ∀ {E Es A B S U} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
               {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U} {r : Ret U T} {m n}
           → StepI (loop {cnt = cnt} body ⨾ k) r m n [] body (case k (loop {cnt = cnt} body ⨾ k) ∷ⁱ r) m n
  -- ★ THROUGH A CELL'S CODE WORD (D436): a call of the trampoline the cell
  -- names, in a frame of its own, as `i-call` (the flat run's
  -- `instr-call-closure`): the caller's top view (a copy's) and the operand
  i-icall  : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {i}
               {lam : Lam once g X A B} {x a} {os : Stk S} {n}
           → StepI (icall ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (tr1 lam)) (frm {t = nothing} k es os r) ([]ᵉ ∥ mpair (mfn i lam x) a ∷ˢ []ˢ) n
  -- ★ D480: a many-use closure applied owned: its owned entry, as a one-shot closure's call
  -- ★ D480: a many-use closure made the one-shot closure of its owned body (no event)
  i-oncify : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U} {r : Ret U T} {es : Slots Es} {i}
               {lam : Lam many g X A B} {x a} {os : Stk S} {n}
           → StepI (oncify ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n [] k r (es ∥ mpair (mfn i (once-of lam) x) a ∷ˢ os) n
  i-icallω : ∀ {Es g X A B S U} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U} {r : Ret U T}
               {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {a} {os : Stk S} {n}
           → see es ≡ mfn i lam x
           → StepI (icallω ⨾ k) r (es ∥ a ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (trω lam)) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ a ∷ˢ []ˢ) n
  i-iobs   : ∀ {Γ} {ds : Defs Γ} {Es F S S′ U} {k : Codeᴵ (Es ∣ LF∙ F (Nu F) ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
               {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
           → StepI (iobs ds ⨾ k) r (es ∥ mnu i p ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (ktro ε F S)) (frm {t = nothing} k es os r) ([]ᵉ ∥ mnu i p ∷ˢ []ˢ) n
  i-ccopy  : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T}
               {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
           → see es ≡ mfn i lam x
           → StepI (ccopy ⨾ k) r (es ∥ mone ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (ktrc X (Fn kd g A B))) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n
  i-ncopy  : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T} {i} {p : MV (Coalg F S ⊗t S)}
               {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
           → see es ≡ mnu i p
           → StepI (ncopy ⨾ k) r (es ∥ mone ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (ktrc (Coalg F S ⊗t S) (Nu F))) (frm {t = just _} k es os r) (vw (see es) []ᵉ ∥ mone ∷ˢ []ˢ) n
  -- ★ D513: a list's copy in one step: `Core.Values.copy`'s value, events and counter (the core's
  -- `bcopy` leaf at the viewed list); only where the switch picks it
  i-lcopy  : ∀ {Es F S U} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U} {r : Ret U T}
               {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
           → copyPick F ≡ just l
           → StepI (lcopy l ⨾ k) r (es ∥ mone ∷ˢ os) n (proj₂ (proj₂ (copy (see es) n)))
                   k r (es ∥ proj₁ (copy (see es) n) ∷ˢ os) (proj₁ (proj₂ (copy (see es) n)))
  i-cfree  : ∀ {Es kd g X A B S U} {c : Codeᴵ (Es ∣ One ∷ S) U} {r : Ret U T} {es : Slots Es} {i}
               {lam : Lam kd g X A B} {x : MV X} {os : Stk S} {n}
           → StepI (cfree ⨾ c) r (es ∥ mfn i lam x ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (ktrf X (Fn kd g A B))) (frm {t = nothing} c es os r) ([]ᵉ ∥ mfn i lam x ∷ˢ []ˢ) n
  i-nfree  : ∀ {Es F S S′ U} {c : Codeᴵ (Es ∣ One ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
               {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
           → StepI (nfree ⨾ c) r (es ∥ mnu i p ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                   (blockᴵ (ktrf (Coalg F S ⊗t S) (Nu F))) (frm {t = nothing} c es os r) ([]ᵉ ∥ mnu i p ∷ˢ []ˢ) n
  -- ★ a trampoline's cell part (D436)
  -- a one-shot closure: its environment beside the argument, the cell freed
  i-open1  : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) U} {r : Ret U T} {es i}
               {lam : Lam once g X A B} {x a os n}
           → StepI (open1 ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n (free i ∷ []) k r (es ∥ mpair x a ∷ˢ os) n
  -- ★ D480: a many-use closure applied owned: its environment out, the cell freed
  -- a many-use closure: its environment viewed
  -- a ν: its coalgebra and seed, the cell freed
  i-nopen  : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U T} {es i}
               {p : MV (Coalg F S ⊗t S)} {os n}
           → StepI (nopen ⨾ k) r (es ∥ mnu i p ∷ˢ os) n (free i ∷ []) k r (es ∥ p ∷ˢ os) n
  -- a copy: the viewed cell's contents viewed …
  -- … then a fresh cell around their copy, with the viewed cell's code words
  i-reclose : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T}
                {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os n}
            → see es ≡ mfn i lam x
            → StepI (reclose ⨾ k) r (es ∥ x′ ∷ˢ os) n (alloc (szc X , n) ∷ []) k r (es ∥ mfn (szc X , n) lam x′ ∷ˢ os) (suc n)
  i-recloseν : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T}
                 {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os n}
             → see es ≡ mnu i p
             → StepI (reclose ⨾ k) r (es ∥ p′ ∷ˢ os) n (alloc (szν F S , n) ∷ []) k r (es ∥ mnu (szν F S , n) p′ ∷ˢ os) (suc n)
  -- a free: the cell freed, what it held out
  i-fopen  : ∀ {Es kd g X A B S U} {k : Codeᴵ (Es ∣ X ∷ S) U} {r : Ret U T} {es i} {lam : Lam kd g X A B} {x : MV X} {os n}
           → StepI (fopen ⨾ k) r (es ∥ mfn i lam x ∷ˢ os) n (free i ∷ []) k r (es ∥ x ∷ˢ os) n
  i-fopenν : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U T} {es i} {p : MV (Coalg F S ⊗t S)} {os n}
           → StepI (fopen ⨾ k) r (es ∥ mnu i p ∷ˢ os) n (free i ∷ []) k r (es ∥ p ∷ˢ os) n

-- the shuffles under their old rules' names (D510), each with its old rule's
-- hidden arguments in its order
pattern i-unpair {Es} {A} {B} {S} {U} {k} {r} {es} {a} {b} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-unpair {Es} {A} {B} {S} {es} {a} {b} {os})
pattern i-pair {Es} {A} {B} {S} {U} {k} {r} {es} {a} {b} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-pair {Es} {A} {B} {S} {es} {a} {b} {os})
pattern i-swap {Es} {A} {B} {S} {U} {k} {r} {es} {a} {b} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-swap {Es} {A} {B} {S} {es} {a} {b} {os})
pattern i-unit {Es} {S} {U} {k} {r} {es} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-unit {Es} {S} {es} {os})
pattern i-untag {Es} {l} {X} {A} {S} {U} {k} {r} {es} {x} {a} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-untag {Es} {l} {X} {A} {S} {es} {x} {a} {os})
pattern i-untag₁ {Es} {l} {X} {S} {U} {k} {r} {es} {x} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-untag₁ {Es} {l} {X} {S} {es} {x} {os})
pattern i-tag₁ {Es} {l} {X} {S} {U} {k} {r} {es} {x} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-tag₁ {Es} {l} {X} {S} {es} {x} {os})
pattern i-elend {E} {Es} {X} {A} {S} {U} {k} {r} {es} {x} {a} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-elend {E} {Es} {X} {A} {S} {es} {x} {a} {os})
pattern i-eunlend {E} {Es} {X} {B} {S} {U} {k} {r} {e} {es} {x} {w} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-eunlend {E} {Es} {X} {B} {S} {e} {es} {x} {w} {os})
pattern i-elift {Es} {S} {U} {k} {r} {es} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-elift {Es} {S} {es} {os})
pattern i-efst {E₁} {E₂} {Es} {S} {U} {k} {r} {e₁} {e₂} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-efst {E₁} {E₂} {Es} {S} {e₁} {e₂} {es} {os} eq)
pattern i-esnd {E₁} {E₂} {Es} {S} {U} {k} {r} {e₁} {e₂} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-esnd {E₁} {E₂} {Es} {S} {e₁} {e₂} {es} {os} eq)
pattern i-eout {F} {Es} {S} {U} {k} {r} {i} {v} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-eout {F} {Es} {S} {i} {v} {es} {os} eq)
pattern i-eoutq {F} {Es} {S} {U} {k} {r} {i} {v} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-eoutq {F} {Es} {S} {i} {v} {es} {os} eq)
pattern i-eapp {l} {X} {Es} {S} {U} {k} {r} {x} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-eapp {l} {X} {Es} {S} {x} {es} {os} eq)
pattern i-epop {E} {Es} {S} {U} {k} {r} {e} {es} {os} {n} =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-epop {E} {Es} {S} {e} {es} {os})
pattern i-eword {b} {Es} {S} {U} {k} {r} {x} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-eword {b} {Es} {S} {x} {es} {os} eq)
pattern i-openω {Es} {g} {X} {A} {B} {S} {U} {k} {r} {lam} {i} {x} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-openω {Es} {g} {X} {A} {B} {S} {lam} {i} {x} {es} {os} eq)
pattern i-copen {Es} {kd} {g} {X} {A} {B} {S} {U} {k} {r} {lam} {i} {x} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-copen {Es} {kd} {g} {X} {A} {B} {S} {lam} {i} {x} {es} {os} eq)
pattern i-copenν {Es} {F} {S} {S′} {U} {k} {r} {i} {p} {es} {os} {n} eq =
  i-shuffle {U = U} {k = k} {r = r} {n = n} (sh-copenν {Es} {F} {S} {S′} {i} {p} {es} {os} eq)

-- a shuffle shows the world nothing (a viewed cell read is no SigOp)
shuffle-quiet : ∀ {sh sh′} {ins : Insᴵ sh sh′} {m m′ t₀} → Shuffle ins m m′ t₀ → ios t₀ ≡ []
shuffle-quiet sh-unpair = refl
shuffle-quiet sh-pair = refl
shuffle-quiet sh-swap = refl
shuffle-quiet sh-unit = refl
shuffle-quiet sh-untag = refl
shuffle-quiet sh-untag₁ = refl
shuffle-quiet sh-tag₁ = refl
shuffle-quiet sh-elend = refl
shuffle-quiet sh-eunlend = refl
shuffle-quiet sh-elift = refl
shuffle-quiet (sh-epair _) = refl
shuffle-quiet (sh-efst _) = refl
shuffle-quiet (sh-esnd _) = refl
shuffle-quiet (sh-eout _) = refl
shuffle-quiet (sh-eoutq _) = refl
shuffle-quiet (sh-eapp _) = refl
shuffle-quiet sh-epop = refl
shuffle-quiet (sh-eword _) = refl
shuffle-quiet (sh-openω _) = refl
shuffle-quiet (sh-copen _) = refl
shuffle-quiet (sh-copenν _) = refl

-- a halted image takes no step (the one absurd split on a step at `halted`, here
-- in a small context: a split of `StepI` costs ~10 s in a large module)
halted-stuck : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
             → c ≡ halted → StepI c r m n t c′ r′ m′ n′ → ⊥
halted-stuck refl ()
