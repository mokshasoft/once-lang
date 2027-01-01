-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ThroughRegister — plan 0.159 step 4a (3g): THE FACTS OF THE PLAIN PROGRAM'S IMAGE ARE THE EMITTED ONE'S. The two
-- differ in the instructions that reach the frame, in the emitted one through its register (`Sw`): each a load or a store in
-- both. So what is said of each instruction, of labels, entries, jumps and calls, and of the leaf points, carries over
-- (`Via`), and no fact of an image is proved again.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractReg)

module Once.LinCore.VCode.Image.ThroughRegister {FS : FrameSemantics} (rF : AbstractReg) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.LeafPoints {FS} using (Leaves; module Leaves; Falls; Words; wd-push; wd-pop)
open import Once.CCC.Machine.SMCore hiding (AbstractReg)
open import Once.LinCore.VCode.Emit.Mates {FS} using (Mates; []; _∷_; find-eq; entry-eq)
open FlatMachine {FS} using (fetch; label-of?; entry-of?)

-- ★ an instruction that reaches the frame, and as it is through the register; any other is itself
data Sw : AbstractInstr → AbstractInstr → Set where
  same : ∀ {i} → Sw i i
  sw-ld   : ∀ s r → Sw (instr-load (s-word (p-slot s)) r) (instr-load (s-word (p-at rF s)) r)
  sw-st   : ∀ r s → Sw (instr-store r (p-slot s)) (instr-store r (p-at rF s))
  sw-ad₀  : ∀ r → Sw (instr-load (s-addr-slot 0) r) (instr-load (s-reg rF) r)
  sw-ad   : ∀ s r → Sw (instr-load (s-addr-slot (suc s)) r) (instr-load (s-addr-at rF (suc s)) r)

data Via : AbstractTrace → AbstractTrace → Set where
  []  : Via [] []
  _∷_ : ∀ {i i′ C R} → Sw i i′ → Via C R → Via (i ∷ C) (i′ ∷ R)

via-refl : ∀ t → Via t t
via-refl []      = []
via-refl (i ∷ t) = same ∷ via-refl t

via-++ : ∀ {C R D S} → Via C R → Via D S → Via (C ++ D) (R ++ S)
via-++ []      v = v
via-++ (s ∷ u) v = s ∷ via-++ u v

-- ★ what is said of each instruction, where the register's forms have it too
via-all : ∀ {P : AbstractInstr → Set} → (∀ {i i′} → Sw i i′ → P i → P i′) → ∀ {C R} → Via C R → All P C → All P R
via-all f []      []       = []
via-all f (s ∷ v) (p ∷ ps) = f s p ∷ via-all f v ps

-- ★ the instruction at a pc, read back
back : ∀ {C R} → Via C R → ∀ p {i′} → fetch R p ≡ just i′ → Σ AbstractInstr λ i → Sw i i′ × (fetch C p ≡ just i)
back (s ∷ v) zero    refl = _ , s , refl
back (s ∷ v) (suc p) e    = back v p e

-- … one that is neither a load nor a store is the plain one
Own : AbstractInstr → Set
Own i′ = ∀ {i} → Sw i i′ → i ≡ i′

back-own : ∀ {C R} → Via C R → ∀ p {i′} → Own i′ → fetch R p ≡ just i′ → fetch C p ≡ just i′
back-own {C} v p o e = let (i , s , f) = back v p e in subst (λ x → fetch C p ≡ just x) (o s) f

-- … and forth
fore-own : ∀ {C R} → Via C R → ∀ p {i} → (∀ {i′} → Sw i i′ → i′ ≡ i) → fetch C p ≡ just i → fetch R p ≡ just i
fore-own (s ∷ v) zero    o refl = subst (λ x → just x ≡ just _) (sym (o s)) refl
fore-own (s ∷ v) (suc p) o e    = fore-own v p o e

ctrl-own : ∀ c → Own (instr-ctrl c)
ctrl-own c same = refl

ctrl-fore : ∀ c {i′} → Sw (instr-ctrl c) i′ → i′ ≡ instr-ctrl c
ctrl-fore c same = refl

clos-own : Own instr-call-closure
clos-own same = refl

sig-own : ∀ {X Y} si → Own (instr-sigop {X} {Y} si)
sig-own si same = refl

-- ★ the labels and the entries stand where they did
mates : ∀ {C R} → Via C R → Mates C R
mates []      = []
mates (s ∷ v) = (lab s , ent s) ∷ mates v
  where
    lab : ∀ {i i′} → Sw i i′ → label-of? i′ ≡ label-of? i
    lab same     = refl
    lab (sw-ld _ _) = refl
    lab (sw-st _ _) = refl
    lab (sw-ad₀ _)  = refl
    lab (sw-ad _ _) = refl
    ent : ∀ {i i′} → Sw i i′ → entry-of? i′ ≡ entry-of? i
    ent same     = refl
    ent (sw-ld _ _) = refl
    ent (sw-st _ _) = refl
    ent (sw-ad₀ _)  = refl
    ent (sw-ad _ _) = refl

onces : ∀ {i i′} → Sw i i′ → once-label-of i′ ≡ once-label-of i
onces same     = refl
onces (sw-ld _ _) = refl
onces (sw-st _ _) = refl
onces (sw-ad₀ _)  = refl
onces (sw-ad _ _) = refl

call-back : ∀ {i i′ f} → Sw i i′ → FnCall i′ f → FnCall i f
call-back same c = c

private
  -- a load or a store: no call, no word moved, a step past it the next
  falls : ∀ {i i′} → Sw i i′ → Falls i′ → Falls i
  falls same     f = f
  falls (sw-ld _ _) f = (λ _ ()) , (λ _ ()) , λ ()
  falls (sw-st _ _) f = (λ _ ()) , (λ _ ()) , λ ()
  falls (sw-ad₀ _)  f = (λ _ ()) , (λ _ ()) , λ ()
  falls (sw-ad _ _) f = (λ _ ()) , (λ _ ()) , λ ()

  wordsᵛ : ∀ {i i′} → Sw i i′ → Words i′ → Words i
  wordsᵛ same     w            = w
  wordsᵛ (sw-ld _ _) (wd-push ())
  wordsᵛ (sw-ld _ _) (wd-pop _ ())
  wordsᵛ (sw-st _ _) (wd-push ())
  wordsᵛ (sw-st _ _) (wd-pop _ ())
  wordsᵛ (sw-ad₀ _)  (wd-push ())
  wordsᵛ (sw-ad₀ _)  (wd-pop _ ())
  wordsᵛ (sw-ad _ _) (wd-push ())
  wordsᵛ (sw-ad _ _) (wd-pop _ ())

-- ★★ THE LEAF POINTS
leaves : ∀ {A C R} → Via C R → Leaves A C → Leaves A R
leaves {C = C} {R} v L = record
  { leaf     = leaf
  ; lf-entry = λ k m b e → lf-entry k m b (back-own v k (ctrl-own _) e)
  ; lf-start = λ k b r e → lf-start k b r (back-own v k (ctrl-own _) e)
  ; lf-clos  = λ k e → lf-clos k (back-own v k clos-own e)
  ; lf-fn    = λ k i f j e c l g → let (x , s , h) = back v k e in lf-fn k x f j h (call-back s c) l (trans (sym (entry-eq m _)) g)
  ; lf-sigop = λ k si x e → lf-sigop k si x (back-own v k (sig-own si) e)
  ; lf-words = λ k i e w → let (x , s , h) = back v k e in lf-words k x h (wordsᵛ s w)
  ; lf-fall  = λ k i e f → let (x , s , h) = back v k e in lf-fall k x h (falls s f)
  ; lf-jump  = λ k i l j e q g → let (x , s , h) = back v k e in lf-jump k x l j h (trans (sym (onces s)) q) (trans (sym (find-eq m l)) g) }
  where
    open Leaves L
    m = mates v
