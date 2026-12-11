-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Function (was `ListSum.Function`, `VSumCall`, T4b) — plan 0.159 R2b (D659 O3, D664): ★ THE SUM
-- ARM'S FUNCTION, entry to `ret`: the accumulator's literal and the jump
-- to the head, the body (`VCode.Arm.Monoid.Body`), the nil block (`VCode.Compile.Lower.nilEnd`: the
-- `ret` at 0, else the constant's literal and the add).
--
-- A literal is `ldConst`'s (the module's parameter): its word and that it
-- keeps the machine are this module's parameters, given at instantiation.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (ℤ)
import Data.Integer
open import Relation.Nullary.Decidable.Core using (does)
open import Data.Bool using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.Function
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vlit; vop; ret; jmp; vcall; vfreec; brt; _⨾_; module Step; module Machine)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L; nm-ne)
open import Once.LinCore.VCode.Arm.Monoid.Body fmt ans bw using (module B)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace
open import Data.List.Membership.Propositional using (_∈_)

module C {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; set; sets; gets; outOf; opRun; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM; leaveM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open L {FS} U ncty wordOf ldConst fr P
  open B {FS} U ncty wordOf ldConst fr P
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-1)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-at; tr-then; op-res; module BodyT)

  -- the nil block's code and answer (`VCode.Compile.Lower.nilEnd`), over the arm's code parameters alone
  -- (`u`: the unit's literal, `CoreOpt.Recognise.Entry.unitLit`)
  module NC (s : Sig) (hFirst : Bool) (wE : ℕ) (u : ℤ) (litW : ∀ {b} → Lit b → W) where
    x z a₂ k₂ r₂ : ℕ
    x = wE ; z = wE + 1 ; a₂ = wE + 13 ; k₂ = wE + 14 ; r₂ = wE + 15

    -- the constant is the unit: nothing to add
    isU : ℤ → Bool
    isU c = does (c Data.Integer.≟ u)

    -- the nil block's code, as `VCode.Compile.Lower.nilEnd` builds it (`nilIf`: by whether the constant is the unit)
    nilIf : Bool → ℤ → VCode ℕ
    nilIf true  c = ret (a₂ ∷ [])
    nilIf false c = vlit {b = int} k₂ c ⨾ vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])

    nilEnd′ : ℤ → VCode ℕ
    nilEnd′ c = nilIf (isU c) c

    -- the nil block's answer, its name, its steps
    resIf : Bool → ℕ
    resIf true  = a₂
    resIf false = r₂

    ansIf : Bool → ℤ → W → W
    ansIf true  c a = a
    ansIf false c a = rAns s (argsOf hFirst (litW {int} c) a)

    nIf : Bool → ℕ
    nIf true  = 0
    nIf false = 2

    nilRes : ℤ → ℕ
    nilRes c = resIf (isU c)

    nilAns : ℤ → W → W
    nilAns c = ansIf (isU c) c

    nilN : ℤ → ℕ
    nilN c = nIf (isU c)

  module Fn (s : Sig) (hFirst : Bool) (wE : ℕ) (u : ℤ) (IntW : W → Set) (fsF : ℕ)
            (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                → RegEx s (argsOf hFirst h a) m)
            (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
            -- a literal's word, and that its load keeps the machine
            (litW : ∀ {b} → Lit b → W)
            (lit-out  : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v)
            (lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m))
            (ilit : ∀ (c : ℤ) → IntW (litW {int} c))
            (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (wC : ℕ) (c : ℤ) where

    open NC s hFirst wE u litW

    open Body s hFirst wE IntW fsF rx rint frm bl st wC (nilEnd′ c) using (headBody; endBody; module Go)
    open Arm s hFirst wE IntW fsF rx rint using (ne; consL; endL; consBody; accOf; a₁; cl₁; f₁; a₃; f₃; l₃)

    -- ★ a literal's step
    lit-step : ∀ cd d {b} (v : Lit b) (e : Env) m → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (vlit d v ⨾ cd) e m st) ≡ vstate frm bl cd (set e d (litW v)) (run (ldConst v) m) st
    lit-step cd d v e m h = trans (step-run refl h) (cong (λ w → vstate frm bl cd (set e d w) (run (ldConst v) m) st) (lit-out v m h))

    NilOut : Bool → ℤ → Env → Mem → W → Set
    NilOut b c′ e m a = Σ Env λ e′ → Σ Mem λ m′ → stepsS P (nIf b) (vstate frm bl (nilIf b c′) e m st) ≡ vstate frm bl (ret (resIf b ∷ [])) e′ m′ st
                        × e′ (resIf b) ≡ just (ansIf b c′ a) × Kept m m′

    -- the constant's literal, then the add (a constant not the unit)
    addRun : ∀ c′ (e : Env) m {a} → e a₂ ≡ just a → IntW a → LocState.halted (Mem.loc m) ≡ false
           → AllocState.frame-slots (Mem.alloc m) ≡ fsF
           → Σ Env λ e′ → Σ Mem λ m′
               → stepsS P 2 (vstate frm bl (vlit {b = int} k₂ c′ ⨾ vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e m st)
                 ≡ vstate frm bl (ret (r₂ ∷ [])) e′ m′ st
               × e′ r₂ ≡ just (rAns s (argsOf hFirst (litW {int} c′) a)) × Kept m m′
    addRun c′ e m {a} ea ia hm al =
      set e₁ r₂ (rAns s ws) , m₂
      , step+ 1 (vstate frm bl (vlit {b = int} k₂ c′ ⨾ vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e m st)
                (vstate frm bl (vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e₁ m₁ st)
          (lit-step (vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) k₂ c′ e m hm)
          (step+ 0 (vstate frm bl (vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e₁ m₁ st)
                   (vstate frm bl (ret (r₂ ∷ [])) (set e₁ r₂ (rAns s ws)) m₂ st)
             (op-step frm bl (ret (r₂ ∷ [])) st s (argsOf hFirst k₂ a₂) r₂ ws e₁ m₁
                (gets-args e₁ hFirst (set-hit e k₂ (litW {int} c′)) (trans (set-miss e k₂ (litW {int} c′) a₂ (ne (λ ()))) ea)) h₁ X)
             refl)
      , set-hit e₁ r₂ (rAns s ws)
      , kept-trans K₁ (kept-op m₁ h₁ X)
      where
        e₁ = set e k₂ (litW {int} c′)
        m₁ = run (ldConst {int} c′) m
        K₁ : Kept m m₁
        K₁ = lit-kept {int} c′ m hm
        h₁ = Kept.k-hlt K₁
        ws = argsOf hFirst (litW {int} c′) a
        X  = rx (litW {int} c′) a m₁ (ilit c′) ia h₁ (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)
        m₂ = proj₂ (opRun s ws 1 m₁)

    -- ★ the nil block: the `ret` at the unit, else the add of the constant
    nilRun : ∀ b c′ (e : Env) m {a} → e a₂ ≡ just a → IntW a → LocState.halted (Mem.loc m) ≡ false
           → AllocState.frame-slots (Mem.alloc m) ≡ fsF → NilOut b c′ e m a
    nilRun true  c′ e m ea ia hm al = e , m , refl , ea , kept-refl m hm
    nilRun false c′ e m ea ia hm al = addRun c′ e m ea ia hm al

    -- (D744) the add's trace: the literal, the add (its answer not in memory, its operands decode)
    addTr : ∀ c′ (e : Env) m {a} → in-memory? (Sig.sB s) ≡ false → e a₂ ≡ just a → IntW a → LocState.halted (Mem.loc m) ≡ false
          → AllocState.frame-slots (Mem.alloc m) ≡ fsF
          → Tr 2 (vstate frm bl (vlit {b = int} k₂ c′ ⨾ vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e m st)
    addTr c′ e m {a} nim ea ia hm al =
      tr-at (vstate frm bl (vlit {b = int} k₂ c′ ⨾ vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e m st)
            (vstate frm bl (vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) e₁ m₁ st)
            (lit-step (vop s (argsOf hFirst k₂ a₂) (r₂ ∷ []) ⨾ ret (r₂ ∷ [])) k₂ c′ e m hm) (λ _ → tt)
        (tr-1 (λ _ {_} g′ → op-res s (argsOf hFirst k₂ a₂) e₁ m₁ nim g X g′))
      where
        e₁ = set e k₂ (litW {int} c′)
        m₁ = run (ldConst {int} c′) m
        K₁ : Kept m m₁
        K₁ = lit-kept {int} c′ m hm
        h₁ = Kept.k-hlt K₁
        ws = argsOf hFirst (litW {int} c′) a
        X  = rx (litW {int} c′) a m₁ (ilit c′) ia h₁ (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)
        g : gets e₁ (argsOf hFirst k₂ a₂) ≡ just ws
        g = gets-args e₁ hFirst (set-hit e k₂ (litW {int} c′)) (trans (set-miss e k₂ (litW {int} c′) a₂ (ne (λ ()))) ea)

    -- (D744) the nil block's trace
    nilTr : ∀ b c′ (e : Env) m {a} → in-memory? (Sig.sB s) ≡ false → e a₂ ≡ just a → IntW a → LocState.halted (Mem.loc m) ≡ false
          → AllocState.frame-slots (Mem.alloc m) ≡ fsF → Tr (nIf b) (vstate frm bl (nilIf b c′) e m st)
    nilTr true  c′ e m nim ea ia hm al = tr-0
    nilTr false c′ e m nim ea ia hm al = addTr c′ e m nim ea ia hm al

    -- freed, then kept
    freed-kept : ∀ {m₀ m₁ m₂ is} → Freed m₀ m₁ is → Kept m₁ m₂ → Freed m₀ m₂ is
    freed-kept F K = record { f-miss = λ hl nes → trans (Kept.k-heap K hl) (Freed.f-miss F hl nes)
                            ; f-hit = λ hl mm → trans (Kept.k-heap K hl) (Freed.f-hit F hl mm)
                            ; f-M = Freed.f-M F ; f-al = trans (Kept.k-al K) (Freed.f-al F) ; f-M-miss = Freed.f-M-miss F
                            ; f-hlt = Kept.k-hlt K ; f-log = trans (Kept.k-log K) (Freed.f-log F) }

    -- the accumulator stays an `Int` word
    acc-int : ∀ hs {a} → IntW a → All IntW hs → IntW (accOf a hs)
    acc-int []       ia []         = ia
    acc-int (h ∷ hs) ia (ih ∷ ihs) = acc-int hs (rint h _ ih ia) ihs

    entryC : VCode ℕ
    entryC = vlit {b = int} z u ⨾ jmp 0 (z ∷ x ∷ [])

    module Whole (bh : blockAt bl 0 ≡ just (vblock (Body.a₀ s hFirst wE IntW fsF rx rint frm bl st wC (nilEnd′ c)
                                                    ∷ Body.cl₀ s hFirst wE IntW fsF rx rint frm bl st wC (nilEnd′ c) ∷ []) headBody))
                 (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ f₁ ∷ []) consBody))
                 (be : blockAt bl endL ≡ just (vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) endBody))
                 (bn : blockAt bl 3 ≡ just (vblock (a₂ ∷ []) (nilEnd′ c))) where
      open Go bc be bn using (toNil)
      open Arm s hFirst wE IntW fsF rx rint using (steps-+)
      a₀ cl₀ : ℕ
      a₀ = wE + 2 ; cl₀ = wE + 3

      z0 : W
      z0 = litW {int} u

      -- ★★ THE ARM'S FUNCTION: entry to `ret`, the answer the add folded over the heads, then the constant
      fnRun : ∀ hs is (e : Env) m {xw} → e x ≡ just xw → All IntW hs
            → LSeg (LocState.heapMem (Mem.loc m)) xw hs is → Cells wC (Mem.alloc m) is
            → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
            → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entryC e m st) ≡ vstate frm bl (ret (nilRes c ∷ [])) e′ m′ st
                × e′ (nilRes c) ≡ just (nilAns c (accOf z0 hs)) × Freed m m′ is
      fnRun hs is e m {xw} ex ihs sg C hm al =
        suc (suc (N₁ + nilN c)) , proj₁ NR , proj₁ (proj₂ NR)
        , step+ (suc (N₁ + nilN c)) (vstate frm bl entryC e m st) (vstate frm bl (jmp 0 (z ∷ x ∷ [])) e₁ m₁ st)
            (lit-step (jmp 0 (z ∷ x ∷ [])) z u e m hm)
            (step+ (N₁ + nilN c) (vstate frm bl (jmp 0 (z ∷ x ∷ [])) e₁ m₁ st) σH
               (jmp-step frm bl st 0 (z ∷ x ∷ []) e₁ m₁ bh (gets2 e₁ (set-hit e z z0) (trans (set-miss e z z0 x x≢z) ex)) h₁)
               (trans (steps-+ N₁ (nilN c) σH)
                  (trans (cong (stepsS P (nilN c)) (proj₁ (proj₂ (proj₂ (proj₂ TN))))) (proj₁ (proj₂ (proj₂ NR))))))
        , proj₁ (proj₂ (proj₂ (proj₂ NR)))
        , freed-kept (kept-freed K₁ FN) (proj₂ (proj₂ (proj₂ (proj₂ NR))))
        where
          x≢z : x ≢ z
          x≢z eq = nm-ne wE {0} {1} (λ ()) (trans (Data.Nat.Properties.+-identityʳ wE) eq)
          e₁ = set e z z0
          m₁ = run (ldConst {int} u) m
          K₁ : Kept m m₁
          K₁ = lit-kept {int} u m hm
          h₁ = Kept.k-hlt K₁
          eH = sets e₁ (a₀ ∷ cl₀ ∷ []) (z0 ∷ xw ∷ [])
          σH = vstate frm bl headBody eH m₁ st
          TN = toNil hs is eH m₁ {xw} {z0}
                 (trans (set-miss (set e₁ a₀ z0) cl₀ xw a₀ (ne (λ ()))) (set-hit e₁ a₀ z0))
                 (set-hit (set e₁ a₀ z0) cl₀ xw)
                 (ilit u) ihs
                 (lseg-stable (Kept.k-heap K₁) hs is sg) (cells-eq (Kept.k-al K₁) C) h₁
                 (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)
          N₁ = proj₁ TN
          e₂ = proj₁ (proj₂ TN)
          m₂ = proj₁ (proj₂ (proj₂ TN))
          FN : Freed m₁ m₂ is
          FN = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TN))))
          NR : NilOut (isU c) c e₂ m₂ (accOf z0 hs)
          NR = nilRun (isU c) c e₂ m₂ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TN))))) (acc-int hs (ilit u) ihs) (Freed.f-hlt FN)
                 (trans (cong AllocState.frame-slots (Freed.f-al FN)) (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al))

      -- ★ (D744) the function's trace: the literal, the jump, the head to the nil block, the nil block
      fnTr : ∀ hs is (e : Env) m {xw} → in-memory? (Sig.sB s) ≡ false → (ex : e x ≡ just xw) → (ihs : All IntW hs)
           → (sg : LSeg (LocState.heapMem (Mem.loc m)) xw hs is) → (C : Cells wC (Mem.alloc m) is)
           → (hm : LocState.halted (Mem.loc m) ≡ false) → (al : AllocState.frame-slots (Mem.alloc m) ≡ fsF)
           → Tr (proj₁ (fnRun hs is e m ex ihs sg C hm al)) (vstate frm bl entryC e m st)
      fnTr hs is e m {xw} nim ex ihs sg C hm al =
        tr-at (vstate frm bl entryC e m st) (vstate frm bl (jmp 0 (z ∷ x ∷ [])) e₁ m₁ st)
              (lit-step (jmp 0 (z ∷ x ∷ [])) z u e m hm) (λ _ → tt)
          (tr-at (vstate frm bl (jmp 0 (z ∷ x ∷ [])) e₁ m₁ st) σH (jmp-step frm bl st 0 (z ∷ x ∷ []) e₁ m₁ bh (gets2 e₁ (set-hit e z z0) (trans (set-miss e z z0 x x≢z) ex)) h₁) (λ _ → tt)
            (tr-then N₁ σH (vstate frm bl (nilEnd′ c) e₂ m₂ st) (proj₁ (proj₂ (proj₂ (proj₂ TN)))) TT
               (nilTr (isU c) c e₂ m₂ nim (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TN))))) (acc-int hs (ilit u) ihs) (Freed.f-hlt FN)
                  (trans (cong AllocState.frame-slots (Freed.f-al FN)) (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)))))
        where
          open BodyT s hFirst wE IntW fsF rx rint frm bl st wC (nilEnd′ c) nim using (module GoT)
          open GoT bc be bn using (toNil-tr)
          x≢z : x ≢ z
          x≢z eq = nm-ne wE {0} {1} (λ ()) (trans (Data.Nat.Properties.+-identityʳ wE) eq)
          e₁ = set e z z0
          m₁ = run (ldConst {int} u) m
          K₁ : Kept m m₁
          K₁ = lit-kept {int} u m hm
          h₁ = Kept.k-hlt K₁
          eH = sets e₁ (a₀ ∷ cl₀ ∷ []) (z0 ∷ xw ∷ [])
          σH = vstate frm bl headBody eH m₁ st
          ez : eH a₀ ≡ just z0
          ez = trans (set-miss (set e₁ a₀ z0) cl₀ xw a₀ (ne (λ ()))) (set-hit e₁ a₀ z0)
          ex′ : eH cl₀ ≡ just xw
          ex′ = set-hit (set e₁ a₀ z0) cl₀ xw
          sg′ = lseg-stable (Kept.k-heap K₁) hs is sg
          C′ = cells-eq (Kept.k-al K₁) C
          al′ = trans (cong AllocState.frame-slots (Kept.k-al K₁)) al
          TN = toNil hs is eH m₁ {xw} {z0} ez ex′ (ilit u) ihs sg′ C′ h₁ al′
          TT = toNil-tr hs is eH m₁ {xw} {z0} ez ex′ (ilit u) ihs sg′ C′ h₁ al′
          N₁ = proj₁ TN
          e₂ = proj₁ (proj₂ TN)
          m₂ = proj₁ (proj₂ (proj₂ TN))
          FN : Freed m₁ m₂ is
          FN = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TN))))

  ----------------------------------------------------------------------
  -- ★★ THE CALL (D664): the caller at `vcall`, the function's frame
  -- entered (`enterM`), its body (`fnRun`), its `ret` past the frame's gate
  -- (`leaveM`): the caller's next code, the answer bound, the cells freed
  ----------------------------------------------------------------------

  -- a running machine's `ret` to a suspended caller
  ret-step : ∀ frm bl res (e : Env) m b bl₀ e₀ c rs st {w} → e res ≡ just w → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (ret (res ∷ [])) e m (susp b bl₀ e₀ c rs ∷ st))
             ≡ vstate b bl₀ c (sets e₀ rs (w ∷ [])) (leaveM frm m) st
  ret-step frm bl res e m b bl₀ e₀ c rs st ew h =
    trans (step-run refl h)
      (cong (Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr (vstate frm bl (ret (res ∷ [])) e m (susp b bl₀ e₀ c rs ∷ st)) (susp b bl₀ e₀ c rs ∷ st))
            (trans (cong (maybe′ (λ w′ → maybe′ (λ ws → just (w′ ∷ ws)) nothing (gets e [])) nothing) ew) refl))

  -- a running machine's call of a function it finds
  call-step : ∀ frm bl c st f as rs (e : Env) m {F ws} → findFn P (e-fn f) ≡ just F → gets e as ≡ just ws
            → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vcall f as rs ⨾ c) e m st)
              ≡ vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m) (susp frm bl e c rs ∷ st)
  call-step frm bl c st f as rs e m {F} {ws} ef eg h =
    trans (step-run refl h)
      (trans (cong (maybe′ (λ ws′ → Machine.callS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ (findFn P (e-fn f)) ws′ c rs) _) eg)
             (cong (λ q → Machine.callS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ q ws c rs) ef))
    where σ = vstate frm bl (vcall f as rs ⨾ c) e m st

  private
    ≡ᵇ-refl : ∀ r → (r Data.Nat.≡ᵇ r) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc r) = ≡ᵇ-refl r

  -- the return's gate passes when the frame in force is the function's
  leaveM-ok : ∀ b m → AllocState.frame-slots (Mem.alloc m) ≡ b → leaveM b m ≡ mem (Mem.loc m) (FlatMachine.leave-frame {FS} (Mem.alloc m))
  leaveM-ok b m fs = cong (λ t → if t then mem (Mem.loc m) (FlatMachine.leave-frame {FS} (Mem.alloc m)) else faultM m)
                          (trans (cong (b Data.Nat.≡ᵇ_) fs) (≡ᵇ-refl b))
    where open Data.Bool using (if_then_else_)

  -- the cells, seen from the callee's frame (the frame changes none of their facts)
  cells-enter : ∀ {k n al is} → Cells k al is → Cells k (FlatMachine.grow-frame {FS} n (FlatMachine.enter-call {FS} al)) is
  cells-enter C = record { c-live = Cells.c-live C ; c-pos = Cells.c-pos C ; c-uniq = Cells.c-uniq C ; c-below = Cells.c-below C }

  module Call (s : Sig) (hFirst : Bool) (wE : ℕ) (u : ℤ) (IntW : W → Set) (F : VFun ℕ)
              (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr F
                  → RegEx s (argsOf hFirst h a) m)
              (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
              (litW : ∀ {b} → Lit b → W)
              (lit-out  : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v)
              (lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m))
              (ilit : ∀ (c : ℤ) → IntW (litW {int} c))
              (wC : ℕ) (c : ℤ) (f : CanonicalName)
              -- ★ the function is the arm's (`VCode.Compile.Lower.sumFoldFun`'s code, by computation at instantiation)
              (fF : findFn P (e-fn f) ≡ just F)
              (eF : VFun.entry F ≡ vlit {b = int} (wE + 1) u ⨾ jmp 0 (wE + 1 ∷ wE ∷ []))
              (bh : blockAt (VFun.blocks F) 0 ≡ just (vblock (wE + 2 ∷ wE + 3 ∷ []) (brt (wE + 3) 3 (wE + 2 ∷ []) 1 (wE + 2 ∷ wE + 3 ∷ wE + 3 ∷ []))))
              (bc : blockAt (VFun.blocks F) 1 ≡ just (vblock (wE + 4 ∷ wE + 5 ∷ wE + 6 ∷ []) (Arm.consBody s hFirst wE IntW (fr F) rx rint)))
              (be : blockAt (VFun.blocks F) 2 ≡ just (vblock (wE + 10 ∷ wE + 11 ∷ wE + 12 ∷ []) (vfreec (wE + 11) (wE + 12) wC ⨾ jmp 3 (wE + 10 ∷ []))))
              (bn : blockAt (VFun.blocks F) 3 ≡ just (vblock (wE + 13 ∷ []) (NC.nilEnd′ s hFirst wE u litW c))) where
    open NC s hFirst wE u litW using (nilAns; nilRes)
    open Arm s hFirst wE IntW (fr F) rx rint using (accOf; steps-+)

    Answer : List W → W
    Answer hs = nilAns c (accOf (litW {int} u) hs)

    -- ★★ O3: THE CALL OF THE ARM — from the caller at `vcall`, its list's word heading a segment of
    -- cells, to the caller's next code: the answer bound, the cells freed, every other word kept
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws hs is {xw}
            → in-memory? (Sig.sB s) ≡ false
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws wE ≡ just xw
            → All IntW hs → LSeg (LocState.heapMem (Mem.loc m₀)) xw hs is → Cells wC (Mem.alloc m₀) is
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ r (Answer hs)) m′ st₀
                × Freed m₀ m′ is
                -- (D744) the residue along the call
                × Tr N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws hs is {xw} nim eg ex ihs sg C hm =
      suc (N₁ + 1) , mF
      , step+ (N₁ + 1) (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀) σ₁
          (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm)
          (trans (steps-+ N₁ 1 σ₁)
            (trans (cong (stepsS P 1) (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR))))))
              (trans (ret-step (fr F) (VFun.blocks F) _ e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))) (Freed.f-hlt FD))
                     (cong (vstate frm₀ bl₀ cK (set e₀ r (Answer hs)) ◇ st₀) (leaveM-ok (fr F) m′ fsm)))))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      , tr-at (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀) σ₁ (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm) (λ _ → tt)
          (tr-then N₁ σ₁ (vstate (fr F) (VFun.blocks F) (ret (nilRes c ∷ [])) e′ m′ stF) (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR)))))
             (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (fnTr hs is eP mE {xw} nim ex ihs sg (cells-enter C) hm refl))
             (tr-1 (λ _ → tt)))
      where
        _◇_ : ∀ {A B C : Set} → (A → B → C) → B → A → C
        (g ◇ b) a = g a b
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Fn s hFirst wE u IntW (fr F) rx rint litW lit-out lit-kept ilit (fr F) (VFun.blocks F) stF wC c using (module Whole)
        open Whole bh bc be bn using (fnRun; fnTr)
        FR = fnRun hs is eP mE {xw} ex ihs sg (cells-enter C) hm refl
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        FD : Freed mE m′ is
        FD = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))
        fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
