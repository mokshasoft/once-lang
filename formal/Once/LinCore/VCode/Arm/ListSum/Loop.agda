-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.Loop (was `VSumLoop`, T4b) — plan 0.159 R2b (D659 O3): ★ THE SUM ARM'S LOOP
-- on the VCode machine, as D632's spike proved it on its own machine: a
-- loop invariant over a list segment, one step lemma per instruction.
--
-- `VCode.Compile.Lower.sumFoldFun`'s cons block, run from a cell of a list segment
-- (`LSeg`: K = 1 cells `[link, head]`, D621/D633, nil the null word
-- `SV-Tag 0`): five steps a cell (the head loaded, the add, the cell kept,
-- the link loaded, the branch), the accumulator the add's answer, every
-- heap word, the allocator, the log as they were.
--
-- The add's facts (its operands decode, its answer an `Int` word again,
-- `RegEx` at every state of the loop) are the module's parameters: the
-- arm's instantiation gives them for the add (`Inst`, D656).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.ListSum.Loop
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vop; vmov; vfreec; brt; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Emit.RegisterSigop

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Once.CCC.Codegen.ChainFreeOk
import Once.CCC.Codegen.AllocExpandChain
import Once.CCC.Codegen.AllocExpandRen

------------------------------------------------------------------------
-- names apart: VLower's names are `wE + k` (the environment's words first)
------------------------------------------------------------------------

nm-ne : ∀ w {a b} → a ≢ b → w + a ≢ w + b
nm-ne w ne eq = ne (Data.Nat.Properties.+-cancelˡ-≡ w _ _ eq)

module L {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; set; sets; gets; stepI; opRun; withI; withO)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step; step-run)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns; module RegEx)
  open FlatMachine {FS} using (tag-test)
  open Lowering U ncty using (consHead)

  ----------------------------------------------------------------------
  -- 1. ★ THE LIST IN THE HEAP: a segment from the word `x` to nil, its
  -- heads `hs`, its cells `is` (D621: nil the null word; D633: the link at
  -- word `cellLink`, the head at `consHead`)
  ----------------------------------------------------------------------

  nilW : W
  nilW = SV-Tag 0

  LSeg : (HeapLocation → Maybe W) → W → List W → List Id → Set
  LSeg rd x []       []       = x ≡ nilW
  LSeg rd x (h ∷ hs) (i ∷ is) = x ≡ cellPtr i × rd (cellLoc i consHead) ≡ just h
                                × Σ W λ n → rd (cellLoc i cellLink) ≡ just n × LSeg rd n hs is
  LSeg rd x []       (_ ∷ _)  = ⊥
  LSeg rd x (_ ∷ _)  []       = ⊥

  -- kept by any heap that agrees everywhere
  lseg-stable : ∀ {rd rd′ : HeapLocation → Maybe W} → (∀ l → rd′ l ≡ rd l) → ∀ {x} hs is → LSeg rd x hs is → LSeg rd′ x hs is
  lseg-stable e []       []       s = s
  lseg-stable e (h ∷ hs) (i ∷ is) (px , hh , n , hn , s) = px , trans (e _) hh , n , trans (e _) hn , lseg-stable e hs is s
  lseg-stable e []       (_ ∷ _)  ()
  lseg-stable e (_ ∷ _)  []       ()

  ----------------------------------------------------------------------
  -- 2. ONE STEP PER INSTRUCTION, its state explicit
  ----------------------------------------------------------------------

  sets1 : ∀ (e : Env) n w → sets e (n ∷ []) (w ∷ []) ≡ set e n w
  sets1 e n w = refl

  gets2 : ∀ (e : Env) {x y u v} → e x ≡ just u → e y ≡ just v → gets e (x ∷ y ∷ []) ≡ just (u ∷ v ∷ [])
  gets2 e {x} {y} ex ey =
    trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e (y ∷ []))) nothing) ex)
          (cong (maybe′ (λ ws → just (_ ∷ ws)) nothing) (trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e [])) nothing) ey) refl))

  -- ★ the add: its answer named, the machine as `opRun` leaves it
  op-step : ∀ frm bl c st s as r ws (e : Env) m → gets e as ≡ just ws → LocState.halted (Mem.loc m) ≡ false
          → RegEx s ws m
          → stepS P (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st) ≡ vstate frm bl c (set e r (rAns s ws)) (proj₂ (opRun s ws 1 m)) st
  op-step frm bl c st s as r ws e m g h X =
    trans (step-run refl h)
      (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st)
        (trans (cong (maybe′ (λ ws′ → let q = opRun s ws′ 1 m in sets e (r ∷ []) (proj₁ q) , proj₂ q) (e , _)) g)
               (cong (λ a → sets e (r ∷ []) a , proj₂ (opRun s ws 1 m)) (RegEx.r-word X))))

  -- a step, then the rest (the states explicit: `stepS` does not invert)
  step+ : ∀ n σ σ′ {τ} → stepS P σ ≡ σ′ → stepsS P n σ′ ≡ τ → stepsS P (suc n) σ ≡ τ
  step+ n σ σ′ e q = trans (cong (stepsS P n) e) q

  -- a move
  mov-step : ∀ frm bl c st d x (e : Env) m {w} → e x ≡ just w → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (vmov d x ⨾ c) e m st) ≡ vstate frm bl c (set e d w) m st
  mov-step frm bl c st d x e m ex h =
    trans (step-run refl h) (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st) (cong (maybe′ (λ w → set e d w , m) (e , _)) ex))

  -- a jump to a block, its parameters bound
  jump-eq : ∀ (σ : VState) l as {b ws} → blockAt (VState.blocks σ) l ≡ just b → gets (VState.env σ) as ≡ just ws
          → jumpS σ l as ≡ record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }
  jump-eq σ l as {b} {ws} eb eg =
    trans (cong (maybe′ (λ b′ → maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ }) _ (gets (VState.env σ) as)) _) eb)
          (cong (maybe′ (λ ws′ → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws′ }) _) eg)

  -- a branch on a word's tag
  brt-step : ∀ frm bl st t l₀ a₀ l₁ a₁ (e : Env) m {w z} → e t ≡ just w → tag-test (just w) ≡ just z → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)
             ≡ (if z then jumpS (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) l₀ a₀ else jumpS (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) l₁ a₁)
  brt-step frm bl st t l₀ a₀ l₁ a₁ e m {w} {z} et tt h =
    trans (step-run refl h)
      (trans (cong (maybe′ (λ x → maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _ (tag-test (just x))) _) et)
             (cong (maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _) tt))
    where σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st

  gets3 : ∀ (e : Env) {x y z u v w} → e x ≡ just u → e y ≡ just v → e z ≡ just w → gets e (x ∷ y ∷ z ∷ []) ≡ just (u ∷ v ∷ w ∷ [])
  gets3 e {x} {y} {z} ex ey ez =
    trans (cong (maybe′ (λ w′ → maybe′ (λ ws → just (w′ ∷ ws)) nothing (gets e (y ∷ z ∷ []))) nothing) ex)
          (cong (maybe′ (λ ws → just (_ ∷ ws)) nothing) (gets2 e ey ez))

  -- the add's operands, in the algebra's order
  argsOf : ∀ {A : Set} → Bool → A → A → List A
  argsOf true  h a = h ∷ a ∷ []
  argsOf false h a = a ∷ h ∷ []

  gets-args : ∀ (e : Env) hf {x y u v} → e x ≡ just u → e y ≡ just v → gets e (argsOf hf x y) ≡ just (argsOf hf u v)
  gets-args e true  ex ey = gets2 e ex ey
  gets-args e false ex ey = gets2 e ey ex

  ----------------------------------------------------------------------
  -- 3. THE MACHINE KEPT: the heap, the allocator, running, the log, the
  -- ending flags (only the registers and the frame's buffer change)
  ----------------------------------------------------------------------

  record Kept (m₀ m : Mem) : Set where
    field
      k-heap : ∀ l → LocState.heapMem (Mem.loc m) l ≡ LocState.heapMem (Mem.loc m₀) l
      k-al   : Mem.alloc m ≡ Mem.alloc m₀
      k-hlt  : LocState.halted (Mem.loc m) ≡ false
      k-log  : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (Mem.loc m₀)
      k-flt  : LocState.faulted (Mem.loc m) ≡ LocState.faulted (Mem.loc m₀)
      k-lft  : LocState.left (Mem.loc m) ≡ LocState.left (Mem.loc m₀)

  kept-trans : ∀ {m₀ m₁ m₂} → Kept m₀ m₁ → Kept m₁ m₂ → Kept m₀ m₂
  kept-trans a b = record
    { k-heap = λ l → trans (Kept.k-heap b l) (Kept.k-heap a l) ; k-al = trans (Kept.k-al b) (Kept.k-al a)
    ; k-hlt = Kept.k-hlt b ; k-log = trans (Kept.k-log b) (Kept.k-log a)
    ; k-flt = trans (Kept.k-flt b) (Kept.k-flt a) ; k-lft = trans (Kept.k-lft b) (Kept.k-lft a) }

  -- a load keeps it (only `Input1`/`Output` change)
  kept-ld : ∀ m x w → LocState.halted (Mem.loc m) ≡ false → Kept m (ldM m x w)
  kept-ld m x w h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- the add keeps it (`RegEx`: its buffer is the frame's, the heap is public)
  kept-op : ∀ {s ws} m → LocState.halted (Mem.loc m) ≡ false → (X : RegEx s ws m) → Kept m (proj₂ (opRun s ws 1 m))
  kept-op m h X = record { k-heap = λ l → RegEx.r-pub X (AtDynamic l) tt ; k-al = RegEx.r-al X ; k-hlt = trans (RegEx.r-hlt X) h
                         ; k-log = RegEx.r-log X ; k-flt = RegEx.r-flt X ; k-lft = RegEx.r-lft X }
    where open import Data.Unit using (tt)

  ----------------------------------------------------------------------
  -- 4. ★ THE CONS BLOCK (`VCode.Compile.Lower.sumFoldFun`'s block 1, D630/D633): a
  -- cell's round, and the loop to the end block
  ----------------------------------------------------------------------

  module Arm (s : Sig) (hFirst : Bool) (wE : ℕ) (IntW : W → Set) (fsF : ℕ)
             (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                 → RegEx s (argsOf hFirst h a) m)
             (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a))) where

    ne : ∀ {a b} → a ≢ b → wE + a ≢ wE + b
    ne = nm-ne wE

    -- the names, as `sumFoldFun` numbers them
    a₁ cl₁ f₁ h₁ n₁ r₁ p₁ a₃ f₃ l₃ : ℕ
    a₁ = wE + 4 ; cl₁ = wE + 5 ; f₁ = wE + 6 ; h₁ = wE + 7 ; n₁ = wE + 8 ; r₁ = wE + 9 ; p₁ = wE + 16
    a₃ = wE + 10 ; f₃ = wE + 11 ; l₃ = wE + 12

    consL endL : ℕ
    consL = 1
    endL  = 2

    consBody : VCode ℕ
    consBody = vld h₁ cl₁ consHead ⨾ vop s (argsOf hFirst h₁ a₁) (r₁ ∷ []) ⨾ vmov p₁ cl₁ ⨾ vld n₁ cl₁ cellLink
               ⨾ brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])

    -- the accumulator after the heads, the add's answer each time
    accOf : W → List W → W
    accOf a []       = a
    accOf a (h ∷ hs) = accOf (rAns s (argsOf hFirst h a)) hs

    lastOf : Id → List Id → Id
    lastOf i []       = i
    lastOf i (j ∷ js) = lastOf j js

    -- five steps a cell
    steps5 : List W → ℕ
    steps5 []       = 5
    steps5 (_ ∷ hs) = 5 + steps5 hs

    -- the code after each of the round's instructions
    c₁ c₂ c₃ : VCode ℕ
    c₁ = vop s (argsOf hFirst h₁ a₁) (r₁ ∷ []) ⨾ vmov p₁ cl₁ ⨾ vld n₁ cl₁ cellLink ⨾ c₄
      where c₄ = brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])
    c₂ = vmov p₁ cl₁ ⨾ vld n₁ cl₁ cellLink ⨾ brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])
    c₃ = vld n₁ cl₁ cellLink ⨾ brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])

    brtC : VCode ℕ
    brtC = brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])


    -- ★ the round's first four steps: the head loaded, the add, the cell kept, the link loaded
    record Round4 (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
                  (e : Env) (m : Mem) (i : Id) (h a f n : W) : Set where
      field
        e₄  : Env
        m₄  : Mem
        run4 : stepsS P 4 (vstate frm bl consBody e m st) ≡ vstate frm bl brtC e₄ m₄ st
        kpt : Kept m m₄
        r-e : e₄ r₁ ≡ just (rAns s (argsOf hFirst h a))
        n-e : e₄ n₁ ≡ just n
        f-e : e₄ f₁ ≡ just f
        p-e : e₄ p₁ ≡ just (cellPtr i)

    round4 : ∀ frm bl st (e : Env) m {i h a f n} → IntW a → IntW h
           → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i) → e f₁ ≡ just f
           → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just h → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just n
           → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
           → Round4 frm bl st e m i h a f n
    round4 frm bl st e m {i} {h} {a} {f} {n} ia ih ea ecl ef hh hn hm al = record
      { e₄ = e₄ ; m₄ = m₄
      ; run4 = step+ 3 (vstate frm bl consBody e m st) (vstate frm bl c₁ e₁ m₁ st) (ld-step frm bl c₁ st h₁ cl₁ consHead i e m ecl hh hm)
                 (step+ 2 (vstate frm bl c₁ e₁ m₁ st) (vstate frm bl c₂ e₂ m₂ st) (op-step frm bl c₂ st s (argsOf hFirst h₁ a₁) r₁ ws e₁ m₁ g hm X)
                   (step+ 1 (vstate frm bl c₂ e₂ m₂ st) (vstate frm bl c₃ e₃ m₂ st) (mov-step frm bl c₃ st p₁ cl₁ e₂ m₂ cl-e₂ (Kept.k-hlt K₂))
                     (step+ 0 (vstate frm bl c₃ e₃ m₂ st) (vstate frm bl brtC e₄ m₄ st)
                        (ld-step frm bl brtC st n₁ cl₁ cellLink i e₃ m₂ cl-e₃ (trans (Kept.k-heap K₂ _) hn) (Kept.k-hlt K₂)) refl)))
      ; kpt = K₄
      ; r-e = trans (set-miss e₃ n₁ n r₁ (ne (λ ()))) (trans (set-miss e₂ p₁ (cellPtr i) r₁ (ne (λ ()))) (set-hit e₁ r₁ a′))
      ; n-e = set-hit e₃ n₁ n
      ; f-e = trans (set-miss e₃ n₁ n f₁ (ne (λ ()))) (trans (set-miss e₂ p₁ (cellPtr i) f₁ (ne (λ ())))
                (trans (set-miss e₁ r₁ a′ f₁ (ne (λ ()))) (trans (set-miss e h₁ h f₁ (ne (λ ()))) ef)))
      ; p-e = trans (set-miss e₃ n₁ n p₁ (ne (λ ()))) (set-hit e₂ p₁ (cellPtr i))
      }
      where
        ws = argsOf hFirst h a
        e₁ = set e h₁ h
        m₁ = ldM m (cellPtr i) h
        a′ = rAns s ws
        X  = rx h a m₁ ih ia hm al
        g : gets e₁ (argsOf hFirst h₁ a₁) ≡ just ws
        g = gets-args e₁ hFirst (set-hit e h₁ h) (trans (set-miss e h₁ h a₁ (ne (λ ()))) ea)
        e₂ = set e₁ r₁ a′
        m₂ = proj₂ (opRun s ws 1 m₁)
        K₂ : Kept m m₂
        K₂ = kept-trans (kept-ld m (cellPtr i) h hm) (kept-op m₁ hm X)
        e₃ = set e₂ p₁ (cellPtr i)
        e₄ = set e₃ n₁ n
        m₄ = ldM m₂ (cellPtr i) n
        K₄ : Kept m m₄
        K₄ = kept-trans K₂ (kept-ld m₂ (cellPtr i) n (Kept.k-hlt K₂))
        cl-e₂ : e₂ cl₁ ≡ just (cellPtr i)
        cl-e₂ = trans (set-miss e₁ r₁ a′ cl₁ (ne (λ ()))) (trans (set-miss e h₁ h cl₁ (ne (λ ()))) ecl)
        cl-e₃ : e₃ cl₁ ≡ just (cellPtr i)
        cl-e₃ = trans (set-miss e₂ p₁ (cellPtr i) cl₁ (ne (λ ()))) cl-e₂

    steps-+ : ∀ n k σ → stepsS P (n + k) σ ≡ stepsS P k (stepsS P n σ)
    steps-+ zero    k σ = refl
    steps-+ (suc n) k σ = steps-+ n k (stepS P σ)

    module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (eb : VCode ℕ)
                (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ f₁ ∷ []) consBody))
                (be : blockAt bl endL ≡ just (vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) eb)) where

      Out : Env → Mem → (hs : List W) → (is : List Id) → Id → W → W → W → Set
      Out e m hs is i h a f = Σ Env λ e′ → Σ Mem λ m′ → stepsS P (steps5 hs) (vstate frm bl consBody e m st) ≡ vstate frm bl eb e′ m′ st
                              × e′ a₃ ≡ just (accOf a (h ∷ hs)) × e′ f₃ ≡ just f × e′ l₃ ≡ just (cellPtr (lastOf i is)) × Kept m m′

      -- ★ THE LOOP: from a cell of the segment to the end block, the accumulator the heads' sum
      loop : ∀ hs is {i h a f} (e : Env) m → IntW a → IntW h → Data.List.Relation.Unary.All.All IntW hs
           → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i) → e f₁ ≡ just f
           → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is)
           → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
           → Out e m hs is i h a f
      -- the link is nil: the end block, the accumulator, the first cell, this the last
      loop [] [] {i} {h} {a} {f} e m ia ih [] ea ecl ef (_ , hh , n , hn , refl) hm al =
        e₅ , Round4.m₄ R
        , trans (steps-+ 4 1 (vstate frm bl consBody e m st))
            (trans (cong (stepsS P 1) (Round4.run4 R))
              (trans (brt-step frm bl st n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ []) e₄ (Round4.m₄ R) (Round4.n-e R) refl (Kept.k-hlt (Round4.kpt R)))
                     (jump-eq σ₄ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) be (gets3 e₄ {r₁} {f₁} {p₁} (Round4.r-e R) (Round4.f-e R) (Round4.p-e R)))))
        , trans (set-miss (set (set e₄ a₃ a′) f₃ f) l₃ (cellPtr i) a₃ (ne (λ ())))
            (trans (set-miss (set e₄ a₃ a′) f₃ f a₃ (ne (λ ()))) (set-hit e₄ a₃ a′))
        , trans (set-miss (set (set e₄ a₃ a′) f₃ f) l₃ (cellPtr i) f₃ (ne (λ ()))) (set-hit (set e₄ a₃ a′) f₃ f)
        , set-hit (set (set e₄ a₃ a′) f₃ f) l₃ (cellPtr i)
        , Round4.kpt R
        where
          R  = round4 frm bl st e m {i} {h} {a} {f} {n} ia ih ea ecl ef hh hn hm al
          e₄ = Round4.e₄ R
          a′ = rAns s (argsOf hFirst h a)
          σ₄ = vstate frm bl brtC e₄ (Round4.m₄ R) st
          e₅ = sets e₄ (a₃ ∷ f₃ ∷ l₃ ∷ []) (a′ ∷ f ∷ cellPtr i ∷ [])
      -- the next cell: the round again, from it
      loop (h′ ∷ hs′) (i′ ∷ is′) {i} {h} {a} {f} e m ia ih (ih′ ∷ ihs′) ea ecl ef (_ , hh , n , hn , (refl , rest′)) hm al =
        proj₁ Q , proj₁ (proj₂ Q)
        , trans (steps-+ 4 (suc (steps5 hs′)) (vstate frm bl consBody e m st))
            (trans (cong (stepsS P (suc (steps5 hs′))) (Round4.run4 R))
              (step+ (steps5 hs′) σ₄ σ₅
                (trans (brt-step frm bl st n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ []) e₄ m₄ (Round4.n-e R) refl (Kept.k-hlt K₄))
                       (jump-eq σ₄ consL (r₁ ∷ n₁ ∷ f₁ ∷ []) bc (gets3 e₄ {r₁} {n₁} {f₁} (Round4.r-e R) (Round4.n-e R) (Round4.f-e R))))
                (proj₁ (proj₂ (proj₂ Q)))))
        , proj₁ (proj₂ (proj₂ (proj₂ Q))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ Q))))
        , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Q)))))
        , kept-trans K₄ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Q))))))
        where
          R  = round4 frm bl st e m {i} {h} {a} {f} {n} ia ih ea ecl ef hh hn hm al
          e₄ = Round4.e₄ R
          m₄ = Round4.m₄ R
          K₄ = Round4.kpt R
          a′ = rAns s (argsOf hFirst h a)
          σ₄ = vstate frm bl brtC e₄ m₄ st
          e₅ = sets e₄ (a₁ ∷ cl₁ ∷ f₁ ∷ []) (a′ ∷ cellPtr i′ ∷ f ∷ [])
          σ₅ = vstate frm bl consBody e₅ m₄ st
          Q : Out e₅ m₄ hs′ is′ i′ h′ a′ f
          Q = loop hs′ is′ {i′} {h′} {a′} {f} e₅ m₄ (rint h a ih ia) ih′ ihs′
                (trans (set-miss (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f a₁ (ne (λ ())))
                   (trans (set-miss (set e₄ a₁ a′) cl₁ (cellPtr i′) a₁ (ne (λ ()))) (set-hit e₄ a₁ a′)))
                (trans (set-miss (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f cl₁ (ne (λ ()))) (set-hit (set e₄ a₁ a′) cl₁ (cellPtr i′)))
                (set-hit (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f)
                (lseg-stable (Kept.k-heap K₄) (h′ ∷ hs′) (i′ ∷ is′) (refl , rest′))
                (Kept.k-hlt K₄) (trans (cong AllocState.frame-slots (Kept.k-al K₄)) al)

  ----------------------------------------------------------------------
  -- 5. ★ THE CHAIN FREE OF THE SEGMENT (`vfreec`, D633): its blocks freed
  -- one by one (`ChainFreeOk.walk-ok`), a cell's link its next's base
  ----------------------------------------------------------------------

  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; walk-ok; uniq-bound; base-t)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-last)
  open Once.CCC.Codegen.AllocExpandRen {FS} using (blk)

  serials : List Id → List ℕ
  serials []       = []
  serials (i ∷ is) = serial i ∷ serials is

  lastI : Id → List Id → Id
  lastI i []       = i
  lastI i (j ∷ js) = lastI j js

  -- the segment's links are the chain's
  lseg-lnk : ∀ {rd} i h hs is → LSeg rd (cellPtr i) (h ∷ hs) (i ∷ is) → Lnk rd (serial i) (serials is) (serial (lastI i is))
  lseg-lnk i h []         []         (_ , _ , _ , _ , _)               = refl
  lseg-lnk i h (h′ ∷ hs)  (i′ ∷ is)  (_ , _ , n , hn , (refl , rest)) = hn , lseg-lnk i′ h′ hs is (refl , rest)

  -- ★ the chain free's step
  freec-step : ∀ frm bl c st f l k (e : Env) m {x y} → e f ≡ just x → e l ≡ just y → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (vfreec f l k ⨾ c) e m st) ≡ vstate frm bl c e (run (instr-free-chain k) (withI y (withO x m))) st
  freec-step frm bl c st f l k e m {x} {y} ef el h =
    trans (step-run refl h)
      (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st)
        (trans (cong (maybe′ (λ x′ → maybe′ (λ y′ → e , run (instr-free-chain k) (withI y′ (withO x′ m))) (e , _) (e l)) (e , _)) ef)
               (cong (maybe′ (λ y′ → e , run (instr-free-chain k) (withI y′ (withO x m))) (e , _)) el)))

  -- ★ the chain free run on the machine: the segment's blocks freed, no fault
  chain-run : ∀ k (m : Mem) b bs t → Lnk (LocState.heapMem (Mem.loc m)) b bs t
            → All (λ x → (AllocState.block-size (Mem.alloc m) x ≡ k) × (AllocState.freed (Mem.alloc m) x ≡ false)) (b ∷ bs) → 0 Data.Nat.< k
            → Unique (b ∷ bs) → All (λ x → x Data.Nat.< AllocState.next-heap-ref (Mem.alloc m)) (b ∷ bs)
            → run (instr-free-chain k) (withI (blk t) (withO (blk b) m))
              ≡ mem (proj₁ (freeAll (b ∷ bs) (Mem.loc (withI (blk t) (withO (blk b) m))) (Mem.alloc m)))
                    (proj₂ (freeAll (b ∷ bs) (Mem.loc (withI (blk t) (withO (blk b) m))) (Mem.alloc m)))
  chain-run k (mem s al) b bs t lk lv pos u lt =
    trans (cong (λ g → if g then mem (proj₁ C) (proj₂ C) else _) gate)
          (cong (λ r → mem (proj₁ r) (proj₂ r)) (walk-ok k (AllocState.next-heap-ref al) b bs t s′ al lk lv pos u (uniq-bound _ (b ∷ bs) u lt)))
    where
      s′ = Mem.loc (withI (blk t) (withO (blk b) (mem s al)))
      C = AbstractExec.chainFree {FS} k (AllocState.next-heap-ref al) (blk b) (blk t) s′ al
      lvt = Data.List.Relation.Unary.All.lookup lv (lnk-last (LocState.heapMem s) b bs t lk)
      gate : FlatMachine.gate-ok {FS} (instr-free-chain k) s′ al ≡ true
      gate = cong₂ Data.Bool._∧_ (base-t k b al (proj₁ (Data.List.Relation.Unary.All.head lv)) (proj₂ (Data.List.Relation.Unary.All.head lv)) pos)
                                 (cong (Data.Bool._∧ true) (base-t k t al (proj₁ lvt) (proj₂ lvt) pos))

  ----------------------------------------------------------------------
  -- 6. ★ THE END BLOCK (`vfreec f₃ l₃ wC ⨾ jmp nilL [a₃]`): the segment's
  -- cells freed, the accumulator carried to the nil block
  ----------------------------------------------------------------------

  -- the cells the chain free may free: live, of the size, distinct, below the counter
  record Cells (k : ℕ) (al : AllocState {FS}) (is : List Id) : Set where
    field
      c-live : All (λ x → (AllocState.block-size al x ≡ k) × (AllocState.freed al x ≡ false)) (serials is)
      c-pos  : 0 Data.Nat.< k
      c-uniq : Unique (serials is)
      c-below : All (λ x → x Data.Nat.< AllocState.next-heap-ref al) (serials is)

  -- what the frees leave: the cells' words gone, every other word kept, the cells marked, the rest as it was
  record Freed (m₀ m : Mem) (is : List Id) : Set where
    field
      f-miss : ∀ hl → All (λ b → ¬ Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ≡ b) (serials is)
             → LocState.heapMem (Mem.loc m) hl ≡ LocState.heapMem (Mem.loc m₀) hl
      f-hit  : ∀ hl → Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ∈ serials is → LocState.heapMem (Mem.loc m) hl ≡ nothing
      f-M    : ℕ → Bool
      f-al   : Mem.alloc m ≡ record (Mem.alloc m₀) { freed = f-M }
      -- (D687) a block not among the cells keeps its mark: what the caller's other cells need
      f-M-miss : ∀ x → All (λ b → ¬ x ≡ b) (serials is) → f-M x ≡ AllocState.freed (Mem.alloc m₀) x
      f-hlt  : LocState.halted (Mem.loc m) ≡ false
      f-log  : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (Mem.loc m₀)

  jmp-step : ∀ frm bl st l as (e : Env) m {b ws} → blockAt bl l ≡ just b → gets e as ≡ just ws → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (jmp l as) e m st) ≡ vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st
  jmp-step frm bl st l as e m eb eg h = trans (step-run refl h) (jump-eq (vstate frm bl (jmp l as) e m st) l as eb eg)

  -- ★ the end block: two steps, to the nil block with the accumulator
  module End (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
             (wC a₃ f₃ l₃ a₂ nilL : ℕ) (nb : VCode ℕ) (bn : blockAt bl nilL ≡ just (vblock (a₂ ∷ []) nb)) where

    endRun : ∀ (e : Env) m {acc} i hs is h → e a₃ ≡ just acc → e f₃ ≡ just (cellPtr i) → e l₃ ≡ just (cellPtr (lastI i is))
           → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is) → Cells wC (Mem.alloc m) (i ∷ is)
           → LocState.halted (Mem.loc m) ≡ false
           → Σ Mem λ m′ → stepsS P 2 (vstate frm bl (vfreec f₃ l₃ wC ⨾ jmp nilL (a₃ ∷ [])) e m st) ≡ vstate frm bl nb (set e a₂ acc) m′ st
               × Freed m m′ (i ∷ is)
    endRun e m {acc} i hs is h ea ef el sg C hm =
      m₁
      , step+ 1 (vstate frm bl (vfreec f₃ l₃ wC ⨾ jmp nilL (a₃ ∷ [])) e m st) (vstate frm bl (jmp nilL (a₃ ∷ [])) e m₁ st)
          (trans (freec-step frm bl (jmp nilL (a₃ ∷ [])) st f₃ l₃ wC e m ef el hm) (cong (λ q → vstate frm bl (jmp nilL (a₃ ∷ [])) e q st) cr))
          (step+ 0 (vstate frm bl (jmp nilL (a₃ ∷ [])) e m₁ st) (vstate frm bl nb (set e a₂ acc) m₁ st)
             (jmp-step frm bl st nilL (a₃ ∷ []) e m₁ bn (trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e [])) nothing) ea) refl) h₁)
             refl)
      , record { f-miss = λ hl nes → trans (cong (λ L → LocState.heapMem L hl) (proj₂ HL)) (trans (sym (cong (λ L → LocState.heapMem L hl) (proj₂ HL))) (freeAll-miss′ hl nes))
               ; f-hit = λ hl m′ → freeAll-hit′ hl m′
               ; f-M = proj₁ AL ; f-al = proj₂ AL
               ; f-M-miss = λ x nes → trans (sym (cong (λ a → AllocState.freed a x) (proj₂ AL))) (freeAll-mark-miss (b ∷ serials is) s′ (Mem.alloc m) x nes)
               ; f-hlt = trans (cong LocState.halted (proj₂ HL)) hm
               ; f-log = cong LocState.ev-log (proj₂ HL) }
      where
        open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll-loc; freeAll-al; freeAll-miss; freeAll-hit; freeAll-mark-miss)
        b = serial i
        t = serial (lastI i is)
        s′ = Mem.loc (withI (blk t) (withO (blk b) m))
        FA = freeAll (b ∷ serials is) s′ (Mem.alloc m)
        m₁ = mem (proj₁ FA) (proj₂ FA)
        cr : run (instr-free-chain wC) (withI (cellPtr (lastI i is)) (withO (cellPtr i) m)) ≡ m₁
        cr = chain-run wC m b (serials is) t (lseg-lnk i h hs is sg) (Cells.c-live C) (Cells.c-pos C) (Cells.c-uniq C) (Cells.c-below C)
        HL = freeAll-loc (b ∷ serials is) s′ (Mem.alloc m)
        AL = freeAll-al (b ∷ serials is) s′ (Mem.alloc m)
        h₁ : LocState.halted (Mem.loc m₁) ≡ false
        h₁ = trans (cong LocState.halted (proj₂ HL)) hm
        freeAll-miss′ : ∀ hl → All (λ x → ¬ Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ≡ x) (b ∷ serials is)
                      → LocState.heapMem (proj₁ FA) hl ≡ LocState.heapMem (Mem.loc m) hl
        freeAll-miss′ hl nes = freeAll-miss (b ∷ serials is) s′ (Mem.alloc m) hl nes
        freeAll-hit′ : ∀ hl → Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ∈ b ∷ serials is → LocState.heapMem (proj₁ FA) hl ≡ nothing
        freeAll-hit′ hl mm = freeAll-hit (b ∷ serials is) s′ (Mem.alloc m) hl mm

  kept-refl : ∀ m → LocState.halted (Mem.loc m) ≡ false → Kept m m
  kept-refl m h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- nothing freed: kept
  freed-nil : ∀ {m₀ m₁} → Kept m₀ m₁ → Freed m₀ m₁ []
  freed-nil {m₀} K = record { f-miss = λ hl _ → Kept.k-heap K hl ; f-hit = λ hl () ; f-M = AllocState.freed (Mem.alloc m₀)
                            ; f-al = Kept.k-al K ; f-M-miss = λ _ _ → refl ; f-hlt = Kept.k-hlt K ; f-log = Kept.k-log K }

  -- kept, then freed
  kept-freed : ∀ {m₀ m₁ m₂ is} → Kept m₀ m₁ → Freed m₁ m₂ is → Freed m₀ m₂ is
  kept-freed K F = record { f-miss = λ hl nes → trans (Freed.f-miss F hl nes) (Kept.k-heap K hl) ; f-hit = Freed.f-hit F
                          ; f-M = Freed.f-M F ; f-al = trans (Freed.f-al F) (cong (λ a → record a { freed = Freed.f-M F }) (Kept.k-al K))
                          ; f-M-miss = λ x nes → trans (Freed.f-M-miss F x nes) (cong (λ a → AllocState.freed a x) (Kept.k-al K))
                          ; f-hlt = Freed.f-hlt F ; f-log = trans (Freed.f-log F) (Kept.k-log K) }

  cells-eq : ∀ {k al al′ is} → al′ ≡ al → Cells k al is → Cells k al′ is
  cells-eq refl C = C
