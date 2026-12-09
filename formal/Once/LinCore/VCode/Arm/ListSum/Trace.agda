-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.Trace (was `VSumTr`, T4b) — plan 0.159 R4 (D744): ★ THE SUM ARM'S RESIDUE
-- TRACE, by the arm's own induction.
--
-- The arm (`VCode.Compile.Lower.sumFoldFun`) owes the emission two things along its run
-- (`VCode.Trace.Residue`): at the cons block's head load, fused into the add, the cell's
-- head word is there (`LoadOK`); at each add (the cons block's and the nil
-- block's), its answer is not in memory and its operands decode (`ResOp`,
-- from the add's `RegEx`). Everything else is plain. The traces here
-- follow `VCode.Arm.ListSum.Loop.Arm.Loop.loop` and `VCode.Arm.ListSum.Body.Body.Go.toNil` step by
-- step, over the same hypotheses; their counts are those lemmas' own.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just)
import Data.Maybe.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (heap-loc)

module Once.LinCore.VCode.Arm.ListSum.Trace
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig; sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vmov; jmp; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
open import Once.LinCore.VCode.Arm.ListSum.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.ListSum.Body fmt ans bw using (module B)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Emit.Stop
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.SigOp.Info using (SigOpSem; mk-info')

-- ★ the recognised add's answer is an `Int`: not in memory
add-nim : ∀ (s : Sig) → isAdd s ≡ true → in-memory? (Sig.sB s) ≡ false
add-nim (sig (mk-info' n e bA cB)) h = go e (isAdd-inv e h)
  where
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → in-memory? B ≡ false
    go _ add-01 = refl
    go _ add-10 = refl

module T {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets; opRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns; module RegEx)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ldOut; heapOf)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; ResOp; RegInV; AnsExV; regShape; LoadOK; tr-0; tr-step; tr-1; tr-+; tr-straight)
  open Lowering U ncty using (consHead)
  open L {FS} U ncty wordOf ldConst fr P
  open B {FS} U ncty wordOf ldConst fr P

  ----------------------------------------------------------------------
  -- ★ COMBINATORS over the step equations the arm's lemmas give
  ----------------------------------------------------------------------

  -- a step, then a trace from where it lands
  -- (the states explicit: inferred from `stepS P ?σ`, a concrete code's step would unfold)
  tr-at : ∀ {N} σ σ′ → stepS P σ ≡ σ′ → VResR σ → Tr N σ′ → Tr (suc N) σ
  tr-at {N} σ σ′ e r t = tr-step {N} {σ} r (subst (Tr N) (sym e) t)

  -- `K` steps' trace, then a trace from where they land
  tr-then : ∀ K {N} σ σ′ → stepsS P K σ ≡ σ′ → Tr K σ → Tr N σ′ → Tr (K + N) σ
  tr-then K {N} σ σ′ e t₁ t₂ = tr-+ {K} {N} {σ} t₁ (subst (Tr N) (sym e) t₂)

  ----------------------------------------------------------------------
  -- ★ THE TWO RESIDUES
  ----------------------------------------------------------------------

  -- a cell's word read: the load fused into the add reads it
  load-ok : ∀ (e : Env) m p i j {w} → e p ≡ just (cellPtr i) → LocState.heapMem (Mem.loc m) (cellLoc i j) ≡ just w → LoadOK e m p j
  load-ok e m p i j {w} ep hw {x} ex =
    w , subst (λ y → ldOut j (heapOf y) (Mem.loc m) ≡ just w) (Data.Maybe.Properties.just-injective (trans (sym ep) ex))
              (trans (cong (λ o → LocState.heapMem (Mem.loc m) (heap-loc _ o)) (Data.Nat.Properties.+-identityʳ j)) hw)

  private
    f≢t : false ≡ true → Data.Empty.⊥
    f≢t ()

  -- the add: its answer not in memory, its operands decode (the add's `RegEx`)
  op-res : ∀ s as (e : Env) m {ws} → in-memory? (Sig.sB s) ≡ false → gets e as ≡ just ws → RegEx s ws m
         → ∀ {ws′} → gets e as ≡ just ws′ → AnsExV s ws′ m × (regShape s ≡ true → RegInV s ws′)
  op-res s as e m {ws} nim g X {ws′} g′ =
    (λ t → ⊥-elim (f≢t (trans (sym nim) t)))
    , λ _ → subst (RegInV s) (Data.Maybe.Properties.just-injective (trans (sym g) g′)) (RegEx.r-dec X)

  ----------------------------------------------------------------------
  -- ★ THE CONS BLOCK'S ROUND AND THE LOOP
  ----------------------------------------------------------------------

  module ArmT (s : Sig) (hFirst : Bool) (wE : ℕ) (IntW : W → Set) (fsF : ℕ)
              (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                  → RegEx s (argsOf hFirst h a) m)
              (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
              (nim : in-memory? (Sig.sB s) ≡ false) where
    open Arm s hFirst wE IntW fsF rx rint

    -- the round's four steps: the fused load (its cell's head there), the add, the move, the link's load
    round-tr : ∀ frm bl st (e : Env) m {i h a} → IntW a → IntW h
             → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i)
             → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just h
             → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
             → Tr 4 (vstate frm bl consBody e m st)
    round-tr frm bl st e m {i} {h} {a} ia ih ea ecl hh hm al =
      tr-at (vstate frm bl consBody e m st) (vstate frm bl c₁ e₁ m₁ st) (ld-step frm bl c₁ st h₁ cl₁ consHead i e m ecl hh hm) (λ _ {_} ex → load-ok e m cl₁ i consHead ecl hh ex)
        (tr-at (vstate frm bl c₁ e₁ m₁ st) (vstate frm bl c₂ e₂ m₂ st) (op-step frm bl c₂ st s (argsOf hFirst h₁ a₁) r₁ ws e₁ m₁ g hm X) (λ _ {_} g′ → op-res s (argsOf hFirst h₁ a₁) e₁ m₁ nim g X g′)
          (tr-straight (vmov p₁ cl₁ ∷ vld n₁ cl₁ cellLink ∷ []) brtC (vstate frm bl c₂ e₂ m₂ st) refl (tt , tt , tt)))
      where
        ws = argsOf hFirst h a
        e₁ = set e h₁ h
        m₁ = ldM m (cellPtr i) h
        X  = rx h a m₁ ih ia hm al
        g : gets e₁ (argsOf hFirst h₁ a₁) ≡ just ws
        g = gets-args e₁ hFirst (set-hit e h₁ h) (trans (set-miss e h₁ h a₁ (ne (λ ()))) ea)
        e₂ = set e₁ r₁ (rAns s ws)
        m₂ = proj₂ (opRun s ws 1 m₁)

    module LoopT (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (eb : VCode ℕ)
                 (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ f₁ ∷ []) consBody))
                 (be : blockAt bl endL ≡ just (vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) eb)) where
      open Loop frm bl st eb bc be

      -- ★ THE LOOP'S TRACE: a round, the branch, the next round (its count `loop`'s, `steps5`)
      loop-tr : ∀ hs is {i h a f} (e : Env) m → IntW a → IntW h → All IntW hs
              → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i) → e f₁ ≡ just f
              → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is)
              → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
              → Tr (steps5 hs) (vstate frm bl consBody e m st)
      loop-tr [] [] {i} {h} {a} {f} e m ia ih [] ea ecl ef (_ , hh , n , hn , refl) hm al =
        tr-then 4 (vstate frm bl consBody e m st) (vstate frm bl brtC (Round4.e₄ R) (Round4.m₄ R) st)
          (Round4.run4 R) (round-tr frm bl st e m {i} {h} {a} ia ih ea ecl hh hm al) (tr-1 (λ _ → tt))
        where
          R = round4 frm bl st e m {i} {h} {a} {f} {n} ia ih ea ecl ef hh hn hm al
      loop-tr (h′ ∷ hs′) (i′ ∷ is′) {i} {h} {a} {f} e m ia ih (ih′ ∷ ihs′) ea ecl ef (_ , hh , n , hn , (refl , rest′)) hm al =
        tr-then 4 (vstate frm bl consBody e m st) σ₄ (Round4.run4 R) (round-tr frm bl st e m {i} {h} {a} ia ih ea ecl hh hm al)
          (tr-at σ₄ (vstate frm bl consBody e₅ m₄ st) (trans (brt-step frm bl st n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ []) e₄ m₄ (Round4.n-e R) refl (Kept.k-hlt K₄))
                        (jump-eq σ₄ consL (r₁ ∷ n₁ ∷ f₁ ∷ []) bc (gets3 e₄ {r₁} {n₁} {f₁} (Round4.r-e R) (Round4.n-e R) (Round4.f-e R))))
                 (λ _ → tt)
                 (loop-tr hs′ is′ {i′} {h′} {a′} {f} e₅ m₄ (rint h a ih ia) ih′ ihs′
                    (trans (set-miss (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f a₁ (ne (λ ())))
                       (trans (set-miss (set e₄ a₁ a′) cl₁ (cellPtr i′) a₁ (ne (λ ()))) (set-hit e₄ a₁ a′)))
                    (trans (set-miss (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f cl₁ (ne (λ ()))) (set-hit (set e₄ a₁ a′) cl₁ (cellPtr i′)))
                    (set-hit (set (set e₄ a₁ a′) cl₁ (cellPtr i′)) f₁ f)
                    (lseg-stable (Kept.k-heap K₄) (h′ ∷ hs′) (i′ ∷ is′) (refl , rest′))
                    (Kept.k-hlt K₄) (trans (cong AllocState.frame-slots (Kept.k-al K₄)) al)))
        where
          R  = round4 frm bl st e m {i} {h} {a} {f} {n} ia ih ea ecl ef hh hn hm al
          e₄ = Round4.e₄ R
          m₄ = Round4.m₄ R
          K₄ = Round4.kpt R
          a′ = rAns s (argsOf hFirst h a)
          σ₄ = vstate frm bl brtC e₄ m₄ st
          e₅ = sets e₄ (a₁ ∷ cl₁ ∷ f₁ ∷ []) (a′ ∷ cellPtr i′ ∷ f ∷ [])

  ----------------------------------------------------------------------
  -- ★ FROM THE HEAD TO THE NIL BLOCK: `toNil`'s trace
  ----------------------------------------------------------------------

  module BodyT (s : Sig) (hFirst : Bool) (wE : ℕ) (IntW : W → Set) (fsF : ℕ)
               (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                   → RegEx s (argsOf hFirst h a) m)
               (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
               (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (wC : ℕ) (nb : VCode ℕ)
               (nim : in-memory? (Sig.sB s) ≡ false) where
    open Body s hFirst wE IntW fsF rx rint frm bl st wC nb
    open Arm s hFirst wE IntW fsF rx rint
    open ArmT s hFirst wE IntW fsF rx rint nim

    module GoT (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ f₁ ∷ []) consBody))
               (be : blockAt bl endL ≡ just (vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) endBody))
               (bn : blockAt bl nilL ≡ just (vblock (a₂ ∷ []) nb)) where
      open Go bc be bn
      open Loop frm bl st endBody bc be
      open LoopT frm bl st endBody bc be

      -- ★ the head's branch, then the loop and the end block (the chain free, the jump), or the nil
      toNil-tr : ∀ hs is (e : Env) m {x z} (ez : e a₀ ≡ just z) (ex : e cl₀ ≡ just x) (iz : IntW z) (ihs : All IntW hs)
               (sg : LSeg (LocState.heapMem (Mem.loc m)) x hs is) (C : Cells wC (Mem.alloc m) is)
               (hm : LocState.halted (Mem.loc m) ≡ false) (al : AllocState.frame-slots (Mem.alloc m) ≡ fsF)
               → Tr (proj₁ (toNil hs is e m ez ex iz ihs sg C hm al)) (vstate frm bl headBody e m st)
      toNil-tr [] [] e m {x} {z} ez ex iz [] refl C hm al = tr-1 (λ _ → tt)
      toNil-tr (h ∷ hs) (i ∷ is) e m {x} {z} ez ex iz (ih ∷ ihs) sg@(refl , _) C hm al =
        tr-at (vstate frm bl headBody e m st) (vstate frm bl consBody e₁ m st) (trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []) e m ex refl hm)
                     (jump-eq (vstate frm bl headBody e m st) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []) bc (gets3 e {a₀} {cl₀} {cl₀} ez ex ex)))
              (λ _ → tt)
              (tr-then (steps5 hs) (vstate frm bl consBody e₁ m st) (vstate frm bl endBody eL mL st) (proj₁ (proj₂ (proj₂ LO))) (loop-tr hs is {i} {h} {z} {cellPtr i} e₁ m iz ih ihs ea ecl ef sg hm al)
                 (tr-at (vstate frm bl endBody eL mL st) _ (freec-step frm bl (jmp nilL (a₃ ∷ [])) st f₃ l₃ wC eL mL
                           (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LO))))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LO))))))
                           (Kept.k-hlt (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LO))))))))
                        (λ _ → tt) (tr-1 (λ _ → tt))))
        where
          e₁ = sets e (a₁ ∷ cl₁ ∷ f₁ ∷ []) (z ∷ cellPtr i ∷ cellPtr i ∷ [])
          ea = trans (set-miss (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i) a₁ (ne (λ ())))
                     (trans (set-miss (set e a₁ z) cl₁ (cellPtr i) a₁ (ne (λ ()))) (set-hit e a₁ z))
          ecl = trans (set-miss (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i) cl₁ (ne (λ ()))) (set-hit (set e a₁ z) cl₁ (cellPtr i))
          ef = set-hit (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i)
          LO : Out e₁ m hs is i h z (cellPtr i)
          LO = loop hs is {i} {h} {z} {cellPtr i} e₁ m iz ih ihs ea ecl ef sg hm al
          eL = proj₁ LO
          mL = proj₁ (proj₂ LO)
