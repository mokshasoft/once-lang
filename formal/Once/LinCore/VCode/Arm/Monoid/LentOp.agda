-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.LentOp — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §5,
-- bench/cata/hand/monoid-target.md §2a): ★ THE BORROWED OP FORM'S LOOP, on the VCode machine: the read-only
-- forward loop over a list segment (D632's shape, `Arm.Monoid.Loop.LSeg`), no frees, no exit. (D798) The segment
-- states the heads only where the operand reads them (`Loop.LSegG`): a list's for any operand, a counter's for a
-- literal.
--
-- `VCode.Compile.Lower.LentOpCode`'s blocks: the head tests the list's word (nil to the nil block with the
-- unit, a cell to the cons block); the cons block makes the operand (`genRound`: the head's load, or the
-- literal in its name), runs the op, loads the link and branches on it (nil: the nil block with the
-- accumulator; a cell: the cons block again). The owned loop's round (`Loop.Arm.round`) less the cell kept for
-- the end's free: no `vmov`, no first cell carried, no end block. Every heap word, the allocator, the log are
-- kept (`Loop.Kept`), so the call frees nothing. The op's facts (`rx`, `rint`) and the operand's
-- (`GenIn`, `gen-make`) are the owned loop's. With the residue traces (`Arm.Monoid.Trace`'s combinators): the
-- head's load fused into the op reads the cell's word, the op's answer is not in memory and its operands
-- decode; the rest is plain.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.LentOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vop; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace

module LO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets; vopRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; tr-straight)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-at; tr-then; op-res; gen-tr)
  open Lowering U ncty using (consHead; genNm; genRound)
  open L {FS} U ncty wordOf ldConst fr P

  -- one name's word
  gets1 : ∀ (e : Env) {x w} → e x ≡ just w → gets e (x ∷ []) ≡ just (w ∷ [])
  gets1 e ex = trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e [])) nothing) ex) refl

  module LArm (s : Sig) (hFirst : Bool) (wE : ℕ) (g : Gen) (kW : W) (IntW : W → Set) (fsF : ℕ)
              (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                  → RegEx s (argsOf hFirst h a) m)
              (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a))) where
    open Arm s hFirst wE g kW IntW fsF rx rint using (ne; gen; accOf; gset; steps-then)

    -- the names, as `LentOpCode` numbers them
    a₀ cl₀ a₁ cl₁ h₁ n₁ r₁ a₂ : ℕ
    a₀ = wE + 2 ; cl₀ = wE + 3 ; a₁ = wE + 4 ; cl₁ = wE + 5 ; h₁ = genNm wE g ; n₁ = wE + 8 ; r₁ = wE + 9 ; a₂ = wE + 13

    consL nilL : ℕ
    consL = 1
    nilL  = 2

    -- the head's test, and the cons block's code after each of the round's instructions
    headBody brtC c₃ c₁ consBody : VCode ℕ
    headBody = brt cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ [])
    brtC = brt n₁ nilL (r₁ ∷ []) consL (r₁ ∷ n₁ ∷ [])
    c₃ = vld n₁ cl₁ cellLink ⨾ brtC
    c₁ = vop s (argsOf hFirst h₁ a₁) (r₁ ∷ []) ⨾ c₃
    consBody = genRound wE g c₁

    -- a round's steps to its branch, and the loop's
    roundN : ℕ
    roundN = genSteps g + 2

    loopN : List W → ℕ
    loopN []       = roundN + 1
    loopN (_ ∷ hs) = roundN + suc (loopN hs)

    -- ★ the round to its branch: the operand made, the op, the link loaded
    record Round (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
                 (e : Env) (m : Mem) (i : Id) (h a n : W) : Set where
      field
        e₄  : Env
        m₄  : Mem
        run4 : stepsS P roundN (vstate frm bl consBody e m st) ≡ vstate frm bl brtC e₄ m₄ st
        kpt : Kept m m₄
        r-e : e₄ r₁ ≡ just (rAns s (argsOf hFirst (gen h) a))
        n-e : e₄ n₁ ≡ just n
        g-e : GenIn g wE kW e₄

    round : ∀ frm bl st (e : Env) m {i h a n} → IntW a → IntW (gen h) → GenIn g wE kW e
          → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i)
          → HeadAt g (LocState.heapMem (Mem.loc m)) i h → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just n
          → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
          → Round frm bl st e m i h a n
    round frm bl st e m {i} {h} {a} {n} ia ih gi ea ecl hh hn hm al = record
      { e₄ = e₃ ; m₄ = m₃
      ; run4 = steps-then (genSteps g) 2 (vstate frm bl consBody e m st) (vstate frm bl c₁ e₁ m₁ st) (vstate frm bl brtC e₃ m₃ st) (GenMade.runs M)
                 (step+ 1 (vstate frm bl c₁ e₁ m₁ st) (vstate frm bl c₃ e₂ m₂ st) (op-step frm bl c₃ st s (argsOf hFirst h₁ a₁) r₁ ws e₁ m₁ gs h₁m X)
                   (step+ 0 (vstate frm bl c₃ e₂ m₂ st) (vstate frm bl brtC e₃ m₃ st)
                      (ld-step frm bl brtC st n₁ cl₁ cellLink i e₂ m₂ cl-e₂ (trans (Kept.k-heap K₂ _) hn) (Kept.k-hlt K₂)) refl))
      ; kpt = K₃
      ; r-e = trans (set-miss e₂ n₁ n r₁ (ne (λ ()))) (set-hit e₁ r₁ a′)
      ; n-e = set-hit e₂ n₁ n
      ; g-e = gset e₂ 8 n (λ ()) (gset e₁ 9 a′ (λ ()) (gen-old g wE kW e e₁ (GenMade.old M (wE + 17) (ne (λ ()))) gi))
      }
      where
        M  = gen-make g wE kW c₁ frm bl st e m {i} {h} gi ecl hh hm
        ws = argsOf hFirst (gen h) a
        e₁ = GenMade.e′ M
        m₁ = GenMade.m′ M
        K₁ = GenMade.kpt M
        h₁m = Kept.k-hlt K₁
        a′ = rAns s ws
        X  = rx (gen h) a m₁ ih ia h₁m (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)
        gs : gets e₁ (argsOf hFirst h₁ a₁) ≡ just ws
        gs = gets-args e₁ hFirst (GenMade.made M) (trans (GenMade.old M a₁ (ne (λ ()))) ea)
        e₂ = set e₁ r₁ a′
        m₂ = proj₂ (vopRun s ws 1 m₁)
        K₂ : Kept m m₂
        K₂ = kept-trans K₁ (kept-op m₁ h₁m X)
        e₃ = set e₂ n₁ n
        m₃ = ldM m₂ (cellPtr i) n
        K₃ : Kept m m₃
        K₃ = kept-trans K₂ (kept-ld m₂ (cellPtr i) n (Kept.k-hlt K₂))
        cl-e₂ : e₂ cl₁ ≡ just (cellPtr i)
        cl-e₂ = trans (set-miss e₁ r₁ a′ cl₁ (ne (λ ()))) (trans (GenMade.old M cl₁ (ne (λ ()))) ecl)

    -- ★ the round's trace: the operand's making, the op (its residue), the link's load
    round-tr : ∀ frm bl st (e : Env) m {i h a} → in-memory? (Sig.sB s) ≡ false → IntW a → IntW (gen h) → GenIn g wE kW e
             → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i)
             → HeadAt g (LocState.heapMem (Mem.loc m)) i h
             → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
             → Tr roundN (vstate frm bl consBody e m st)
    round-tr frm bl st e m {i} {h} {a} nim ia ih gi ea ecl hh hm al =
      tr-then (genSteps g) (vstate frm bl consBody e m st) (vstate frm bl c₁ e₁ m₁ st) (GenMade.runs M)
        (gen-tr g wE kW s (argsOf hFirst h₁ a₁) (r₁ ∷ []) c₃ frm bl st e m {i} {h} gi ecl hh hm)
        (tr-at (vstate frm bl c₁ e₁ m₁ st) (vstate frm bl c₃ e₂ m₂ st) (op-step frm bl c₃ st s (argsOf hFirst h₁ a₁) r₁ ws e₁ m₁ gs h₁m X)
               (λ _ {_} g′ → op-res s (argsOf hFirst h₁ a₁) e₁ m₁ nim gs X g′)
          (tr-straight (vld n₁ cl₁ cellLink ∷ []) brtC (vstate frm bl c₃ e₂ m₂ st) refl (tt , tt)))
      where
        M  = gen-make g wE kW c₁ frm bl st e m {i} {h} gi ecl hh hm
        ws = argsOf hFirst (gen h) a
        e₁ = GenMade.e′ M
        m₁ = GenMade.m′ M
        K₁ = GenMade.kpt M
        h₁m = Kept.k-hlt K₁
        X  = rx (gen h) a m₁ ih ia h₁m (trans (cong AllocState.frame-slots (Kept.k-al K₁)) al)
        gs : gets e₁ (argsOf hFirst h₁ a₁) ≡ just ws
        gs = gets-args e₁ hFirst (GenMade.made M) (trans (GenMade.old M a₁ (ne (λ ()))) ea)
        e₂ = set e₁ r₁ (rAns s ws)
        m₂ = proj₂ (vopRun s ws 1 m₁)

    module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (nb : VCode ℕ)
                (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ []) consBody))
                (bn : blockAt bl nilL ≡ just (vblock (a₂ ∷ []) nb)) where

      Out : Env → Mem → List W → W → W → Set
      Out e m hs h a = Σ Env λ e′ → Σ Mem λ m′ → stepsS P (loopN hs) (vstate frm bl consBody e m st) ≡ vstate frm bl nb e′ m′ st
                       × e′ a₂ ≡ just (accOf a (map gen (h ∷ hs))) × Kept m m′

      -- ★ THE LOOP: from a cell of the segment to the nil block, the accumulator the op over the heads' operands
      loop : ∀ hs is {i h a} (e : Env) m → IntW a → IntW (gen h) → All IntW (map gen hs) → GenIn g wE kW e
           → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i)
           → LSegG g (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is)
           → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
           → Out e m hs h a
      -- the link is nil: the nil block with the accumulator
      loop [] [] {i} {h} {a} e m ia ih [] gi ea ecl (_ , hh , n , hn , refl) hm al =
        set e₄ a₂ a′ , Round.m₄ R
        , steps-then roundN 1 (vstate frm bl consBody e m st) σ₄ (vstate frm bl nb (set e₄ a₂ a′) (Round.m₄ R) st) (Round.run4 R)
            (trans (brt-step frm bl st n₁ nilL (r₁ ∷ []) consL (r₁ ∷ n₁ ∷ []) e₄ (Round.m₄ R) (Round.n-e R) refl (Kept.k-hlt (Round.kpt R)))
                   (jump-eq σ₄ nilL (r₁ ∷ []) bn (gets1 e₄ {r₁} (Round.r-e R))))
        , set-hit e₄ a₂ a′
        , Round.kpt R
        where
          R  = round frm bl st e m {i} {h} {a} {n} ia ih gi ea ecl hh hn hm al
          e₄ = Round.e₄ R
          a′ = rAns s (argsOf hFirst (gen h) a)
          σ₄ = vstate frm bl brtC e₄ (Round.m₄ R) st
      -- the next cell: the round again, from it
      loop (h′ ∷ hs′) (i′ ∷ is′) {i} {h} {a} e m ia ih (ih′ ∷ ihs′) gi ea ecl (_ , hh , n , hn , (refl , rest′)) hm al =
        proj₁ Q , proj₁ (proj₂ Q)
        , steps-then roundN (suc (loopN hs′)) (vstate frm bl consBody e m st) σ₄ (vstate frm bl nb (proj₁ Q) (proj₁ (proj₂ Q)) st) (Round.run4 R)
            (step+ (loopN hs′) σ₄ σ₅
               (trans (brt-step frm bl st n₁ nilL (r₁ ∷ []) consL (r₁ ∷ n₁ ∷ []) e₄ m₄ (Round.n-e R) refl (Kept.k-hlt K₄))
                      (jump-eq σ₄ consL (r₁ ∷ n₁ ∷ []) bc (gets2 e₄ {r₁} {n₁} (Round.r-e R) (Round.n-e R))))
               (proj₁ (proj₂ (proj₂ Q))))
        , proj₁ (proj₂ (proj₂ (proj₂ Q)))
        , kept-trans K₄ (proj₂ (proj₂ (proj₂ (proj₂ Q))))
        where
          R  = round frm bl st e m {i} {h} {a} {n} ia ih gi ea ecl hh hn hm al
          e₄ = Round.e₄ R
          m₄ = Round.m₄ R
          K₄ = Round.kpt R
          a′ = rAns s (argsOf hFirst (gen h) a)
          σ₄ = vstate frm bl brtC e₄ m₄ st
          e₅ = sets e₄ (a₁ ∷ cl₁ ∷ []) (a′ ∷ cellPtr i′ ∷ [])
          σ₅ = vstate frm bl consBody e₅ m₄ st
          Q : Out e₅ m₄ hs′ h′ a′
          Q = loop hs′ is′ {i′} {h′} {a′} e₅ m₄ (rint (gen h) a ih ia) ih′ ihs′
                (gset (set e₄ a₁ a′) 5 (cellPtr i′) (λ ()) (gset e₄ 4 a′ (λ ()) (Round.g-e R)))
                (trans (set-miss (set e₄ a₁ a′) cl₁ (cellPtr i′) a₁ (ne (λ ()))) (set-hit e₄ a₁ a′))
                (set-hit (set e₄ a₁ a′) cl₁ (cellPtr i′))
                (lsegG-stable g (Kept.k-heap K₄) (h′ ∷ hs′) (i′ ∷ is′) (refl , rest′))
                (Kept.k-hlt K₄) (trans (cong AllocState.frame-slots (Kept.k-al K₄)) al)

      -- ★ the loop's trace: a round, the branch, the next round (its count `loop`'s, `loopN`)
      loop-tr : ∀ hs is {i h a} (e : Env) m → in-memory? (Sig.sB s) ≡ false → IntW a → IntW (gen h) → All IntW (map gen hs) → GenIn g wE kW e
              → e a₁ ≡ just a → e cl₁ ≡ just (cellPtr i)
              → LSegG g (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is)
              → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
              → Tr (loopN hs) (vstate frm bl consBody e m st)
      loop-tr [] [] {i} {h} {a} e m nim ia ih [] gi ea ecl (_ , hh , n , hn , refl) hm al =
        tr-then roundN (vstate frm bl consBody e m st) (vstate frm bl brtC (Round.e₄ R) (Round.m₄ R) st)
          (Round.run4 R) (round-tr frm bl st e m {i} {h} {a} nim ia ih gi ea ecl hh hm al) (tr-1 (λ _ → tt))
        where
          R = round frm bl st e m {i} {h} {a} {n} ia ih gi ea ecl hh hn hm al
      loop-tr (h′ ∷ hs′) (i′ ∷ is′) {i} {h} {a} e m nim ia ih (ih′ ∷ ihs′) gi ea ecl (_ , hh , n , hn , (refl , rest′)) hm al =
        tr-then roundN (vstate frm bl consBody e m st) σ₄ (Round.run4 R) (round-tr frm bl st e m {i} {h} {a} nim ia ih gi ea ecl hh hm al)
          (tr-at σ₄ (vstate frm bl consBody e₅ m₄ st)
                 (trans (brt-step frm bl st n₁ nilL (r₁ ∷ []) consL (r₁ ∷ n₁ ∷ []) e₄ m₄ (Round.n-e R) refl (Kept.k-hlt K₄))
                        (jump-eq σ₄ consL (r₁ ∷ n₁ ∷ []) bc (gets2 e₄ {r₁} {n₁} (Round.r-e R) (Round.n-e R))))
                 (λ _ → tt)
                 (loop-tr hs′ is′ {i′} {h′} {a′} e₅ m₄ nim (rint (gen h) a ih ia) ih′ ihs′
                    (gset (set e₄ a₁ a′) 5 (cellPtr i′) (λ ()) (gset e₄ 4 a′ (λ ()) (Round.g-e R)))
                    (trans (set-miss (set e₄ a₁ a′) cl₁ (cellPtr i′) a₁ (ne (λ ()))) (set-hit e₄ a₁ a′))
                    (set-hit (set e₄ a₁ a′) cl₁ (cellPtr i′))
                    (lsegG-stable g (Kept.k-heap K₄) (h′ ∷ hs′) (i′ ∷ is′) (refl , rest′))
                    (Kept.k-hlt K₄) (trans (cong AllocState.frame-slots (Kept.k-al K₄)) al)))
        where
          R  = round frm bl st e m {i} {h} {a} {n} ia ih gi ea ecl hh hn hm al
          e₄ = Round.e₄ R
          m₄ = Round.m₄ R
          K₄ = Round.kpt R
          a′ = rAns s (argsOf hFirst (gen h) a)
          σ₄ = vstate frm bl brtC e₄ m₄ st
          e₅ = sets e₄ (a₁ ∷ cl₁ ∷ []) (a′ ∷ cellPtr i′ ∷ [])

      ------------------------------------------------------------------
      -- ★ FROM THE HEAD TO THE NIL BLOCK: the list's word tested; nil goes straight on, a cell runs the loop
      ------------------------------------------------------------------

      ToNil : Env → Mem → W → List W → Set
      ToNil e m z hs = Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl headBody e m st) ≡ vstate frm bl nb e′ m′ st
                       × e′ a₂ ≡ just (accOf z (map gen hs)) × Kept m m′

      toNil : ∀ hs is (e : Env) m {x z} → e a₀ ≡ just z → e cl₀ ≡ just x → IntW z → All IntW (map gen hs) → GenIn g wE kW e
            → LSegG g (LocState.heapMem (Mem.loc m)) x hs is
            → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
            → ToNil e m z hs
      toNil [] [] e m {x} {z} ez ex iz [] gi refl hm al =
        1 , set e a₂ z , m
        , step+ 0 (vstate frm bl headBody e m st) (vstate frm bl nb (set e a₂ z) m st)
            (trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ []) e m ex refl hm)
                   (jump-eq (vstate frm bl headBody e m st) nilL (a₀ ∷ []) bn (gets1 e {a₀} ez)))
            refl
        , set-hit e a₂ z
        , kept-refl m hm
      toNil (h ∷ hs) (i ∷ is) e m {x} {z} ez ex iz (ih ∷ ihs) gi sg@(refl , _) hm al =
        suc (loopN hs) , proj₁ LO , proj₁ (proj₂ LO)
        , step+ (loopN hs) (vstate frm bl headBody e m st) (vstate frm bl consBody e₁ m st)
            (trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ []) e m ex refl hm)
                   (jump-eq (vstate frm bl headBody e m st) consL (a₀ ∷ cl₀ ∷ []) bc (gets2 e {a₀} {cl₀} ez ex)))
            (proj₁ (proj₂ (proj₂ LO)))
        , proj₁ (proj₂ (proj₂ (proj₂ LO)))
        , proj₂ (proj₂ (proj₂ (proj₂ LO)))
        where
          e₁ = sets e (a₁ ∷ cl₁ ∷ []) (z ∷ cellPtr i ∷ [])
          LO : Out e₁ m hs h z
          LO = loop hs is {i} {h} {z} e₁ m iz ih ihs
                 (gset (set e a₁ z) 5 (cellPtr i) (λ ()) (gset e 4 z (λ ()) gi))
                 (trans (set-miss (set e a₁ z) cl₁ (cellPtr i) a₁ (ne (λ ()))) (set-hit e a₁ z))
                 (set-hit (set e a₁ z) cl₁ (cellPtr i))
                 sg hm al

      -- ★ its trace: the head's branch, then the loop's
      toNil-tr : ∀ hs is (e : Env) m {x z} (ez : e a₀ ≡ just z) (ex : e cl₀ ≡ just x) (iz : IntW z) (ihs : All IntW (map gen hs)) (gi : GenIn g wE kW e)
                 (sg : LSegG g (LocState.heapMem (Mem.loc m)) x hs is)
                 (hm : LocState.halted (Mem.loc m) ≡ false) (al : AllocState.frame-slots (Mem.alloc m) ≡ fsF)
               → in-memory? (Sig.sB s) ≡ false
               → Tr (proj₁ (toNil hs is e m ez ex iz ihs gi sg hm al)) (vstate frm bl headBody e m st)
      toNil-tr [] [] e m {x} {z} ez ex iz [] gi refl hm al nim = tr-1 (λ _ → tt)
      toNil-tr (h ∷ hs) (i ∷ is) e m {x} {z} ez ex iz (ih ∷ ihs) gi sg@(refl , _) hm al nim =
        tr-at (vstate frm bl headBody e m st) (vstate frm bl consBody e₁ m st)
              (trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ []) e m ex refl hm)
                     (jump-eq (vstate frm bl headBody e m st) consL (a₀ ∷ cl₀ ∷ []) bc (gets2 e {a₀} {cl₀} ez ex)))
              (λ _ → tt)
              (loop-tr hs is {i} {h} {z} e₁ m nim iz ih ihs
                 (gset (set e a₁ z) 5 (cellPtr i) (λ ()) (gset e 4 z (λ ()) gi))
                 (trans (set-miss (set e a₁ z) cl₁ (cellPtr i) a₁ (ne (λ ()))) (set-hit e a₁ z))
                 (set-hit (set e a₁ z) cl₁ (cellPtr i))
                 sg hm al)
        where
          e₁ = sets e (a₁ ∷ cl₁ ∷ []) (z ∷ cellPtr i ∷ [])
