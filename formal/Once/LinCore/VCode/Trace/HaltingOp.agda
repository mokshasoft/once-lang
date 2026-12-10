-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.HaltingOp (was `VHaltTr`, T4b) — plan 0.159 R4 (D744): ★ THE TRACE OF AN OP THAT
-- HALTS (`VCode.Sim.Base.Assembly.halt-case`). The machine's one step is the op's sigop
-- (`VCode.Sim.HaltingOp`'s code shape); its residue (`VCode.Trace.Residue`) holds: the answer is not
-- in memory (`OpHalt`'s first fact; a compare's is an `Int`), and the
-- sigop is no register one — it halts without faulting, so it is not pure.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Trace.HaltingOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Lower fmt bw using (cmpOf; inMem; opSig)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vop; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Machine.OpRun
import Once.LinCore.VCode.Sim.Step.Op
import Once.LinCore.VCode.Trace.Residue
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers)
open import Once.CCC.Machine.SMCore using (in-memory?; module AbstractExec)
open import Data.Empty using (⊥; ⊥-elim)
import Once.Spec.Type as ST

module HT {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI; opCode)
  open Rel {FS} U wordOf using (W; VW)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem; opRun; bufIn)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpHalt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-len)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; module FitS)
  open FitS using (f-code)
  open Once.LinCore.VCode.Machine.OpRun.O fmt ans bw {FS} U wordOf ldConst using (armed; module Armed; vw-flat; fsOf)
  open Once.LinCore.VCode.Sim.Step.Op.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (vv-vw; logOf)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; ResOp; AnsExV; pureS; regShape; regShape-np; res-at; tr-step; tr-0)
  open AbstractExec {FS} using (exec-sigop-halts; exec-sigop-faults; exec-sigop-halts-of; exec-sigop-faults-of)

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    opHead : ∀ (s : Sig) ns c (mo : Maybe (CmpAt (Sig.sA s))) (cK : VCode ℕ)
           → Σ (List ℕ) λ rs → Σ (VCode ℕ) λ rest → seqI (proj₁ (opCode s ns c mo)) cK ≡ vop (opSig s mo) ns rs ⨾ rest
    opHead s ns c nothing  cK = _ , _ , refl
    opHead s ns c (just o) cK = _ , _ , refl

    -- a sigop that halts and does not fault is not pure (a pure one halts only by faulting)
    np-of : ∀ {A B} (si : SigOpInfo A B) ls (e : EffectShape B)
          → exec-sigop-halts-of e si ls ≡ true → exec-sigop-faults-of e si ls ≡ false → pureS e ≡ false
    np-of si ls Pure        h fl = ⊥-elim (t≢f (trans (sym h) fl))
    np-of si ls (Emits _)   h fl = refl
    np-of si ls (Halts _)   h fl = refl
    np-of si ls Answers     h fl = refl

    -- an answer not in memory is not an in-memory type
    inm : ∀ {B} (b : ST.Base ST.∅ₖ B) → inMem b ≡ false → in-memory? B ≡ false
    inm (ST.b-var {i = ()} _) _
    inm ST.b-Unit    _ = refl
    inm ST.b-Void    _ = refl
    inm ST.b-Int     _ = refl
    inm ST.b-Float   _ = refl
    inm (ST.b-* _ _) ()
    inm (ST.b-+ _ _) ()

    -- the op's sigop, either kind: its answer not in memory
    ans-no : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) → inMem (SigOpInfo.conB (Sig.info s)) ≡ false
           → in-memory? (Sig.sB (opSig s mo)) ≡ false
    ans-no s nothing  q = inm (SigOpInfo.conB (Sig.info s)) q
    ans-no s (just o) q = refl

    -- not of a register sigop's shape
    rs-no : ∀ (s : Sig) → pureS (effect (Sig.info s)) ≡ false → regShape s ≡ true → ⊥
    rs-no s p q = t≢f (trans (sym q) (regShape-np s p))

  -- ★★ (D744) AN OP THAT HALTS: its one machine step's trace — the sigop's answer is not in memory
  -- (`OpHalt`'s first fact), and it is no register sigop (it halts without faulting, so it is not pure)
  halt-tr : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {os : Stk S} {x : MV ⌜ sdom s ⌝} {E n σ}
          → (V : VRelated (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → FitS σ → FrameOK σ
          → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpHalt s x E fs)
          → Tr 1 σ
  halt-tr {ds′ = ds′} {s = s} {k = k} {r} {es} {os} {x} {E} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } fit fok C =
    go (cmpOf s) refl
    where
      c   = St.fresh σL
      Nx  = nextAt F L tt
      cK  = codeOf F (Next.L′ Nx)
      e   = VState.env σ
      m   = VState.vmem σ
      ws  = proj₁ pv
      pa  = proj₂ (proj₂ pv)
      vx : VW (LocState.heapMem (Mem.loc m)) x ws
      vx  = vv-vw (sdom s) pa
      -- the frame holds the buffer (the sigop's code needs it)
      fitA : ∀ (rs : List ℕ) (rest : VCode ℕ) (mo : Maybe (CmpAt (Sig.sA s))) → VState.code σ ≡ vop (opSig s mo) na rs ⨾ rest
           → (1 ≤ AllocState.frame-slots (Mem.alloc m)) × (length ws ≤ AllocState.frame-slots (Mem.alloc m))
      fitA rs rest mo cdE =
        let frm : VState.frame σ ≡ AllocState.frame-slots (Mem.alloc m)
            frm = sym (proj₁ (proj₂ fok))
            lws : length ws ≡ length na
            lws = gets-len e na (proj₁ (proj₂ pv))
            nd₀ : needOp (opSig s mo) (length na) (length rs) ≤ AllocState.frame-slots (Mem.alloc m)
            nd₀ = subst (needOp (opSig s mo) (length na) (length rs) ≤_) frm
                    (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needOp (opSig s mo) (length na) (length rs)) (needC rest))
                       (subst (λ cd → needC cd ≤ VState.frame σ) cdE (f-code fit)))
            l₁ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (1 ⊔ (length na + length rs)) _) nd₀
        in Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n 1 (length na + length rs)) l₁
           , subst (_≤ AllocState.frame-slots (Mem.alloc m)) (sym lws)
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length na) (length rs))
                  (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m 1 (length na + length rs)) l₁))
      go : (mo : Maybe (CmpAt (Sig.sA s))) → cmpOf s ≡ mo → Tr 1 σ
      go mo eq = tr-step {0} {σ} (λ _ → res-at σ cdE resO) (tr-0 {stepS P σ})
        where
          OH  = opHead s na c mo cK
          rs  = proj₁ OH
          rest = proj₁ (proj₂ OH)
          cdE : VState.code σ ≡ vop (opSig s mo) na rs ⨾ rest
          cdE = trans (trans hc (Next.at Nx)) (trans (cong (λ q → seqI (proj₁ (opCode s na c q)) cK) eq) (proj₂ (proj₂ OH)))
          FA  = fitA rs rest mo cdE
          A   = armed s {x = x} ws m ru (proj₁ FA) (proj₂ FA) vx
          CA  = C (fsOf (bufIn 0 ws m)) (Armed.a-log A)
          R   = proj₂ CA 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)
          np₀ : pureS (effect (Sig.info (opSig s (cmpOf s)))) ≡ false
          np₀ = np-of (Sig.info (opSig s (cmpOf s))) _ (effect (Sig.info (opSig s (cmpOf s)))) (proj₁ R) (proj₂ (proj₂ R))
          np  : pureS (effect (Sig.info (opSig s mo))) ≡ false
          np  = subst (λ q → pureS (effect (Sig.info (opSig s q))) ≡ false) eq np₀
          resO : ResOp (opSig s mo) na e m
          resO {ws′} _ = (λ q → ⊥-elim (t≢f (trans (sym q) (ans-no s mo (proj₁ CA)))))
                       , (λ q → ⊥-elim (rs-no (opSig s mo) np q))
