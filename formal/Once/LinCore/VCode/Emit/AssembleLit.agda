{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleLit:
-- Plan 0.159: a literal folded into the register SigOp after it, as its
-- immediate (`VCode.Compile.Emit`'s `litM`, its register SigOp's case), at
-- the relation: the literal's and the SigOp's VCode steps against one flat
-- run of the SigOp's code (`VCode.Emit.FusedLoad.KnownAt` at `LitAt`), the
-- frames below kept, the frame, stack and placement kept.
--
-- What it asks of the VCode run: the SigOp's words decode at the literal's
-- state (`LitEx`), the literal's name dead past the SigOp, and the machine's
-- own fact that the target computes the SigOp's body inline (`fs-rsig`;
-- where the emission's test is `RegOps.inline`, the instantiation's
-- `Inst.inl`).
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _<ᵇ_; _≤_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Data.Integer using (+_)
import Data.Nat
import Once.LinCore.VCode.Emit.Op
import Data.Nat.Properties
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.AssembleLit (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Compile.Check
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VCode; vlit; vop; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; none; module Walk)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble; module RunFrames; gets-total)
open import Once.LinCore.VCode.Emit.AssembleWords fmt {FS} using (module AssembleOp)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (Inst; module Inst)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns; kp-rsig)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; kp-load; kp-store)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB; free-run; freeB-run; NoPtrStore)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState)

module AssembleLitJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (Live; module Live; Rel; lift; past₂; after; module CJ; module CE; LitC; lit-src; kept0-run)
  open VStack ldConst using (Keep0; run-k0)
  open AssembleOp ldConst fr VP k ro H image using (module CRS; module CFz; rk-by)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; set; run; opRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP)

  ne-B : ∀ b c → ¬ slot k b c ≡ b
  ne-B b c e = slot-past k b c (Data.Nat.Properties.n<1+n b) (sym e)

  -- the machine's gate at the emitted operands is the emission's decision at the literals it saw: pointwise
  -- the same literals (`lits-agree`) where the target takes immediates, read by neither where it does not
  inlL-by : ∀ (I : Inst ro) {A Bt} (si : SigOpInfo A Bt) P mf fl as {c₀ ars} → CE.opRegs P mf fl as ≡ just (c₀ , ars)
          → ∀ b → RegOps.imm-opnd ro ≡ b → RegOps.inlineL ro si (litsOf ars) ≡ RegOps.inlineL ro si (CE.litsM P mf as)
  inlL-by I si P mf fl as {ars = ars} oe true  im = Inst.inlL-ext I si (litsOf ars) (CE.litsM P mf as) (CRS.lits-agree P im mf fl as oe)
  inlL-by I si P mf fl as {ars = ars} oe false im = trans (Inst.inlL-noimm I im si (litsOf ars)) (sym (Inst.inlL-noimm I im si (CE.litsM P mf as)))

  inlL-ops : ∀ (I : Inst ro) {A Bt} (si : SigOpInfo A Bt) P mf fl as {c₀ ars} → CE.opRegs P mf fl as ≡ just (c₀ , ars)
           → RegOps.inlineL ro si (litsOf ars) ≡ RegOps.inlineL ro si (CE.litsM P mf as)
  inlL-ops I si P mf fl as oe = inlL-by I si P mf fl as oe (RegOps.imm-opnd ro) refl

  -- ★ the literal and the register SigOp it is folded into: two VCode steps, one flat stretch
  module LitStep (I : Inst ro) (lc : LitC) {d n s as r c′ frm bl e m st fs}
                 (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs) where
    P  = Live.P L
    Rn = Live.run L
    mf = CE.atH P d (ro-lit n)
    c₁ = vop s as (r ∷ []) ⨾ c′
    K  = CFz.LitAt.K P d n c₁ frm bl e m st fs Rn (lc (+ n)) (Inst.immop I)
    m₁ = run (ldConst {int} (+ n)) m
    e₁ = set e d (CFz.litW P n)
    D  = CJ.Run.D {P} Rn

    -- (plan 0.159 arm 2) the literal's load writes no stack cell
    k0 : Keep0 m m₁
    k0 = run-k0 (ldConst {int} (+ n)) m (subst Free (sym (proj₂ (lit-src lc (+ n)))) (λ _ _ → tt))
                (subst (FreeB 0) (sym (proj₂ (lit-src lc (+ n)))) (λ _ _ → tt))

    -- the SigOp's operands defined at the literal's state: `d` just set, the rest before
    dfA : ∀ x → memN x as ≡ true → Σ (StoredValue FS) λ w′ → e₁ x ≡ just w′
    dfA x mx = CFz.def-set P e d (CFz.litW P n) D (CJ.Run.dfn {P} Rn) x
                 (subN-mem x as (unionN (d ∷ []) D) (∧-l _ (CFz.Known.k-defd {P} K)) mx)

    G  = gets-total {ldConst} e₁ as dfA
    ws = proj₁ G
    t  = λ c₀ ars → c₀ ++ CRS.tailR P s ars r

    step-lit : ∀ {c₀ ars}
             → CRS.E.regSigL P s (CE.litsM P mf as) ≡ true
             → CE.opRegs P mf (CE.spillFor P s (CE.litsM P mf as)) as ≡ just (c₀ , ars)
             → CFz.Folded P (vlit {b = int} d (+ n)) s as r c′ c₀ ars
             → memN d (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c′)) ≡ false
             → CFz.LitEx P e d n c₁
             → length as ≤ FunP.B P
             → RegAns.RegD ldConst s ws
               × stepS VP (vstate frm bl (vlit {b = int} d (+ n) ⨾ c₁) e m st) ≡ vstate frm bl c₁ e₁ m₁ st
               × stepS VP (vstate frm bl c₁ e₁ m₁ st) ≡ vstate frm bl c′ (set e₁ r (RegAns.rAns ldConst s ws)) m₁ st
               × Σ ℕ λ M → Σ (FlatSteps image M fs (runS (t c₀ ars) fs)) λ ch → chain-ctrls ch ≡ 0
                 × Rel (vstate frm bl c′ (set e₁ r (RegAns.rAns ldConst s ws)) m₁ st) (runS (t c₀ ars) fs)
    step-lit {c₀} {ars} rg oe E dead Z la =
      let si = Sig.info s
          il = ∧-l (CRS.E.inlOp P si ∨ RegOps.inlineL ro si (CE.litsM P mf as)) rg
          rs = Inst.inl I si (litsOf ars) (trans (cong (RegOps.inline ro si ∨_) (inlL-ops I si P mf _ as oe)) il)
          X  = Z (proj₂ G)
          pw = trans (sym (Once.LinCore.VCode.Emit.Op.Kinds.shape-eq fmt {FS} ldConst k ro s)) (∧-r (CRS.E.inlOp P si ∨ RegOps.inlineL ro si (CE.litsM P mf as)) rg)
          C  = CFz.KnownAt.result P (vlit {b = int} d (+ n)) d s as r c′ c₀ ars frm bl e m st fs {ws} Rn K
                 (λ nx lb → cong proj₁ (E (FunP.ps P) nx lb)) oe dead (proj₂ G) pw X rs (rk-by I si P mf _ as oe)
          Kp : All Keeps (t c₀ ars)
          Kp = CRS.vopR-allM P {Keeps} kp-load kp-rsig mf s as r c₀ ars (kp-store Output _) oe
          Fr : All Free (t c₀ ars)
          Fr = CRS.vopR-allM P {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → tt) oe
          FB : All (FreeB (FunP.B P)) (t c₀ ars)
          FB = CRS.vopR-allM P {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → ne-B (FunP.B P) (FunP.col P r)) oe
          NP : All NoPtrStore (t c₀ ars)
          NP = CRS.vopR-allM P {NoPtrStore} (λ _ _ → tt) (λ _ _ _ → tt) mf s as r c₀ ars tt oe
          blT : All (FunP.Bl P) (t c₀ ars)
          blT = ++⁻ˡ (t c₀ ars) (subst (All (FunP.Bl P)) (cong proj₁ (E (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn))) (CJ.Run.bel {P} Rn))
          frames′ = frames-run (t c₀ ars) Kp blT (free-run (t c₀ ars) Fr fs) (freeB-run (FunP.B P) (t c₀ ars) FB fs) (Live.frames L)
          R  = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C))))
      in X , proj₁ C , proj₁ (proj₂ C) , proj₁ (proj₂ (proj₂ C)) , proj₁ (proj₂ (proj₂ (proj₂ C))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C))))
         , lift L (inj₁ R) frames′ refl (past₂ P {bl} {vlit {b = int} d (+ n)} {vop s as (r ∷ [])} {frm = frm} {e} {m} (proj₁ (Live.place L)) (proj₂ (Live.place L)) (after P (just (vop s as (r ∷ []))) (λ _ _ _ → refl) c′))
             (kept0-run {σ′ = vstate frm bl c′ (set e₁ r (RegAns.rAns ldConst s ws)) m₁ st} L (t c₀ ars) Kp NP blT k0)
