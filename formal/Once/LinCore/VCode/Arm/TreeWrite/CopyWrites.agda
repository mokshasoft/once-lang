-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyWrites — plan 0.159, the other tree walks, map B27: ★ THE LENT COPY'S WORDS
-- (`Lowering.TreeWrite.intoCopy`): each word field of the walked node in turn (`CopyWord.CW.Copy.word-run`). As
-- `Writes.WR.Words.writes-run` for the owned map's in-place writes: the copy's word fields hold their words (`wrC`),
-- the walked node only read, the names below the fields kept (`copy-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module MemOps)

module Once.LinCore.VCode.Arm.TreeWrite.CopyWrites (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWrite.CopyWord
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Data.List.Membership.Propositional.Properties
import Data.Sum
import Once.Memory.HeapAddress

module CR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; seqI-++)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; wh-miss)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyWord.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (Heap; hpOf)
  open Lowering U ncty using (seqI; readsF; module TreeWrite; module TreeNames)

  module Copy (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W) (ss : Syms)
              (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (c : Id) where
    open TreeNames x using (flds; acc)
    open TreeWrite x wC p qs fs using (intoCopy; off; loads; missing)
    module CW = Once.LinCore.VCode.Arm.TreeWrite.CopyWord.CR.Copy fmt ans bw {FS} U ncty wordOf ldConst fr P
                  lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks i H ss sym-ok c
    open CW using (FA; CWOk; c[]; c∷; cwrs; wrC; wrC-cong; Inv; into-inv; loads-ldsC; rown-e; module W1; word-run)

    -- ★ what the stores' run gives
    record COut (code : List (VIns ℕ)) (K : VCode ℕ) (e₀ : Env) (m₀ : Mem) {ws} (ok : CWOk ws) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (seqI code K) e₀ m₀ st) ≡ vstate frm bl K e′ m′ st
        keepE : ∀ y → y < flds → e′ y ≡ e₀ y
        heap  : ∀ l → hpOf m′ l ≡ wrC (hpOf m₀) (cwrs ok) l
        al    : Mem.alloc m′ ≡ Mem.alloc m₀
        hlt   : LocState.halted (Mem.loc m′) ≡ false
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr    : Tr N (vstate frm bl (seqI code K) e₀ m₀ st)

    -- ★★ THE COPY'S STORES' RUN
    copy-run : ∀ have ws (ok : CWOk ws) cc {code c″} → intoCopy have ws cc ≡ just (code , c″) → flds + n ≤ cc
             → (∀ {k} → k ∈ have → OwnF ks n k)
             → ∀ K (e₀ : Env) m → e₀ x ≡ just (cellPtr i) → e₀ acc ≡ just (cellPtr c) → FA have e₀
             → (∀ {k} → OwnF ks n k → hpOf m (cellLoc i (off k)) ≡ just (H k)) → ¬ serial c ≡ serial i
             → AllocState.freed (Mem.alloc m) (serial c) ≡ false
             → (∀ {j e} → (j , e) ∈ ws → off j < AllocState.block-size (Mem.alloc m) (serial c))
             → LocState.halted (Mem.loc m) ≡ false
             → COut code K e₀ m ok
    copy-run have [] c[] cc {code} q flc rh K e₀ m ex ea fa hw nc live bnd hm =
      subst (λ cd → COut cd K e₀ m c[]) (cong proj₁ (just-inj q))
        (record { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ → refl ; heap = λ _ → refl ; al = refl ; hlt = hm
                ; log = refl ; stk = λ _ _ → refl ; tr = λ _ () })
      where
        just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
        just-inj refl = refl
    copy-run have ((j , e) ∷ ws) (c∷ b y mt ow pl kj ok) cc {code} {c″} q flc rh K e₀ m ex ea fa hw nc live bnd hm =
      subst (λ cd → COut cd K e₀ m (c∷ b y mt ow pl kj ok)) (sym CE)
        (record
          { N = W1.N WR + COut.N IH ; e′ = COut.e′ IH ; m′ = COut.m′ IH
          ; run = trans (steps-+ (W1.N WR) (COut.N IH) σ₀) (trans (cong (stepsS P (COut.N IH)) (trans (cong (stepsS P (W1.N WR)) CD₀) (W1.run WR))) (COut.run IH))
          ; keepE = λ y′ lt → trans (COut.keepE IH y′ lt) (W1.keepE WR y′ lt)
          ; heap = λ l → trans (COut.heap IH l) (wrC-cong {hpOf m₁} {writeHeapMem (hpOf m) (cellLoc c (off j)) (wordOf y)} (W1.heap WR) (cwrs ok) l)
          ; al = trans (COut.al IH) (W1.al WR)
          ; hlt = COut.hlt IH
          ; log = trans (COut.log IH) (W1.log WR)
          ; stk = λ f j′ → trans (COut.stk IH f j′) (W1.stk WR f j′)
          ; tr = tr-+ {W1.N WR} {COut.N IH} {σ₀} (subst (Tr (W1.N WR)) (sym CD₀) (W1.tr WR))
                   (subst (Tr (COut.N IH)) (sym (trans (cong (stepsS P (W1.N WR)) CD₀) (W1.run WR))) (COut.tr IH))
          })
      where
        II = into-inv have j e ws cc q
        open Inv II using (is; v; c′; code′; eqC; eqR; CE)
        L = missing have (readsF e [])
        R = have ++ readsF e []
        K′ = seqI code′ K
        CD₀ : vstate frm bl (seqI (loads L ++ is ++ vst acc (off j) v ∷ code′) K) e₀ m st
            ≡ vstate frm bl (Once.LinCore.VCode.Arm.TreeWalk.Loads.LD.ldsC fmt ans bw {FS} U ncty wordOf ldConst fr P x flds wC L (seqI is (vst acc (off j) v ⨾ K′))) e₀ m st
        CD₀ = cong (λ cd → vstate frm bl cd e₀ m st)
                (trans (seqI-++ (loads L) (is ++ vst acc (off j) v ∷ code′) K)
                  (trans (loads-ldsC L (seqI (is ++ vst acc (off j) v ∷ code′) K)) (cong (Once.LinCore.VCode.Arm.TreeWalk.Loads.LD.ldsC fmt ans bw {FS} U ncty wordOf ldConst fr P x flds wC L) (seqI-++ is (vst acc (off j) v ∷ code′) K))))
        σ₀ = vstate frm bl (seqI (loads L ++ is ++ vst acc (off j) v ∷ code′) K) e₀ m st
        WR = word-run have j e b y mt ow pl cc eqC flc rh K′ e₀ m ex ea fa hw live (bnd (here refl)) hm
        m₁ = W1.m′ WR
        e₁ = W1.e′ WR
        al₁ = W1.al WR
        xlt : x < flds
        xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})
        accl : acc < flds
        accl = Data.Nat.Properties.+-monoˡ-< x {4} {6} (Data.Nat.Properties.<-trans (Data.Nat.Properties.n<1+n 4) (Data.Nat.Properties.n<1+n 5))
        rR : ∀ {k} → k ∈ R → OwnF ks n k
        rR {k} km = by (Data.List.Membership.Propositional.Properties.∈-++⁻ have km)
          where
            by : (k ∈ have) Data.Sum.⊎ (k ∈ readsF e []) → OwnF ks n k
            by (Data.Sum.inj₁ kh) = rh kh
            by (Data.Sum.inj₂ kr) = rown-e e ow kr
        IH : COut code′ K e₁ m₁ ok
        IH = copy-run R ws ok c′ eqR (Data.Nat.Properties.≤-trans flc (W1.up WR)) rR K e₁ m₁
               (trans (W1.keepE WR x xlt) ex) (trans (W1.keepE WR acc accl) ea) (W1.fa WR)
               (λ {k} o → trans (W1.heap WR _) (trans (wh-miss (hpOf m) (cellLoc c (off j)) (wordOf y) (cellLoc i (off k))
                                   (λ eq → nc (cong (λ l → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref l)) eq))) (hw o)))
               nc (trans (cong (λ al → AllocState.freed al (serial c)) al₁) live)
               (λ mem → subst (λ al → off _ < AllocState.block-size al (serial c)) (sym al₁) (bnd (there mem)))
               (W1.hlt WR)
