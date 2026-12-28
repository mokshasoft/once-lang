-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.TermRun — plan 0.159, the other tree walks W6: ★ ONE TERM ADDED INTO THE SUM. A node's
-- term (`Lowering.TreeSumCode.terms`): the fields it reads loaded (`Arm.TreeWalk.Loads`), its code (`svCE` at the
-- fields' names) run by `Arm.Recursion.Expr.EX.Run.xrun` at the symbols of those fields alone (`Arm.TreeWalk.Own`,
-- `Env`), its word added into the accumulator in place (`Arm.TreeWalk.Add`): `term-run`, the accumulator `t ⊕ a`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.TreeWalk.TermRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Sig; Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-lit; sv-unit; sv-pair; sv-op; sv-inl; sv-inr; sv-hidden; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has; own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vop; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (readsT; keepS; keep-out; mt-keep; has-∈; reads-own)
open import Once.LinCore.VCode.Arm.TreeWalk.Env fmt bw using (envB; below-envB; module EC)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (_⊕_)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.Add
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.LoadCell

module TM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vbase; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; kept-trans; gets2)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; seqI-++; gets-inv; OpC; module Run)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC; module Loads)
  open Once.LinCore.VCode.Arm.TreeWalk.Add.AD fmt ans bw {FS} ldConst using (add-cmp; add-pure)
  open Once.LinCore.VCode.Arm.TreeWalk.Add.AR fmt ans bw {FS} U wordOf using (add-ret)
  open Lowering U ncty using (svCE; envF; readsF; seqI; cellOff)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open EC U ncty using (svCE-own)

  -- the fields a term reads, as the code reads them
  reads-eq : ∀ e r → readsT e r ≡ readsF e r
  reads-eq (sv-var i) r = refl
  reads-eq (sv-pair a b) r = trans (cong (readsT b) (reads-eq a r)) (reads-eq b (readsF a r))
  reads-eq (sv-op s a) r = reads-eq a r
  reads-eq (sv-lit _) r = refl
  reads-eq sv-unit r = refl
  reads-eq (sv-inl _) r = refl
  reads-eq (sv-inr _) r = refl
  reads-eq sv-hidden r = refl
  reads-eq (sv-lam1 _ _ _) r = refl
  reads-eq (sv-lamω _ _ _) r = refl
  reads-eq (sv-lamωᶜ _ _ _) r = refl
  reads-eq (sv-ct _) r = refl
  reads-eq (sv-in _) r = refl
  reads-eq (sv-cond _ _ _) r = refl
  reads-eq (sv-app _ _) r = refl

  hd-eq : ∀ {a a′ : W} {as as′} → a ∷ as ≡ a′ ∷ as′ → a ≡ a′
  hd-eq refl = refl

  vw-base : ∀ {rd b} {h : ⟦ b ⟧b} {ws} → VW rd (mbase h) ws → ws ≡ wordOf h ∷ []
  vw-base vbase = refl

  -- a node's own field: below `n`, not a child
  OwnF : List ℕ → ℕ → ℕ → Set
  OwnF ks n k = (k <ᵇ n) ∧ not (has ks k) ≡ true

  -- (an own field is below the word count)
  own-lt : ∀ {ks n k} → OwnF ks n k → k < n
  own-lt {ks} {n} {k} o = Data.Nat.Properties.<ᵇ⇒< k n (own-T (k <ᵇ n) o)
    where
      own-T : ∀ b → b ∧ not (has ks k) ≡ true → Data.Bool.Base.T b
      own-T true _ = _

  -- ★ the fields a term reads: its node's own
  reads-ownF : ∀ {ks n} e → own ks n e ≡ true → ∀ {k} → k ∈ readsF e [] → OwnF ks n k
  reads-ownF {ks} {n} e ow {k} q = sp (reads-own e [] k ow (subst (λ L → has L k ≡ true) (sym (reads-eq e [])) (in-has q)))
    where
      in-has : ∀ {L} → k ∈ L → has L k ≡ true
      in-has {x ∷ xs} (here refl) = cong (λ z → Data.Bool.Base._∨_ z (has xs k)) (eqb k)
        where
          eqb : ∀ z → (z Data.Nat.≡ᵇ z) ≡ true
          eqb ℕ.zero = refl
          eqb (ℕ.suc z) = eqb z
      in-has {x ∷ xs} (there q′) = or-r (k Data.Nat.≡ᵇ x) (in-has q′)
        where
          or-r : ∀ b {c} → c ≡ true → Data.Bool.Base._∨_ b c ≡ true
          or-r true  _ = refl
          or-r false q″ = q″
      sp : (has [] k ≡ true) ⊎ OwnF ks n k → OwnF ks n k
      sp (inj₁ ())
      sp (inj₂ q′) = q′

  -- ★ the fields read, at their names: the expression's symbols (`fl` the fields' names, `n` the node's fields, `ks` its children)
  module FieldsAt (fl n : ℕ) (ks : List ℕ) (H : ℕ → W) where
    envS-of : ∀ (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) R
            → (∀ {k} → k ∈ R → OwnF ks n k) → ∀ (e₁ : Env) → (∀ {j} → j ∈ R → e₁ (fl + j) ≡ just (H j)) → EnvS (keepS R ss) (envB n fl) e₁
    envS-of ss sym-ok R rown e₁ got {k} {b} {h} {x} q en = by (k <ᵇ n) refl en
      where
        ko = keep-out R ss q
        kR : k ∈ R
        kR = has-∈ R k (proj₂ ko)
        by : ∀ z → (k <ᵇ n) ≡ z → (if z then just (fl + k) else nothing) ≡ just x → e₁ x ≡ just (wordOf h)
        by true  _ refl = trans (got kR) (cong just (sym-ok (proj₁ ko) (rown kR)))
        by false _ ()

  -- `xN` the node, `i` its cell, `fl` the fields' names, `n` the node's fields, `ks` its children, `acc` the sum, `H`
  -- the cell's words
  module Term (lok : LitOK) (oV : OpC)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN fl wC n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W)
              (acc : ℕ) (xlt : xN < fl) (alt : acc < fl) (add : Sig) (addA : isAdd add ≡ true) where
    open Loads frm bl st xN fl wC i H xlt using (LOut; module LOut; loads-run; keep)

    -- the cell's own words in memory
    HeapO : Mem → Set
    HeapO m = ∀ {j} → OwnF ks n j → LocState.heapMem (Mem.loc m) (cellLoc i (cellOff wC j)) ≡ just (H j)

    -- ★ what a term's run gives
    record TOut (K : VCode ℕ) (is : List (VIns ℕ)) (v : ℕ) (e₀ : Env) (m₀ : Mem) (R : List ℕ) (t A : ⟦ int ⟧b) (c c′ : ℕ) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl (ldsC xN fl wC R (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ K))) e₀ m₀ st) ≡ vstate frm bl K e′ m′ st
        accE : e′ acc ≡ just (wordOf {int} (t ⊕ A))
        keepE : ∀ y → y < fl → ¬ y ≡ acc → e′ y ≡ e₀ y
        kept : Kept m₀ m′
        stk  : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr   : Tr N (vstate frm bl (ldsC xN fl wC R (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ K))) e₀ m₀ st)
        up   : c ≤ c′

    -- ★★ THE TERM'S RUN
    term-run : ∀ (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
             → ∀ e {t} → Mt (σS ss) e (Bt int) (mbase {int} t) → own ks n e ≡ true → plainE e ≡ true
             → ∀ c {is v c′} → svCE e (envF fl) c ≡ just (is , v ∷ [] , c′) → fl + n ≤ c
             → ∀ K (e₀ : Env) m {A} → e₀ xN ≡ just (cellPtr i) → e₀ acc ≡ just (wordOf {int} A) → HeapO m
             → LocState.halted (Mem.loc m) ≡ false
             → TOut K is v e₀ m (readsF e []) t A c c′
    term-run ss sym-ok e {t} mt ow pl c {is} {v} {c′} eqC flc K e₀ m {A} ex ea hO hm = record
      { N = LOut.N O + (XOut.N X + 1) ; e′ = e₃ ; m′ = XOut.m′ X
      ; run = trans (steps-+ (LOut.N O) (XOut.N X + 1) σ₀) (trans (cong (stepsS P (XOut.N X + 1)) (LOut.run O))
                (trans (steps-+ (XOut.N X) 1 σ₁) (trans (cong (stepsS P 1) (XOut.run X)) (proj₁ (proj₂ OP)))))
      ; accE = trans (cong (λ ws → sets e₂ (acc ∷ []) ws acc) WY) (set-hit e₂ acc (wordOf {int} (t ⊕ A)))
      ; keepE = λ y lt ne → trans (cong (λ ws → sets e₂ (acc ∷ []) ws y) WY)
                  (trans (set-miss e₂ acc _ y ne) (trans (XOut.keep X y (lt-c lt)) (keep O y lt)))
      ; kept = kept-trans (LOut.kept O) (XOut.kept X)
      ; stk = λ f j → trans (XOut.stk X f j) (LOut.stk O f j)
      ; tr = tr-+ (LOut.tr O) (subst (Tr (XOut.N X + 1)) (sym (LOut.run O))
                  (tr-+ (XOut.tr X) (subst (Tr 1) (sym (XOut.run X)) (proj₂ (proj₂ (proj₂ OP))))))
      ; up = XOut.up X
      }
      where
        R = readsF e []
        Kc = vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ K
        σ₀ = vstate frm bl (ldsC xN fl wC R (seqI is Kc)) e₀ m st
        rown : ∀ {k} → k ∈ R → OwnF ks n k
        rown = reads-ownF e ow
        O : LOut R (seqI is Kc) e₀ m
        O = loads-run R (seqI is Kc) e₀ m ex (λ q → hO (rown q)) hm
        e₁ = LOut.e′ O
        m₁ = LOut.m′ O
        σ₁ = vstate frm bl (seqI is Kc) e₁ m₁ st
        lt-c : ∀ {y} → y < fl → y < c
        lt-c lt = Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n fl n) flc)
        -- the fields read, at their names
        es : EnvS (keepS R ss) (envB n fl) e₁
        es = FieldsAt.envS-of fl n ks H ss sym-ok R rown e₁ (LOut.got O)
        bel : BelowE (envB n fl) c
        bel en = Data.Nat.Properties.<-≤-trans (below-envB n fl en) flc
        mtK : Mt (σS (keepS R ss)) e (Bt int) (mbase {int} t)
        mtK = mt-keep {ks} {n} {R} {ss} e [] (λ k q → subst (λ L → has L k ≡ true) (reads-eq e []) q) ow mt
        X : XOut frm bl Kc st e₁ m₁ c (mbase {int} t) is (v ∷ []) c′
        X = Run.xrun lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (keepS R ss) mtK (envB n fl) c (trans (sym (svCE-own e fl c ow)) eqC) pl
              (λ {k} {b} {h′} {n′} → es {k} {b} {h′} {n′}) (λ {k} {n′} → bel {k} {n′}) frm bl Kc st m₁ (Kept.k-hlt (LOut.kept O))
        e₂ = XOut.e′ X
        m₂ = XOut.m′ X
        G = gets-inv e₂ v [] (XOut.get X)
        ev : e₂ v ≡ just (wordOf {int} t)
        ev = trans (proj₁ (proj₂ (proj₂ G))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G))))) (vw-base (XOut.val X {λ _ → nothing})))))
        eacc : e₂ acc ≡ just (wordOf {int} A)
        eacc = trans (XOut.keep X acc (lt-c alt)) (trans (keep O acc alt) ea)
        AR = add-ret add addA t A
        OP = Run.op-run lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) add (proj₁ AR) (proj₁ (proj₂ (proj₂ AR))) (add-cmp add addA) (add-pure add addA)
               frm bl K st e₂ m₂ (v ∷ acc ∷ []) (acc ∷ []) (gets2 e₂ ev eacc) (proj₁ (proj₂ (proj₂ (proj₂ AR)))) (Kept.k-hlt (XOut.kept X))
        WY : proj₁ OP ≡ wordOf {int} (t ⊕ A) ∷ []
        WY = proj₂ (proj₂ (proj₂ (proj₂ AR))) (proj₁ (proj₂ (proj₂ OP)) {λ _ → nothing})
        e₃ = sets e₂ (acc ∷ []) (proj₁ OP)
