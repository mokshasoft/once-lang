-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyWord — plan 0.159, the other tree walks, map B27: ★ ONE WORD OF THE LENT COPY
-- (`Lowering.TreeWrite.intoCopy`'s step): the fields the word's expression reads and not read before loaded (`loads`,
-- `Loads.LD.loads-run`), the expression's code (`Recursion.Expr.EX.Run.xrun`), its word stored at the field of the
-- copy `m` (`word-run`); the code's inversion (`into-inv`), the copy's words (`CWOk`, `wrC`). `CopyWrites` runs them all.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ)
open import Data.Bool.ListAction using (any)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
import Data.List.Properties
import Data.List.Membership.Propositional.Properties
import Data.Empty
import Data.Bool.Base
import Relation.Nullary.Decidable.Core
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)
import Once.Memory.HeapAddress

module Once.LinCore.VCode.Arm.TreeWrite.CopyWord (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-unit; sv-pair; sv-inl; sv-inr; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has; own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (readsT; keepS; keep-out; mt-keep; has-∈; reads-own; has-++ˡ)
open import Once.LinCore.VCode.Arm.TreeWalk.Env fmt bw using (envB; below-envB; module EC)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWalk.Loads

private
  ∨-l : ∀ a {b} → a ≡ true → a ∨ b ≡ true
  ∨-l true _ = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  ≡ᵇ-refl : ∀ z → (z ≡ᵇ z) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc z) = ≡ᵇ-refl z

  in-has : ∀ {L : List ℕ} {k} → k ∈ L → has L k ≡ true
  in-has {y ∷ ys} {k} (here refl) = ∨-l (k ≡ᵇ k) (≡ᵇ-refl k)
  in-has {y ∷ ys} {k} (there m′) = ∨-r (k ≡ᵇ y) (in-has m′)

  has-++ʳ : ∀ xs ys k → has ys k ≡ true → has (xs ++ ys) k ≡ true
  has-++ʳ []       ys k h = h
  has-++ʳ (x ∷ xs) ys k h = ∨-r (k ≡ᵇ x) (has-++ʳ xs ys k h)

  -- a read not missing is had
  in-missing : ∀ (have : List ℕ) (L : List ℕ) {k} → k ∈ L
             → (k ∈ filterᵇ (λ i → not (any (i ≡ᵇ_) have)) L) ⊎ (k ∈ have)
  in-missing have L {k} km = by (any (k ≡ᵇ_) have) refl
    where
      by : ∀ b → any (k ≡ᵇ_) have ≡ b → (k ∈ filterᵇ (λ i → not (any (i ≡ᵇ_) have)) L) ⊎ (k ∈ have)
      by true  q = inj₂ (has-∈ have k q)
      by false q = inj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (any (i ≡ᵇ_) have))) km
                           (subst (λ z → Data.Bool.Base.T (not z)) (sym q) _))

module CR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; Kept; module Kept)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; seqI-++; gets-inv; OpC; module Run)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; st-step; inb; stM; wh-miss; wh-hit)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF; hd-eq; vw-base)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC; module Loads)
  open Lowering U ncty using (svCE; envF; seqI; readsF; module TreeWrite; module TreeNames)
  open EC U ncty using (svCE-own)

  Heap : Set
  Heap = HeapLocation → Maybe W

  hpOf : Mem → Heap
  hpOf m = LocState.heapMem (Mem.loc m)

  -- `x` the walked node, `i` its cell, `H` its words, `ss` its own symbols, `c` the copy's cell
  module Copy (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W) (ss : Syms)
              (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (c : Id) where
    open TreeNames x using (flds; acc)
    open TreeWrite x wC p qs fs using (intoCopy; off; kid; loads; missing)

    -- the fields `R` loaded at their names
    FA : List ℕ → Env → Set
    FA R e = ∀ {k} → k ∈ R → e (flds + k) ≡ just (H k)

    -- ★ each word: its expression's value, an own expression
    data CWOk : List (ℕ × SV) → Set where
      c[] : CWOk []
      c∷  : ∀ {j e ws} (b : Base) (y : ⟦ b ⟧b) → Mt (σS ss) e (Bt b) (mbase y) → own ks n e ≡ true → plainE e ≡ true
          → kid j ≡ false → CWOk ws → CWOk ((j , e) ∷ ws)

    -- the stores: each word field's offset and its word
    cwrs : ∀ {ws} → CWOk ws → List (ℕ × W)
    cwrs c[] = []
    cwrs (c∷ {j} b y _ _ _ _ ok) = (j , wordOf y) ∷ cwrs ok

    wrC : Heap → List (ℕ × W) → Heap
    wrC hp []             = hp
    wrC hp ((j , w) ∷ ws) = wrC (writeHeapMem hp (cellLoc c (off j)) w) ws

    wh-pt : ∀ {hp hp′ : Heap} hl w l → hp l ≡ hp′ l → writeHeapMem hp hl w l ≡ writeHeapMem hp′ hl w l
    wh-pt hl w l e = cong (λ v → MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ hl l) v w) e

    wrC-cong : ∀ {hp hp′ : Heap} → (∀ l → hp l ≡ hp′ l) → ∀ ws l → wrC hp ws l ≡ wrC hp′ ws l
    wrC-cong e []             l = e l
    wrC-cong {hp} {hp′} e ((j , w) ∷ ws) l = wrC-cong {writeHeapMem hp (cellLoc c (off j)) w} {writeHeapMem hp′ (cellLoc c (off j)) w} (λ l′ → wh-pt {hp} {hp′} (cellLoc c (off j)) w l′ (e l′)) ws l

    -- the stores miss every other cell
    wrC-miss : ∀ (hp : Heap) ws l → (∀ {j} → ¬ cellLoc c (off j) ≡ l) → wrC hp ws l ≡ hp l
    wrC-miss hp []             l d = refl
    wrC-miss hp ((j , w) ∷ ws) l d = trans (wrC-miss (writeHeapMem hp (cellLoc c (off j)) w) ws l d) (wh-miss hp (cellLoc c (off j)) w l d)

    -- (the code of a word: its missing fields' loads, its expression's code, its store, the rest's)
    record Inv (have : List ℕ) (j : ℕ) (e : SV) (ws : List (ℕ × SV)) (cc : ℕ) (code : List (VIns ℕ)) (c″ : ℕ) : Set where
      field
        is    : List (VIns ℕ)
        v     : ℕ
        c′    : ℕ
        code′ : List (VIns ℕ)
        eqC   : svCE e (envF flds) cc ≡ just (is , v ∷ [] , c′)
        eqR   : intoCopy (have ++ readsF e []) ws c′ ≡ just (code′ , c″)
        CE    : code ≡ loads (missing have (readsF e [])) ++ is ++ vst acc (off j) v ∷ code′

    into-inv : ∀ have j e ws cc {code c″} → intoCopy have ((j , e) ∷ ws) cc ≡ just (code , c″) → Inv have j e ws cc code c″
    into-inv have j e ws cc q = go (svCE e (envF flds) cc) refl q
      where
        go : ∀ r → svCE e (envF flds) cc ≡ r → ∀ {code c″}
           → Data.Maybe.Base.map (λ q′ → loads (missing have (readsF e [])) ++ proj₁ q′ , proj₂ q′) (TreeWrite.put x wC p qs fs acc j r (intoCopy (have ++ readsF e []) ws)) ≡ just (code , c″)
           → Inv have j e ws cc code c″
        go (just (is , v ∷ [] , c′)) eq q′ = go2 (intoCopy (have ++ readsF e []) ws c′) refl q′
          where
            go2 : ∀ r′ → intoCopy (have ++ readsF e []) ws c′ ≡ r′ → ∀ {code c″}
                → Data.Maybe.Base.map (λ q″ → loads (missing have (readsF e [])) ++ proj₁ q″ , proj₂ q″)
                    (Data.Maybe.Base.map (λ q″ → is ++ vst acc (off j) v ∷ proj₁ q″ , proj₂ q″) r′) ≡ just (code , c″)
                → Inv have j e ws cc code c″
            go2 (just (code′ , c″)) e₂ refl = record { is = is ; v = v ; c′ = c′ ; code′ = code′ ; eqC = eq ; eqR = e₂ ; CE = refl }
            go2 nothing e₂ ()
        go (just (is , [] , c′)) eq ()
        go (just (is , v ∷ w ∷ ws′ , c′)) eq ()
        go nothing eq ()

    rTF : ∀ e r → readsT e r ≡ readsF e r
    rTF (sv-var i) r = refl
    rTF (sv-pair a b) r = trans (cong (readsT b) (rTF a r)) (rTF b (readsF a r))
    rTF (sv-op s a) r = rTF a r
    rTF sv-unit r = refl
    rTF (sv-inl _) r = refl
    rTF (sv-inr _) r = refl
    rTF sv-hidden r = refl
    rTF (sv-lit _) r = refl
    rTF (sv-lam1 _ _ _) r = refl
    rTF (sv-lamω _ _ _) r = refl
    rTF (sv-lamωᶜ _ _ _) r = refl
    rTF (sv-ct _) r = refl
    rTF (sv-in _) r = refl
    rTF (sv-cond _ _ _) r = refl
    rTF (sv-app _ _) r = refl

    filt-sub : ∀ (f : ℕ → Bool) (L : List ℕ) {k} → k ∈ filterᵇ f L → k ∈ L
    filt-sub f L m = proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (f i)) m)

    -- an own expression reads own fields
    rown-e : ∀ e → own ks n e ≡ true → ∀ {k} → k ∈ readsF e [] → OwnF ks n k
    rown-e e ow {k} km = by (reads-own e [] k ow (subst (λ l → has l k ≡ true) (sym (rTF e [])) (in-has km)))
      where
        by : (has [] k ≡ true) ⊎ OwnF ks n k → OwnF ks n k
        by (inj₁ ())
        by (inj₂ o) = o

    own-lt : ∀ {k} → OwnF ks n k → k < n
    own-lt {k} o = Data.Nat.Properties.<ᵇ⇒< k n (subst Data.Bool.Base.T (sym (∧-l′ o)) _)
      where
        ∧-l′ : ∀ {a b} → a ∧ b ≡ true → a ≡ true
        ∧-l′ {true} _ = refl

    -- (the loads, as the walk's)
    loads-ldsC : ∀ L K → seqI (loads L) K ≡ ldsC x flds wC L K
    loads-ldsC []       K = refl
    loads-ldsC (j ∷ L) K = cong (_ ⨾_) (loads-ldsC L K)

    -- ★ what one word's run gives
    record W1 (cd : VCode ℕ) (K : VCode ℕ) (e₀ : Env) (m₀ : Mem) (R : List ℕ) (j : ℕ) (w : W) (cc c′ : ℕ) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl K e′ m′ st
        keepE : ∀ y → y < flds → e′ y ≡ e₀ y
        fa    : FA R e′
        heap  : ∀ l → hpOf m′ l ≡ writeHeapMem (hpOf m₀) (cellLoc c (off j)) w l
        al    : Mem.alloc m′ ≡ Mem.alloc m₀
        hlt   : LocState.halted (Mem.loc m′) ≡ false
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : ∀ f j′ → LocState.stackMem (Mem.loc m′) f j′ ≡ LocState.stackMem (Mem.loc m₀) f j′
        tr    : Tr N (vstate frm bl cd e₀ m₀ st)
        up    : cc ≤ c′

    -- ★★ ONE WORD'S RUN
    word-run : ∀ have j e b (y : ⟦ b ⟧b) → Mt (σS ss) e (Bt b) (mbase y) → own ks n e ≡ true → plainE e ≡ true
             → ∀ cc {is v c′} → svCE e (envF flds) cc ≡ just (is , v ∷ [] , c′) → flds + n ≤ cc
             → (∀ {k} → k ∈ have → OwnF ks n k)
             → ∀ K (e₀ : Env) m → e₀ x ≡ just (cellPtr i) → e₀ acc ≡ just (cellPtr c) → FA have e₀
             → (∀ {k} → OwnF ks n k → hpOf m (cellLoc i (off k)) ≡ just (H k))
             → AllocState.freed (Mem.alloc m) (serial c) ≡ false → off j < AllocState.block-size (Mem.alloc m) (serial c)
             → LocState.halted (Mem.loc m) ≡ false
             → W1 (ldsC x flds wC (missing have (readsF e [])) (seqI is (vst acc (off j) v ⨾ K))) K e₀ m (have ++ readsF e []) j (wordOf y) cc c′
    word-run have j e b y mt ow pl cc {is} {v} {c′} eqC flc rh K e₀ m ex ea fa hw live bnd hm = record
      { N = LN + (XOut.N X + 1) ; e′ = e₂ ; m′ = m₃
      ; run = trans (steps-+ LN (XOut.N X + 1) σ₀)
                (trans (cong (stepsS P (XOut.N X + 1)) (LOut.run LR))
                  (trans (steps-+ (XOut.N X) 1 σ₁) (trans (cong (stepsS P 1) (XOut.run X)) (cong (stepsS P 0) S))))
      ; keepE = λ y′ lt → trans (XOut.keep X y′ (lt-cc′ lt)) (LD′.keep LR y′ lt)
      ; fa = λ {k} kR → trans (XOut.keep X (flds + k) (lt-cc (rR kR))) (fa₁ kR)
      ; heap = λ l → wh-pt {hpOf m₂} {hpOf m} (cellLoc c (off j)) (wordOf y) l (h₂ l)
      ; al = al₂
      ; hlt = Kept.k-hlt (XOut.kept X)
      ; log = trans (Kept.k-log (XOut.kept X)) (Kept.k-log (LOut.kept LR))
      ; stk = λ f j′ → trans (XOut.stk X f j′) (LOut.stk LR f j′)
      ; tr = tr-+ {LN} {XOut.N X + 1} {σ₀} (LOut.tr LR)
               (subst (Tr (XOut.N X + 1)) (sym (LOut.run LR))
                 (tr-+ {XOut.N X} {1} {σ₁} (XOut.tr X) (subst (Tr 1) (sym (XOut.run X)) (tr-step (λ _ → _) (λ _ ())))))
      ; up = XOut.up X
      }
      where
        L = missing have (readsF e [])
        R = have ++ readsF e []
        Kv = vst acc (off j) v ⨾ K
        σ₀ = vstate frm bl (ldsC x flds wC L (seqI is Kv)) e₀ m st
        xlt : x < flds
        xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})
        module LD′ = Loads frm bl st x flds wC i H xlt
        open LD′ using (LOut; module LOut)
        rL : ∀ {k} → k ∈ L → OwnF ks n k
        rL km = rown-e e ow (filt-sub (λ i′ → not (any (i′ ≡ᵇ_) have)) (readsF e []) km)
        LR : LOut L (seqI is Kv) e₀ m
        LR = LD′.loads-run L (seqI is Kv) e₀ m ex (λ km → hw (rL km)) hm
        LN = LOut.N LR
        e₁ = LOut.e′ LR
        m₁ = LOut.m′ LR
        σ₁ = vstate frm bl (seqI is Kv) e₁ m₁ st
        lt-cc : ∀ {k} → OwnF ks n k → flds + k < cc
        lt-cc o = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< flds (own-lt o)) flc
        lt-cc′ : ∀ {y′} → y′ < flds → y′ < cc
        lt-cc′ lt = Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc)
        haveCase : ∀ {k} → k ∈ have → e₁ (flds + k) ≡ just (H k)
        haveCase {k} km = by (LOut.oth LR (flds + k))
          where
            by : (e₁ (flds + k) ≡ e₀ (flds + k)) ⊎ (Σ ℕ λ j′ → (j′ ∈ L) × (flds + k ≡ flds + j′) × (e₁ (flds + k) ≡ just (H j′))) → e₁ (flds + k) ≡ just (H k)
            by (inj₁ eq) = trans eq (fa km)
            by (inj₂ (j′ , _ , eq , w)) = trans w (cong (λ z → just (H z)) (sym (Data.Nat.Properties.+-cancelˡ-≡ flds k j′ eq)))
        fa₁ : FA R e₁
        fa₁ {k} km = by (Data.List.Membership.Propositional.Properties.∈-++⁻ have km)
          where
            by : (k ∈ have) ⊎ (k ∈ readsF e []) → e₁ (flds + k) ≡ just (H k)
            by (inj₁ kh) = haveCase kh
            by (inj₂ kr) = by2 (in-missing have (readsF e []) kr)
              where
                by2 : (k ∈ L) ⊎ (k ∈ have) → e₁ (flds + k) ≡ just (H k)
                by2 (inj₁ kl) = LOut.got LR kl
                by2 (inj₂ kh) = haveCase kh
        rR : ∀ {k} → k ∈ R → OwnF ks n k
        rR {k} km = by (Data.List.Membership.Propositional.Properties.∈-++⁻ have km)
          where
            by : (k ∈ have) ⊎ (k ∈ readsF e []) → OwnF ks n k
            by (inj₁ kh) = rh kh
            by (inj₂ kr) = rown-e e ow kr
        es : EnvS (keepS R ss) (envB n flds) e₁
        es {k} {b′} {h} {x′} q′ en = by (k <ᵇ n) refl en
          where
            ko = keep-out R ss q′
            kR : k ∈ R
            kR = has-∈ R k (proj₂ ko)
            by : ∀ z → (k <ᵇ n) ≡ z → (if z then just (flds + k) else nothing) ≡ just x′ → e₁ x′ ≡ just (wordOf h)
            by true  _ refl = trans (fa₁ kR) (cong just (sym-ok (proj₁ ko) (rR kR)))
            by false _ ()
        bel : BelowE (envB n flds) cc
        bel en = Data.Nat.Properties.<-≤-trans (below-envB n flds en) flc
        mtK : Mt (σS (keepS R ss)) e (Bt b) (mbase y)
        mtK = mt-keep {ks} {n} {R} {ss} e [] (λ k h → has-++ʳ have (readsF e []) k (subst (λ l → has l k ≡ true) (rTF e []) h)) ow mt
        X : XOut frm bl Kv st e₁ m₁ cc (mbase y) is (v ∷ []) c′
        X = Run.xrun lok (λ {s} {x″} {y₀} → oV {s} {x″} {y₀}) (keepS R ss) mtK (envB n flds) cc (trans (sym (svCE-own e flds cc ow)) eqC) pl
              (λ {k} {b′} {h′} {n′} → es {k} {b′} {h′} {n′}) (λ {k} {n′} → bel {k} {n′}) frm bl Kv st m₁ (Kept.k-hlt (LOut.kept LR))
        e₂ = XOut.e′ X
        m₂ = XOut.m′ X
        G′ = gets-inv e₂ v [] (XOut.get X)
        ev : e₂ v ≡ just (wordOf y)
        ev = trans (proj₁ (proj₂ (proj₂ G′))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G′))))) (vw-base (XOut.val X {λ _ → nothing})))))
        accl : acc < flds
        accl = Data.Nat.Properties.+-monoˡ-< x {4} {6} (Data.Nat.Properties.<-trans (Data.Nat.Properties.n<1+n 4) (Data.Nat.Properties.n<1+n 5))
        acc₂ : e₂ acc ≡ just (cellPtr c)
        acc₂ = trans (XOut.keep X acc (lt-cc′ accl)) (trans (LD′.keep LR acc accl) ea)
        al₂ : Mem.alloc m₂ ≡ Mem.alloc m
        al₂ = trans (Kept.k-al (XOut.kept X)) (Kept.k-al (LOut.kept LR))
        h₂ : ∀ l → hpOf m₂ l ≡ hpOf m l
        h₂ l = trans (Kept.k-heap (XOut.kept X) l) (Kept.k-heap (LOut.kept LR) l)
        σ₂ = vstate frm bl Kv e₂ m₂ st
        m₃ = stM m₂ (cellPtr c) (wordOf y) (cellLoc c (off j))
        S : stepS P σ₂ ≡ vstate frm bl K e₂ m₃ st
        S = st-step frm bl K st acc (off j) v c e₂ m₂ acc₂ ev
              (inb (Mem.alloc m₂) c (off j) (trans (cong (λ al → AllocState.freed al (serial c)) al₂) live)
                   (subst (λ al → off j < AllocState.block-size al (serial c)) (sym al₂) bnd))
              (Kept.k-hlt (XOut.kept X))
