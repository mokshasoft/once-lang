-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Writes — plan 0.159, the other tree walks, map B5: ★ A WRITTEN NODE'S OWN WORDS,
-- IN PLACE. The owned map's node block, after its fields are loaded (`TreeWalk.Loads`): each own word it changes
-- (`Lowering.TreeWrite.changed`), its expression's code (`svCE` at the fields' names) run by
-- `Arm.Recursion.Expr.EX.Run.xrun` at the loaded fields' symbols (`TreeWalk.Own.keepS`, as `TreeWalk.TermRun`), its word
-- stored at the field's offset (`TreeWrite.put`); then each moved child's field stored from its source field's name
-- (`goW []`, `moves-run`: a map moves none, a mirror swaps two) (`writes-run`): the cell's changed words written, then
-- the moves (`wrH`), every name below the first fresh one kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
import Data.List.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties
import Data.Empty
import Data.Sum.Base
open import Relation.Nullary using (¬_)
import Relation.Nullary.Decidable.Core
import Data.Unit.Base
import Data.Bool.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.TreeWrite.Writes (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has; own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (readsT; keepS; keep-out; mt-keep; has-∈)
open import Once.LinCore.VCode.Arm.TreeWalk.Env fmt bw using (envB; below-envB; module EC)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.TermRun

module WR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vbase; cellPtr; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; Kept; module Kept)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; seqI-++; gets-inv; OpC; module Run)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; st-step; inb; stM; wh-miss; wh-hit)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF; own-lt; hd-eq; vw-base)
  open Lowering U ncty using (svCE; envF; seqI; module TreeWrite; module TreeNames)
  open EC U ncty using (svCE-own)

  Heap : Set
  Heap = HeapLocation → Maybe W

  private
    ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    ∧-l {true} _ = refl

  -- `x` the node, `i` its cell, `H` its words, `R` the fields loaded, `ss` the node's own symbols
  module Words (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
               (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W) (R : List ℕ) (ss : Syms)
               (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
               (rown : ∀ {k} → k ∈ R → OwnF ks n k) where
    open TreeNames x using (flds)
    open TreeWrite x wC p qs fs using (put; goW; off; src; kid)

    -- the loaded fields at their names
    FA : Env → Set
    FA e = ∀ {k} → k ∈ R → e (flds + k) ≡ just (H k)

    -- ★ each changed word: its expression's value, an own expression of loaded fields
    data WOk : List (ℕ × SV) → Set where
      w[] : WOk []
      w∷  : ∀ {j e ws} (b : Base) (y : ⟦ b ⟧b) → Mt (σS ss) e (Bt b) (mbase y) → own ks n e ≡ true → plainE e ≡ true
          → (∀ k → has (readsT e []) k ≡ true → has R k ≡ true) → kid j ≡ false → WOk ws → WOk ((j , e) ∷ ws)

    -- the writes: each changed field's offset and its new word
    wrs : ∀ {ws} → WOk ws → List (ℕ × W)
    wrs w[] = []
    wrs (w∷ {j} b y _ _ _ _ _ ok) = (j , wordOf y) ∷ wrs ok

    wrH : Heap → List (ℕ × W) → Heap
    wrH hp []             = hp
    wrH hp ((j , w) ∷ ws) = wrH (writeHeapMem hp (cellLoc i (off j)) w) ws

    wh-cong : ∀ {hp hp′ : Heap} → (∀ l → hp l ≡ hp′ l) → ∀ hl w l → writeHeapMem hp hl w l ≡ writeHeapMem hp′ hl w l
    wh-cong {hp} {hp′} e hl w l = cong (λ v → MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ hl l) v w) (e l)

    wrH-cong : ∀ {hp hp′ : Heap} → (∀ l → hp l ≡ hp′ l) → ∀ ws l → wrH hp ws l ≡ wrH hp′ ws l
    wrH-cong e []             l = e l
    wrH-cong e ((j , w) ∷ ws) l = wrH-cong (wh-cong e (cellLoc i (off j)) w) ws l

    -- (the writes read the heap only where they are read)
    wh-pt : ∀ {hp hp′ : Heap} hl w l → hp l ≡ hp′ l → writeHeapMem hp hl w l ≡ writeHeapMem hp′ hl w l
    wh-pt hl w l e = cong (λ v → MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ hl l) v w) e

    wrH-pt : ∀ {hp hp′ : Heap} ws l → hp l ≡ hp′ l → wrH hp ws l ≡ wrH hp′ ws l
    wrH-pt []             l e = e
    wrH-pt {hp} {hp′} ((j , w) ∷ ws) l e = wrH-pt {writeHeapMem hp (cellLoc i (off j)) w} {writeHeapMem hp′ (cellLoc i (off j)) w} ws l (wh-pt {hp} {hp′} (cellLoc i (off j)) w l e)

    -- the writes miss every word at another field's offset; a child's field is not written
    wrH-miss : ∀ (hp : Heap) ws l → (∀ {j w} → (j , w) ∈ ws → ¬ cellLoc i (off j) ≡ l) → wrH hp ws l ≡ hp l
    wrH-miss hp []             l d = refl
    wrH-miss hp ((j , w) ∷ ws) l d =
      trans (wrH-miss (writeHeapMem hp (cellLoc i (off j)) w) ws l (λ m → d (there m))) (wh-miss hp (cellLoc i (off j)) w l (d (here refl)))

    off-inj : ∀ a b → off a ≡ off b → a ≡ b
    off-inj a b q = by (suc a ≡ᵇ wC) (suc b ≡ᵇ wC) refl refl q
      where
        by : ∀ u v → (suc a ≡ᵇ wC) ≡ u → (suc b ≡ᵇ wC) ≡ v → (if u then 0 else suc a) ≡ (if v then 0 else suc b) → a ≡ b
        by true  true  ea eb _ = Data.Nat.Properties.suc-injective
                                   (trans (Data.Nat.Properties.≡ᵇ⇒≡ (suc a) wC (subst Data.Bool.Base.T (sym ea) _))
                                          (sym (Data.Nat.Properties.≡ᵇ⇒≡ (suc b) wC (subst Data.Bool.Base.T (sym eb) _))))
        by true  false ea eb ()
        by false true  ea eb ()
        by false false ea eb e = Data.Nat.Properties.suc-injective e

    loc-inj : ∀ {a b} → cellLoc i a ≡ cellLoc i b → a ≡ b
    loc-inj refl = refl

    -- (a written field, not a child, is not the child `q`'s)
    kid-off : ∀ {j q} → kid j ≡ false → kid q ≡ true → ¬ cellLoc i (off j) ≡ cellLoc i (off q)
    kid-off {j} {q} kj kq e = t≢f (trans (sym kq) (trans (cong kid (sym (off-inj j q (loc-inj e)))) kj))
      where
        t≢f : true ≡ false → Data.Empty.⊥
        t≢f ()

    -- the writes' fields, none a child's
    wrs-kid : ∀ {ws} (ok : WOk ws) {j w} → (j , w) ∈ wrs ok → kid j ≡ false
    wrs-kid w[] ()
    wrs-kid (w∷ b y _ _ _ _ kj ok) (here refl) = kj
    wrs-kid (w∷ b y _ _ _ _ kj ok) (there m) = wrs-kid ok m

    -- the writes' fields: the changed words' fields, in order
    wrs-fst : ∀ {ws} (ok : WOk ws) → map proj₁ (wrs ok) ≡ map proj₁ ws
    wrs-fst w[] = refl
    wrs-fst (w∷ {j} b y _ _ _ _ _ ok) = cong (j ∷_) (wrs-fst ok)

    wrs-in : ∀ {ws} (ok : WOk ws) {j w} → (j , w) ∈ wrs ok → Σ SV λ e → (j , e) ∈ ws
    wrs-in (w∷ {j} {e} b y _ _ _ _ _ ok) (here refl) = e , here refl
    wrs-in (w∷ b y _ _ _ _ _ ok) (there m) = let (e′ , m′) = wrs-in ok m in e′ , there m′

    -- ★ a written field holds its word, the fields distinct
    wrH-hit : ∀ (hp : Heap) (ws : List (ℕ × W)) → Unique (map proj₁ ws) → ∀ {j w} → (j , w) ∈ ws → wrH hp ws (cellLoc i (off j)) ≡ just w
    wrH-hit hp ((j , w) ∷ ws) (u Data.List.Relation.Unary.AllPairs.∷ us) (here refl) =
      trans (wrH-miss (writeHeapMem hp (cellLoc i (off j)) w) ws (cellLoc i (off j))
               (λ {j₂} m q → Data.List.Relation.Unary.All.lookup u (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₁ m)
                               (sym (off-inj j₂ j (loc-inj q)))))
            (wh-hit hp (cellLoc i (off j)) w)
    wrH-hit hp ((j′ , w′) ∷ ws) (u Data.List.Relation.Unary.AllPairs.∷ us) (there m) =
      wrH-hit (writeHeapMem hp (cellLoc i (off j′)) w′) ws us m

    -- ★ what the writes' run gives
    record WOut (code : List (VIns ℕ)) (K : VCode ℕ) (e₀ : Env) (m₀ : Mem) (c : ℕ) {ws} (ok : WOk ws) (mv : List (ℕ × W)) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (seqI code K) e₀ m₀ st) ≡ vstate frm bl K e′ m′ st
        keepE : ∀ y → y < c → e′ y ≡ e₀ y
        heap  : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ wrH (LocState.heapMem (Mem.loc m₀)) (wrs ok ++ mv) l
        al    : Mem.alloc m′ ≡ Mem.alloc m₀
        hlt   : LocState.halted (Mem.loc m′) ≡ false
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr    : Tr N (vstate frm bl (seqI code K) e₀ m₀ st)

    -- a word's code then its store, and the rest's
    put-inv : ∀ j (m : Maybe (List (VIns ℕ) × List ℕ × ℕ)) (k : ℕ → Maybe (List (VIns ℕ) × ℕ)) {code c″}
            → put x j m k ≡ just (code , c″)
            → Σ (List (VIns ℕ)) λ is → Σ ℕ λ v → Σ ℕ λ c′ → Σ (List (VIns ℕ)) λ code′
              → (m ≡ just (is , v ∷ [] , c′)) × (k c′ ≡ just (code′ , c″)) × (code ≡ is ++ vst x (off j) v ∷ code′)
    put-inv j (just (is , v ∷ [] , c′)) k q = go (k c′) refl q
      where
        go : ∀ (r : Maybe (List (VIns ℕ) × ℕ)) → k c′ ≡ r → ∀ {code c″}
           → Data.Maybe.Base.map (λ q′ → is ++ vst x (off j) v ∷ proj₁ q′ , proj₂ q′) r ≡ just (code , c″)
           → Σ (List (VIns ℕ)) λ is′ → Σ ℕ λ v′ → Σ ℕ λ c‴ → Σ (List (VIns ℕ)) λ code′
             → (just (is , v ∷ [] , c′) ≡ just (is′ , v′ ∷ [] , c‴)) × (k c‴ ≡ just (code′ , c″)) × (code ≡ is′ ++ vst x (off j) v′ ∷ code′)
        go (just (code′ , c″)) e refl = is , v , c′ , code′ , refl , e , refl
        go nothing e ()
    put-inv j (just (is , [] , c′)) k ()
    put-inv j (just (is , v ∷ w ∷ ws , c′)) k ()
    put-inv j nothing k ()

    -- ★ the moves: each moved child's field (`mvI`), stored from its source field's name, its word the source's
    mvI : List ℕ
    mvI = filterᵇ (λ j → not (src j ≡ᵇ j)) (p ∷ qs)

    mvW : List ℕ → List (ℕ × W)
    mvW = map (λ j → j , H (src j))

    private
      F : List ℕ → List ℕ
      F = filterᵇ (λ j → not (src j ≡ᵇ j))

      t≢f′ : true ≡ false → Data.Empty.⊥
      t≢f′ ()

      not-T : ∀ b → Data.Bool.Base.T (not b) → b ≡ false
      not-T false _ = refl

    -- (a moved field is moved; a moved child is among the moves)
    fb-src : ∀ js {j} → j ∈ F js → (src j ≡ᵇ j) ≡ false
    fb-src js {j} m = not-T (src j ≡ᵇ j) (proj₂ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′))) {xs = js} m))

    fb-in : ∀ js {q} → q ∈ js → (src q ≡ᵇ q) ≡ false → q ∈ F js
    fb-in js {q} m e = Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′))) m
                         (subst (λ b → Data.Bool.Base.T (not b)) (sym e) Data.Unit.Base.tt)

    mvI-in : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → q ∈ mvI
    mvI-in m e = fb-in (p ∷ qs) m e

    -- (a field not moved is not among the moves' fields; nor among the writes' where it is a child)
    mv-miss : ∀ {q j w} → (src q ≡ᵇ q) ≡ true → (j , w) ∈ mvW mvI → ¬ cellLoc i (off j) ≡ cellLoc i (off q)
    mv-miss {q} {j} {w} e m eqL = t≢f′ (trans (sym e) (subst (λ z → (src z ≡ᵇ z) ≡ false) jq (fb-src (p ∷ qs) (proj₁ (proj₂ X)))))
      where
        X = Data.List.Membership.Propositional.Properties.∈-map⁻ (λ j′ → j′ , H (src j′)) m
        jq : proj₁ X ≡ q
        jq = trans (sym (cong proj₁ (proj₂ (proj₂ X)))) (off-inj j q (loc-inj eqL))

    wm-miss : ∀ {ws} (ok : WOk ws) {q} → kid q ≡ true → (src q ≡ᵇ q) ≡ true → ∀ {j w} → (j , w) ∈ wrs ok ++ mvW mvI → ¬ cellLoc i (off j) ≡ cellLoc i (off q)
    wm-miss ok kq e m = Data.Sum.Base.[ (λ m₁ → kid-off (wrs-kid ok m₁) kq) , (λ m₂ → mv-miss e m₂) ]′
                          (Data.List.Membership.Propositional.Properties.∈-++⁻ (wrs ok) m)

    moves-run : ∀ js c K (e₀ : Env) m → e₀ x ≡ just (cellPtr i) → (∀ {j} → j ∈ js → e₀ (flds + src j) ≡ just (H (src j)))
              → AllocState.freed (Mem.alloc m) (serial i) ≡ false
              → (∀ {j} → j ∈ js → off j < AllocState.block-size (Mem.alloc m) (serial i))
              → LocState.halted (Mem.loc m) ≡ false
              → WOut (map (λ j → vst x (off j) (flds + src j)) js) K e₀ m c w[] (mvW js)
    moves-run [] c K e₀ m ex mve live bnd hm =
      record { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ → refl ; heap = λ _ → refl ; al = refl ; hlt = hm
             ; log = refl ; stk = λ _ _ → refl ; tr = λ _ () }
    moves-run (j ∷ js) c K e₀ m ex mve live bnd hm =
      record
        { N = suc (WOut.N IH) ; e′ = WOut.e′ IH ; m′ = WOut.m′ IH
        ; run = step+ (WOut.N IH) σ₀ σ₁ S (WOut.run IH)
        ; keepE = WOut.keepE IH
        ; heap = WOut.heap IH
        ; al = WOut.al IH
        ; hlt = WOut.hlt IH
        ; log = WOut.log IH
        ; stk = WOut.stk IH
        ; tr = tr-step (λ _ → _) (subst (Tr (WOut.N IH)) (sym S) (WOut.tr IH))
        }
      where
        rest = map (λ j′ → vst x (off j′) (flds + src j′)) js
        σ₀ = vstate frm bl (vst x (off j) (flds + src j) ⨾ seqI rest K) e₀ m st
        m₁ = stM m (cellPtr i) (H (src j)) (cellLoc i (off j))
        σ₁ = vstate frm bl (seqI rest K) e₀ m₁ st
        S : stepS P σ₀ ≡ σ₁
        S = st-step frm bl (seqI rest K) st x (off j) (flds + src j) i e₀ m ex (mve (here refl))
              (inb (Mem.alloc m) i (off j) live (bnd (here refl))) hm
        IH : WOut rest K e₀ m₁ c w[] (mvW js)
        IH = moves-run js c K e₀ m₁ ex (λ jm → mve (there jm)) live (λ jm → bnd (there jm)) hm

    -- (the writes then the moves: the moves on the written heap)
    wrH-++ : ∀ (hp : Heap) A B l → wrH hp (A ++ B) l ≡ wrH (wrH hp A) B l
    wrH-++ hp []             B l = refl
    wrH-++ hp ((j , w) ∷ A) B l = wrH-++ (writeHeapMem hp (cellLoc i (off j)) w) A B l

    -- (the moves miss a word's field)
    mv-word-miss : (∀ {q} → q ∈ p ∷ qs → kid q ≡ true) → ∀ {j} → kid j ≡ false → ∀ {k w} → (k , w) ∈ mvW mvI → ¬ cellLoc i (off k) ≡ cellLoc i (off j)
    mv-word-miss kidP {j} nk {k} m eqL =
      let (k′ , km , ke) = Data.List.Membership.Propositional.Properties.∈-map⁻ (λ j′ → j′ , H (src j′)) m
          kj : k′ ≡ j
          kj = trans (sym (cong proj₁ ke)) (off-inj k j (loc-inj eqL))
      in t≢f′ (trans (sym (kidP (proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′))) {xs = p ∷ qs} (subst (_∈ mvI) kj km))))) nk)

    -- ★ a child's field after the writes and the moves: the walked word at its source field
    kid-src-at : ∀ {ws} (ok : WOk ws) (hp : Heap) → Unique (p ∷ qs) → (∀ {k} → k ∈ p ∷ qs → hp (cellLoc i (off (src k))) ≡ just (H (src k)))
               → ∀ {q} → q ∈ p ∷ qs → kid q ≡ true → wrH hp (wrs ok ++ mvW mvI) (cellLoc i (off q)) ≡ hp (cellLoc i (off (src q)))
    kid-src-at ok hp u hs {q} qm kq = by (src q ≡ᵇ q) refl
      where
        UM : Unique (map proj₁ (mvW mvI))
        UM = subst Unique (sym (trans (sym (Data.List.Properties.map-∘ mvI)) (Data.List.Properties.map-id mvI)))
               (Data.List.Relation.Unary.Unique.Propositional.Properties.filter⁺ (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′))) u)
        by : ∀ b → (src q ≡ᵇ q) ≡ b → wrH hp (wrs ok ++ mvW mvI) (cellLoc i (off q)) ≡ hp (cellLoc i (off (src q)))
        by true  e = trans (wrH-miss hp _ _ (wm-miss ok kq e)) (cong (λ k → hp (cellLoc i (off k))) (sym (Data.Nat.Properties.≡ᵇ⇒≡ (src q) q (subst Data.Bool.Base.T (sym e) Data.Unit.Base.tt))))
        by false e = trans (wrH-++ hp (wrs ok) (mvW mvI) _)
                       (trans (wrH-hit (wrH hp (wrs ok)) (mvW mvI) UM (Data.List.Membership.Propositional.Properties.∈-map⁺ (λ j′ → j′ , H (src j′)) (mvI-in qm e))) (sym (hs qm)))

    -- (a map moves no child: no moves)
    moves-none : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → mvI ≡ []
    moves-none = go (p ∷ qs)
      where
        go : ∀ js → all (λ j → src j ≡ᵇ j) js ≡ true → filterᵇ (λ j → not (src j ≡ᵇ j)) js ≡ []
        go []       _ = refl
        go (j ∷ js) a = by (src j ≡ᵇ j) refl a
          where
            by : ∀ b → (src j ≡ᵇ j) ≡ b → b ∧ all (λ j′ → src j′ ≡ᵇ j′) js ≡ true → filterᵇ (λ j′ → not (src j′ ≡ᵇ j′)) (j ∷ js) ≡ []
            by true  q a′ = trans (Data.List.Properties.filter-reject (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′)))
                                     (λ t → subst (λ z → Data.Bool.Base.T (not z)) q t)) (go js a′)
            by false q ()

    -- ★★ THE WRITES' RUN
    writes-run : (∀ {j} → j ∈ mvI → src j < n)
               → ∀ ws (ok : WOk ws) c {code c″} → goW ws c ≡ just (code , c″) → flds + n ≤ c
               → ∀ K (e₀ : Env) m → e₀ x ≡ just (cellPtr i) → FA e₀ → (∀ {j} → j ∈ mvI → e₀ (flds + src j) ≡ just (H (src j)))
               → AllocState.freed (Mem.alloc m) (serial i) ≡ false
               → (∀ {j e} → (j , e) ∈ ws → off j < AllocState.block-size (Mem.alloc m) (serial i))
               → (∀ {j} → j ∈ mvI → off j < AllocState.block-size (Mem.alloc m) (serial i))
               → LocState.halted (Mem.loc m) ≡ false
               → WOut code K e₀ m c ok (mvW mvI)
    writes-run mvlt [] w[] c {code} q flc K e₀ m ex fa mve live bnd bndK hm =
      subst (λ cd → WOut cd K e₀ m c w[] (mvW mvI)) (cong proj₁ (just-inj q)) (moves-run mvI c K e₀ m ex mve live bndK hm)
      where
        just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
        just-inj refl = refl
    writes-run mvlt ((j , e) ∷ ws) (w∷ b y mt ow pl rd kj ok) c {code} {c″} q flc K e₀ m ex fa mve live bnd bndK hm =
      subst (λ cd → WOut cd K e₀ m c (w∷ b y mt ow pl rd kj ok) (mvW mvI)) (sym CE)
        (record
          { N = XOut.N X + suc (WOut.N IH) ; e′ = WOut.e′ IH ; m′ = WOut.m′ IH
          ; run = trans (steps-+ (XOut.N X) (suc (WOut.N IH)) σ₀)
                    (trans (cong (stepsS P (suc (WOut.N IH))) RX) (step+ (WOut.N IH) σ₂ σ₃ S (WOut.run IH)))
          ; keepE = λ y lt → trans (WOut.keepE IH y (Data.Nat.Properties.<-≤-trans lt (XOut.up X))) (XOut.keep X y lt)
          ; heap = λ l → trans (WOut.heap IH l) (wrH-cong (wh-cong (Kept.k-heap (XOut.kept X)) (cellLoc i (off j)) (wordOf y)) (wrs ok ++ mvW mvI) l)
          ; al = trans (WOut.al IH) (Kept.k-al (XOut.kept X))
          ; hlt = WOut.hlt IH
          ; log = trans (WOut.log IH) (Kept.k-log (XOut.kept X))
          ; stk = λ f j′ → trans (WOut.stk IH f j′) (XOut.stk X f j′)
          ; tr = tr-+ (subst (Tr (XOut.N X)) (cong (λ cd → vstate frm bl cd e₀ m st) (sym CD)) (XOut.tr X))
                      (subst (Tr (suc (WOut.N IH))) (sym RX)
                             (tr-step (λ _ → _) (subst (Tr (WOut.N IH)) (sym S) (WOut.tr IH))))
          })
      where
        PI = put-inv j (svCE e (envF flds) c) (goW ws) q
        is = proj₁ PI
        v = proj₁ (proj₂ PI)
        c′ = proj₁ (proj₂ (proj₂ PI))
        code′ = proj₁ (proj₂ (proj₂ (proj₂ PI)))
        eqC = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ PI))))
        eqR = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ PI)))))
        CE : code ≡ is ++ vst x (off j) v ∷ code′
        CE = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ PI)))))
        Kv = vst x (off j) v ⨾ seqI code′ K
        CD : seqI (is ++ vst x (off j) v ∷ code′) K ≡ seqI is Kv
        CD = seqI-++ is (vst x (off j) v ∷ code′) K
        σ₀ = vstate frm bl (seqI (is ++ vst x (off j) v ∷ code′) K) e₀ m st
        lt-c : ∀ {y} → y < flds + n → y < c
        lt-c lt = Data.Nat.Properties.<-≤-trans lt flc
        fk-lt : ∀ {k} → k ∈ R → flds + k < c
        fk-lt kR = lt-c (Data.Nat.Properties.+-monoʳ-< flds (own-lt {ks} {n} (rown kR)))
        x-lt : x < c
        x-lt = lt-c (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5}))
                                                  (Data.Nat.Properties.m≤m+n flds n))
        es : EnvS (keepS R ss) (envB n flds) e₀
        es {k} {b′} {h} {x′} q′ en = by (k <ᵇ n) refl en
          where
            ko = keep-out R ss q′
            kR : k ∈ R
            kR = has-∈ R k (proj₂ ko)
            by : ∀ z → (k <ᵇ n) ≡ z → (if z then just (flds + k) else nothing) ≡ just x′ → e₀ x′ ≡ just (wordOf h)
            by true  _ refl = trans (fa kR) (cong just (sym-ok (proj₁ ko) (rown kR)))
            by false _ ()
        bel : BelowE (envB n flds) c
        bel en = Data.Nat.Properties.<-≤-trans (below-envB n flds en) flc
        mtK : Mt (σS (keepS R ss)) e (Bt b) (mbase y)
        mtK = mt-keep {ks} {n} {R} {ss} e [] rd ow mt
        X : XOut frm bl Kv st e₀ m c (mbase y) is (v ∷ []) c′
        X = Run.xrun lok (λ {s} {x″} {y₀} → oV {s} {x″} {y₀}) (keepS R ss) mtK (envB n flds) c (trans (sym (svCE-own e flds c ow)) eqC) pl
              (λ {k} {b′} {h′} {n′} → es {k} {b′} {h′} {n′}) (λ {k} {n′} → bel {k} {n′}) frm bl Kv st m hm
        e₂ = XOut.e′ X
        m₂ = XOut.m′ X
        RX : stepsS P (XOut.N X) σ₀ ≡ vstate frm bl Kv e₂ m₂ st
        RX = trans (cong (λ cd → stepsS P (XOut.N X) (vstate frm bl cd e₀ m st)) CD) (XOut.run X)
        G = gets-inv e₂ v [] (XOut.get X)
        ev : e₂ v ≡ just (wordOf y)
        ev = trans (proj₁ (proj₂ (proj₂ G))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G))))) (vw-base (XOut.val X {λ _ → nothing})))))
        x₂ : e₂ x ≡ just (cellPtr i)
        x₂ = trans (XOut.keep X x x-lt) ex
        al₂ = Kept.k-al (XOut.kept X)
        σ₂ = vstate frm bl Kv e₂ m₂ st
        m₃ = stM m₂ (cellPtr i) (wordOf y) (cellLoc i (off j))
        σ₃ = vstate frm bl (seqI code′ K) e₂ m₃ st
        S : stepS P σ₂ ≡ σ₃
        S = st-step frm bl (seqI code′ K) st x (off j) v i e₂ m₂ x₂ ev
              (inb (Mem.alloc m₂) i (off j) (trans (cong (λ al → AllocState.freed al (serial i)) al₂) live)
                   (subst (λ al → off j < AllocState.block-size al (serial i)) (sym al₂) (bnd (here refl))))
              (Kept.k-hlt (XOut.kept X))
        IH : WOut code′ K e₂ m₃ c′ ok (mvW mvI)
        IH = writes-run mvlt ws ok c′ eqR (Data.Nat.Properties.≤-trans flc (XOut.up X)) K e₂ m₃ x₂
               (λ kR → trans (XOut.keep X _ (fk-lt kR)) (fa kR))
               (λ jm → trans (XOut.keep X _ (lt-c (Data.Nat.Properties.+-monoʳ-< flds (mvlt jm)))) (mve jm))
               (trans (cong (λ al → AllocState.freed al (serial i)) al₂) live)
               (λ mem → subst (λ al → off _ < AllocState.block-size al (serial i)) (sym al₂) (bnd (there mem)))
               (λ mem → subst (λ al → off _ < AllocState.block-size al (serial i)) (sym al₂) (bndK mem))
               (Kept.k-hlt (XOut.kept X))
