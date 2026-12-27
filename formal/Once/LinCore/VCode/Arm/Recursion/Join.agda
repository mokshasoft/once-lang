-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Join — plan 0.159 arm 2 B (R4c): ★ A CHILD'S JOIN. `TreeRecCode.joinC` gives a
-- child's join three pieces of code: the call path's (its cuts' words, `fieldsLast`, then moved to the join's names),
-- the nil path's (the cuts folded at nil, `nilOf`, moved the same), and the code past the join (the expressions over
-- the held words and the cuts). `JoinV`: the pieces, from `joinC`'s answer. `wmRun`: a path's words, then its moves:
-- the join's names hold the cuts' words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Join (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (MV; Id)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK; moved)
import Once.LinCore.VCode.Arm.Recursion.Moves
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Push

module JN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepsS)
  open Lowering U ncty using (seqI; readsF; module TreeRecCode)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; seqI-++; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Moves.MV fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (movC; moves′-eq; MovesOut; moves-run)
  module SLM = Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module SWM = Once.LinCore.VCode.Arm.Recursion.SunkWords.SW fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open SLM using (RO; ro-trans; ro-refl; VWs)

  W : Set
  W = StoredValue FS

  gets-len′ : ∀ (e : Env) ns {ws′} → gets e ns ≡ just ws′ → length ws′ ≡ length ns
  gets-len′ e [] refl = refl
  gets-len′ e (n ∷ ns) q = byG (Once.LinCore.VCode.Arm.Recursion.Push.PP.gets-inv fmt ans bw {FS} U ncty wordOf ldConst fr Pv e n ns q)
    where
      byG : (Σ W λ w′ → Σ (List W) λ ws″ → (_ ≡ w′ ∷ ws″) × (e n ≡ just w′) × (gets e ns ≡ just ws″)) → _
      byG (w′ , ws″ , refl , _ , eg) = cong suc (gets-len′ e ns eg)

  module _ (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) where
    module TR = TreeRecCode own xT wC w ks g nils nodes

    ------------------------------------------------------------------
    -- 1. The join's pieces
    ------------------------------------------------------------------

    record JoinV (k : ℕ) (hsC hsN : List ℕ) (rs cs : List SV) (fr₀ : ℕ) (cc nc rc : List (VIns ℕ)) (rn : List ℕ) (fr′ : ℕ) : Set where
      field
        ccW ncW : List (VIns ℕ)
        cN nN   : List ℕ
        frc frn : ℕ
        eC : TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀ ≡ just (ccW , cN , frc)
        eN : TR.words frc hsN [] (map (TR.nilOf k) cs) (frc + wC) ≡ just (ncW , nN , frn)
        eR : TR.words TR.sym (hsN ++ TR.joinN hsN cN nN) [] rs frn ≡ just (rc , rn , fr′)
        ecc : cc ≡ ccW ++ TR.moves′ (TR.joinN hsN cN nN) cN
        enc : nc ≡ ncW ++ TR.moves′ (TR.joinN hsN cN nN) nN

    private
      bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m Data.Maybe.Base.>>= k) ≡ just y → Σ X λ x → m ≡ just x
      bind-inv (just x) q = x , refl
      bind-inv nothing ()

      bind-k : ∀ {X Y : Set} (m : Maybe X) {x} {k : X → Maybe Y} {y} → m ≡ just x → (m Data.Maybe.Base.>>= k) ≡ just y → k x ≡ just y
      bind-k (just x) refl q = q

      map-inv : ∀ {X Y : Set} {f : X → Y} (m : Maybe X) {y} → Data.Maybe.Base.map f m ≡ just y → Σ X λ x → (m ≡ just x) × (f x ≡ y)
      map-inv (just x) refl = x , refl , refl
      map-inv nothing ()

      ×-inj : ∀ {a b c a′ b′ c′ : List (VIns ℕ)} {d d′ : List ℕ} {e e′ : ℕ}
            → _≡_ {A = List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ} (a , b , c , d , e) (a′ , b′ , c′ , d′ , e′)
            → (a ≡ a′) × (b ≡ b′) × (c ≡ c′) × (d ≡ d′) × (e ≡ e′)
      ×-inj refl = refl , refl , refl , refl , refl

    -- ★ the join's pieces, from its code
    joinV : ∀ k hsC hsN rs cs fr₀ {cc nc rc rn fr′} → TR.joinC k hsC hsN (rs , cs) fr₀ ≡ just (cc , nc , rc , rn , fr′)
          → JoinV k hsC hsN rs cs fr₀ cc nc rc rn fr′
    joinV k hsC hsN rs cs fr₀ q =
      let ((ccW , cN , frc) , eC) = bind-inv (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀) q
          q₁ = bind-k (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀) eC q
          ((ncW , nN , frn) , eN) = bind-inv (TR.words frc hsN [] (map (TR.nilOf k) cs) (frc + wC)) q₁
          q₂ = bind-k (TR.words frc hsN [] (map (TR.nilOf k) cs) (frc + wC)) eN q₁
          t = TR.joinN hsN cN nN
          ((rc′ , rn′ , fr″) , eR , ef) = map-inv (TR.words TR.sym (hsN ++ t) [] rs frn) q₂
          (e1 , e2 , e3 , e4 , e5) = ×-inj ef
      in record { ccW = ccW ; ncW = ncW ; cN = cN ; nN = nN ; frc = frc ; frn = frn ; eC = eC ; eN = eN
                ; eR = subst (λ r → TR.words TR.sym (hsN ++ t) [] rs frn ≡ just r) (cong₃ e3 e4 e5) eR
                ; ecc = sym e1 ; enc = sym e2 }
      where
        cong₃ : ∀ {a a′ : List (VIns ℕ)} {b b′ : List ℕ} {c c′ : ℕ} → a ≡ a′ → b ≡ b′ → c ≡ c′ → (a , b , c) ≡ (a′ , b′ , c′)
        cong₃ refl refl refl = refl

    ------------------------------------------------------------------
    -- 2. ★ A path into the join: its words, then its moves
    ------------------------------------------------------------------

    module Path (fb : ℕ) (ci : Id) (fw : ℕ → W) (FA : List ℕ) (lok : LitOK) (oV : OpC) (ss : Syms) (hs : List ℕ) (Rd : ℕ → Set) where
      open SWM.Words own xT wC w ks g nils nodes fb ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss hs Rd

      record WMOut (frm : ℕ) bl (k : VCode ℕ) st (e : Env) (m : Mem) (fr₀ : ℕ) (avs : List (Σ LTy MV)) (is : List (VIns ℕ)) (rs t : List ℕ) (fr′ : ℕ) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS Pv N (vstate frm bl (seqI (is ++ TR.moves′ t rs) k) e m st) ≡ vstate frm bl k e′ m′ st
          ws   : List W
          get  : gets e′ t ≡ just ws
          vals : VWs avs ws
          keep : ∀ n → n < fr₀ → NFa n → ¬ (n ∈ t) → e′ n ≡ e n
          ro   : RO m m′
          tr   : Tr N (vstate frm bl (seqI (is ++ TR.moves′ t rs) k) e m st)
          up   : fr₀ ≤ fr′
          rsB  : All (_< fr′) rs

      wmRun : ∀ frm bl k st es avs fr₀ {is rs fr′} t → Mts ss es avs → All (λ e → plainE e ≡ true) es
            → All (λ e → ∀ {j} → j ∈ readsF e [] → Rd j) es → TR.words fb hs [] es fr₀ ≡ just (is , rs , fr′)
            → ∀ {e m} → WPre e m fr₀ [] → movOK t rs ≡ true → length t ≡ length rs
            → WMOut frm bl k st e m fr₀ avs is rs t fr′
      wmRun frm bl k st es avs fr₀ {is} {rs} {fr′} t ds pes res eq {e} {m} P ok lt = record
        { N = WOut.N O + MovesOut.N M
        ; e′ = MovesOut.e′ M
        ; m′ = WOut.m′ O
        ; run = trans (cong (λ c → stepsS Pv (WOut.N O + MovesOut.N M) (vstate frm bl c e m st)) CD)
                  (trans (steps-+ (WOut.N O) (MovesOut.N M) _) (trans (cong (stepsS Pv (MovesOut.N M)) (WOut.run O)) (MovesOut.run M)))
        ; ws = WOut.ws O
        ; get = MovesOut.get M
        ; vals = WOut.vals O
        ; keep = λ n lt′ nf nt → trans (MovesOut.miss M n nt) (WOut.keep O n lt′ nf)
        ; ro = WOut.ro O
        ; tr = subst (λ c → Tr (WOut.N O + MovesOut.N M) (vstate frm bl c e m st)) (sym CD)
                 (tr-+ {WOut.N O} (WOut.tr O) (subst (Tr (MovesOut.N M)) (sym (WOut.run O)) (MovesOut.tr M)))
        ; up = WOut.up O
        ; rsB = WOut.rsB O }
        where
          O = wordsRun [] es avs fr₀ ds pes res eq P frm bl (seqI (movC (moved t rs)) k) st
          M = moves-run frm bl k st (WOut.e′ O) (WOut.m′ O) t rs (trans (SLM.ro-hlt (WOut.ro O)) (WPre.hlt P)) ok
                lt (wout-gets O)
          CD : seqI (is ++ TR.moves′ t rs) k ≡ seqI is (seqI (movC (moved t rs)) k)
          CD = trans (seqI-++ is (TR.moves′ t rs) k) (cong (λ c → seqI is (seqI c k)) (moves′-eq own xT wC w ks g nils nodes t rs))
