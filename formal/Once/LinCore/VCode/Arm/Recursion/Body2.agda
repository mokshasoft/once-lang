-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2 — plan 0.159 arm 2 B (R4c): ★★ THE NODE FUNCTION'S BODY AT TWO CHILDREN
-- (`NodeCode.NC.fun`, owned). The node's value seen (`node-view`: its payload's words, its cell), each child's
-- (`kid-view`: nil's tag, or a node's cell); the entry run to child 0's test (`entryRun`: the room check, the child's
-- word loaded, the branch); a point of the body reached (`AtJ`: the run there, the join's names holding the cuts'
-- words, the child's cells freed, the caller's frames kept).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; wsz; serial; mbase)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vld; brt; vroom; jmp; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; muLay; lay-null; lay-cell; cellW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (BH; Mts; CV; cv[]; cv∷; toBH; cutSyms)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Nullary using (¬_)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NCG)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.ChildCall
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Data.Bool.Base
import Data.List.Properties
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.Any
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.BHWord
open import Once.LinCore.VCode.Arm.Recursion.Body2Val fmt ans bw using (AVs)
import Data.Maybe.Base
import Data.Unit
open import Once.CCC.Machine.Flat using (module FlatMachine)

module B2 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr; cellLoc; VW; vbase)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  module GN = Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; Rd; θR; hpR; alR; LiveB; place; vcons; vnil; vmuC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ld-step; ldM; LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE; BelowE)
  module SLM = Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module SWM = Once.LinCore.VCode.Arm.Recursion.SunkWords.SW fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module BHW = Once.LinCore.VCode.Arm.Recursion.BHWord.BW fmt ans bw {FS} U wordOf
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open SLM using (RO; VWs; ro-kept; ro-hlt; ro-trans; ro-ld)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; serials; brt-step; jump-eq; jmp-step; mov-step; step+; freed-nil)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-step; tr-+; tr-1; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur; sk-trans; GAtS)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (room-step; freed-trans)

  module _ {G : LF} where
    T : Set
    T = MV (μt (Kone ⊕f G))

    ------------------------------------------------------------------
    -- 1. ★ A node's value seen: its payload's words in its cell
    ------------------------------------------------------------------

    record NodeV (R : Rd) (i : Id) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (xw : W) : Set where
      field
        wp : List W
        vp : VV R p wp
        at : At (hpR R) (place (θR R) i) 0 (ordW wp)
        lb : LiveB (alR R) (θR R i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
        ex : xw ≡ cellPtr (place (θR R) i)

    node-view : ∀ {R i p xw} → VV R (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ []) → NodeV R i p xw
    node-view (vmuC () _ _ _)
    node-view (vcons vp at lb) = record { wp = _ ; vp = vp ; at = at ; lb = lb ; ex = refl }

    -- ★ a child: nil's tag, or a node's cell
    data KidV (R : Rd) : T → W → Set where
      kv-nil  : ∀ {j} → θR R j ≡ 0 → KidV R (mmu j (minl mone)) (SV-Tag 0)
      kv-node : ∀ {j q} → VV R (mmu {F = Kone ⊕f G} j (minr q)) (cellPtr (place (θR R) j) ∷ [])
              → KidV R (mmu j (minr q)) (cellPtr (place (θR R) j))

    kid-view : ∀ {R} {v : T} {cw} → VV R v (cw ∷ []) → KidV R v cw
    kid-view (vmuC () _ _ _)
    kid-view (vnil z) = kv-nil z
    kid-view (vcons vp at lb) = kv-node (vcons vp at lb)

    ------------------------------------------------------------------
    -- 2. ★ The code: the node function at two children, owned, one answer word
    ------------------------------------------------------------------

    -- (L1) over a fold (`NodeVal.FoldI`: its answer word `ansW`) and the mode (`own`: the code's, `NodeCode.NC own`)
    module Code (fG : Flat G) {E : LTy} (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI fmt ans bw fG E) (own : Bool)
                (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC) where
      open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
      module N2 = NCG U ncty own x wC 1 i l g nils nodes tl
      module TR = N2.TR
      open Lowering U ncty using (seqI; cellOff)
      open FlatMachine {FS} using (tag-test)
      module CCm = Once.LinCore.VCode.Arm.Recursion.ChildCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr Pv
      ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W
      ansW = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF.ansWI fmt ans bw {FS} U ncty wordOf ldConst fr Pv FI
      module NRG = Once.LinCore.VCode.Arm.Recursion.NodeRun.NR.Gen fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ansW own g
      module FG = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF.Gen fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ansW own

      private
        tb : ∀ {b} → b ≡ true → Data.Bool.Base.T b
        tb refl = Data.Unit.tt

        ltb : ∀ {m n} → (m Data.Nat.<ᵇ n) ≡ true → m < n
        ltb {m} {n} q = Data.Nat.Properties.<ᵇ⇒< m n (tb q)

        held-in : ∀ hs j {n} → TR.heldAt hs j ≡ just n → n ∈ hs
        held-in (h ∷ hs) zero    refl = Data.List.Relation.Unary.Any.here refl
        held-in (h ∷ hs) (suc j) q    = Data.List.Relation.Unary.Any.there (held-in hs j q)

      -- ★ the names an expression's symbols are read from: below `fr`
      bel-env : ∀ fb hs fr → fb + TR.a₀ ≤ fr → TR.sym + TR.b₀ ≤ fr → All (_< fr) hs → BelowE (TR.env fb hs) fr
      bel-env fb hs fr la lb ah {v} {n} q = by (v Data.Nat.<ᵇ TR.a₀) refl q
        where
          by : ∀ t → (v Data.Nat.<ᵇ TR.a₀) ≡ t
             → (if t then just (fb + v) else (if v Data.Nat.<ᵇ TR.b₀ then just (TR.sym + v) else TR.heldAt hs (v Data.Nat.∸ TR.b₀))) ≡ just n → n < fr
          by true  e refl = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< fb (ltb e)) la
          by false e q′ = by₂ (v Data.Nat.<ᵇ TR.b₀) refl q′
            where
              by₂ : ∀ t → (v Data.Nat.<ᵇ TR.b₀) ≡ t → (if t then just (TR.sym + v) else TR.heldAt hs (v Data.Nat.∸ TR.b₀)) ≡ just n → n < fr
              by₂ true  e₂ refl = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< TR.sym (ltb e₂)) lb
              by₂ false e₂ q₂ = Data.List.Relation.Unary.All.lookup ah (held-in hs (v Data.Nat.∸ TR.b₀) q₂)

      -- (a child's answer: between the fields and the held words, read from `sym`)
      env-mid : ∀ fb hs k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → (k Data.Nat.<ᵇ TR.b₀) ≡ true → TR.env fb hs k ≡ just (TR.sym + k)
      env-mid fb hs k qa qb =
        trans (cong (λ t → if t then just (fb + k) else (if k Data.Nat.<ᵇ TR.b₀ then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀))) qa)
              (cong (λ t → if t then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀)) qb)

      ltb-irr : ∀ n → (n Data.Nat.<ᵇ n) ≡ false
      ltb-irr zero    = refl
      ltb-irr (suc n) = ltb-irr n

      ltb-2 : ∀ n → (n Data.Nat.<ᵇ n + 2) ≡ true
      ltb-2 zero    = refl
      ltb-2 (suc n) = ltb-2 n

      ltb-1 : ∀ n → (n + 1 Data.Nat.<ᵇ n + 2) ≡ true
      ltb-1 zero    = refl
      ltb-1 (suc n) = ltb-1 n

      ltb-1f : ∀ n → (n + 1 Data.Nat.<ᵇ n) ≡ false
      ltb-1f zero    = refl
      ltb-1f (suc n) = ltb-1f n

      -- ★ a symbol past the children's answers names a held name
      env-held : ∀ fb hs k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → (k Data.Nat.<ᵇ TR.b₀) ≡ false → TR.env fb hs k ≡ TR.heldAt hs (k Data.Nat.∸ TR.b₀)
      env-held fb hs k qa qb =
        trans (cong (λ t → if t then just (fb + k) else (if k Data.Nat.<ᵇ TR.b₀ then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀))) qa)
              (cong (λ t → if t then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀)) qb)

      private
        sub-suc : ∀ k bs → bs ≤ k → suc k Data.Nat.∸ bs ≡ suc (k Data.Nat.∸ bs)
        sub-suc k       zero     _                      = refl
        sub-suc (suc k) (suc bs) (Data.Nat.Base.s≤s le) = sub-suc k bs le

        sstep : ∀ k bs → suc bs ≤ k → k Data.Nat.∸ bs ≡ suc (k Data.Nat.∸ suc bs)
        sstep (suc k) bs (Data.Nat.Base.s≤s le) = sub-suc k bs le

        cut-ge : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
        cut-ge bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) = Data.Nat.Properties.≤-refl
        cut-ge bs (u ∷ us) (Data.List.Relation.Unary.Any.there m)   = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n bs) (cut-ge (suc bs) us m)

        gets-hd : ∀ (e : Env) t₀ t {w ws} → gets e (t₀ ∷ t) ≡ just (w ∷ ws) → (e t₀ ≡ just w) × (gets e t ≡ just ws)
        gets-hd e t₀ t {w} {ws} eg =
          let (w′ , ws′ , q , et , eg′) = GN.gets-∷ e t₀ t eg
          in trans et (cong just (sym (Data.List.Properties.∷-injectiveˡ q))) , trans eg′ (cong just (sym (Data.List.Properties.∷-injectiveʳ q)))

      -- ★ a held name's word is its cut's: the `j`th of the join's names holds the `j`th cut's word
      held-word : ∀ (e : Env) t ws bs avs us → gets e t ≡ just ws → VWs avs ws → AVs avs us
                → ∀ {k b h n} → (k , (b , h)) ∈ cutSyms bs us → TR.heldAt t (k Data.Nat.∸ bs) ≡ just n → e n ≡ just (wordOf h)
      held-word e t        ws       bs avs []       eg vs        as        ()        hn
      held-word e []       ws       bs avs (u ∷ us) eg vs        as        m         ()
      held-word e (t₀ ∷ t) []       bs ((A , v) ∷ avs) (u ∷ us) eg () (q AVs.∷ as) m hn
      held-word e (t₀ ∷ t) (w ∷ ws) bs ((A , v) ∷ avs) (u ∷ us) eg (vw VWs.∷ vs) (q AVs.∷ as) {k} {b} {h} {n} (Data.List.Relation.Unary.Any.here refl) hn =
        let hn′ = subst (λ z → TR.heldAt (t₀ ∷ t) z ≡ just n) (Data.Nat.Properties.n∸n≡0 bs) hn
        in trans (cong e (sym (just-inj hn′))) (trans (proj₁ (gets-hd e t₀ t eg)) (cong just (BHW.vw-bh q vw)))
        where
          just-inj : ∀ {X : Set} {a c : X} → just a ≡ just c → a ≡ c
          just-inj refl = refl
      held-word e (t₀ ∷ t) (w ∷ ws) bs ((A , v) ∷ avs) (u ∷ us) eg (vw VWs.∷ vs) (q AVs.∷ as) {k} {b} {h} {n} (Data.List.Relation.Unary.Any.there m) hn =
        held-word e t ws (suc bs) avs us (proj₂ (gets-hd e t₀ t eg)) vs as m
          (subst (λ z → TR.heldAt (t₀ ∷ t) z ≡ just n) (sstep k bs (cut-ge (suc bs) us m)) hn)

      -- ★ names read to the same words, position by position: a held name's word is its original's
      gets-par : ∀ (e e′ : Env) ns ms {ws} → gets e ns ≡ just ws → gets e′ ms ≡ just ws → ∀ j {m′} → TR.heldAt ms j ≡ just m′
               → Σ ℕ λ n → (TR.heldAt ns j ≡ just n) × (e′ m′ ≡ e n)
      gets-par e e′ ns       []        _  _   j ()
      gets-par e e′ []       (m₁ ∷ ms) refl eg′ j hm = ⊥-elim (ab (proj₁ (proj₂ (proj₂ (GN.gets-∷ e′ m₁ ms eg′)))))
        where
          ab : ∀ {w : W} {ws′} → _≡_ {A = List W} [] (w ∷ ws′) → ⊥
          ab ()
      gets-par e e′ (n₁ ∷ ns) (m₁ ∷ ms) {ws} eg eg′ j hm = step (GN.gets-∷ e n₁ ns eg) (GN.gets-∷ e′ m₁ ms eg′) j hm
        where
          step : (Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e n₁ ≡ just w × gets e ns ≡ just ws′)
               → (Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e′ m₁ ≡ just w × gets e′ ms ≡ just ws′)
               → ∀ j {m′} → TR.heldAt (m₁ ∷ ms) j ≡ just m′ → Σ ℕ λ n → (TR.heldAt (n₁ ∷ ns) j ≡ just n) × (e′ m′ ≡ e n)
          step (w , ws′ , q₁ , en , eg₁) (w₂ , ws₂ , q₂ , em , eg₂) zero    refl =
            n₁ , refl , trans em (trans (cong just (sym (Data.List.Properties.∷-injectiveˡ (trans (sym q₁) q₂)))) (sym en))
          step (w , ws′ , q₁ , en , eg₁) (w₂ , ws₂ , q₂ , em , eg₂) (suc j) hm′ =
            gets-par e e′ ns ms eg₁ (subst (λ z → gets e′ ms ≡ just z) (sym (Data.List.Properties.∷-injectiveʳ (trans (sym q₁) q₂))) eg₂) j hm′

      -- (`sym` is past the pointer)
      x<sym : ∀ k → x < TR.sym + k
      x<sym k = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n (suc x)) (Data.Nat.Properties.m≤m+n TR.sym k)

      -- ★ child 0's call path's words: their preconditions, from the pointer at `x` and child 0's answer at `sym + a₀`
      module PreC (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
        module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss [] Rd

        private
          just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
          just-inj refl = refl

        preCall : ∀ (e : Env) m aw → e x ≡ just (cellPtr ci) → e (TR.sym + TR.a₀) ≡ just aw
                → (∀ {b h} → (TR.a₀ , (b , h)) ∈ ss → wordOf h ≡ aw)
                → (∀ {k} → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → k ≡ TR.a₀)
                → (∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → (fw k ≡ wordOf h) × (k ∈ FA))
                → (∀ {j′} → j′ ∈ FA → j′ < wC)
                → (∀ {j′} → j′ ∈ FA → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j′)) ≡ just (fw j′))
                → LocState.halted (Mem.loc m) ≡ false
                → Wd.WPre e m (TR.sym + TR.b₀) []
        preCall e m aw ex ea kidA rd0 symF faL cwm h = record
          { hf = λ ()
          ; hFA = Data.List.Relation.Unary.All.[]
          ; sym-f = symF
          ; sym-n = symN
          ; bel = bel-env TR.sym [] (TR.sym + TR.b₀) (Data.Nat.Properties.+-monoʳ-≤ TR.sym (Data.Nat.Properties.m≤m+n TR.a₀ 2)) Data.Nat.Properties.≤-refl
                    Data.List.Relation.Unary.All.[]
          ; fbb = λ jm → Data.Nat.Properties.+-monoʳ-< TR.sym (Data.Nat.Properties.<-≤-trans (faL jm) (Data.Nat.Properties.m≤m+n TR.a₀ 2))
          ; ptr = ex
          ; xnf = λ {j′} _ q′ → Data.Nat.Properties.<-irrefl q′ (x<sym j′)
          ; xlt = x<sym TR.b₀
          ; cw = cwm
          ; hlt = h }
          where
            symN : ∀ {k b h′ n′} → (k , (b , h′)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → TR.env TR.sym [] k ≡ just n′
                 → (e n′ ≡ just (wordOf h′)) × Wd.NFa n′
            symN {k} {b} {h′} {n′} mk rk kf en =
              let ka = rd0 rk kf
                  ea′ = env-mid TR.sym [] TR.a₀ (ltb-irr TR.a₀) (ltb-2 TR.a₀)
                  en′ = just-inj (trans (sym (subst (λ k′ → TR.env TR.sym [] k′ ≡ just n′) ka en)) ea′)
              in subst (λ n″ → (e n″ ≡ just (wordOf h′)) × Wd.NFa n″) (sym en′)
                   ( trans ea (cong just (sym (kidA (subst (λ k′ → (k′ , (b , h′)) ∈ ss) ka mk))))
                   , λ {j′} jm q′ → Data.Nat.Properties.<-irrefl (sym (Data.Nat.Properties.+-cancelˡ-≡ TR.sym _ _ q′)) (faL jm) )

      ------------------------------------------------------------------
      -- 3. ★ A field of the node: its word at its offset
      ------------------------------------------------------------------

      module SV′ = Once.LinCore.VCode.Arm.Recursion.Slots.View fmt ans bw {FS} U wordOf fG
      module SO = Once.LinCore.VCode.Arm.Recursion.Slots.SlotsOf fmt ans bw {G}
      open Once.LinCore.VCode.Arm.Recursion.Slots.CellAt fmt ans bw {FS} U ncty wordOf using (at-ord)

      -- (the node's words fill its cell)
      wp-wC : ∀ {R i p xw} (N : NodeV R i p xw) → 1 ≤ length (NodeV.wp N) → length (NodeV.wp N) ≡ wC
      wp-wC N le = trans (sym (Data.Nat.Properties.m≤n⇒m⊔n≡n le)) (cong (1 ⊔_) (VRelW.vv-len {FS} U wordOf (NodeV.vp N)))

      field-at : ∀ {R i p xw} (N : NodeV R i p xw) {j s} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) j ≡ just s
               → Σ W λ w → (hpR R (cellLoc (place (θR R) i) (cellOff wC j)) ≡ just w) × SV′.SW R s w
      field-at {R} {i} N {j} q =
        let (w , nw , sw) = SV′.sws-nth (SV′.vv-slots fG (NodeV.vp N)) q
            lt = Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw (NodeV.wp N) nw
        in w , subst (λ c → hpR R (cellLoc (place (θR R) i) (cellOff c j)) ≡ just w) (wp-wC N (Data.Nat.Properties.≤-trans (Data.Nat.Base.s≤s Data.Nat.Base.z≤n) lt))
                     (at-ord (NodeV.wp N) (NodeV.at N) nw) , sw

      module At (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) where
        Fn : VFun ℕ
        Fn = N2.fun j₀ (j₁ , t)

        blF : List (VBlock ℕ)
        blF = VFun.blocks Fn

        frF : ℕ
        frF = fr Fn

        -- (the branch's name, past every other)
        tv : ℕ
        tv = proj₂ (proj₂ t)

        -- block `k`'s code
        bodyAt : ℕ → VCode ℕ
        bodyAt k = Data.Maybe.Base.maybe′ VBlock.body (vroom 0 ⨾ vroom 0 ⨾ vroom 0 ⨾ VFun.entry Fn) (Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr blF k)

        -- ★ the entry: the room check, child 0's word loaded, the branch: to its nil path (nil's tag) or its call
        entryRun : ∀ (eF : Env) mE stF ci cw → eF x ≡ just (cellPtr ci) → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC i)) ≡ just cw
                 → LocState.halted (Mem.loc mE) ≡ false → ∀ {z} → tag-test (just cw) ≡ just z
                 → stepsS Pv 3 (vstate frF blF (VFun.entry Fn) eF mE stF)
                   ≡ vstate frF blF (if z then bodyAt 1 else bodyAt 0) (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
                 × Tr 3 (vstate frF blF (VFun.entry Fn) eF mE stF)
        entryRun eF mE stF ci cw ep hp h {z} tg =
          step+ 2 σ₀ σ₁ S₁ (step+ 1 σ₁ σ₂ S₂ (step+ 0 σ₂ _ (trans S₃ (J z)) refl))
          , tr-step (λ _ → Data.Unit.tt) (subst (Tr 2) (sym S₁) (tr-step (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S₂) (tr-step (λ _ → Data.Unit.tt) tr-0))))
          where
            br = brt tv (TR.nilL 0) [] (TR.callL 0) []
            σ₀ = vstate frF blF (VFun.entry Fn) eF mE stF
            σ₁ = vstate frF blF (vld tv x (cellOff wC i) ⨾ br) eF mE stF
            σ₂ = vstate frF blF br (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
            S₁ : stepS Pv σ₀ ≡ σ₁
            S₁ = room-step frF blF (vld tv x (cellOff wC i) ⨾ br) stF _ eF mE h
            S₂ : stepS Pv σ₁ ≡ σ₂
            S₂ = ld-step frF blF br stF tv x (cellOff wC i) ci eF mE ep hp h
            S₃ = brt-step frF blF stF tv (TR.nilL 0) [] (TR.callL 0) [] (set eF tv cw) (ldM mE (cellPtr ci) cw)
                   (Once.LinCore.VCode.Sim.Names.N.set-hit fmt ans bw {FS} ldConst eF tv cw) tg h
            J : ∀ z′ → (if z′ then Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ₂ (TR.nilL 0) [] else Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ₂ (TR.callL 0) [])
                       ≡ vstate frF blF (if z′ then bodyAt 1 else bodyAt 0) (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
            J true  = jump-eq σ₂ 1 [] refl refl
            J false = jump-eq σ₂ 0 [] refl refl

        ----------------------------------------------------------------
        -- 4. ★ A point of the body reached
        ----------------------------------------------------------------

        -- the run there, the pointer kept, the join's names holding the cuts' words, the cells `fs` freed, the caller's
        -- frames kept
        record AtJ (σ₀ : VState) (K : VCode ℕ) (stF : List Susp) (xw : W) (mE : Mem) (fs : List Id) (t : List ℕ)
                   (avs : List (Σ LTy MV)) : Set where
          field
            N    : ℕ
            e′   : Env
            m′   : Mem
            run  : stepsS Pv N σ₀ ≡ vstate frF blF K e′ m′ stF
            tr   : Tr N σ₀
            ptr  : e′ x ≡ just xw
            ws   : List W
            get  : gets e′ t ≡ just ws
            vals : VWs avs ws
            fd   : Freed mE m′ fs
            sk   : SK (cur mE) mE m′

        -- (the registers alone changed: nothing freed, every frame kept)
        ro-freed : ∀ {m m′} → RO m m′ → LocState.halted (Mem.loc m) ≡ false → Freed m m′ []
        ro-freed R h = freed-nil (ro-kept R h)

        ro-sk : ∀ {c m m′} → RO m m′ → SK c m m′
        ro-sk (SLM.ro′ r l a) f k _ = cong (λ L → LocState.stackMem L f k) l
