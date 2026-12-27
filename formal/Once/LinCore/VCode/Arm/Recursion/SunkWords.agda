-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.SunkWords — plan 0.159 arm 2 B (R4c): ★★ A LIST OF EXPRESSIONS' WORDS
-- (`TreeRecCode.words`), each its code with its new fields' loads sunk (`Sunk`'s run of one expression, `xrunP`,
-- folded over the list: `wordsRun`). Apart from `Sunk` so that neither is past the module cap.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filterᵇ)
open import Data.Bool.ListAction using (any)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.SunkWords (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
import Data.List.Membership.DecPropositional
import Relation.Nullary
import Relation.Nullary.Decidable
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; vfreec; vpush; vpop; vpushz;
  vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep; vcallt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (isn; isW)
open import Once.LinCore.VCode.Arm.Recursion.OpView fmt ans bw using (∧₁; ∧₂)
import Once.LinCore.VCode.Arm.Recursion.OpView
open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; toF; lit)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; mone; mvF; wsz)
import Data.Bool.Properties
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (freshV)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS; σS₀)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; BH)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Once.IR.Semantics.Trace using (ret)
import Once.LinCore.VCode.Arm.Recursion.Sunk
open import Once.LinCore.VCode.Arm.Recursion.Sunk fmt ans bw using (filterᵇ-∷; filter-map; filter-none; filter-all; filter-in; filter-sub; ≡ᵇ-refl; any-in)

module SW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; VW; vone; vpair; vbase; vw-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; pureW)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Lowering U ncty using (seqI; cellOff; readsF; module TreeRecCode; svCE; svCL; svC2; svCat; svOp; svOpC; svVar; opCode)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (plainS; plainE; BelowE; seqI-++; gets-∷; gets-inv; gets-++; gets-1; all-up; all-++; ne-ge; varW; res-w; CLv; cl-sw; cl-no; clv;
           OpC; XOut; module XOut; testS)
  open Once.LinCore.VCode.Arm.Recursion.OpView.OV fmt ans bw {FS} U wordOf ldConst using (swapOp; TestV; module TestV; testV; t≢f; ∨-r)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ldM; ld-step; outM; LitOK; lit-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-1; tr-+; steps-+; res-at; ResL; LoadOK)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Kept)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (load-ok)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-miss; freshV-ge; freshV-end; freshV-below; gets-sets-fresh)

  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv

  -- (a symbol a derivation reads is one of its symbols)
  rf-keys : ∀ {ss e A v} → Mt (σS ss) e A v → ∀ acc {k} → k ∈ readsF e acc → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ ss)
  rf-keys (m-var {k = kv} (_ , bh , mb , _)) acc {k} m = by (any (kv ≡ᵇ_) acc) m
    where
      by : ∀ t → k ∈ (if t then acc else acc ++ kv ∷ []) → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ _)
      by true  m′ = inj₁ m′
      by false m′ = byS (∈-++⁻ acc m′)
        where
          byS : (k ∈ acc) ⊎ (k ∈ kv ∷ []) → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ _)
          byS (inj₁ a) = inj₁ a
          byS (inj₂ (here refl)) = inj₂ (bh , mb)
  rf-keys (m-pair {a = a} ma mb) acc m = byB (rf-keys mb (readsF a acc) m)
    where
      byB : _ ⊎ _ → _
      byB (inj₁ ma′) = rf-keys ma acc ma′
      byB (inj₂ k)   = inj₂ k
  rf-keys (m-op eB mt eo ew) acc m = rf-keys mt acc m
  rf-keys m-unit acc m = inj₁ m
  rf-keys m-lit acc m = inj₁ m
  rf-keys (m-inl _) acc m = inj₁ m
  rf-keys (m-inr _) acc m = inj₁ m
  rf-keys m-hidden acc m = inj₁ m
  rf-keys (m-lam1 _) acc m = inj₁ m
  rf-keys (m-lamω _) acc m = inj₁ m
  rf-keys (m-lamωᶜ _) acc m = inj₁ m
  rf-keys (m-ct _) acc m = inj₁ m
  rf-keys (m-in _) acc m = inj₁ m
  rf-keys (m-condˡ _ _) acc m = inj₁ m
  rf-keys (m-condʳ _ _) acc m = inj₁ m

  ------------------------------------------------------------------
  -- ★★ A LIST OF EXPRESSIONS' WORDS (`TR.words`): each its code with its new fields' loads sunk
  ------------------------------------------------------------------

  -- (`Rd`: the symbols the expressions read)
  module Words (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
                (fb : ℕ) (ci : Id) (fw : ℕ → W) (FA : List ℕ) (lok : LitOK) (oV : OpC) (ss : Syms) (hs : List ℕ) (Rd : ℕ → Set) where
    open Ld own xT wC w ks g nils nodes fb ci fw
    en : ℕ → Maybe ℕ
    en = TR.env fb hs

    NFa : ℕ → Set
    NFa n = ∀ {j} → j ∈ FA → ¬ (n ≡ fb + j)

    -- the fields loaded after the expressions
    haveOf : List ℕ → List SV → List ℕ
    haveOf have []       = have
    haveOf have (e ∷ es) = haveOf (have ++ TR.newOf have e) es

    have-sub : ∀ have es {j} → j ∈ have → j ∈ haveOf have es
    have-sub have []       m = m
    have-sub have (e ∷ es) m = have-sub (have ++ TR.newOf have e) es (∈-++⁺ˡ m)

    record WPre (e₀ : Env) (m : Mem) (fr : ℕ) (have : List ℕ) : Set where
      field
        hf    : ∀ {j} → j ∈ have → e₀ (fb + j) ≡ just (fw j)
        hFA   : All (_∈ FA) have
        sym-f : ∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → (fw k ≡ wordOf h) × (k ∈ FA)
        sym-n : ∀ {k b h n} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → en k ≡ just n → (e₀ n ≡ just (wordOf h)) × NFa n
        bel   : BelowE en fr
        fbb   : ∀ {j} → j ∈ FA → fb + j < fr
        ptr   : e₀ xT ≡ just (cellPtr ci)
        xnf   : NFa xT
        xlt   : xT < fr
        cw    : ∀ {j} → j ∈ FA → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (fw j)
        hlt   : LocState.halted (Mem.loc m) ≡ false

    -- the names: a word's, or a loaded field's
    data PGs (e : Env) (hv : List ℕ) : List ℕ → List W → Set where
      []  : PGs e hv [] []
      _∷_ : ∀ {r rs w ws} → ((e r ≡ just w × NFa r) ⊎ (Σ ℕ λ j → (r ≡ fb + j) × (j ∈ hv) × (fw j ≡ w))) → PGs e hv rs ws
          → PGs e hv (r ∷ rs) (w ∷ ws)

    record WOut (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (fr : ℕ)
                (avs : List (Σ LTy MV)) (is : List (VIns ℕ)) (rs : List ℕ) (fr′ : ℕ) (hv : List ℕ) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS Pv N (vstate frm bl (seqI is k) e₀ m st) ≡ vstate frm bl k e′ m′ st
        ws   : List W
        pgs  : PGs e′ hv rs ws
        vals : VWs avs ws
        keep : ∀ n → n < fr → NFa n → e′ n ≡ e₀ n
        ldk  : ∀ {j} → j ∈ hv → e′ (fb + j) ≡ just (fw j)
        hFA′ : All (_∈ FA) hv
        ro   : RO m m′
        tr   : Tr N (vstate frm bl (seqI is k) e₀ m st)
        rsB  : All (_< fr′) rs
        up   : fr ≤ fr′

    -- ★ the names' words
    wout-gets : ∀ {frm bl k st e₀ m fr avs is rs fr′ hv} (O : WOut frm bl k st e₀ m fr avs is rs fr′ hv) → gets (WOut.e′ O) rs ≡ just (WOut.ws O)
    wout-gets O = go (WOut.pgs O)
      where
        go : ∀ {rs ws} → PGs (WOut.e′ O) _ rs ws → gets (WOut.e′ O) rs ≡ just ws
        go [] = refl
        go (_∷_ {r} {rs} (inj₁ (er , _)) p) = gets-∷ (WOut.e′ O) r rs er (go p)
        go (_∷_ {rs = rs} (inj₂ (j , refl , jh , fwj)) p) = gets-∷ (WOut.e′ O) _ rs (trans (WOut.ldk O jh) (cong just fwj)) (go p)

    -- (a field this expression reads is the node's)
    private
      p0fa-of : ∀ have e {A} {v : MV A} → Mt (σS ss) e A v → (∀ {k} → k ∈ readsF e [] → Rd k) → ∀ {e₀ m fr} → WPre e₀ m fr have
              → ∀ {j} → j ∈ have ++ TR.newOf have e → j ∈ FA
      p0fa-of have e d re P {j} m = by (∈-++⁻ have m)
        where
          by : (j ∈ have) ⊎ (j ∈ TR.newOf have e) → j ∈ FA
          by (inj₁ mh) = Data.List.Relation.Unary.All.lookup (WPre.hFA P) mh
          by (inj₂ mn) = byK (rf-keys d [] (proj₁ fo))
            where
              fo = filter-out (λ i → (i Data.Nat.<ᵇ TR.a₀) ∧ not (any (i ≡ᵇ_) have)) (readsF e []) mn
              byK : (j ∈ []) ⊎ (Σ BH λ bh → (j , bh) ∈ ss) → j ∈ FA
              byK (inj₁ ())
              byK (inj₂ ((b , h) , mk)) = proj₂ (WPre.sym-f P mk (re (proj₁ fo)) (∧₁ (j Data.Nat.<ᵇ TR.a₀) (proj₂ fo)))

      just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
      just-inj refl = refl

    mutual
      wordsRun : ∀ have es avs fr {is rs fr′} → Mts ss es avs → All (λ e → plainE e ≡ true) es → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
               → TR.words fb hs have es fr ≡ just (is , rs , fr′)
               → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st → WOut frm bl k st e₀ m fr avs is rs fr′ (haveOf have es)
      wordsRun have [] [] fr Mts.[] [] [] refl {e₀} {m} P frm bl k st = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; ws = [] ; pgs = [] ; vals = [] ; keep = λ _ _ _ → refl ; ldk = WPre.hf P
        ; hFA′ = WPre.hFA P ; ro = ro-refl m ; tr = tr-0 ; rsB = [] ; up = Data.Nat.Properties.≤-refl }
      wordsRun have (e ∷ es) ((A , v) ∷ avs) fr (d Mts.∷ ds) (pe ∷ pes) (re ∷ res) q P frm bl k st =
        wCons have e es v avs fr d ds pe pes re res (svCE e en fr) refl q P frm bl k st

      wCons : ∀ have e es {A} (v : MV A) avs fr {is rs fr′} → Mt (σS ss) e A v → Mts ss es avs → plainE e ≡ true
            → All (λ e → plainE e ≡ true) es → (∀ {k} → k ∈ readsF e [] → Rd k) → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
            → ∀ r → svCE e en fr ≡ r → TR.oneW fb hs have e es r ≡ just (is , rs , fr′)
            → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st
            → WOut frm bl k st e₀ m fr ((A , v) ∷ avs) is rs fr′ (haveOf (have ++ TR.newOf have e) es)
      wCons have e es v avs fr d ds pe pes re res nothing _ () P frm bl k st
      wCons have e es v avs fr d ds pe pes re res (just (is₁ , [] , fr₁)) _ () P frm bl k st
      wCons have e es v avs fr d ds pe pes re res (just (is₁ , v₁ ∷ v₂ ∷ vs , fr₁)) _ () P frm bl k st
      wCons have e es v avs fr d ds pe pes re res (just (is₁ , v₁ ∷ [] , fr₁)) eq q P frm bl k st =
        wRest have e es v avs fr d ds pe pes re res is₁ v₁ fr₁ eq (TR.words fb hs (have ++ TR.newOf have e) es fr₁) refl q P frm bl k st

      wRest : ∀ have e es {A} (v : MV A) avs fr {is rs fr′} → Mt (σS ss) e A v → Mts ss es avs → plainE e ≡ true
            → All (λ e → plainE e ≡ true) es → (∀ {k} → k ∈ readsF e [] → Rd k) → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
            → ∀ is₁ v₁ fr₁ → svCE e en fr ≡ just (is₁ , v₁ ∷ [] , fr₁)
            → ∀ r → TR.words fb hs (have ++ TR.newOf have e) es fr₁ ≡ r
            → Data.Maybe.Base.map (λ q → TR.sinkL (map ldF (TR.newOf have e)) is₁ ++ proj₁ q , v₁ ∷ proj₁ (proj₂ q) , proj₂ (proj₂ q)) r
              ≡ just (is , rs , fr′)
            → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st
            → WOut frm bl k st e₀ m fr ((A , v) ∷ avs) is rs fr′ (haveOf (have ++ TR.newOf have e) es)
      wRest have e es v avs fr d ds pe pes re res is₁ v₁ fr₁ eq nothing _ () P frm bl k st
      wRest have e es {A} v avs fr d ds pe pes re res is₁ v₁ fr₁ eq (just (is₂ , rs₂ , fr₂)) eqr refl {e₀} {m} P frm bl k st = record
        { N = XS.N O + WOut.N R ; e′ = WOut.e′ R ; m′ = WOut.m′ R
        ; run = trans (cong (λ cd → stepsS Pv (XS.N O + WOut.N R) (vstate frm bl cd e₀ m st)) (seqI-++ (TR.sinkL (map ldF new) is₁) is₂ k))
                  (trans (steps-+ (XS.N O) (WOut.N R) _) (trans (cong (stepsS Pv (WOut.N R)) (XS.run O)) (WOut.run R)))
        ; ws = proj₁ H1 ∷ WOut.ws R
        ; pgs = hd′ (proj₂ (proj₂ H1)) ∷ WOut.pgs R
        ; vals = (λ {rd} → subst (VW rd v) (proj₁ (proj₂ H1)) (XS.val O)) ∷ WOut.vals R
        ; keep = λ n lt nf → trans (WOut.keep R n (Data.Nat.Properties.<-≤-trans lt (XS.up O)) nf) (XS.keep O n lt nf)
        ; ldk = WOut.ldk R
        ; hFA′ = WOut.hFA′ R
        ; ro = ro-trans (XS.ro O) (WOut.ro R)
        ; tr = subst (λ cd → Tr (XS.N O + WOut.N R) (vstate frm bl cd e₀ m st)) (sym (seqI-++ (TR.sinkL (map ldF new) is₁) is₂ k))
                 (tr-+ (XS.tr O) (subst (Tr (WOut.N R)) (sym (XS.run O)) (WOut.tr R)))
        ; rsB = Data.Nat.Properties.<-≤-trans (rsB1 (XS.rsB O)) (WOut.up R) ∷ WOut.rsB R
        ; up = Data.Nat.Properties.≤-trans (XS.up O) (WOut.up R) }
        where
          new = TR.newOf have e
          P0  = have ++ new
          p0fa : ∀ {j} → j ∈ P0 → j ∈ FA
          p0fa = p0fa-of have e d re P
          module X = Fields.XR FA P0 p0fa lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss en (λ k → k ∈ readsF e [])
          open X using (XS)
          pre : X.Pre e₀ m fr new
          pre = record
            { envp = envp′
            ; bel = WPre.bel P ; fbb = WPre.fbb P
            ; ldok = λ {j} jp nj → byL (∈-++⁻ have jp) nj
            ; lsP = Data.List.Relation.Unary.All.tabulate (λ jm → ∈-++⁺ʳ have jm)
            ; ptr = WPre.ptr P ; xnf = WPre.xnf P ; xlt = WPre.xlt P
            ; cw = λ jp → WPre.cw P (p0fa jp) ; hlt = WPre.hlt P }
            where
              byL : ∀ {j} → (j ∈ have) ⊎ (j ∈ new) → ¬ (j ∈ new) → e₀ (fb + j) ≡ just (fw j)
              byL (inj₁ mh) _  = WPre.hf P mh
              byL (inj₂ mn) nn = ⊥-elim (nn mn)
              envp′ : X.EnvP e₀
              envp′ {k} {b} {h} {n} rk mb ek = byK (k Data.Nat.<ᵇ TR.a₀) refl
                where
                  byK : ∀ t → (k Data.Nat.<ᵇ TR.a₀) ≡ t → X.PGr e₀ n (wordOf h)
                  byK false qf = let (en′ , nf) = WPre.sym-n P mb (re rk) qf ek in inj₁ (en′ , nf)
                  byK true  qt = inj₂ (k , just-inj (trans (sym ek) (cong (λ t → if t then just (fb + k) else (if k Data.Nat.<ᵇ TR.b₀ then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀))) qt)) , kin , proj₁ (WPre.sym-f P mb (re rk) qt))
                    where
                      kin : k ∈ P0
                      kin = byH (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ k have)
                        where
                          byH : Relation.Nullary.Dec (k ∈ have) → k ∈ P0
                          byH (Relation.Nullary.yes kh) = ∈-++⁺ˡ kh
                          byH (Relation.Nullary.no nh)  =
                            ∈-++⁺ʳ have (filter-in (λ i → (i Data.Nat.<ᵇ TR.a₀) ∧ not (any (i ≡ᵇ_) have)) rk
                              (cong₂ (λ a b → a ∧ not b) qt (any-false have nh)))
          O = X.xrunS d fr eq pe (rf-vars e []) pre frm bl (seqI is₂ k) st
          pre′ : WPre (XS.e′ O) (XS.m′ O) fr₁ P0
          pre′ = record
            { hf = λ jp → XS.ldk O jp (λ ())
            ; hFA = Data.List.Relation.Unary.All.tabulate p0fa
            ; sym-f = WPre.sym-f P
            ; sym-n = λ mb rk qf ek → let (en′ , nf) = WPre.sym-n P mb rk qf ek in trans (XS.keep O _ (WPre.bel P ek) nf) en′ , nf
            ; bel = λ ek → Data.Nat.Properties.<-≤-trans (WPre.bel P ek) (XS.up O)
            ; fbb = λ jp → Data.Nat.Properties.<-≤-trans (WPre.fbb P jp) (XS.up O)
            ; ptr = trans (XS.keep O xT (WPre.xlt P) (WPre.xnf P)) (WPre.ptr P)
            ; xnf = WPre.xnf P
            ; xlt = Data.Nat.Properties.<-≤-trans (WPre.xlt P) (XS.up O)
            ; cw = λ jp → trans (ro-hp (XS.ro O) _) (WPre.cw P jp)
            ; hlt = trans (ro-hlt (XS.ro O)) (WPre.hlt P) }
          R = wordsRun P0 es avs fr₁ ds pes res eqr pre′ frm bl k st
          H1 : Σ W λ w → (XS.ws O ≡ w ∷ []) × X.PGr (XS.e′ O) v₁ w
          H1 = hd (XS.pgS O)
            where
              hd : ∀ {ws} → X.PG (XS.e′ O) (v₁ ∷ []) ws → Σ W λ w → (ws ≡ w ∷ []) × X.PGr (XS.e′ O) v₁ w
              hd (p X.∷ X.[]) = _ , refl , p
          rsB1 : All (_< fr₁) (v₁ ∷ []) → v₁ < fr₁
          rsB1 (l ∷ []) = l
          hd′ : X.PGr (XS.e′ O) v₁ (proj₁ H1)
              → ((WOut.e′ R v₁ ≡ just (proj₁ H1)) × NFa v₁) ⊎ (Σ ℕ λ j → (v₁ ≡ fb + j) × (j ∈ haveOf P0 es) × (fw j ≡ proj₁ H1))
          hd′ (inj₁ (er , nf)) = inj₁ (trans (WOut.keep R v₁ (rsB1 (XS.rsB O)) nf) er , nf)
          hd′ (inj₂ (j , eqj , jp , fwj)) = inj₂ (j , eqj , have-sub P0 es jp , fwj)
