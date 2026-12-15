-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.ManyUseCall (was `VLandICallW`, T4b) — plan 0.159 (D740): ★ A MANY-USE CLOSURE'S
-- LENT CALL (`StepI.i-icallω`) LANDS through its trampoline's cell part.
-- The image takes `i-icallω`, then the trampoline block's `openω` (a
-- shuffle: the viewed cell's contents over it, the event `peek i`); the
-- machine takes the cell call (`vcallc`, `VCode.Machine.CellCall`: the code word 1 names
-- the body's trampoline under the lent-call fact `lct`, found by `o-tfn`),
-- then the prologue (`VCode.Machine.CellOpen.open-keep`: the contents loaded, the cell
-- kept). The relation lands at the trampoline's `call (kbodyω …) ⨾ epop ⨾
-- end` in its root (`VRel.Root.r-tr`, `VTrPtW.Ltω`), the caller suspended
-- at its next point (`kr-call`, as `VCode.Sim.Step.BlockCall`); nothing is freed, so
-- every value keeps its words (`Frm` over nothing).
-- Build time: the prologue's facts `ep₀`/`nd` are lemmas over the widths
-- only (`ep-lem`, `nd-lem`), lifted out of the landing so they are not
-- elaborated in its context: 58 s → 45 s for the module (D742).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m; ≤-trans; <⇒≢)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Bool using (true)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState; SV-Code)
open import Once.CCC.Label using (e-thunk)

module Once.LinCore.VCode.Sim.Land.ManyUseCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; Gd; Fn; many; cin; cin-gd)
open import Once.LinCore.Core.Values fmt bw using (wsz; mfn; Lam; cω; cωᶜ; hdr; tmp; tnew)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; end; call; icallω; openω; epop; kbodyω)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm; sh-openω)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; []ᵉ; vw; Stk; []ˢ; _∷ˢ_; see; fsz)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; Univ; module Univ)
open import Once.LinCore.Lower fmt bw using (tl; idx)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; inv-stepH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; HFree; HFreeR)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_; St; module St; st; freshV; hd; ldN)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrls)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.Trampoline
import Once.LinCore.VCode.Machine.CellCall
import Once.LinCore.VCode.Machine.CellOpen
import Once.LinCore.VCode.Sim.Land.OneShotCall
import Once.LinCore.VCode.Trace.CellCall

module LW {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; nextAt; module Next)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr; CodeOf; Word1)
  open VRelW {FS} U wordOf using (VV; vfn; vv-len; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; susp; findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (gets-∷; gets-∷⁺; gets-++⁺; gets-sets-fresh; gets-sets-below; sets-miss; set-hit; freshV-ge; freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; off[]; offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.LinCore.VCode.Sim.Trampoline.OneShot fmt ans bw {FS} ds f ldConst fr wordOf using (as₁; c₁; xs₁; c₂; rs₁; c₃)
  open Once.LinCore.VCode.Sim.Trampoline.ManyUse fmt ans bw {FS} ds f ldConst fr wordOf using (gω; trampω; entryω; codeTω; Fω; nmω; Ltω; belowω; paramsω; blocksω)
  open Once.LinCore.VCode.Machine.CellCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr P using (cell-call; callM; frm-call)
  open Once.LinCore.VCode.Machine.CellOpen.CO fmt ans bw {FS} U ncty wordOf ldConst fr P using (open-keep)
  open Once.LinCore.VCode.Sim.Land.OneShotCall.LI fmt ans bw {FS} ds f ldConst fr wordOf P using (OTfn)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.CellCall.CT fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-cell; tr-ldN; callOK-cell; retF-of; retC-seqI; ≡ᵇ-eq)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (m≤n+m c w)

    -- the base, moved back along the machine's run (the run an opaque equation: no whnf of it)
    rebase : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n} {σ₁ σ₂ : VState} {k₀}
           → σ₁ ≡ σ₂ → (V : VRelated c r m n σ₂) → HFree c
           → (∀ {h} → InvH m r n h → Inj (VRelated.v-θ V) h) → HFreeR r → FrameOK σ₂ → BaseR c r m n σ₁ k₀
    rebase refl V hf ij hfr fok = base V hf ij hfr fok

    -- the prologue's facts, over the widths only (not elaborated in the landing's context)
    nd-lem : ∀ wA wX → All (λ d → ¬ 0 ≡ d) (xs₁ wA wX)
    nd-lem wA wX = Data.List.Relation.Unary.All.map (λ le → <⇒≢ (≤-trans (up-fresh wA 1) le)) (freshV-ge wX (c₁ wA))

    ep-lem : ∀ wA (ptr : W) wa → sets (set ∅ 0 ptr) (as₁ wA) wa 0 ≡ just ptr
    ep-lem wA ptr wa = trans (sets-miss (set ∅ 0 ptr) (as₁ wA) wa 0 (Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge wA 1))) (set-hit ∅ 0 ptr)

    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

  -- ★★ the landing, for any many-use closure whose lent body is `kbodyω dz b γ` (word 1 names it)
  land-icallω-at : ∀ {Δ Es g X A B S U′} (dz : Defs Δ) (b : Tm Δ X A B) (γ : Gd g b)
                     {lam : Lam many g X A B} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {i x a} {os : Stk S} {n σ h k₀}
                 → (∀ {w} → Word1 lam w → CodeOf (_ , kbodyω dz b γ) w)
                 → (st : StepI (icallω ⨾ k) r (vw (mfn i lam x) es ∥ a ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                               (openω {X = X} ⨾ call (kbodyω dz b γ) ⨾ epop ⨾ end) (frm {t = just (Fn many g A B)} k (vw (mfn i lam x) es) os r)
                               (vw (mfn i lam x) []ᵉ ∥ a ∷ˢ []ˢ) n)
                 → OTfn
                 → InvI (vw (mfn i lam x) es ∥ a ∷ˢ os) r n h → BaseR (icallω ⨾ k) r (vw (mfn i lam x) es ∥ a ∷ˢ os) n σ k₀
                 → Land st σ k₀
  land-icallω-at {Δ} {Es} {g} {X} {A} {B} {S} {U′} dz b γ {lam} {k} {r} {es} {i} {x} {a} {os} {n} {σ@(vstate fb₀ bl₀ cd e (mem s al) sk)} {h} {k₀}
    W1 stp oT inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nc ∷ en) ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
                 ; v-here = (refl , hb , hf , (((_ , gV , vfn {wx = wx} {wb = wb} w1 cc cf co vx at lb) , pe) , ((wa , gA , va) , pOs))
                                , ((bc , be) , (bA , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr (nx , fsl , so)) =
    land (suc (length xs)) k₀ (STO ⟫ done) refl
         (rebase EQ W′ (tt , tt , tt) (λ inv′ → inj-keep STO inv₁ (tt ∷ []) inj₁ inv′) (hfk , hfr) FOK)
         refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) EQ) (trans LG (sym (++-identityʳ _))))
         (m≤n+m k₀ (vctrls {FS} ldConst fr P (suc (length xs)) σ))
         TR
    where
      H = LocState.heapMem s
      wA = wsz A
      wX = wsz X
      wB = wsz B
      κ = kbodyω dz b γ
      es₀ = vw (mfn i lam x) es
      m₂′ = vw x (vw (mfn i lam x) []ᵉ) ∥ a ∷ˢ []ˢ
      -- the image's second step: the trampoline's `openω`
      STO : StepI (openω {X = X} ⨾ call κ ⨾ epop ⨾ end) (frm k es₀ os r) (vw (mfn i lam x) []ᵉ ∥ a ∷ˢ []ˢ) n (_ ∷ [])
                  (call κ ⨾ epop ⨾ end) (frm k es₀ os r) m₂′ n
      STO = StepI.i-shuffle (sh-openω {lam = lam} {i = i} {x = x} {es = vw (mfn i lam x) []ᵉ} {os = a ∷ˢ []ˢ} refl)
      ι = place θ i
      ptr = cellPtr ι
      -- word 1: the lent body's trampoline
      mo : (_ , κ) ∈ allK U
      mo = proj₁ (W1 w1)
      j = idx mo
      -- the caller's next point
      Nx = nextAt F L tt
      L′ = Next.L′ Nx
      cK = codeOf F L′
      c₀ = St.fresh σL
      rs₀ = proj₁ (freshV wB c₀)
      gT = gω dz b γ j
      fg : findFn P (e-thunk (tl j)) ≡ just gT
      fg = oT mo (trampω dz b γ j)
      ep : e (hd nc) ≡ just ptr
      ep = hd-get e nc gV
      hw : H (cellLoc ι 1) ≡ just (SV-Code (tl j))
      hw = trans (proj₁ (proj₂ at)) (cong just (proj₂ (W1 w1)))
      at5 : At H ι hdr wx
      at5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      m₁ = callM (fr gT) (mem s al) ptr (SV-Code (tl j))
      st₁ = susp fb₀ bl₀ e cK rs₀ ∷ sk
      as = as₁ wA
      xs = xs₁ wA wX
      e₀ = sets (set ∅ 0 ptr) as wa
      S1 = cell-call fb₀ bl₀ cK sk e (mem s al) (hd nc) 1 (nc ++ na) rs₀ ι (tl j) (ptr ∷ wa) gT ep hw (gets-++⁺ e nc na gV gA) fg ru
      -- ★ (D744) the trace: the cell call (its arity, its return count), then the prologue
      ar : length (ptr ∷ wa) ≡ length (VFun.params gT)
      ar = trans (cong suc (trans (vv-len va) (sym (freshV-len wA 1)))) (cong length (sym (paramsω dz b γ j)))
      rt = retF-of gT (length rs₀) _ (blocksω dz b γ j) (entryω dz b γ j)
             (trans (retC-seqI (just (length rs₀)) (ldN 0 hdr xs) _)
                    (≡ᵇ-eq (length (rs₁ wA wX wB)) (length rs₀) (trans (freshV-len wB (c₂ wA wX)) (sym (freshV-len wB c₀)))))
      OKc = callOK-cell e (mem s al) (hd nc) 1 (nc ++ na) rs₀ ι (tl j) gT wX (ptr ∷ wa) ep (s≤s z≤n) (s≤s z≤n)
                        hw (proj₁ (proj₂ lb)) fg (gets-++⁺ e nc na gV gA) ar rt
      TR = tr-cell fb₀ bl₀ cK sk e (mem s al) (hd nc) 1 (nc ++ na) rs₀ S1 OKc
                   (tr-ldN 0 hdr xs (codeTω dz b γ j) _ (entryω dz b γ j) tt)
      -- the prologue: the contents loaded, the cell kept
      nd : All (λ d → ¬ 0 ≡ d) xs
      nd = nd-lem wA wX
      ep₀ : e₀ 0 ≡ just ptr
      ep₀ = ep-lem wA ptr wa
      len : length xs ≡ length wx
      len = trans (freshV-len wX (c₁ wA)) (sym (vv-len vx))
      OK = open-keep (fr gT) (VFun.blocks gT) (codeTω dz b γ j) st₁ 0 ι xs wx e₀ m₁ ep₀ nd at5 len ru
      m₂ = proj₁ OK
      HP : LocState.heapMem (Mem.loc m₂) ≡ LocState.heapMem (Mem.loc m₁)
      HP = proj₁ (proj₂ (proj₂ OK))
      HL : LocState.halted (Mem.loc m₂) ≡ Data.Bool.false
      HL = proj₁ (proj₂ (proj₂ (proj₂ OK)))
      AL : Mem.alloc m₂ ≡ Mem.alloc m₁
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ OK))))
      LG : LocState.ev-log (Mem.loc m₂) ≡ LocState.ev-log (Mem.loc m₁)
      LG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ OK))))
      e₂ = sets e₀ xs wx
      σ₂ = vstate (fr gT) (VFun.blocks gT) (codeTω dz b γ j) e₂ m₂ st₁
      EQ : stepsS P (suc (length xs)) σ ≡ σ₂
      EQ = trans (cong (stepsS P (length xs))
                   (trans S1 (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ wa)) m₁ st₁) (entryω dz b γ j))))
                 (proj₁ (proj₂ OK))
      -- the frames: nothing freed
      fc = frm-call (fr gT) (mem s al) ptr (SV-Code (tl j))
      fmT : Frm H (LocState.heapMem (Mem.loc m₂)) al (Mem.alloc m₂) []
      fmT = record
        { h-miss = λ hl q → trans (cong (λ G → G hl) HP) (Frm.h-miss fc hl q)
        ; a-size = λ y → trans (cong (λ q → AllocState.block-size q y) AL) (Frm.a-size fc y)
        ; a-next = trans (cong AllocState.next-heap-ref AL) (Frm.a-next fc)
        ; a-free = λ y q → trans (cong (λ z → AllocState.freed z y) AL) (Frm.a-free fc y q) }
      cellV : VV (θ , H , al) (mfn i lam x) (ptr ∷ [])
      cellV = vfn w1 cc cf co vx at lb
      -- the trampoline's names: the contents, the cell, the argument
      gx : gets e₂ xs ≡ just wx
      gx = gets-sets-fresh e₀ wX (c₁ wA) wx (vv-len vx)
      g0 : gets e₂ (0 ∷ []) ≡ just (ptr ∷ [])
      g0 = gets-∷⁺ e₂ 0 [] (trans (sets-miss e₀ xs wx 0 nd) ep₀) refl
      ga : gets e₂ as ≡ just wa
      ga = trans (gets-sets-below e₀ (c₁ wA) xs wx as (freshV-below wA 1) (freshV-ge wX (c₁ wA)))
                 (gets-sets-fresh (set ∅ 0 ptr) wA 1 wa (vv-len va))
      up = up-fresh wB c₀
      W′ : VRelated (call κ ⨾ epop ⨾ end) (frm k es₀ os r) m₂′ n σ₂
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-tr gT (st (Fω dz b γ j) [])) (Ltω dz b γ j mo)
        ; v-here = refl , refl , refl
                 , ( ((wx , gx , vv-frame fmT (off[] x) vx) , ((ptr ∷ [] , g0 , vv-frame fmT (off[] (mfn i lam x)) cellV) , tt))
                   , ((wa , ga , vv-frame fmT (off[] a) va) , tt))
                 , belowω dz b γ j mo
        ; v-kr   = kr-call ρ L′ hf hb (rsm-at refl)
                     (envN-frame fmT (nc ∷ en) es₀ (offE[] es₀) ((ptr ∷ [] , gV , cellV) , pe))
                     (stkN-frame fmT ns₀ os (offS[] os) pOs)
                     c₀ refl (bc , be) bOs
                     (belowA-up {c = c₀} {Ts = Fn many g A B ∷ Es} (nc ∷ en) (bc , be) up
                       , (freshV-below wB c₀ , belowA-up {c = c₀} ns₀ bOs up))
                     (kr-frame fmT (offR[] r) kr)
        ; v-run  = HL }
      -- the frames in force: the trampoline's, the caller's saved
      FOK : FrameOK σ₂
      FOK = ( (subst (1 ≤_) (sym (Frm.a-next fmT)) (proj₁ nx)
              , λ y le → trans (Frm.a-free fmT y []) (proj₂ nx y (subst (_≤ y) (Frm.a-next fmT) le)))
            , cong AllocState.frame-slots AL
            , subst (λ z → SavedOK z st₁) (sym (cong AllocState.saved-frames AL)) (fsl , so) )
      -- the image: the call (a temporary), then the view (a read)
      inH = InvI.i-h inv
      inv₁ = proj₂ (inv-stepH stp inH)
      inj₁ = inj-keep stp inH (tt ∷ []) (inj inH) inv₁


  -- ★★ step₀'s case: a many-use closure's lent call (`KIn`'s `lct` fact: word 1 is the lent body's)
  land-icallω : ∀ {Es g X A B S U′} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {a} {os : Stk S} {n σ h k₀}
              → OTfn → Univ.lct U (Fn many g A B) ≡ true → (q : see es ≡ mfn i lam x)
              → InvI (es ∥ a ∷ˢ os) r n h → BaseR (icallω ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
              → Land (StepI.i-icallω {k = k} {r = r} {es = es} {a = a} {os = os} {n = n} q) σ k₀
  land-icallω {k = k} {r = r} {lam = cω dz b γ} {i = i} {x = x} {es = vw _ es} {a = a} {os = os} {n = n} oT lc refl inv bR =
    land-icallω-at dz b γ (λ w1 → w1 lc) (StepI.i-icallω {k = k} {r = r} {lam = cω dz b γ} {i = i} {x = x} {es = vw (mfn i (cω dz b γ) x) es} {a = a} {os = os} {n = n} refl) oT inv bR
  land-icallω {k = k} {r = r} {lam = cωᶜ dz b₀ γ} {i = i} {x = x} {es = vw _ es} {a = a} {os = os} {n = n} oT lc refl inv bR =
    land-icallω-at dz (cin b₀) (cin-gd b₀ γ) (λ w1 → w1 lc) (StepI.i-icallω {k = k} {r = r} {lam = cωᶜ dz b₀ γ} {i = i} {x = x} {es = vw (mfn i (cωᶜ dz b₀ γ) x) es} {a = a} {os = os} {n = n} refl) oT inv bR
