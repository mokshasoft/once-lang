-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.CellCopy (was `VLandCCopy`, T4b) — plan 0.159 (D740/D741): ★ A CELL'S COPY
-- (`StepI.i-ccopy`, `StepI.i-ncopy`) LANDS through its trampoline's cell
-- part. The image takes the copy (into `blockᴵ (ktrc X C)`, a temporary),
-- then the trampoline block's `copen` (a shuffle, no event: the viewed
-- cell's contents over it); the machine takes the cell call (`vcallc`,
-- `VCode.Machine.CellCall`: the code word 2 names the contents' copy trampoline, live at
-- the cell type's copy index, found by `o-tfn`), then the prologue
-- (`VCode.Machine.CellOpen.open-keep`: the contents loaded, the cell kept). The relation
-- lands at the trampoline's `call (kcopy X) ⨾ epop ⨾ reclose ⨾ end` in its
-- root (`VCode.Sim.Relation.Root.r-tr`, `VCode.Sim.Trampoline.Copy.LtC`), the caller suspended at its next
-- point (`kr-call`); nothing is freed, so every value keeps its words.
-- A closure's cell and a ν's are the same shape (word 2 `CodeOfC`), each
-- landed by its own case.
-- Build time: the copy's run equation is `run-eq` over an abstract step
-- count N, never a concrete literal count (Agda unfolds `stepsS`
-- exponentially at a literal; `VCode.Sim.Land.NuCopy` 154 s → 42 s, D742).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m; <⇒≢)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
import Data.Bool
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState; SV-Code)
open import Once.CCC.Label using (e-thunk)

module Once.LinCore.VCode.Sim.Land.CellCopy
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Fn; Nu; Kone)
open import Once.LinCore.Core.Values fmt bw using (wsz; mone; mfn; Lam; hdr; tmp; tnew)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; end; call; epop; ccopy; copen; reclose; kcopy)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm; sh-copen)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; []ᵉ; vw; Stk; []ˢ; _∷ˢ_; see; fsz)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; Univ; module Univ; module In)
open import Once.LinCore.Lower fmt bw using (tl; idx; nameOf)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; inv-stepH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; HFree; HFreeR)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VCode; vcall; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; _∥ₙ_; St; module St; st; freshV; hd; ldN; module Lowering; flatK?; fcopy)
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
import Once.LinCore.VCode.Trace.CellCall
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.Land.OneShotCall

module LC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (inCc)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; nextAt; module Next)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr; CodeOfC)
  open VRelW {FS} U wordOf using (VV; vfn; vnu; vone; vv-len; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; susp; findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (gets-∷; gets-∷⁺; gets-sets-fresh; sets-miss; set-hit; freshV-ge; freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; off[]; offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.LinCore.VCode.Sim.Trampoline.Copy fmt ans bw {FS} ds f ldConst fr wordOf using (xsC; gC; trampC-eq; entryC; codeTC; stC; LtC; atC; belowC; retTC)
  open Once.LinCore.VCode.Machine.CellCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr P using (cell-call; callM; frm-call)
  open Once.LinCore.VCode.Machine.CellOpen.CO fmt ans bw {FS} U ncty wordOf ldConst fr P using (open-keep)
  open Once.LinCore.VCode.Sim.Land.OneShotCall.LI fmt ans bw {FS} ds f ldConst fr wordOf P using (OTfn)
  open L P using (Land; land)
  open Lowering U ncty using (nullK; nullC; callK; lowC; trampRet)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (NotVop)
  open Once.LinCore.VCode.Trace.CellCall.CT fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-cell; tr-ldN; callOK-cell)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (m≤n+m c w)

    -- the base, moved back along the machine's run (the run an opaque equation: no whnf of it)
    rebase : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n} {σ₁ σ₂ : VState} {k₀}
           → σ₁ ≡ σ₂ → (V : VRelated c r m n σ₂) → HFree c
           → (∀ {h} → InvH m r n h → Inj (VRelated.v-θ V) h) → HFreeR r → FrameOK σ₂ → BaseR c r m n σ₁ k₀
    rebase refl V hf ij hfr fok = base V hf ij hfr fok

    -- the prologue's facts, over the width only (not elaborated in the landing's context)
    nd-lem : ∀ w → All (λ d → ¬ 0 ≡ d) (xsC w)
    nd-lem w = Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge w 1)

    -- the run: the call, then the prologue (over an abstract count: no unfolding of `stepsS`)
    run-eq : ∀ N (σ τ τ′ σ₂ : VState) → Machine.stepS {FS} {ℕ} Data.Nat._≟_ ldConst fr P σ ≡ τ → τ ≡ τ′
           → stepsS P N τ′ ≡ σ₂ → stepsS P (suc N) σ ≡ σ₂
    run-eq N σ τ τ′ σ₂ s₁ e₁ r = trans (cong (stepsS P N) (trans s₁ e₁)) r

    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

  -- the copy trampoline's point starts with no SigOp: a call, a null test, or (G1, flat) an allocation
  nvTC : ∀ X j m → NotVop (codeTC X j m)
  nvTC X j nothing  = byB (nullK (kcopy X)) (freshV (wsz X) 1)
    where
      kT : Nm × ℕ → Nm → St → VCode ℕ × St
      kT r rs σ = lowC {X ∷ Nu Kone ∷ [] ∣ X ∷ []} ((proj₁ r ∷ (0 ∷ []) ∷ []) ∥ₙ (rs ∷ [])) (epop ⨾ reclose {X = X} {C = Nu Kone} ⨾ end) (tt , tt , tt) trampRet σ
      byB : ∀ b r → NotVop (proj₁ (if b then nullC (hd (proj₁ r)) (proj₁ r) (vcall (nameOf j) (proj₁ r ++ [])) (wsz X) (kT r) (st (proj₂ r) [])
                                        else callK (vcall (nameOf j) (proj₁ r ++ [])) (wsz X) (kT r) (st (proj₂ r) [])))
      byB true  r = tt
      byB false r = tt
  nvTC X j (just (fcopy w)) = tt

  ----------------------------------------------------------------------
  -- ★★ a closure's copy
  ----------------------------------------------------------------------

  land-ccopy : ∀ {Es kd g X A B S U′} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U′} {r : Ret U′ T₀}
                 {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n σ h k₀}
             → OTfn → (q : see es ≡ mfn i lam x)
             → InvI (es ∥ mone ∷ˢ os) r n h → BaseR (ccopy ⨾ k) r (es ∥ mone ∷ˢ os) n σ k₀
             → Land (StepI.i-ccopy {k = k} {r = r} {es = es} {os = os} {n = n} q) σ k₀
  land-ccopy {Es} {kd} {g} {X} {A} {B} {S} {U′} {k} {r} {lam} {i} {x} {vw _ es} {os} {n} {σ@(vstate fb₀ bl₀ cd e (mem s al) sk)} {h} {k₀}
    oT refl inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nc ∷ en) ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
                 ; v-here = (refl , hb , hf , (((_ , gV , vfn {wx = wx} w1 cc cf co vx at lb) , pe) , (_ , pOs))
                                , ((bc , be) , (bA , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr (nx , fsl , so)) =
    land (suc (length xs)) k₀ (STO ⟫ done) refl
         (rebase EQ W′ (tt , tt , tt , tt) (λ inv′ → inj-keep STO inv₁ [] inj₁ inv′) (hfk , hfr) FOK)
         refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) EQ) (trans LG (sym (++-identityʳ _))))
         (m≤n+m k₀ (vctrls {FS} ldConst fr P (suc (length xs)) σ))
         TR
    where
      H = LocState.heapMem s
      w = wsz X
      C = Fn kd g A B
      v = mfn i lam x
      es₀ = vw v es
      m₂′ = vw x (vw v []ᵉ) ∥ mone ∷ˢ []ˢ
      -- the image's first step: the copy's call
      stp : StepI (ccopy ⨾ k) r (es₀ ∥ mone ∷ˢ os) n (tmp (tnew fsz) ∷ [])
                  (copen {X = X} ⨾ call (kcopy X) ⨾ epop ⨾ reclose ⨾ end) (frm {t = just C} k es₀ os r) (vw v []ᵉ ∥ mone ∷ˢ []ˢ) n
      stp = StepI.i-ccopy {k = k} {r = r} {lam = lam} {i = i} {x = x} {es = es₀} {os = os} {n = n} refl
      -- the image's second step: the trampoline's `copen` (a read)
      STO : StepI (copen {X = X} ⨾ call (kcopy X) ⨾ epop ⨾ reclose ⨾ end) (frm k es₀ os r) (vw v []ᵉ ∥ mone ∷ˢ []ˢ) n []
                  (call (kcopy X) ⨾ epop ⨾ reclose ⨾ end) (frm k es₀ os r) m₂′ n
      STO = StepI.i-shuffle (sh-copen {lam = lam} {i = i} {x = x} {es = vw v []ᵉ} {os = mone ∷ˢ []ˢ} refl)
      ι = place θ i
      ptr = cellPtr ι
      -- word 2: the contents' copy trampoline
      mc : X ∈ Univ.cts U
      mc = proj₁ cc
      mo : (_ , kcopy X) ∈ allK U
      mo = inCc mc
      j = idx mo
      -- the caller's next point
      Nx = nextAt F L tt
      L′ = Next.L′ Nx
      cK = codeOf F L′
      c₀ = St.fresh σL
      rs₀ = proj₁ (freshV 1 c₀)
      mF = flatK? (kcopy X)
      gT = gC X j mF
      fg : findFn P (e-thunk (tl j)) ≡ just gT
      fg = oT mo (trampC-eq mc)
      ep : e (hd nc) ≡ just ptr
      ep = hd-get e nc gV
      hw : H (cellLoc ι 2) ≡ just (SV-Code (tl j))
      hw = trans (proj₁ (proj₂ (proj₂ at))) (cong just (proj₂ cc))
      at5 : At H ι hdr wx
      at5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      m₁ = callM (fr gT) (mem s al) ptr (SV-Code (tl j))
      st₁ = susp fb₀ bl₀ e cK rs₀ ∷ sk
      xs = xsC w
      e₀ = set ∅ 0 ptr
      S1 = cell-call fb₀ bl₀ cK sk e (mem s al) (hd nc) 2 nc rs₀ ι (tl j) (ptr ∷ []) gT ep hw gV fg ru
      -- ★ (D744) the trace: the cell call (its arity, its one result), then the prologue
      ar : length (ptr ∷ []) ≡ length (VFun.params gT)
      ar = refl
      rt = retTC X mo mF
      OKc = callOK-cell e (mem s al) (hd nc) 2 nc rs₀ ι (tl j) gT w (ptr ∷ []) ep (s≤s z≤n) (s≤s (s≤s z≤n))
                        hw (proj₁ (proj₂ lb)) fg gV ar rt
      TR = tr-cell fb₀ bl₀ cK sk e (mem s al) (hd nc) 2 nc rs₀
                   (trans S1 (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ [])) m₁ st₁) (entryC X j mF)))
                   OKc (tr-ldN 0 hdr xs (codeTC X j mF) _ refl (nvTC X j mF))
      -- the prologue: the contents loaded, the cell kept
      nd : All (λ d → ¬ 0 ≡ d) xs
      nd = nd-lem w
      ep₀ : e₀ 0 ≡ just ptr
      ep₀ = set-hit ∅ 0 ptr
      len : length xs ≡ length wx
      len = trans (freshV-len w 1) (sym (vv-len vx))
      OK = open-keep (fr gT) (VFun.blocks gT) (codeTC X j mF) st₁ 0 ι xs wx e₀ m₁ ep₀ nd at5 len ru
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
      σ₂ = vstate (fr gT) (VFun.blocks gT) (codeTC X j mF) e₂ m₂ st₁
      EQ : stepsS P (suc (length xs)) σ ≡ σ₂
      EQ = run-eq (length xs) σ _ _ σ₂ S1
                  (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ [])) m₁ st₁) (entryC X j mF))
                  (proj₁ (proj₂ OK))
      -- the frames: nothing freed
      fc = frm-call (fr gT) (mem s al) ptr (SV-Code (tl j))
      fmT : Frm H (LocState.heapMem (Mem.loc m₂)) al (Mem.alloc m₂) []
      fmT = record
        { h-miss = λ hl q → trans (cong (λ G → G hl) HP) (Frm.h-miss fc hl q)
        ; a-size = λ y → trans (cong (λ q → AllocState.block-size q y) AL) (Frm.a-size fc y)
        ; a-next = trans (cong AllocState.next-heap-ref AL) (Frm.a-next fc)
        ; a-free = λ y q → trans (cong (λ z → AllocState.freed z y) AL) (Frm.a-free fc y q) }
      cellV : VV (θ , H , al) v (ptr ∷ [])
      cellV = vfn w1 cc cf co vx at lb
      -- the trampoline's names: the contents, the cell
      gx : gets e₂ xs ≡ just wx
      gx = gets-sets-fresh e₀ w 1 wx (vv-len vx)
      g0 : gets e₂ (0 ∷ []) ≡ just (ptr ∷ [])
      g0 = gets-∷⁺ e₂ 0 [] (trans (sets-miss e₀ xs wx 0 nd) ep₀) refl
      up = up-fresh 1 c₀
      W′ : VRelated (call (kcopy X) ⨾ epop ⨾ reclose ⨾ end) (frm k es₀ os r) m₂′ n σ₂
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-tr gT (stC X j mF)) (LtC X C mo)
        ; v-here = sym (atC X C mo) , refl , refl
                 , ( ((wx , gx , vv-frame fmT (off[] x) vx) , ((ptr ∷ [] , g0 , vv-frame fmT (off[] v) cellV) , tt))
                   , (([] , refl , vone) , tt))
                 , belowC X C
        ; v-kr   = kr-call ρ L′ hf hb (rsm-at refl)
                     (envN-frame fmT (nc ∷ en) es₀ (offE[] es₀) ((ptr ∷ [] , gV , cellV) , pe))
                     (stkN-frame fmT ns₀ os (offS[] os) pOs)
                     c₀ refl (bc , be) bOs
                     (belowA-up {c = c₀} {Ts = C ∷ Es} (nc ∷ en) (bc , be) up
                       , (freshV-below 1 c₀ , belowA-up {c = c₀} ns₀ bOs up))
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
