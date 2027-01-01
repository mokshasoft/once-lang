-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.Fate — plan 0.159 step 4a (3f): ★ A RUNNING VCODE STATE HAS NOT FAULTED, along a run whose
-- residue's trace is given (`nf-steps`).
--
-- So a run's end that left as a running state left (`Layers.VEndLeft`) has not faulted either, and the emission owes
-- nothing for a run into a fault: a framed function's body need not be shown to fault as the unframed one does.
--
-- The trace is asked at one place: a SigOp's step sets `halted` whatever it was (`exec-abstract`), so its argument's
-- run must not fault, which the residue says (`RegsOff.Fit`). Every other instruction: `FlatLeft.FaultPres.abs-fault`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; m≤m+n; +-suc; <⇒<ᵇ)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; T)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.Type using (fits-int; fits-float)
import Once.CCC.Machine.FlatLeft
import Once.LinCore.VCode.Machine.RegsOff
import Once.LinCore.VCode.Machine.OpRegs
import Once.LinCore.VCode.Trace.Residue

module Once.LinCore.VCode.Machine.Fate (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Machine.Straight fmt using (Straight; module Straight; Headed; hd-call; hd-callt; hd-callc; hd-straight; headed)

module FT {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr
  open FlatMachine {FS} using (gate-ok; tag-test; present; by-push; by-call; pop-mem; leave-frame)
  open AbstractExec {FS} using (exec-abstract)
  open Once.CCC.Machine.FlatLeft.FaultPres {FS} using (abs-fault)
  open Once.LinCore.VCode.Machine.RegsOff.RO fmt {FS} ldConst using (Fit; module Fit; ArgOK)
  open Once.LinCore.VCode.Machine.OpRegs.OR fmt {FS} ldConst using (storeAl; bufAl; argAl; loadBack)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (VRes; Tr; res-op; module OpEx)

  Runs : Mem → Set
  Runs m = LocState.halted (Mem.loc m) ≡ false

  Sound : Mem → Set
  Sound m = LocState.faulted (Mem.loc m) ≡ false

  -- ★ running, it has not faulted
  -- (a record: a goal unifies with a lemma's by the memory, not unfolded)
  record NF (m : Mem) : Set where
    constructor nf
    field sound : Runs m → Sound m
  open NF

  ----------------------------------------------------------------------
  -- 1. AN INSTRUCTION
  ----------------------------------------------------------------------

  private
    nf-if : ∀ (b : Bool) {x y} → NF x → NF y → NF (if b then x else y)
    nf-if true  p q = p
    nf-if false p q = q

    nf-may : ∀ {A : Set} (o : Maybe A) {k : A → Env × Mem} {z} → (∀ a → NF (proj₂ (k a))) → NF (proj₂ z) → NF (proj₂ (maybe′ k z o))
    nf-may (just a) p q = p a
    nf-may nothing  p q = q

  run-nf : ∀ i m → Sound m → NF (run i m)
  run-nf i m f = go (gate-ok i s al)
    where
      s = Mem.loc m
      al = Mem.alloc m
      go : ∀ b → NF (if b then mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al)) else faultM (mem s al))
      go true  = nf (λ h → trans (abs-fault i s al h) f)
      go false = nf (λ ())

  private
    pop-nf : ∀ b mv s al al′ → LocState.faulted s ≡ false → NF (if b then mem (pop-mem Output mv s) al else faultM (mem s al′))
    pop-nf true  (just v) s al al′ f = nf (λ _ → f)
    pop-nf true  nothing  s al al′ f = nf (λ ())
    pop-nf false mv       s al al′ f = nf (λ ())

    pushIf-nf : ∀ t w m → Sound m → NF (pushIf t w m)
    pushIf-nf (just true)  w        m f = nf (λ _ → f)
    pushIf-nf (just false) (just v) m f = nf (λ _ → f)
    pushIf-nf (just false) nothing  m f = nf (λ ())
    pushIf-nf nothing      w        m f = nf (λ ())

    nz-nf : ∀ w m → Sound m → NF (nzRun w m)
    nz-nf (SV-Lit fits-int n)   m f = run-nf (instr-reg-op out-nz) (withO (SV-Lit fits-int n) m) f
    nz-nf (SV-Lit fits-float n) m f = nf (λ ())
    nz-nf (SV-Ptr _)            m f = nf (λ ())
    nz-nf (SV-Tag _)            m f = nf (λ ())
    nz-nf (SV-Code _)           m f = nf (λ ())

  ----------------------------------------------------------------------
  -- 2. ★ A SIGOP THROUGH THE BUFFER: its argument's run does not fault in a frame that covers it
  ----------------------------------------------------------------------

  private
    slots : Mem → ℕ
    slots m = AllocState.frame-slots (Mem.alloc m)

    T-true : ∀ {b} → T b → b ≡ true
    T-true {true} _ = refl

    store-ok : ∀ k w s al → (k <ᵇ AllocState.frame-slots al) ≡ true → LocState.faulted s ≡ false → Sound (run (store-at-slot k) (withO w (mem s al)))
    store-ok k w s al lt f = go (k <ᵇ AllocState.frame-slots al) lt
      where
        go : ∀ b → b ≡ true → Sound (if b then mem (proj₁ (exec-abstract (store-at-slot k) (record s { regs = writeReg (LocState.regs s) Output w }) al)) al
                                     else faultM (withO w (mem s al)))
        go true _ = f

    lea-ok : ∀ k s al → (k <ᵇ AllocState.frame-slots al) ≡ true → LocState.faulted s ≡ false → Sound (run (lea-slot k) (mem s al))
    lea-ok k s al lt f = go (k <ᵇ AllocState.frame-slots al) lt
      where
        go : ∀ b → b ≡ true → Sound (if b then mem (proj₁ (exec-abstract (lea-slot k) s al)) al else faultM (mem s al))
        go true _ = f

    lea-in : ∀ s al → (0 <ᵇ AllocState.frame-slots al) ≡ true → LocState.faulted s ≡ false → Sound (run mov-to-input (run (lea-slot 0) (mem s al)))
    lea-in s al lt f = go (0 <ᵇ AllocState.frame-slots al) lt
      where
        go : ∀ b → b ≡ true → Sound (run mov-to-input (if b then mem (proj₁ (exec-abstract (lea-slot 0) s al)) al else faultM (mem s al)))
        go true _ = f

    buf-ok : ∀ k ws m → k + length ws ≤ slots m → Sound m → Sound (bufIn k ws m)
    buf-ok k []       m le f = f
    buf-ok k (w ∷ ws) m le f = buf-ok (suc k) ws (run (store-at-slot k) (withO w m))
      (subst (λ al → suc k + length ws ≤ AllocState.frame-slots al) (sym (storeAl k w (Mem.loc m) (Mem.alloc m))) le′)
      (store-ok k w (Mem.loc m) (Mem.alloc m) (T-true (<⇒<ᵇ (≤-trans (s≤s (m≤m+n k (length ws))) le′))) f)
      where
        le′ : suc k + length ws ≤ slots m
        le′ = subst (_≤ slots m) (+-suc k (length ws)) le

    arg-ok : ∀ kd ws m → ArgOK kd ws → (0 <ᵇ slots m) ≡ true → Sound m → Sound (argM kd ws m)
    arg-ok k-reg  []       m () _ f
    arg-ok k-reg  (w ∷ ws) m _  _ f = f
    arg-ok k-mem  ws       m _  l f = lea-in (Mem.loc m) (Mem.alloc m) l f
    arg-ok k-none ws       m _  l f = lea-in (Mem.loc m) (Mem.alloc m) l f

    ans-ok : ∀ kd a m → (kd ≡ k-mem → (a <ᵇ slots m) ≡ true) → Sound m → Sound (ansM kd a m)
    ans-ok k-reg  a m l f = f
    ans-ok k-none a m l f = f
    ans-ok k-mem  a m l f = lea-ok a (Mem.loc m) (Mem.alloc m) (l refl) f

    out-nf : ∀ k n m → NF m → NF (proj₂ (bufOut k n m))
    out-nf k zero    m f = f
    out-nf k (suc n) m f = out-nf (suc k) n (run (load-from-slot k) m)
      (nf (λ h → sound (run-nf (load-from-slot k) m (sound f (loadBack k m h))) h))

    back-nf : ∀ kd a r m → NF m → NF (proj₂ (ansOut kd a r m))
    back-nf k-reg  a r m f = f
    back-nf k-mem  a r m f = out-nf a r m f
    back-nf k-none a r m f = f

  op-nf : ∀ s ws r m → Fit s ws (Mem.alloc m) → Sound m → NF (proj₂ (opRun s ws r m))
  op-nf s ws r m ft f = back-nf kB (length ws) r (run (instr-sigop (Sig.info s)) m₃) (run-nf (instr-sigop (Sig.info s)) m₃ f₃)
    where
      kA = kind (SigOpInfo.baseA (Sig.info s))
      kB = kind (SigOpInfo.conB (Sig.info s))
      m₁ = bufIn 0 ws m
      m₂ = argM kA ws m₁
      m₃ = ansM kB (length ws) m₂
      al₁ : Mem.alloc m₁ ≡ Mem.alloc m
      al₁ = bufAl 0 ws m
      al₂ : Mem.alloc m₂ ≡ Mem.alloc m
      al₂ = trans (argAl kA ws m₁) al₁
      at : ∀ k {al} → al ≡ Mem.alloc m → (k <ᵇ slots m) ≡ true → (k <ᵇ AllocState.frame-slots al) ≡ true
      at k e l = trans (cong (λ al → k <ᵇ AllocState.frame-slots al) e) l
      f₃ : Sound m₃
      f₃ = ans-ok kB (length ws) m₂ (λ q → at (length ws) al₂ (Fit.f-out ft q))
             (arg-ok kA ws m₁ (Fit.f-arg ft) (at 0 al₁ (Fit.f-in ft)) (buf-ok 0 ws m (Fit.f-len ft) f))

  vop-nf : ∀ s ws r m → (pureW s ≡ false → Fit s ws (Mem.alloc m)) → Sound m → NF (proj₂ (vopRun s ws r m))
  vop-nf s ws r m ft f = go (pureW s) ft
    where
      word : ∀ b → NF (if b then m else faultM m)
      word true  = nf (λ _ → f)
      word false = nf (λ ())
      go : ∀ b → (b ≡ false → Fit s ws (Mem.alloc m)) → NF (proj₂ (if b then wordRun s ws m else opRun s ws r m))
      go true  _ = word (present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws))
      go false g = op-nf s ws r m (g refl) f

  ----------------------------------------------------------------------
  -- 3. ★ A STEP
  ----------------------------------------------------------------------

  -- an instruction's residue, where it has one here
  FitHere : VIns ℕ → Env → Mem → Set
  FitHere i e m = Once.LinCore.VCode.Machine.RegsOff.RO.FitI fmt {FS} ldConst i e (Mem.alloc m)

  stepI-nf : ∀ i e m → FitHere i e m → Sound m → NF (proj₂ (stepI i e m))
  stepI-nf (vmov d s)     e m _ f = nf-may (e s) (λ _ → nf (λ _ → f)) (nf (λ ()))
  stepI-nf (vld d p k)    e m _ f = nf-may (e p) (λ x → run-nf (load-at k) (withI x m) f) (nf (λ ()))
  stepI-nf (vst p k s)    e m _ f = nf-may (e p) (λ x → nf-may (e s) (λ y → run-nf (store-at k) (withO y (withI x m)) f) (nf (λ ()))) (nf (λ ()))
  stepI-nf (vaddr d p k)  e m _ f = nf-may (e p) (λ x → run-nf (addr-at k) (withI x m) f) (nf (λ ()))
  stepI-nf (valloc d k)   e m _ f = run-nf (instr-alloc-heap Output k) m f
  stepI-nf (vfree p k)    e m _ f = nf-may (e p) (λ x → run-nf (instr-free-heap k) (withI x m) f) (nf (λ ()))
  stepI-nf (vfreec a l k) e m _ f = nf-may (e a) (λ x → nf-may (e l) (λ y → run-nf (instr-free-chain k Output Input1) (withI y (withO x m)) f) (nf (λ ()))) (nf (λ ()))
  stepI-nf (vpush s)      e m _ f = nf-may (e s) (λ x → nf (λ _ → f)) (nf (λ ()))
  stepI-nf (vpop d)       e m _ f = pop-nf ((AllocState.frame-slots (Mem.alloc m) Data.Nat.≡ᵇ 1) ∧ by-push (AllocState.saved-frames (Mem.alloc m)) (AllocState.marks (Mem.alloc m)))
    (LocState.stackMem (Mem.loc m) (AllocState.current-frame (Mem.alloc m)) 0) (Mem.loc m) (leave-frame (Mem.alloc m)) (Mem.alloc m) f
  stepI-nf (vpushz p k)   e m _ f = nf-may (e p) (λ x → pushIf-nf (ifRd (present (ExecFinal.frame-gate {FS} (Mem.alloc m) k (sv-as-loc x))) (tag-test (atWord (Mem.loc m) k x))) (atWord (Mem.loc m) k x) m f) (nf (λ ()))
  stepI-nf (vtake d k)    e m _ f = run-nf (instr-list (l-take Output k)) m f
  stepI-nf (vgive s k)    e m _ f = nf-may (e s) (λ x → run-nf (instr-list (l-give Output k)) (withO x m) f) (nf (λ ()))
  stepI-nf (vbump d k)    e m _ f = run-nf (instr-list (l-bump Output k)) m f
  stepI-nf (vbumpt d k)   e m _ f = run-nf (instr-list (l-bumpt Output k)) m f
  stepI-nf vfits          e m _ f = run-nf (instr-list l-fits) m f
  stepI-nf (vroom n)      e m _ f = run-nf (instr-list (l-room n)) m f
  stepI-nf (vkeep s)      e m _ f = nf-may (e s) (λ x → nf (λ _ → f)) (nf (λ ()))
  stepI-nf (vlit d v)     e m _ f = run-nf (ldConst v) m f
  stepI-nf (vtag d t)     e m _ f = run-nf (instr-load-tag-lit t) m f
  stepI-nf (vcode d ℓ)    e m _ f = run-nf (instr-load-code-addr ℓ) m f
  stepI-nf (vop s as rs)  e m g f = go (gets e as) refl
    where
      go : ∀ o → gets e as ≡ o → NF (proj₂ (maybe′ (λ ws → let r = vopRun s ws (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) o))
      go (just ws) q = vop-nf s ws (length rs) m (g q) f
      go nothing   q = nf (λ ())
  stepI-nf (vnz d s)      e m _ f = nf-may (e s) (λ x → nz-nf x m f) (nf (λ ()))
  stepI-nf (vz d s)       e m _ f = nf-may (e s) (λ x → run-nf (instr-reg-op out-z) (withO x m) f) (nf (λ ()))
  stepI-nf (vcall g as rs)    e m _ f = nf (λ ())
  stepI-nf (vcallt g as rs)   e m _ f = nf (λ ())
  stepI-nf (vcallc c w as rs) e m _ f = nf (λ ())

  record NFσ (σ : VState) : Set where
    constructor nfσ
    field mem-nf : NF (VState.vmem σ)
  open NFσ

  private
    σ-if : ∀ (b : Bool) {x y} → NFσ x → NFσ y → NFσ (if b then x else y)
    σ-if true  p q = p
    σ-if false p q = q

    σ-may : ∀ {A : Set} (o : Maybe A) {k : A → VState} {z} → (∀ a → NFσ (k a)) → NFσ z → NFσ (maybe′ k z o)
    σ-may (just a) p q = p a
    σ-may nothing  p q = q

    call-nf : ∀ σ mf ws c rs → NFσ σ → NFσ (callS σ mf ws c rs)
    call-nf σ nothing  ws c rs f = nfσ (nf (λ ()))
    call-nf σ (just g) ws c rs f = nfσ (nf (sound (mem-nf f)))

    jump-nf : ∀ σ l as → NFσ σ → NFσ (jumpS σ l as)
    jump-nf σ l as f = σ-may (blockAt (VState.blocks σ) l) (λ b → σ-may (gets (VState.env σ) as) (λ _ → nfσ (mem-nf f)) (nfσ (nf (λ ())))) (nfσ (nf (λ ())))

    leave-nf : ∀ b m → NF m → NF (leaveM b m)
    leave-nf b (mem s al) f = nf-if (by-call (AllocState.marks al) ∧ (b Data.Nat.≡ᵇ AllocState.frame-slots al)) (nf (sound f)) (nf (λ ()))

    ret-nf : ∀ σ st mws → NFσ σ → NFσ (retS σ st mws)
    ret-nf σ []                      mws       f = nfσ (nf (λ ()))
    ret-nf σ (susp b bl e c rs ∷ st) nothing   f = nfσ (nf (λ ()))
    ret-nf σ (susp b bl e c rs ∷ st) (just ws) f = nfσ (leave-nf (VState.frame σ) (VState.vmem σ) (mem-nf f))

    -- (the residue read at the code's head)
    fit-at : ∀ i {c frm bl e m st} → VRes (vstate frm bl (i ⨾ c) e m st) → FitHere i e m
    fit-at (vop s as rs) {e = e} {m} r = λ g n → OpEx.x-fit (res-op {s} {as} {e} {m} r g) n
    fit-at (vmov _ _) r = _
    fit-at (vld _ _ _) r = _
    fit-at (vst _ _ _) r = _
    fit-at (vaddr _ _ _) r = _
    fit-at (valloc _ _) r = _
    fit-at (vfree _ _) r = _
    fit-at (vfreec _ _ _) r = _
    fit-at (vpush _) r = _
    fit-at (vpop _) r = _
    fit-at (vpushz _ _) r = _
    fit-at (vtake _ _) r = _
    fit-at (vgive _ _) r = _
    fit-at (vbump _ _) r = _
    fit-at (vbumpt _ _) r = _
    fit-at vfits r = _
    fit-at (vroom _) r = _
    fit-at (vkeep _) r = _
    fit-at (vlit _ _) r = _
    fit-at (vtag _ _) r = _
    fit-at (vcode _ _) r = _
    fit-at (vnz _ _) r = _
    fit-at (vz _ _) r = _
    fit-at (vcall _ _ _) r = _
    fit-at (vcallt _ _ _) r = _
    fit-at (vcallc _ _ _ _) r = _

  -- ★★ a step from a running state with its residue
  step-nf : ∀ σ → VRes σ → Sound (VState.vmem σ) → NFσ (stepS P σ)
  step-nf (vstate frm bl (i ⨾ c) e m st) r f = go (headed i) r
    where
      here : ∀ {fr′ bl′ c′ e′ st′} → NFσ (vstate fr′ bl′ c′ e′ m st′)
      here = nfσ (nf (λ _ → f))
      go : ∀ {i} → Headed i → VRes (vstate frm bl (i ⨾ c) e m st) → NFσ (stepS P (vstate frm bl (i ⨾ c) e m st))
      go (hd-call {g} {as} {rs})  _ = σ-if (LocState.halted (Mem.loc m)) here
        (σ-may (gets e as) (λ ws → call-nf (vstate frm bl (vcall g as rs ⨾ c) e m st) (findFn P (e-fn g)) ws c rs here) (nfσ (nf (λ ()))))
      go (hd-callt {g} {as} {rs}) _ = σ-if (LocState.halted (Mem.loc m)) here
        (σ-may (gets e as) (λ ws → call-nf (vstate frm bl (vcallt g as rs ⨾ c) e m st) (findFn P (e-fn g)) ws c rs here) (nfσ (nf (λ ()))))
      go (hd-callc {x} {w} {as} {rs}) _ = σ-if (LocState.halted (Mem.loc m)) here
        (σ-may (e x) (λ p → σ-may (gets e as) (λ ws → σ-may (codeEntry (run (load-at w) (withI p m)))
          (λ q → call-nf (vstate frm bl (vcallc x w as rs ⨾ c) e (run (load-at w) (withI p m)) st) (findFn P q) ws c rs (nfσ (run-nf (load-at w) (withI p m) f))) (nfσ (nf (λ ())))) (nfσ (nf (λ ())))) (nfσ (nf (λ ()))))
      go (hd-straight {i} S) r = subst NFσ (sym (Straight.steps S Data.Nat._≟_ ldConst fr P frm bl c e m st))
        (σ-if (LocState.halted (Mem.loc m)) here (nfσ (stepI-nf i e m (fit-at i {c} {frm} {bl} {e} {m} {st} r) f)))
  step-nf (vstate frm bl (jmp l as) e m st) r f = σ-if (LocState.halted (Mem.loc m)) (nfσ (nf (λ _ → f))) (jump-nf (vstate frm bl (jmp l as) e m st) l as (nfσ (nf (λ _ → f))))
  step-nf (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) r f = σ-if (LocState.halted (Mem.loc m)) (nfσ (nf (λ _ → f)))
    (σ-may (e t) (λ x → σ-may (tag-test (just x)) (λ z → σ-if z (jump-nf (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) l₀ a₀ (nfσ (nf (λ _ → f)))) (jump-nf (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) l₁ a₁ (nfσ (nf (λ _ → f))))) (nfσ (nf (λ ())))) (nfσ (nf (λ ()))))
  step-nf (vstate frm bl (ret xs) e m st) r f = σ-if (LocState.halted (Mem.loc m)) (nfσ (nf (λ _ → f))) (ret-nf (vstate frm bl (ret xs) e m st) st (gets e xs) (nfσ (nf (λ _ → f))))
  step-nf (vstate frm bl leave e m st) r f = σ-if (LocState.halted (Mem.loc m)) (nfσ (nf (λ _ → f))) (nfσ (nf (λ ())))

  -- ★★ along a run, its trace given
  nf-steps : ∀ N σ → Tr N σ → NFσ σ → NFσ (stepsS P N σ)
  nf-steps zero    σ t f = f
  nf-steps (suc N) σ t f = nf-steps N (stepS P σ) (λ j lt → t (suc j) (s≤s lt)) (next (LocState.halted (Mem.loc (VState.vmem σ))) refl)
    where
      stays : ∀ {b} → b ≡ true → ∀ {X} → (if b then σ else X) ≡ σ
      stays refl = refl
      next : ∀ b → LocState.halted (Mem.loc (VState.vmem σ)) ≡ b → NFσ (stepS P σ)
      next true  h = subst NFσ (sym (stays h)) f
      next false h = step-nf σ (t 0 (s≤s z≤n) h) (sound (mem-nf f) h)

  -- …from a start that has not faulted
  not-faulted : ∀ N σ → Tr N σ → LocState.faulted (Mem.loc (VState.vmem σ)) ≡ false
              → LocState.halted (Mem.loc (VState.vmem (stepsS P N σ))) ≡ false → LocState.faulted (Mem.loc (VState.vmem (stepsS P N σ))) ≡ false
  not-faulted N σ t f h = sound (mem-nf (nf-steps N σ t (nfσ (nf (λ _ → f))))) h
