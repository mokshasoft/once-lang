-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.RegsOff — plan 0.159 ana B4: ★ A STEP READS NO REGISTER IT DID NOT WRITE. From memories equal
-- but for the registers, an instruction gives memories equal but for the registers, and equal names while it has not
-- halted (`offI`): its flat instructions read `Input1`/`Output` after it wrote them (`withI`/`withO`). A sunk constant
-- leaves its word in `Output` earlier or later than the unsunk one: that is all the two runs' memories differ in.
-- A SigOp's run is given (`OpOff`, over its fitting its frame, `FitI`; `Machine.OpRegs`), the literal load's too.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤)
open import Once.SigOp.Info using (module SigOpInfo)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-int; fits-float)

module Once.LinCore.VCode.Machine.RegsOff (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt

module RO {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open ExecFinal {FS}
  open MemOps {FS} using (readLoc)
  open AbstractExec {FS} using (chainFree; chainStep; baseOk; sameBlock; linkOf; heapRefOf; freeMem; freeMark)
  open FlatMachine {FS} using (tag-test; present; by-push; leave-frame)

  -- ★ equal but for the registers
  record Off (m m′ : Mem) : Set where
    constructor off
    field
      al-eq  : Mem.alloc m ≡ Mem.alloc m′
      st-eq  : LocState.stackMem (Mem.loc m) ≡ LocState.stackMem (Mem.loc m′)
      hp-eq  : LocState.heapMem (Mem.loc m) ≡ LocState.heapMem (Mem.loc m′)
      hlt-eq : LocState.halted (Mem.loc m) ≡ LocState.halted (Mem.loc m′)
      log-eq : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (Mem.loc m′)
      lft-eq : LocState.left (Mem.loc m) ≡ LocState.left (Mem.loc m′)
      flt-eq : LocState.faulted (Mem.loc m) ≡ LocState.faulted (Mem.loc m′)
      rd-eq  : LocState.rdead (Mem.loc m) ≡ LocState.rdead (Mem.loc m′)

  -- (field by field: a lemma's implicit state would be solved with one side's registers in it)
  pattern same = off refl refl refl refl refl refl refl refl

  running : Mem → Set
  running m = LocState.halted (Mem.loc m) ≡ false

  -- …and `Output` equal while running
  record OffO (m m′ : Mem) : Set where
    constructor offO
    field
      offm : Off m m′
      out  : running m → outOf m ≡ outOf m′

  -- a step's two results
  record Res (p q : Env × Mem) : Set where
    constructor res
    field
      r-off : Off (proj₂ p) (proj₂ q)
      r-env : running (proj₂ p) → ∀ y → proj₁ p y ≡ proj₁ q y

  off≡ : ∀ {s r al} → Off (mem s al) (mem (record s { regs = r }) al)
  off≡ = off refl refl refl refl refl refl refl refl

  fault-off : ∀ {m m′} → Off m m′ → Off (faultM m) (faultM m′)
  fault-off (off a s h _ l f _ r) = off a s h refl l f refl r

  private
    ifF : ∀ b {x x′ y y′} → Off x x′ → Off y y′ → Off (if b then x else y) (if b then x′ else y′)
    ifF true  p q = p
    ifF false p q = q

    ifO : ∀ b {x x′ y y′} → OffO x x′ → OffO y y′ → OffO (if b then x else y) (if b then x′ else y′)
    ifO true  p q = p
    ifO false p q = q

    valO : ∀ mv (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (mem (exec-load-with-value Output mv (record s { regs = r₁ })) al) (mem (exec-load-with-value Output mv (record s { regs = r₂ })) al)
    valO (just v) s r₁ r₂ al = offO same (λ _ → refl)
    valO nothing s r₁ r₂ al  = offO same (λ ())

    -- a load, a store, an address through a resolved pointer
    ldO : ∀ ml k (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (mem (exec-load-at-resolved k Output ml (record s { regs = r₁ })) al) (mem (exec-load-at-resolved k Output ml (record s { regs = r₂ })) al)
    ldO (just (AtStack f j))  k s r₁ r₂ al = valO (readLoc s (offsetLoc (AtStack f j) k)) s r₁ r₂ al
    ldO (just (AtDynamic hl)) k s r₁ r₂ al = valO (readLoc s (offsetLoc (AtDynamic hl) k)) s r₁ r₂ al
    ldO nothing               k s r₁ r₂ al     = offO same (λ ())

    stB : ∀ b loc y (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (mem (exec-store-in-block b loc y (record s { regs = r₁ })) al) (mem (exec-store-in-block b loc y (record s { regs = r₂ })) al)
    stB true  (AtStack f j)  y s r₁ r₂ al = same
    stB true  (AtDynamic hl) (SV-Ptr (AtStack f j)) s r₁ r₂ al = same
    stB true  (AtDynamic hl) (SV-Ptr (AtDynamic l)) s r₁ r₂ al = same
    stB true  (AtDynamic hl) (SV-Lit p x) s r₁ r₂ al = same
    stB true  (AtDynamic hl) (SV-Tag t) s r₁ r₂ al = same
    stB true  (AtDynamic hl) (SV-Code c) s r₁ r₂ al = same
    stB false loc            y s r₁ r₂ al = same

    stF : ∀ bs ml k y (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (mem (exec-store-at-resolved bs k ml y (record s { regs = r₁ })) al) (mem (exec-store-at-resolved bs k ml y (record s { regs = r₂ })) al)
    stF bs (just loc) k y s r₁ r₂ al = stB (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) y s r₁ r₂ al
    stF bs nothing    k y s r₁ r₂ al     = same

    adB : ∀ b loc (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (mem (exec-addr-in-block Output b loc (record s { regs = r₁ })) al) (mem (exec-addr-in-block Output b loc (record s { regs = r₂ })) al)
    adB true  loc s r₁ r₂ al = offO same (λ _ → refl)
    adB false loc s r₁ r₂ al = offO same (λ ())

    adO : ∀ bs ml k (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (mem (exec-addr-at-resolved Output bs k ml (record s { regs = r₁ })) al) (mem (exec-addr-at-resolved Output bs k ml (record s { regs = r₂ })) al)
    adO bs (just loc) k s r₁ r₂ al = adB (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s r₁ r₂ al
    adO bs nothing    k s r₁ r₂ al     = offO same (λ ())

    -- a chain's free: its walk reads the heap alone
    pairM : LocState FS × AllocState {FS} → Mem
    pairM p = mem (proj₁ p) (proj₂ p)

    chF : ∀ n f v l (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (pairM (chainFree n f v l (record s { regs = r₁ }) al)) (pairM (chainFree n f v l (record s { regs = r₂ }) al))
    chS : ∀ n f v l g b mn (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (pairM (chainStep n f v l g b mn (record s { regs = r₁ }) al)) (pairM (chainStep n f v l g b mn (record s { regs = r₂ }) al))
    chF n zero    v                            l s r₁ r₂ al = same
    chF n (suc f) (SV-Ptr (AtStack fr j))      l s r₁ r₂ al = chS n f (SV-Ptr (AtStack fr j)) l (baseOk n (SV-Ptr (AtStack fr j)) al) (sameBlock (heapRefOf (SV-Ptr (AtStack fr j))) (heapRefOf l)) (linkOf (SV-Ptr (AtStack fr j)) s) s r₁ r₂ al
    chF n (suc f) (SV-Ptr (AtDynamic hl))      l s r₁ r₂ al = chS n f (SV-Ptr (AtDynamic hl)) l (baseOk n (SV-Ptr (AtDynamic hl)) al) (sameBlock (heapRefOf (SV-Ptr (AtDynamic hl))) (heapRefOf l)) (linkOf (SV-Ptr (AtDynamic hl)) s) s r₁ r₂ al
    chF n (suc f) (SV-Lit p x)                 l s r₁ r₂ al = chS n f (SV-Lit p x) l (baseOk n (SV-Lit p x) al) (sameBlock (heapRefOf (SV-Lit p x)) (heapRefOf l)) (linkOf (SV-Lit p x) s) s r₁ r₂ al
    chF n (suc f) (SV-Tag t)                   l s r₁ r₂ al = chS n f (SV-Tag t) l (baseOk n (SV-Tag t) al) (sameBlock (heapRefOf (SV-Tag t)) (heapRefOf l)) (linkOf (SV-Tag t) s) s r₁ r₂ al
    chF n (suc f) (SV-Code c)                  l s r₁ r₂ al = chS n f (SV-Code c) l (baseOk n (SV-Code c) al) (sameBlock (heapRefOf (SV-Code c)) (heapRefOf l)) (linkOf (SV-Code c) s) s r₁ r₂ al
    chS n f v l false b     mn s r₁ r₂ al        = same
    chS n f v l true  true  mn s r₁ r₂ al        = same
    chS n f v l true  false (just nx) s r₁ r₂ al = chF n f nx l (record s { heapMem = freeMem v (LocState.heapMem s) }) r₁ r₂ (record al { freed = freeMark v (AllocState.freed al) })
    chS n f v l true  false nothing s r₁ r₂ al   = same

  ----------------------------------------------------------------------
  -- ★ a step's results: an operand read, a word named
  ----------------------------------------------------------------------

  private
    useR : ∀ {A : Set} (mx : Maybe A) e s r al {k k′ : A → Env × Mem} → (∀ x → Res (k x) (k′ x))
         → Res (maybe′ k (e , faultM (mem s al)) mx) (maybe′ k′ (e , faultM (mem (record s { regs = r }) al)) mx)
    useR (just x) e s r al f = f x
    useR nothing  e s r al f = res same (λ ())

    namedR : ∀ d e {m m′} → OffO m m′ → Res (named d e m) (named d e m′)
    namedR d e (offO o q) = res o (λ h y → cong (λ w → set e d w y) (q h))

    keepR : ∀ e {m m′} → Off m m′ → Res (e , m) (e , m′)
    keepR e o = res o (λ _ _ → refl)

    -- a word pushed unless null; the last one popped
    pshF : ∀ x (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (pushM x (mem (record s { regs = r₁ }) al)) (pushM x (mem (record s { regs = r₂ }) al))
    pshF x s r₁ r₂ al = same

    pshIfF : ∀ t mw (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (pushIf t mw (mem (record s { regs = r₁ }) al)) (pushIf t mw (mem (record s { regs = r₂ }) al))
    pshIfF (just true)  w s r₁ r₂ al        = same
    pshIfF (just false) (just v) s r₁ r₂ al = same
    pshIfF (just false) nothing s r₁ r₂ al  = same
    pshIfF nothing      w s r₁ r₂ al        = same

    nzO : ∀ x (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (nzRun x (mem (record s { regs = r₁ }) al)) (nzRun x (mem (record s { regs = r₂ }) al))
    nzO (SV-Lit fits-int n) s r₁ r₂ al   = ifO (sv-word {FS} (SV-Lit fits-int n)) (offO same (λ _ → refl)) (offO same (λ ()))
    nzO (SV-Lit fits-float n) s r₁ r₂ al = offO same (λ ())
    nzO (SV-Tag t) s r₁ r₂ al            = offO same (λ ())
    nzO (SV-Ptr l) s r₁ r₂ al            = offO same (λ ())
    nzO (SV-Code c) s r₁ r₂ al           = offO same (λ ())

    zO : ∀ x (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → OffO (zRun x (mem (record s { regs = r₁ }) al)) (zRun x (mem (record s { regs = r₂ }) al))
    zO x s r₁ r₂ al = ifO _ (offO same (λ _ → refl)) (offO same (λ ()))

    popV : ∀ mv (s : LocState FS) r₁ r₂ (al : AllocState {FS})
         → OffO (mem (FlatMachine.pop-mem {FS} Output mv (record s { regs = r₁ })) al) (mem (FlatMachine.pop-mem {FS} Output mv (record s { regs = r₂ })) al)
    popV (just v) s r₁ r₂ al = offO same (λ _ → refl)
    popV nothing  s r₁ r₂ al = offO same (λ ())

    popO : ∀ s r al → OffO (popM (mem s al)) (popM (mem (record s { regs = r }) al))
    popO s r al = go ((AllocState.frame-slots al ≡ᵇ 1) ∧ by-push (AllocState.saved-frames al) (AllocState.marks al))
      where
        mv = LocState.stackMem s (AllocState.current-frame al) 0
        go : ∀ b → OffO (if b then mem (FlatMachine.pop-mem {FS} Output mv s) (leave-frame al) else faultM (mem s al))
                        (if b then mem (FlatMachine.pop-mem {FS} Output mv (record s { regs = r })) (leave-frame al) else faultM (mem (record s { regs = r }) al))
        go true  = popV mv s (LocState.regs s) r (leave-frame al)
        go false = offO same (λ ())

    -- a cell's word is the memory's
    atE : ∀ x k (s : LocState FS) r₁ r₂ → atWord (record s { regs = r₁ }) k x ≡ atWord (record s { regs = r₂ }) k x
    atE (SV-Ptr (AtStack f j))  k s r₁ r₂ = refl
    atE (SV-Ptr (AtDynamic hl)) k s r₁ r₂ = refl
    atE (SV-Lit p v)            k s r₁ r₂ = refl
    atE (SV-Tag t)              k s r₁ r₂ = refl
    atE (SV-Code c)             k s r₁ r₂ = refl

    pzF : ∀ x k (s : LocState FS) r₁ r₂ (al : AllocState {FS}) → Off (pushzM k x (mem (record s { regs = r₁ }) al)) (pushzM k x (mem (record s { regs = r₂ }) al))
    pzF x k s r₁ r₂ al =
      subst₂ (λ w w′ → Off (pushIf (ifRd g (tag-test w)) w (mem (record s { regs = r₁ }) al)) (pushIf (ifRd g (tag-test w′)) w′ (mem (record s { regs = r₂ }) al)))
             refl (atE x k s r₁ r₂) (pshIfF (ifRd g (tag-test w₀)) w₀ s r₁ r₂ al)
      where
        g  = present (frame-gate al k (sv-as-loc x))
        w₀ = atWord (record s { regs = r₁ }) k x

  ----------------------------------------------------------------------
  -- ★★ A STEP, from memories equal but for the registers
  ----------------------------------------------------------------------

  -- the literal load's (`LoadCell.LitOK` gives it) and a SigOp's run
  LitOff : Set
  LitOff = ∀ {b} (v : Lit b) s r al → OffO (run (ldConst v) (mem s al)) (run (ldConst v) (mem (record s { regs = r }) al))

  -- what a SigOp's run through the buffer needs: a scalar argument has its word, the buffer's addresses are inside the
  -- frame's reservation. Else its address faults, `Input1` is stale, and the SigOp, run on it, sets the halt flag anew.
  ArgOK : Kind → List W → Set
  ArgOK k-reg []      = ⊥
  {-# CATCHALL #-}
  ArgOK kd    ws      = ⊤

  record Fit (σ : Sig) (ws : List W) (al : AllocState {FS}) : Set where
    field
      f-arg : ArgOK (kind (SigOpInfo.baseA (Sig.info σ))) ws
      f-in  : (0 <ᵇ AllocState.frame-slots al) ≡ true
      f-out : kind (SigOpInfo.conB (Sig.info σ)) ≡ k-mem → (length ws <ᵇ AllocState.frame-slots al) ≡ true
      -- (4a, 3f) the argument's words are inside it
      f-len : length ws Data.Nat.≤ AllocState.frame-slots al

  FitI : VIns ℕ → Env → AllocState {FS} → Set
  FitI (vop σ as rs) e al = ∀ {ws} → gets e as ≡ just ws → pureW σ ≡ false → Fit σ ws al
  {-# CATCHALL #-}
  FitI i             e al = ⊤

  record OpRes (p q : List W × Mem) : Set where
    constructor opres
    field
      o-off : Off (proj₂ p) (proj₂ q)
      o-ws  : running (proj₂ p) → proj₁ p ≡ proj₁ q

  OpOff : Set
  OpOff = ∀ σ ws n s r al → (pureW σ ≡ false → Fit σ ws al) → OpRes (vopRun σ ws n (mem s al)) (vopRun σ ws n (mem (record s { regs = r }) al))

  offS : LitOff → OpOff → ∀ j e s r al → FitI j e al → Res (stepI j e (mem s al)) (stepI j e (mem (record s { regs = r }) al))
  offS L O (vmov d a)     e s r al _ = useR (e a) e s r al (λ x → res same (λ _ _ → refl))
  offS L O (vld d p k)    e s r al _ = useR (e p) e s r al (λ x → namedR d e (ldO (frame-gate al k (sv-as-loc x)) k s (writeReg (LocState.regs s) Input1 x) (writeReg r Input1 x) al))
  offS L O (vst p k a)    e s r al _ = useR (e p) e s r al (λ x → useR (e a) e s r al (λ y → keepR e
      (stF (live-size al) (frame-gate al k (sv-as-loc x)) k y s (writeReg (writeReg (LocState.regs s) Input1 x) Output y) (writeReg (writeReg r Input1 x) Output y) al)))
  offS L O (vaddr d p k)  e s r al _ = useR (e p) e s r al (λ x → namedR d e (adO (AllocState.block-size al) (heap-gate (sv-as-loc x)) k s (writeReg (LocState.regs s) Input1 x) (writeReg r Input1 x) al))
  offS L O (valloc d k)   e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O (vfree p k)    e s r al _ = useR (e p) e s r al (λ x → keepR e (ifF _ same same))
  offS L O (vfreec f l k) e s r al _ = useR (e f) e s r al (λ x → useR (e l) e s r al (λ y → keepR e (ifF _
      (chF k (suc (AllocState.next-heap-ref al)) x y s (writeReg (writeReg (LocState.regs s) Output x) Input1 y) (writeReg (writeReg r Output x) Input1 y) al) same)))
  offS L O (vpush a)      e s r al _ = useR (e a) e s r al (λ x → keepR e same)
  offS L O (vpop d)       e s r al _ = namedR d e (popO s r al)
  offS L O (vpushz p k)   e s r al _ = useR (e p) e s r al (λ x → keepR e (pzF x k s (LocState.regs s) r al))
  offS L O (vtake d k)    e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O (vgive a k)    e s r al _ = useR (e a) e s r al (λ x → keepR e same)
  offS L O (vbump d k)    e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O (vbumpt d k)   e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O vfits          e s r al _ = keepR e same
  offS L O (vroom n)      e s r al _ = keepR e same
  offS L O (vkeep a)      e s r al _ = useR (e a) e s r al (λ x → keepR e same)
  offS L O (vlit d v)     e s r al _ = namedR d e (L v s r al)
  offS L O (vtag d t)     e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O (vcode d ℓ)    e s r al _ = namedR d e (offO same (λ _ → refl))
  offS L O (vop σ as rs)  e s r al ft = go (gets e as) refl
    where
      go : ∀ mx → gets e as ≡ mx
         → Res (maybe′ (λ ws → let q = vopRun σ ws (length rs) (mem s al) in sets e rs (proj₁ q) , proj₂ q) (e , faultM (mem s al)) mx)
               (maybe′ (λ ws → let q = vopRun σ ws (length rs) (mem (record s { regs = r }) al) in sets e rs (proj₁ q) , proj₂ q) (e , faultM (mem (record s { regs = r }) al)) mx)
      go nothing   g = res same (λ ())
      go (just ws) g = let o = O σ ws (length rs) s r al (ft g) in res (OpRes.o-off o) (λ h y → cong (λ z → sets e rs z y) (OpRes.o-ws o h))
  offS L O (vnz d a)      e s r al _ = useR (e a) e s r al (λ x → namedR d e (nzO x s (LocState.regs s) r al))
  offS L O (vz d a)       e s r al _ = useR (e a) e s r al (λ x → namedR d e (zO x s (LocState.regs s) r al))
  offS L O (vcall f as rs)    e s r al _ = keepR e same
  offS L O (vcallt f as rs)   e s r al _ = keepR e same
  offS L O (vcallc c w as rs) e s r al _ = keepR e same
