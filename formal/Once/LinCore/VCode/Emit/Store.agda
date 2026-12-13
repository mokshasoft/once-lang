-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Store (was `EmitStore`, T4b) — plan 0.159 R4 (g) (D553): ★ `vst p j s`, A
-- STORE THROUGH A NAME'S POINTER.
--
-- The emission writes a store as the pointer's register (`base p`), the
-- value's register (`s`'s, or its slot loaded into `Output`), then the store
-- at the offset. The VCode machine sets `Input1` and `Output` and stores. The
-- pointer being no stack pointer (`VCode.Emit.Stop.NS`), both write the same heap cell
-- (inside its block) or both fault — the heap stays equal, no colour moves
-- (`Kept`), or both stop alike.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Memory.HeapAddress using (offsetHL; HeapLocation; _≟HL_)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Store (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vst)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack; writeLoc; writeLocToHeap; writeHeapMem-aux)
open AbstractExec {FS} using (load-src; reg-guard; src-rd; reg-rd; reg-in; store-place)
open ExecFinal {FS} using (exec-load-with-value; frame-gate; exec-store-at-resolved; exec-store-in-block; in-block?; live-size)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; heapOf; gate-ns; module Stopped; HeapNS)
open import Relation.Nullary using (Dec; yes; no)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)

-- a heap write is the heap's write, whatever the word
write-heap : ∀ s hl v → writeLoc s (AtDynamic hl) v ≡ writeLocToHeap s hl v
write-heap s hl (SV-Ptr (AtStack f k))   = refl
write-heap s hl (SV-Ptr (AtDynamic v))   = refl
write-heap s hl (SV-Tag t)               = refl
write-heap s hl (SV-Lit p v)             = refl
write-heap s hl (SV-Code c)              = refl

-- the cell a store through `x` at offset `j` writes
stHL : StoredValue FS → ℕ → Maybe HeapLocation
stHL (SV-Ptr (AtDynamic hl)) j = just (offsetHL hl j)
{-# CATCHALL #-}
stHL _                       j = nothing

-- ★ the store: the heap write inside the block, else a fault
stBlk : Bool → HeapLocation → StoredValue FS → LocState FS → LocState FS
stBlk true  hl y s = writeLocToHeap s hl y
stBlk false hl y s = record s { halted = true ; faulted = true }

stR : Maybe HeapLocation → (ℕ → ℕ) → StoredValue FS → LocState FS → LocState FS
stR (just hl) bs y s = stBlk (in-block? bs (AtDynamic hl)) hl y s
stR nothing   bs y s = record s { halted = true ; faulted = true }

st-blk : ∀ b hl y s → exec-store-in-block b (AtDynamic hl) y s ≡ stBlk b hl y s
st-blk true  hl y s = write-heap s hl y
st-blk false hl y s = refl

st-res : ∀ {x} → NS x → ∀ bs j y s → exec-store-at-resolved bs j (heapOf x) y s ≡ stR (stHL x j) bs y s
st-res ns-lit  bs j y s = refl
st-res ns-tag  bs j y s = refl
st-res ns-code bs j y s = refl
st-res (ns-heap {hl}) bs j y s = st-blk (in-block? bs (AtDynamic (offsetHL hl j))) (offsetHL hl j) y s

-- ★ D557: a store of a no-stack-pointer word keeps the heap free of them
stR-hns : ∀ o bs y s → NS y → HeapNS s → HeapNS (stR o bs y s)
stR-hns (just hl) bs y s n H = blk (in-block? bs (AtDynamic hl))
  where
    blk : ∀ b → HeapNS (stBlk b hl y s)
    blk true  hl′ w e = wr (hl ≟HL hl′) e
      where
        wr : ∀ (q : Dec (hl ≡ hl′)) → writeHeapMem-aux q (LocState.heapMem s hl′) y ≡ just w → NS w
        wr (yes _) refl = n
        wr (no _)  e′   = H hl′ w e′
    blk false = H
stR-hns nothing bs y s n H = H

-- the same heap write keeps the heap's agreement
heap-write-agree : ∀ s₁ s₂ hl y → (∀ l → Pub l → readLoc s₁ l ≡ readLoc s₂ l)
                 → ∀ l → Pub l → readLoc (writeLocToHeap s₁ hl y) l ≡ readLoc (writeLocToHeap s₂ hl y) l
heap-write-agree s₁ s₂ hl y a (AtStack f j) ()
heap-write-agree s₁ s₂ hl y a (AtDynamic hl′) p = cong (λ o → writeHeapMem-aux (hl ≟HL hl′) o y) (a (AtDynamic hl′) p)

-- writing `Output` keeps every other register's validity (D769: `Output`'s own bit is set)
ok-out : ∀ (rg : Registers FS) v r → r ≢ Output → reg-ok (writeReg rg Output v) r ≡ reg-ok rg r
ok-out rg v Input1 _  = refl
ok-out rg v Output ne = ⊥-elim (ne refl)
ok-out rg v (Gp i) _  = refl

module StoreStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withI; withO)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open Stopped ldConst using (Stop)

  -- ★ a step that moves no colour: related and running, every colour as it was
  Kept : Mem → FlatState → FlatState → Set
  Kept m′ fs fs′ = MemRel B m′ fs′ × (∀ c → rdC fs′ c ≡ rdC fs c) × LocState.halted (floc fs′) ≡ false

  Res : Mem → FlatState → FlatState → Set
  Res m′ fs fs′ = Kept m′ fs fs′ ⊎ Stop m′ fs′

  -- a `Res` from a state whose colours read as `fs`'s
  from-fs : ∀ {m′ fsB fs′} {fs : FlatState} → (∀ c → rdC fsB c ≡ rdC fs c) → Res m′ fsB fs′ → Res m′ fs fs′
  from-fs same (inj₁ (R , kc , h)) = inj₁ (R , (λ c → trans (kc c) (same c)) , h)
  from-fs same (inj₂ S)            = inj₂ S

  -- the flat registers rewritten: still related (no register is)
  rel-flat : ∀ {m fs} → MemRel B m fs → ∀ rg′ n → MemRel B m (record fs { floc = record (floc fs) { regs = rg′ } ; fpc = n })
  rel-flat {m} {fs} R rg′ n = record
    { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
    ; pub = λ l pl → trans (MemRel.pub R l pl) (sym (rd-regs (floc fs) rg′ l)) }

  -- ★ the VCode machine's store of `y` through `x`
  vstM : StoredValue FS → StoredValue FS → ℕ → Mem → Mem
  vstM x y j m = run (store-at j) (withO y (withI x m))

  vst-hns : ∀ x y j m → NS x → NS y → HeapNS (Mem.loc m) → HeapNS (Mem.loc (vstM x y j m))
  vst-hns x y j m ns ny H = subst (λ z → HeapNS (Mem.loc z)) (sym vm-eq) (stR-hns (stHL x j) (live-size alm) y s″ ny H)
    where
      lm  = Mem.loc m
      alm = Mem.alloc m
      s″  = record lm { regs = writeReg (writeReg (LocState.regs lm) Input1 x) Output y }
      vm-eq : vstM x y j m ≡ mem (stR (stHL x j) (live-size alm) y s″) alm
      vm-eq = cong (λ L → mem L alm)
                (trans (cong (λ G → exec-store-at-resolved (live-size alm) j G y s″) (gate-ns ns alm j)) (st-res ns (live-size alm) j y s″))

  -- ★★ from a state whose register `r` holds the pointer and `rs` the word: the store
  tail-core : ∀ x y j r rs m fsB → NS x → MemRel B m fsB → LocState.halted (floc fsB) ≡ false
            → reg-rd (floc fsB) r ≡ true → readReg (LocState.regs (floc fsB)) r ≡ x
            → reg-rd (floc fsB) rs ≡ true → readReg (LocState.regs (floc fsB)) rs ≡ y
            → Res (vstM x y j m) fsB (runS (instr-store rs (p-at r j) ∷ []) fsB)
  tail-core x y j r rs m fsB ns R h Hr Hx Hs Hy =
    subst (λ z → Res z fsB (runS (instr-store rs (p-at r j) ∷ []) fsB)) (sym vm-eq)
      (subst (λ b′ → Res (Mv o) fsB (if b′ then fsB else flat-step-straight (instr-store rs (p-at r j)) fsB)) (sym h)
        (subst (λ Y → Res (Mv o) fsB (record fsB { floc = reg-guard Y sB (store-place rs (p-at r j) sB al) ; fpc = suc (fpc fsB) }))
               (sym (∧-t Hs Hr))
               (subst (λ L → Res (Mv o) fsB (record fsB { floc = L ; fpc = suc (fpc fsB) })) (sym st-flat) (fin o))))
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      al  = falloc fsB
      lm  = Mem.loc m
      alm = Mem.alloc m
      s″  = record lm { regs = writeReg (writeReg (LocState.regs lm) Input1 x) Output y }
      o   = stHL x j
      Mv : Maybe HeapLocation → Mem
      Mv o′ = mem (stR o′ (live-size al) y s″) alm
      vm-eq : vstM x y j m ≡ Mv o
      vm-eq = cong (λ L → mem L alm)
                (trans (cong (λ G → exec-store-at-resolved (live-size alm) j G y s″) (gate-ns ns alm j))
                  (trans (st-res ns (live-size alm) j y s″) (cong (λ a → stR o (live-size a) y s″) (MemRel.al-eq R))))
      st-flat : store-place rs (p-at r j) sB al ≡ stR o (live-size al) y sB
      st-flat = trans (cong₂ (λ z w → exec-store-at-resolved (live-size al) j (frame-gate al j (sv-as-loc z)) w sB) Hx Hy)
                  (trans (cong (λ G → exec-store-at-resolved (live-size al) j G y sB) (gate-ns ns al j))
                    (st-res ns (live-size al) j y sB))
      stop : Stop (mem (record s″ { halted = true ; faulted = true }) alm) (record fsB { floc = record sB { halted = true ; faulted = true } ; fpc = suc (fpc fsB) })
      stop = record
        { v-halted = refl
        ; f-halted = refl
        ; end-eq   = cong (λ b → b , true) (MemRel.lft-eq R)
        ; log-eq   = MemRel.log-eq R }
      fin-b : ∀ b hl → Res (mem (stBlk b hl y s″) alm) fsB (record fsB { floc = stBlk b hl y sB ; fpc = suc (fpc fsB) })
      fin-b true  hl = inj₁ (record
        { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
        ; pub = heap-write-agree s″ sB hl y (λ l pl → trans (rd-regs lm _ l) (MemRel.pub R l pl)) }
        , (λ c → refl) , h)
      fin-b false hl = inj₂ stop
      fin : ∀ o′ → Res (Mv o′) fsB (record fsB { floc = stR o′ (live-size al) y sB ; fpc = suc (fpc fsB) })
      fin (just hl) = fin-b (in-block? (live-size al) (AtDynamic hl)) hl
      fin nothing   = inj₂ stop

  -- the store's code after the base `r`: `s`'s register, or its slot loaded into `Output`
  Ts : ℕ → ℕ → AbstractReg → AbstractTrace
  Ts s j r = if col s <ᵇ k then instr-store (Gp (col s)) (p-at r j) ∷ []
             else load-from-slot (slot k B (col s)) ∷ instr-store Output (p-at r j) ∷ []

  -- ★★ from a state whose register `r` (not `Output`) holds the pointer, `s`'s colour the word
  s-core : ∀ x y j s r m fsB → NS x → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col s) fsB → r ≢ Output
         → reg-rd (floc fsB) r ≡ true → readReg (LocState.regs (floc fsB)) r ≡ x → rdC fsB (col s) ≡ just y
         → Res (vstM x y j m) fsB (runS (Ts s j r) fsB)
  s-core x y j s r m fsB ns R h Fs nO Hr Hx rs = go (col s <ᵇ k) refl
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      al  = falloc fsB
      cs  = col s
      js  = slot k B cs
      T : AbstractTrace
      T = instr-store Output (p-at r j) ∷ []
      rd : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                    else readLoc sB (AtStack (cur al) js)) ≡ just y
      rd b es = subst (λ b′ → (if b′ then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                 else readLoc sB (AtStack (cur al) js)) ≡ just y) es rs
      go : ∀ b → (cs <ᵇ k) ≡ b
         → Res (vstM x y j m) fsB (runS (if b then instr-store (Gp cs) (p-at r j) ∷ [] else load-from-slot js ∷ T) fsB)
      go true es =
        let ov = okval (Registers.gp-ok rgB cs) (Registers.gp rgB cs) y (rd true es)
        in tail-core x y j r (Gp cs) m fsB ns R h Hr Hx (∧-t (proj₁ Fs es) (proj₁ ov)) (proj₂ ov)
      go false es =
        subst (λ b′ → Res (vstM x y j m) fsB (if b′ then fsB else runS T (flat-step-straight (load-from-slot js) fsB))) (sym h)
          (subst (λ G → Res (vstM x y j m) fsB (runS T (straight-at G (load-from-slot js) fsB))) (sym (proj₂ Fs es))
            (subst (λ mv → Res (vstM x y j m) fsB (runS T (record fsB { floc = exec-load-with-value Output mv sB ; fpc = suc (fpc fsB) })))
                   (sym (rd false es))
                   (from-fs {fsB = fsC} {fs = fsB} (λ c → refl)
                     (tail-core x y j r Output m fsC ns (rel-flat R (writeReg rgB Output y) (suc (fpc fsB))) h
                        (trans (cong (λ b → reg-in r ∧ b) (ok-out rgB y r nO)) Hr)
                        (trans (writeReg-preserves rgB Output r y nO) Hx) refl refl))))
        where
          fsC : FlatState
          fsC = record fsB { floc = record sB { regs = writeReg rgB Output y } ; fpc = suc (fpc fsB) }

  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)

  -- ★★ `vst p j s`'s code, from a related running state with `p`'s colour holding `x`, `s`'s `y`
  vst-core : ∀ p j s x y m fs → NS x → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col p) fs → FitsC (col s) fs
           → rdC fs (col p) ≡ just x → rdC fs (col s) ≡ just y → Res (vstM x y j m) fs (runS (insC (vst p j s)) fs)
  vst-core p j s x y m fs ns R h Fp Fs rp rs = go (col p <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cp = col p
      jp = slot k B cp
      bse : Bool → AbstractTrace × AbstractReg
      bse b = if b then ([] , Gp cp) else (restore-input jp ∷ [] , Input1)
      rd : ∀ b → (cp <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                    else readLoc s₀ (AtStack (cur al) jp)) ≡ just x
      rd b ep = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp
      go : ∀ b → (cp <ᵇ k) ≡ b → Res (vstM x y j m) fs (runS (proj₁ (bse b) ++ Ts s j (proj₂ (bse b))) fs)
      go true ep =
        let ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x (rd true ep)
        in s-core x y j s (Gp cp) m fs ns R h Fs (λ ()) (∧-t (proj₁ Fp ep) (proj₁ ov)) (proj₂ ov) rs
      go false ep =
        subst (λ b′ → Res (vstM x y j m) fs (if b′ then fs else runS (Ts s j Input1) (flat-step-straight (restore-input jp) fs))) (sym h)
          (subst (λ G → Res (vstM x y j m) fs (runS (Ts s j Input1) (straight-at G (restore-input jp) fs))) (sym (proj₂ Fp ep))
            (subst (λ mv → Res (vstM x y j m) fs (runS (Ts s j Input1) (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (fpc fs) })))
                   (sym (rd false ep))
                   (from-fs {fsB = fsB} {fs = fs} (λ c → refl)
                     (s-core x y j s Input1 m fsB ns (rel-flat R (writeReg rg Input1 x) (suc (fpc fs))) h Fs (λ ()) refl refl rs))))
        where
          fsB : FlatState
          fsB = record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (fpc fs) }

  ----------------------------------------------------------------------
  -- ★★ `vst p j s` with the names: all kept, or both stopped alike
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; Env; faultM; use)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vst-step : ∀ p j s (e : Env) m fs {Lin out : List ℕ} {x y} → e p ≡ just x → e s ≡ just y
           → memN p Lin ≡ true → memN s Lin ≡ true → NS x
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col p) fs → FitsC (col s) fs
           → NamesAt e fs Lin → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
           → let r = stepI (vst p j s) e m ; fs′ = runS (insC (vst p j s)) fs in
             (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vst-step p j s e m fs {Lin} {out} {x} {y} ep es pL sL ns R h Fp Fs nm live =
    subst (λ o → let r = Data.Maybe.maybe′ (λ x′ → use e s m (λ y′ → e , vstM x′ y′ j m) (e ,_)) (e , faultM m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
          (sym ep)
      (subst (λ o → let r = Data.Maybe.maybe′ (λ y′ → e , vstM x y′ j m) (e , faultM m) o in
                    (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
             (sym es)
             (fin (vst-core p j s x y m fs ns R h Fp Fs (nm p pL x ep) (nm s sL y es))))
    where
      fs′ = runS (insC (vst p j s)) fs
      m′ = vstM x y j m
      fin : Res m′ fs fs′ → (MemRel B m′ fs′ × NamesAt e fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
      fin (inj₁ (R′ , kc , h′)) = inj₁ (R′ , keep-step {e} {fs} {fs′} {Lin} {out} nm kc live , h′)
      fin (inj₂ S) = inj₂ S
