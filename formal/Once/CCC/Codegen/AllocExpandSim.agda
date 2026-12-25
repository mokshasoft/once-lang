-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandSim — the expansion's simulation, a step at a time (D470, 3c3b).
--
-- `core-straight`: a step of the primitive program that keeps its allocator
-- and moves to the next instruction, done by the one instruction it expands to,
-- keeps the relation, given the step's memory relation (`LRel`) and that the
-- expanded heap changed only at live blocks' renamed cells (so the record, the
-- sentinel and the free blocks are as they were).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandSim {FS : FrameSemantics} where

open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit.Base using (⊤; tt)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation)
open import Once.Spec.Type using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
open import Once.Res using (stopped; returns)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; Pure; Emits; Halts; Answers; semM)
open import Once.Type using (fits-in-reg?; fits-int; fits-float)
open import Once.CCC.FrameSemantics using (fs-numerics; fs-ffi)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Data.Bool using (Bool; true; false)
open import Once.Arith.CmpOp using (CmpOp; cmp-word)
open import Once.Spec.Numerics using (TargetNum)
import Data.Empty
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.DropScratch
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandRen {FS} using (ref-of; rhl; rv; rec-loc)
open import Once.CCC.Codegen.AllocExpandRel {FS} using (Rel; module Rel; Live; Chain; chain-frame)
open import Once.CCC.Codegen.AllocExpandStep {FS} using (module L)
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off)

module _ (C : Classes) (P : AbstractTrace) (Sz : ℕ → Set) where
  open Rel

  -- ★ a step that keeps the allocator and moves on
  core-straight : ∀ {fs gs} (R : Rel C P Sz fs gs) (A B : LocState FS)
                → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) A B
                → (∀ q → (∀ r → Live (falloc fs) r → ¬ ρ R r ≡ ref-of q) → LocState.heapMem B q ≡ LocState.heapMem (floc gs) q)
                → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
                → Rel C P Sz (record fs { floc = A ; fpc = suc (fpc fs) }) (record gs { floc = B ; fpc = suc (fpc gs) })
  core-straight {fs} {gs} R A B LR frame pc = record
    { ρ = ρ R ; lists = lists R
    ; r-pc = sym pc
    ; r-ret = r-ret R ; r-link = r-link R
    ; r-frame = r-frame R ; r-saved = r-saved R ; r-slots = r-slots R ; r-next-slot = r-next-slot R ; r-marks = r-marks R
    ; r-inj = r-inj R
    ; r-loc = LR
    ; r-clo = r-clo R
    ; r-size = r-size R
    ; r-below = r-below R ; r-not-free = r-not-free R
    ; r-heads = heads′
    ; r-nofree = r-nofree R
    ; r-unsized = r-unsized R
    ; r-rec0 = r-rec0 R ; r-csize = r-csize R ; r-lsize = r-lsize R ; r-lpos = r-lpos R
    ; r-lbelow = r-lbelow R ; r-luniq = r-luniq R ; r-lone = r-lone R ; r-next = r-next R ; r-pnext = r-pnext R ; r-pfresh = r-pfresh R ; r-ρbelow = r-ρbelow R }
    where
      -- the record's words: no live block is renamed to ref 0
      rec-free : ∀ k → LocState.heapMem B (rec-loc k) ≡ LocState.heapMem (floc gs) (rec-loc k)
      rec-free k = frame (rec-loc k) (λ r lv e → Data.Nat.Properties.<-irrefl (sym e) (proj₁ (r-below R r lv)))
      heads′ : ∀ c → c < count C → Σ (StoredValue FS) λ v → LocState.heapMem B (rec-loc (head-word c)) ≡ just v
                                                         × Chain (LocState.heapMem B) (lists R c) v
      heads′ c c< = hd (r-heads R c c<)
        where
          hd : (Σ (StoredValue FS) λ v → LocState.heapMem (floc gs) (rec-loc (head-word c)) ≡ just v
                                     × Chain (LocState.heapMem (floc gs)) (lists R c) v)
             → Σ (StoredValue FS) λ v → LocState.heapMem B (rec-loc (head-word c)) ≡ just v
                                     × Chain (LocState.heapMem B) (lists R c) v
          hd (v , e , ch) = v , trans (rec-free (head-word c)) e
                          , chain-frame (LocState.heapMem (floc gs)) (LocState.heapMem B) (lists R c) v
                              (λ b m → frame (heap-loc (mkHeapRef b) 0) (λ r lv e′ → r-not-free R r c b lv m e′)) ch

  ------------------------------------------------------------------------
  -- ★ The register and slot instructions, one by one
  ------------------------------------------------------------------------

  open FlatMachine {FS} using (flat-exec-instr; fetch)
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (off-suc)
  open import Data.Bool using (Bool; true; false)
  import Once.Type

  E = expand C P

  -- the next pc, for an instruction the expansion keeps
  next-pc : ∀ {fs gs} (R : Rel C P Sz fs gs) i → fetch P (fpc fs) ≡ just i → expand-at C (fpc fs + 0) i ≡ i ∷ []
          → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
  next-pc {fs} {gs} R i f ex =
    trans (off-suc C 0 P (fpc fs) i f)
      (trans (cong (λ xs → off C 0 P (fpc fs) + length xs) ex)
        (trans (Data.Nat.Properties.+-comm (off C 0 P (fpc fs)) 1) (cong suc (sym (r-pc R)))))


  open FlatMachine {FS} using (straight-at; straight-go)

  -- ★ a gated straight step: the gate is the same on both sides, and when it
  -- fails the primitive faults (which a sound run does not)
  gated-step : ∀ {fs gs} (R : Rel C P Sz fs gs) i (bP bE : Bool) (A B : LocState FS)
             → flat-exec-instr i P fs ≡ straight-at bP i fs → flat-exec-instr i E gs ≡ straight-at bE i gs → bE ≡ bP
             → straight-go i fs ≡ record fs { floc = A ; fpc = suc (fpc fs) }
             → straight-go i gs ≡ record gs { floc = B ; fpc = suc (fpc gs) }
             → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) A B
             → (∀ q → (∀ r → Live (falloc fs) r → ¬ ρ R r ≡ ref-of q) → LocState.heapMem B q ≡ LocState.heapMem (floc gs) q)
             → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
             → LocState.faulted (floc (flat-exec-instr i P fs)) ≡ false
             → Rel C P Sz (flat-exec-instr i P fs) (flat-exec-instr i E gs)
  gated-step {fs} {gs} R i true  .true A B eP eE refl gP gE LR frame pc nf =
    subst (λ x → Rel C P Sz x (flat-exec-instr i E gs)) (sym (trans eP gP))
      (subst (λ y → Rel C P Sz (record fs { floc = A ; fpc = suc (fpc fs) }) y) (sym (trans eE gE))
         (core-straight R A B LR frame pc))
  gated-step {fs} {gs} R i false .false A B eP eE refl gP gE LR frame pc nf = absurd (trans (sym (cong (λ x → LocState.faulted (floc x)) eP)) nf)
    where
      absurd : true ≡ false → Rel C P Sz (flat-exec-instr i P fs) (flat-exec-instr i E gs)
      absurd ()


  -- the slot instructions with a definite allocator, and the constants


  ------------------------------------------------------------------------
  -- The heap instructions
  ------------------------------------------------------------------------

  open ExecFinal {FS} using (frame-gate; heap-gate; live-frames; exec-load-at-resolved; exec-load-with-value
                            ; exec-store-at-resolved; exec-store-in-block; exec-addr-at-resolved; exec-addr-in-block; in-block?; live-size)
  open import Once.CCC.Codegen.AllocExpandRen {FS} using (rloc)
  open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)

  -- the live frames are the same on both sides
  frames-eq : ∀ {fs gs} → Rel C P Sz fs gs → live-frames (falloc gs) ≡ live-frames (falloc fs)
  frames-eq R = cong₂ _∷_ (cong₂ _,_ (r-frame R) (r-slots R)) (r-saved R)

  -- D769: a register check passed: the register written
  ∧l : ∀ (a b : Bool) → (a Data.Bool.∧ b) ≡ true → a ≡ true
  ∧l true  b _ = refl
  ∧l false b ()
  ∧r : ∀ (a b : Bool) → (a Data.Bool.∧ b) ≡ true → b ≡ true
  ∧r true  b e = e
  ∧r false b ()
  rd-ok : ∀ (s : LocState FS) r → AbstractExec.reg-rd {FS} s r ≡ true → reg-ok (LocState.regs s) r ≡ true
  rd-ok s r e = ∧r (regIn FS r) (reg-ok (LocState.regs s) r) e

  -- a checked read: alike when the check passes
  ifRd-cong : ∀ {X : Set} b {x y : Maybe X} → (b ≡ true → x ≡ y) → ifRd b x ≡ ifRd b y
  ifRd-cong true  f = f refl
  ifRd-cong false f = refl

  -- the expanded side's gate, by the primitive's (its register written)
  gate-is : ∀ {fs gs} (R : Rel C P Sz fs gs) r′ k → reg-ok (LocState.regs (floc fs)) r′ ≡ true
          → frame-gate (falloc gs) k (sv-as-loc (readReg (LocState.regs (floc gs)) r′))
            ≡ Data.Maybe.map (rloc (ρ R)) (frame-gate (falloc fs) k (sv-as-loc (readReg (LocState.regs (floc fs)) r′)))
  gate-is {fs} {gs} R r′ k ok =
    trans (cong (λ v → frame-gate (falloc gs) k (sv-as-loc v)) (L.LRel.l-regs (r-loc R) r′ ok))
      (trans (cong (frame-gate (falloc gs) k) (L.as-loc-rv (ρ R) (Live (falloc fs)) (r-inj R) (readReg (LocState.regs (floc fs)) r′)))
             (L.frame-gate-rv (ρ R) (Live (falloc fs)) (r-inj R) (falloc fs) (falloc gs) k (frames-eq R)
                (sv-as-loc (readReg (LocState.regs (floc fs)) r′))))

  -- a load leaves the heap
  lw-heap : ∀ r mv (s : LocState FS) q → LocState.heapMem (exec-load-with-value r mv s) q ≡ LocState.heapMem s q
  lw-heap r (just _) s q = refl
  lw-heap r nothing  s q = refl

  la-heap : ∀ r k ml (s : LocState FS) q → LocState.heapMem (exec-load-at-resolved k r ml s) q ≡ LocState.heapMem s q
  la-heap r k (just loc) s q = lw-heap r (MemOps.readLoc {FS} s (offsetLoc loc k)) s q
  la-heap r k nothing s q = refl


  -- the store gate passed: a live block, inside its renamed block too
  open import Data.Nat using (_<ᵇ_; _≤_; z≤n; s≤s)
  open import Data.Nat.Properties using (<ᵇ⇒<; <⇒<ᵇ; <-≤-trans; n≮0)
  open import Data.Empty using (⊥; ⊥-elim)
  open import Data.Bool using (T)

  private
    T-of : ∀ {b : Bool} → b ≡ true → T b
    T-of refl = Data.Unit.tt
      where import Data.Unit
    of-T : ∀ {b : Bool} → T b → b ≡ true
    of-T {true} _ = refl

    -- the store gate's size of a freed block is 0
    live-free : ∀ (al : AllocState {FS}) r → AllocState.freed al r ≡ true → live-size al r ≡ 0
    live-free al r e = cong (λ b → Data.Bool.if b then 0 else AllocState.block-size al r) e
    live-kept : ∀ (al : AllocState {FS}) r → AllocState.freed al r ≡ false → live-size al r ≡ AllocState.block-size al r
    live-kept al r e = cong (λ b → Data.Bool.if b then 0 else AllocState.block-size al r) e

  ib-live : ∀ {fs gs} (R : Rel C P Sz fs gs) hl → in-block? (live-size (falloc fs)) (AtDynamic hl) ≡ true → Live (falloc fs) (ref-of hl)
  ib-live {fs} R hl ib = pos , below , unfreed (AllocState.freed (falloc fs) (ref-of hl)) refl
    where
      lt : HeapLocation.heap-offset hl < live-size (falloc fs) (ref-of hl)
      lt = <ᵇ⇒< _ _ (T-of ib)
      unfreed : ∀ b → AllocState.freed (falloc fs) (ref-of hl) ≡ b → AllocState.freed (falloc fs) (ref-of hl) ≡ false
      unfreed false e = e
      unfreed true  e = ⊥-elim (n≮0 (subst (HeapLocation.heap-offset hl <_) (live-free (falloc fs) (ref-of hl) e) lt))
      below : ref-of hl < AllocState.next-heap-ref (falloc fs)
      below = Data.Nat.Properties.≰⇒> λ ge → n≮0 (subst (HeapLocation.heap-offset hl <_)
                (trans (live-kept (falloc fs) (ref-of hl) (unfreed (AllocState.freed (falloc fs) (ref-of hl)) refl)) (r-unsized R (ref-of hl) ge)) lt)
      pos : 0 < ref-of hl
      pos = nonzero (ref-of hl) refl
        where
          nonzero : ∀ r → ref-of hl ≡ r → 0 < ref-of hl
          nonzero (suc r) e = subst (0 <_) (sym e) (s≤s z≤n)
          nonzero zero    e = ⊥-elim (n≮0 (subst (HeapLocation.heap-offset hl <_)
                                (trans (live-kept (falloc fs) (ref-of hl) (unfreed (AllocState.freed (falloc fs) (ref-of hl)) refl))
                                       (trans (cong (AllocState.block-size (falloc fs)) e) (r-rec0 R))) lt))

  ib-mono : ∀ {fs gs} (R : Rel C P Sz fs gs) hl → in-block? (live-size (falloc fs)) (AtDynamic hl) ≡ true
          → in-block? (live-size (falloc gs)) (AtDynamic (rhl (ρ R) hl)) ≡ true
  ib-mono {fs} {gs} R hl ib = of-T (<⇒<ᵇ (<-≤-trans lt sz))
    where
      lv = ib-live R hl ib
      lt : HeapLocation.heap-offset hl < AllocState.block-size (falloc fs) (ref-of hl)
      lt = subst (HeapLocation.heap-offset hl <_) (live-kept (falloc fs) (ref-of hl) (proj₂ (proj₂ lv))) (<ᵇ⇒< _ _ (T-of ib))
      sz : AllocState.block-size (falloc fs) (ref-of hl) ≤ live-size (falloc gs) (ρ R (ref-of hl))
      sz = subst (AllocState.block-size (falloc fs) (ref-of hl) ≤_) (sym (live-kept (falloc gs) (ρ R (ref-of hl)) (r-nofree R _)))
                 (r-size R (ref-of hl) (proj₁ (proj₂ lv)))

  open import Once.CCC.Codegen.AllocExpandStep {FS} using (ref-off)
  open MemOps {FS} using (writeHeapMem; writeHeapMem-aux; writeLoc)
  open import Once.Memory.HeapAddress using (offsetHL; _≟HL_)

  -- the store's frame: the expanded write is at a live block's renamed cell
  store-frame : ∀ {fs gs} (R : Rel C P Sz fs gs) k ml v w
              → LocState.faulted (exec-store-at-resolved (live-size (falloc fs)) k ml v (floc fs)) ≡ false
              → ∀ q → (∀ r → Live (falloc fs) r → ¬ ρ R r ≡ ref-of q)
              → LocState.heapMem (exec-store-at-resolved (live-size (falloc gs)) k (Data.Maybe.map (rloc (ρ R)) ml) w (floc gs)) q
                ≡ LocState.heapMem (floc gs) q
  store-frame R k nothing v w () q miss
  store-frame R k (just (AtStack f j)) v w nf q miss = refl
  store-frame {fs} {gs} R k (just (AtDynamic hl)) v w nf q miss =
    go (in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl k))) refl nf
       (in-block? (live-size (falloc gs)) (AtDynamic (offsetHL (rhl (ρ R) hl) k)))
    where
      go : ∀ b → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ b
         → LocState.faulted (exec-store-in-block b (AtDynamic (offsetHL hl k)) v (floc fs)) ≡ false
         → ∀ b′ → LocState.heapMem (exec-store-in-block b′ (AtDynamic (offsetHL (rhl (ρ R) hl) k)) w (floc gs)) q ≡ LocState.heapMem (floc gs) q
      go false _ () b′
      go true  e _ false = refl
      go true  e _ true  =
        trans (cong (λ s′ → LocState.heapMem s′ q) (L.dyn-write (ρ R) (Live (falloc fs)) (r-inj R) (floc gs) (offsetHL (rhl (ρ R) hl) k) w))
              (other (offsetHL (rhl (ρ R) hl) k ≟HL q))
        where
          lv : Live (falloc fs) (ref-of (offsetHL hl k))
          lv = ib-live R (offsetHL hl k) e
          other : ∀ (d : Relation.Nullary.Dec (offsetHL (rhl (ρ R) hl) k ≡ q))
                → writeHeapMem-aux {hl = offsetHL (rhl (ρ R) hl) k} {hl' = q} d (LocState.heapMem (floc gs) q) w ≡ LocState.heapMem (floc gs) q
          other (Relation.Nullary.yes eq) = ⊥-elim (miss (ref-of hl) (subst (Live (falloc fs)) (ref-off hl k) lv)
                                                     (trans (sym (ref-off (rhl (ρ R) hl) k)) (cong ref-of eq)))
          other (Relation.Nullary.no _)   = refl


  -- the address gate passed: a block handed out, inside its renamed block too
  ib-size : ∀ {fs gs} (R : Rel C P Sz fs gs) hl → in-block? (AllocState.block-size (falloc fs)) (AtDynamic hl) ≡ true
          → in-block? (AllocState.block-size (falloc gs)) (AtDynamic (rhl (ρ R) hl)) ≡ true
  ib-size {fs} {gs} R hl ib = of-T (<⇒<ᵇ (<-≤-trans lt (r-size R (ref-of hl) below)))
    where
      lt : HeapLocation.heap-offset hl < AllocState.block-size (falloc fs) (ref-of hl)
      lt = <ᵇ⇒< _ _ (T-of ib)
      below : ref-of hl < AllocState.next-heap-ref (falloc fs)
      below = Data.Nat.Properties.≰⇒> λ ge → n≮0 (subst (HeapLocation.heap-offset hl <_) (r-unsized R (ref-of hl) ge) lt)

  aa-heap : ∀ r bs k ml (s : LocState FS) q → LocState.heapMem (exec-addr-at-resolved r bs k ml s) q ≡ LocState.heapMem s q
  aa-heap r bs k (just loc) s q = ai (in-block? bs (offsetLoc loc k))
    where
      ai : ∀ b → LocState.heapMem (exec-addr-in-block r b (offsetLoc loc k) s) q ≡ LocState.heapMem s q
      ai true  = refl
      ai false = refl
  aa-heap r bs k nothing s q = refl

  -- the expanded side's address gate, by the primitive's
  hgate-is : ∀ {fs gs} (R : Rel C P Sz fs gs) r′ → reg-ok (LocState.regs (floc fs)) r′ ≡ true
           → heap-gate (sv-as-loc (readReg (LocState.regs (floc gs)) r′))
             ≡ Data.Maybe.map (rloc (ρ R)) (heap-gate (sv-as-loc (readReg (LocState.regs (floc fs)) r′)))
  hgate-is {fs} {gs} R r′ ok =
    trans (cong (λ v → heap-gate (sv-as-loc v)) (L.LRel.l-regs (r-loc R) r′ ok))
      (trans (cong heap-gate (L.as-loc-rv (ρ R) (Live (falloc fs)) (r-inj R) (readReg (LocState.regs (floc fs)) r′)))
             (L.heap-gate-rv (ρ R) (Live (falloc fs)) (r-inj R) (sv-as-loc (readReg (LocState.regs (floc fs)) r′))))


  ------------------------------------------------------------------------
  -- ★ D527: a load and a store, generic in the register, by the operand
  -- (the record words are the expansion's own: the primitive program has none)
  ------------------------------------------------------------------------

  -- plan 0.159 R4 (D530): a move that did not fault passed its register check, on
  -- both sides (the check reads only the validity bits, which agree: `l-ok`)
  private
    go-nf : ∀ i (fs : FlatState) → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} i fs)) ≡ false
          → LocState.faulted (floc (FlatMachine.straight-go {FS} i fs)) ≡ false
    go-nf i fs nf = subst (λ t → LocState.faulted (floc t) ≡ false) (FlatMachine.straight-pass {FS} i fs (FlatMachine.straight-ok {FS} i fs nf)) nf

    okL : ∀ {fs gs} (R : Rel C P Sz fs gs) src r → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-load src r) fs)) ≡ false
        → AbstractExec.load-ok? {FS} src r (floc fs) ≡ true
    okL {fs} R src r nf = AbstractExec.guard-true {FS} (AbstractExec.load-ok? {FS} src r (floc fs)) (floc fs) (AbstractExec.load-src {FS} src r (floc fs) (falloc fs)) (go-nf (instr-load src r) fs nf)

    okLE : ∀ {fs gs} (R : Rel C P Sz fs gs) src r → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-load src r) fs)) ≡ false
         → AbstractExec.load-ok? {FS} src r (floc gs) ≡ true
    okLE {fs} R src r nf = trans (L.load-ok-agree (ρ R) (Live (falloc fs)) (r-inj R) src r (r-loc R)) (okL R src r nf)

    okS : ∀ {fs gs} (R : Rel C P Sz fs gs) r p → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-store r p) fs)) ≡ false
        → AbstractExec.store-ok? {FS} r p (floc fs) ≡ true
    okS {fs} R r p nf = AbstractExec.guard-true {FS} (AbstractExec.store-ok? {FS} r p (floc fs)) (floc fs) (AbstractExec.store-place {FS} r p (floc fs) (falloc fs)) (go-nf (instr-store r p) fs nf)

    okSE : ∀ {fs gs} (R : Rel C P Sz fs gs) r p → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-store r p) fs)) ≡ false
         → AbstractExec.store-ok? {FS} r p (floc gs) ≡ true
    okSE {fs} R r p nf = trans (L.store-ok-agree (ρ R) (Live (falloc fs)) (r-inj R) r p (r-loc R)) (okS R r p nf)

    pnL : ∀ (fs : FlatState) src r → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-load src r) fs)) ≡ false
        → LocState.faulted (AbstractExec.load-src {FS} src r (floc fs) (falloc fs)) ≡ false
    pnL fs src r nf = AbstractExec.guard-fault {FS} (AbstractExec.load-ok? {FS} src r (floc fs)) (floc fs) (AbstractExec.load-src {FS} src r (floc fs) (falloc fs)) (go-nf (instr-load src r) fs nf)

    pnS : ∀ (fs : FlatState) r p → LocState.faulted (floc (FlatMachine.flat-step-straight {FS} (instr-store r p) fs)) ≡ false
        → LocState.faulted (AbstractExec.store-place {FS} r p (floc fs) (falloc fs)) ≡ false
    pnS fs r p nf = AbstractExec.guard-fault {FS} (AbstractExec.store-ok? {FS} r p (floc fs)) (floc fs) (AbstractExec.store-place {FS} r p (floc fs) (falloc fs)) (go-nf (instr-store r p) fs nf)

    lift-L : ∀ {fs gs} (R : Rel C P Sz fs gs) src r nf
           → Rel C P Sz (record fs { floc = AbstractExec.load-src {FS} src r (floc fs) (falloc fs) ; fpc = suc (fpc fs) })
                        (record gs { floc = AbstractExec.load-src {FS} src r (floc gs) (falloc gs) ; fpc = suc (fpc gs) })
           → Rel C P Sz (FlatMachine.straight-go {FS} (instr-load src r) fs) (FlatMachine.straight-go {FS} (instr-load src r) gs)
    lift-L {fs} {gs} R src r nf X =
      subst₂ (Rel C P Sz) (sym (FlatMachine.load-go {FS} src r fs (okL R src r nf))) (sym (FlatMachine.load-go {FS} src r gs (okLE R src r nf))) X

    lift-S : ∀ {fs gs} (R : Rel C P Sz fs gs) r p nf
           → Rel C P Sz (record fs { floc = AbstractExec.store-place {FS} r p (floc fs) (falloc fs) ; fpc = suc (fpc fs) })
                        (record gs { floc = AbstractExec.store-place {FS} r p (floc gs) (falloc gs) ; fpc = suc (fpc gs) })
           → Rel C P Sz (FlatMachine.straight-go {FS} (instr-store r p) fs) (FlatMachine.straight-go {FS} (instr-store r p) gs)
    lift-S {fs} {gs} R r p nf X =
      subst₂ (Rel C P Sz) (sym (FlatMachine.store-go {FS} r p fs (okS R r p nf))) (sym (FlatMachine.store-go {FS} r p gs (okSE R r p nf))) X

  step-load : ∀ {fs gs} (R : Rel C P Sz fs gs) src r → (∀ k → src ≡ s-word (p-rec k) → ⊥) → fetch P (fpc fs) ≡ just (instr-load src r)
            → LocState.faulted (floc (flat-exec-instr (instr-load src r) P fs)) ≡ false
            → Rel C P Sz (flat-exec-instr (instr-load src r) P fs) (flat-exec-instr (instr-load src r) E gs)
  step-load {fs} {gs} R (s-reg r′) r nr f nf =
    lift-L R (s-reg r′) r nf (core-straight R _ _ (L.mov-rel (ρ R) (Live (falloc fs)) (r-inj R) r′ r (okL R (s-reg r′) r nf) (r-loc R)) (λ q _ → refl) (next-pc R _ f refl))
  step-load {fs} {gs} R (s-word (p-slot k)) r nr f nf =
    gated-step R (instr-load (s-word (p-slot k)) r) _ _ _ _ refl refl (cong (k Data.Nat.<ᵇ_) (r-slots R)) (FlatMachine.load-go {FS} (s-word (p-slot k)) r fs (okL R (s-word (p-slot k)) r nf)) (FlatMachine.load-go {FS} (s-word (p-slot k)) r gs (okLE R (s-word (p-slot k)) r nf))
      (L.Moves.slot-load (ρ R) (Live (falloc fs)) (r-inj R) {al = falloc fs} {al′ = falloc gs} (r-frame R) k r (r-loc R))
      (λ q _ → lw-heap r (LocState.stackMem (floc gs) (AllocState.current-frame (falloc gs)) k) (floc gs) q)
      (next-pc R _ f refl) nf
  step-load {fs} {gs} R (s-word (p-at r′ k)) r nr f nf =
    lift-L R (s-word (p-at r′ k)) r nf (core-straight R _ _
      (subst (λ m → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-load-at-resolved k r ml (floc fs)) (exec-load-at-resolved k r m (floc gs)))
             (sym (gate-is R r′ k okr))
             (L.load-at-rel (ρ R) (Live (falloc fs)) (r-inj R) r k ml (r-loc R) (pnL fs (s-word (p-at r′ k)) r nf)))
      (λ q _ → la-heap r k (frame-gate (falloc gs) k (sv-as-loc (readReg (LocState.regs (floc gs)) r′))) (floc gs) q) (next-pc R _ f refl))
    where
      ml = frame-gate (falloc fs) k (sv-as-loc (readReg (LocState.regs (floc fs)) r′))
      okr = rd-ok (floc fs) r′ (∧l _ (AbstractExec.reg-in {FS} r) (okL R (s-word (p-at r′ k)) r nf))
  step-load R (s-word (p-rec k)) r nr f nf = ⊥-elim (nr k refl)
  step-load {fs} {gs} R (s-addr-slot k) r nr f nf =
    gated-step R (instr-load (s-addr-slot k) r) _ _ _ _ refl refl (cong (k Data.Nat.<ᵇ_) (r-slots R)) (FlatMachine.load-go {FS} (s-addr-slot k) r fs (okL R (s-addr-slot k) r nf)) (FlatMachine.load-go {FS} (s-addr-slot k) r gs (okLE R (s-addr-slot k) r nf))
      (L.Moves.addr-slot (ρ R) (Live (falloc fs)) (r-inj R) {al = falloc fs} {al′ = falloc gs} (r-frame R) k r (r-loc R))
      (λ q _ → refl) (next-pc R _ f refl) nf
  step-load {fs} {gs} R (s-addr-at r′ k) r nr f nf =
    lift-L R (s-addr-at r′ k) r nf (core-straight R _ _
      (subst (λ m → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-addr-at-resolved r (AllocState.block-size (falloc fs)) k ml (floc fs))
                       (exec-addr-at-resolved r (AllocState.block-size (falloc gs)) k m (floc gs)))
             (sym (hgate-is R r′ okr))
             (L.addr-at-rel (ρ R) (Live (falloc fs)) (r-inj R) r (AllocState.block-size (falloc fs)) (AllocState.block-size (falloc gs)) k ml (r-loc R)
                (ib-size R) (pnL fs (s-addr-at r′ k) r nf)))
      (λ q _ → aa-heap r (AllocState.block-size (falloc gs)) k (heap-gate (sv-as-loc (readReg (LocState.regs (floc gs)) r′))) (floc gs) q)
      (next-pc R _ f refl))
    where
      ml = heap-gate (sv-as-loc (readReg (LocState.regs (floc fs)) r′))
      okr = rd-ok (floc fs) r′ (∧l _ (AbstractExec.reg-in {FS} r) (okL R (s-addr-at r′ k) r nf))
  step-load {fs} {gs} R (s-tag n) r nr f nf =
    lift-L R (s-tag n) r nf (core-straight R _ _ (L.const-to (ρ R) (Live (falloc fs)) (r-inj R) r (SV-Tag n) refl (r-loc R)) (λ q _ → refl) (next-pc R _ f refl))
  step-load {fs} {gs} R (s-const p v) r nr f nf =
    lift-L R (s-const p v) r nf (core-straight R _ _ (L.const-to (ρ R) (Live (falloc fs)) (r-inj R) r (SV-Lit p (AbstractExec.lit-value {FS} p v)) refl (r-loc R))
      (λ q _ → refl) (next-pc R _ f refl))
  step-load {fs} {gs} R (s-code l) r nr f nf =
    lift-L R (s-code l) r nf (core-straight R _ _ (L.const-to (ρ R) (Live (falloc fs)) (r-inj R) r (SV-Code l) refl (r-loc R)) (λ q _ → refl) (next-pc R _ f refl))

  step-store : ∀ {fs gs} (R : Rel C P Sz fs gs) r pl → (∀ k → pl ≡ p-rec k → ⊥) → fetch P (fpc fs) ≡ just (instr-store r pl)
             → LocState.faulted (floc (flat-exec-instr (instr-store r pl) P fs)) ≡ false
             → Rel C P Sz (flat-exec-instr (instr-store r pl) P fs) (flat-exec-instr (instr-store r pl) E gs)
  step-store {fs} {gs} R r (p-slot k) nr f nf =
    gated-step R (instr-store r (p-slot k)) _ _ _ _ refl refl (cong (k Data.Nat.<ᵇ_) (r-slots R)) (FlatMachine.store-go {FS} r (p-slot k) fs (okS R r (p-slot k) nf)) (FlatMachine.store-go {FS} r (p-slot k) gs (okSE R r (p-slot k) nf))
      (L.Moves.slot-store (ρ R) (Live (falloc fs)) (r-inj R) {al = falloc fs} {al′ = falloc gs} (r-frame R) r k
         (rd-ok (floc fs) r (∧l _ true (okS R r (p-slot k) nf))) (r-loc R))
      (λ q _ → refl) (next-pc R _ f refl) nf
  step-store {fs} {gs} R r (p-at r′ k) nr f nf =
    lift-S R r (p-at r′ k) nf (core-straight R _ _
      (subst₂ (λ m w → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-store-at-resolved (live-size (falloc fs)) k ml v (floc fs))
                                (exec-store-at-resolved (live-size (falloc gs)) k m w (floc gs)))
              (sym (gate-is R r′ k okr′)) (sym (L.LRel.l-regs (r-loc R) r okr))
              (L.store-at-rel (ρ R) (Live (falloc fs)) (r-inj R) (live-size (falloc fs)) (live-size (falloc gs)) k ml v (r-loc R)
                 (ib-live R) (ib-mono R) (pnS fs r (p-at r′ k) nf)))
      (λ q miss → trans (cong (λ m → LocState.heapMem (exec-store-at-resolved (live-size (falloc gs)) k m (readReg (LocState.regs (floc gs)) r) (floc gs)) q) (gate-is R r′ k okr′))
                        (store-frame R k ml v (readReg (LocState.regs (floc gs)) r) (pnS fs r (p-at r′ k) nf) q miss))
      (next-pc R _ f refl))
    where
      ml = frame-gate (falloc fs) k (sv-as-loc (readReg (LocState.regs (floc fs)) r′))
      v = readReg (LocState.regs (floc fs)) r
      sk = okS R r (p-at r′ k) nf
      okr = rd-ok (floc fs) r (∧l _ _ sk)
      okr′ = rd-ok (floc fs) r′ (∧r (AbstractExec.reg-rd {FS} (floc fs) r) _ sk)
  step-store R r (p-rec k) nr f nf = ⊥-elim (nr k refl)


  -- the instructions that change nothing but the pc
  step-id : ∀ {fs gs} (R : Rel C P Sz fs gs) i → fetch P (fpc fs) ≡ just i → expand-at C (fpc fs + 0) i ≡ i ∷ []
          → flat-exec-instr i P fs ≡ record fs { fpc = suc (fpc fs) } → flat-exec-instr i E gs ≡ record gs { fpc = suc (fpc gs) }
          → Rel C P Sz (flat-exec-instr i P fs) (flat-exec-instr i E gs)
  step-id {fs} {gs} R i f ex eP eE =
    subst₂ (Rel C P Sz) (sym eP) (sym eE) (core-straight R (floc fs) (floc gs) (r-loc R) (λ q _ → refl) (next-pc R i f ex))


  ------------------------------------------------------------------------
  -- ★ The general step: new states whose control is mapped, frames equal,
  -- heap counters and sizes unchanged
  ------------------------------------------------------------------------

  open import Once.CCC.Codegen.AllocExpandStep {FS} using (lrel-conv)

  record Moves (fs gs fs′ gs′ : FlatState) : Set where
    field
      m-pc    : fpc gs′ ≡ off C 0 P (fpc fs′)
      m-ret   : fret gs′ ≡ map (off C 0 P) (fret fs′)
      m-link  : flink gs′ ≡ Data.Maybe.map (off C 0 P) (flink fs′)
      m-frame : AllocState.current-frame (falloc gs′) ≡ AllocState.current-frame (falloc fs′)
      m-saved : AllocState.saved-frames (falloc gs′) ≡ AllocState.saved-frames (falloc fs′)
      m-slots : AllocState.frame-slots (falloc gs′) ≡ AllocState.frame-slots (falloc fs′)
      m-nslot : AllocState.next-slot (falloc gs′) ≡ AllocState.next-slot (falloc fs′)
      m-marks : AllocState.marks (falloc gs′) ≡ AllocState.marks (falloc fs′)
      -- the heaps' counters, sizes and frees as they were
      m-nextP : AllocState.next-heap-ref (falloc fs′) ≡ AllocState.next-heap-ref (falloc fs)
      m-freeP : ∀ r → AllocState.freed (falloc fs′) r ≡ AllocState.freed (falloc fs) r
      m-sizeP : ∀ r → AllocState.block-size (falloc fs′) r ≡ AllocState.block-size (falloc fs) r
      m-nextE : AllocState.next-heap-ref (falloc gs′) ≡ AllocState.next-heap-ref (falloc gs)
      m-freeE : ∀ r → AllocState.freed (falloc gs′) r ≡ AllocState.freed (falloc gs) r
      m-sizeE : ∀ r → AllocState.block-size (falloc gs′) r ≡ AllocState.block-size (falloc gs) r
  open Moves

  core-gen : ∀ {fs gs fs′ gs′} (R : Rel C P Sz fs gs) → Moves fs gs fs′ gs′
           → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (floc fs′) (floc gs′)
           → fclosure gs′ ≡ rv (ρ R) (fclosure fs′)
           → (∀ q → (∀ r → Live (falloc fs) r → ¬ ρ R r ≡ ref-of q) → LocState.heapMem (floc gs′) q ≡ LocState.heapMem (floc gs) q)
           → Rel C P Sz fs′ gs′
  core-gen {fs} {gs} {fs′} {gs′} R M LR clo frame = record
    { ρ = ρ R ; lists = lists R
    ; r-pc = m-pc M ; r-ret = m-ret M ; r-link = m-link M
    ; r-frame = m-frame M ; r-saved = m-saved M ; r-slots = m-slots M ; r-next-slot = m-nslot M ; r-marks = m-marks M
    ; r-inj = λ r r′ l l′ → r-inj R r r′ (to r l) (to r′ l′)
    ; r-loc = lrel-conv to fro LR
    ; r-clo = clo
    ; r-size = λ r lt → subst₂ _≤_ (sym (m-sizeP M r)) (sym (m-sizeE M (ρ R r))) (r-size R r (subst (r <_) (m-nextP M) lt))
    ; r-below = λ r l → let b = r-below R r (to r l) in proj₁ b , subst (ρ R r <_) (sym (m-nextE M)) (proj₂ b)
    ; r-not-free = λ r c b l → r-not-free R r c b (to r l)
    ; r-heads = heads′
    ; r-nofree = λ r → trans (m-freeE M r) (r-nofree R r)
    ; r-unsized = λ r le → trans (m-sizeP M r) (r-unsized R r (subst (_≤ r) (m-nextP M) le))
    ; r-rec0 = trans (m-sizeP M 0) (r-rec0 R)
    ; r-csize = λ r l → subst₂ (λ a b → bsz C a ≤ b) (sym (m-sizeP M r)) (sym (m-sizeE M (ρ R r))) (r-csize R r (to r l))
    ; r-lsize = λ c b m k z e → subst (bsz C k ≤_) (sym (m-sizeE M b)) (r-lsize R c b m k z e)
    ; r-lpos = r-lpos R
    ; r-lbelow = λ c b m → subst (b <_) (sym (m-nextE M)) (r-lbelow R c b m) ; r-luniq = r-luniq R ; r-lone = r-lone R
    ; r-next = subst (0 <_) (sym (m-nextE M)) (r-next R) ; r-pnext = subst (0 <_) (sym (m-nextP M)) (r-pnext R)
    ; r-pfresh = λ r le → trans (m-freeP M r) (r-pfresh R r (subst (_≤ r) (m-nextP M) le))
    ; r-ρbelow = λ r lt → subst (ρ R r <_) (sym (m-nextE M)) (r-ρbelow R r (subst (r <_) (m-nextP M) lt)) }
    where
      to : ∀ r → Live (falloc fs′) r → Live (falloc fs) r
      to r (pos , lt , fr) = pos , subst (r <_) (m-nextP M) lt , trans (sym (m-freeP M r)) fr
      fro : ∀ r → Live (falloc fs) r → Live (falloc fs′) r
      fro r (pos , lt , fr) = pos , subst (r <_) (sym (m-nextP M)) lt , trans (m-freeP M r) fr
      rec-free : ∀ k → LocState.heapMem (floc gs′) (rec-loc k) ≡ LocState.heapMem (floc gs) (rec-loc k)
      rec-free k = frame (rec-loc k) (λ r lv e → Data.Nat.Properties.<-irrefl (sym e) (proj₁ (r-below R r lv)))
      heads′ : ∀ c → c < count C → Σ (StoredValue FS) λ v → LocState.heapMem (floc gs′) (rec-loc (head-word c)) ≡ just v
                                                         × Chain (LocState.heapMem (floc gs′)) (lists R c) v
      heads′ c c< = hd (r-heads R c c<)
        where
          hd : (Σ (StoredValue FS) λ v → LocState.heapMem (floc gs) (rec-loc (head-word c)) ≡ just v
                                     × Chain (LocState.heapMem (floc gs)) (lists R c) v)
             → Σ (StoredValue FS) λ v → LocState.heapMem (floc gs′) (rec-loc (head-word c)) ≡ just v
                                     × Chain (LocState.heapMem (floc gs′)) (lists R c) v
          hd (v , e , ch) = v , trans (rec-free (head-word c)) e
                          , chain-frame (LocState.heapMem (floc gs)) (LocState.heapMem (floc gs′)) (lists R c) v
                              (λ b m → frame (heap-loc (mkHeapRef b) 0) (λ r lv e′ → r-not-free R r c b lv m e′)) ch

  -- the moves of a step that only advances the pc
  moves-next : ∀ {fs gs} (R : Rel C P Sz fs gs) (fs′ gs′ : FlatState) → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
             → fpc fs′ ≡ suc (fpc fs) → fpc gs′ ≡ suc (fpc gs)
             → fret fs′ ≡ fret fs → fret gs′ ≡ fret gs → flink fs′ ≡ flink fs → flink gs′ ≡ flink gs
             → falloc fs′ ≡ falloc fs → falloc gs′ ≡ falloc gs
             → Moves fs gs fs′ gs′
  moves-next {fs} {gs} R fs′ gs′ pc pf pg rf rg lf lg af ag = record
    { m-pc = trans pg (trans (sym pc) (cong (off C 0 P) (sym pf)))
    ; m-ret = trans rg (trans (r-ret R) (cong (map (off C 0 P)) (sym rf)))
    ; m-link = trans lg (trans (r-link R) (cong (Data.Maybe.map (off C 0 P)) (sym lf)))
    ; m-frame = trans (cong AllocState.current-frame ag) (trans (r-frame R) (cong AllocState.current-frame (sym af)))
    ; m-saved = trans (cong AllocState.saved-frames ag) (trans (r-saved R) (cong AllocState.saved-frames (sym af)))
    ; m-slots = trans (cong AllocState.frame-slots ag) (trans (r-slots R) (cong AllocState.frame-slots (sym af)))
    ; m-nslot = trans (cong AllocState.next-slot ag) (trans (r-next-slot R) (cong AllocState.next-slot (sym af)))
    ; m-marks = trans (cong AllocState.marks ag) (trans (r-marks R) (cong AllocState.marks (sym af)))
    ; m-nextP = cong AllocState.next-heap-ref af ; m-freeP = λ r → cong (λ a → AllocState.freed a r) af
    ; m-sizeP = λ r → cong (λ a → AllocState.block-size a r) af
    ; m-nextE = cong AllocState.next-heap-ref ag ; m-freeE = λ r → cong (λ a → AllocState.freed a r) ag
    ; m-sizeE = λ r → cong (λ a → AllocState.block-size a r) ag }

  -- (D769: through `Input1`'s check, which a run that goes on passed)
  step-save-clo : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just instr-save-closure-reg
                → LocState.faulted (floc (flat-exec-instr instr-save-closure-reg P fs)) ≡ false
                → Rel C P Sz (flat-exec-instr instr-save-closure-reg P fs) (flat-exec-instr instr-save-closure-reg E gs)
  step-save-clo {fs} {gs} R f nf = go (Registers.in1-ok (LocState.regs (floc fs))) refl nf
    where
      go : ∀ b → Registers.in1-ok (LocState.regs (floc fs)) ≡ b → LocState.faulted (floc (FlatMachine.save-closure-at {FS} b fs)) ≡ false
         → Rel C P Sz (FlatMachine.save-closure-at {FS} b fs) (FlatMachine.save-closure-at {FS} (Registers.in1-ok (LocState.regs (floc gs))) gs)
      go false _ ()
      go true e _ =
        subst (λ c → Rel C P Sz (FlatMachine.do-save-closure {FS} fs) (FlatMachine.save-closure-at {FS} c gs)) (sym (trans (L.LRel.l-ok (r-loc R) Input1) e))
          (core-gen R (moves-next R _ _ (next-pc R instr-save-closure-reg f refl) refl refl refl refl refl refl refl refl)
            (r-loc R) (L.LRel.l-regs (r-loc R) Input1 e) (λ q _ → refl))

  step-label : ∀ {fs gs} (R : Rel C P Sz fs gs) l → fetch P (fpc fs) ≡ just (instr-ctrl (c-label l))
             → Rel C P Sz (flat-exec-instr (instr-ctrl (c-label l)) P fs) (flat-exec-instr (instr-ctrl (c-label l)) E gs)
  step-label R l f = step-id R (instr-ctrl (c-label l)) f refl refl refl

  -- (plan 0.159 arm 2) a push's room asked: the flat machine's no-op (the room is the arch's), kept by the expansion
  step-room : ∀ {fs gs} (R : Rel C P Sz fs gs) n → fetch P (fpc fs) ≡ just (instr-list (l-room n))
            → Rel C P Sz (flat-exec-instr (instr-list (l-room n)) P fs) (flat-exec-instr (instr-list (l-room n)) E gs)
  step-room R n f = step-id R (instr-list (l-room n)) f refl refl refl

  -- (D833 option a) a push function's limit read where it is left: the flat machine's no-op (the limit is the arch's),
  -- kept by the expansion
  step-fits : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just (instr-list l-fits)
            → Rel C P Sz (flat-exec-instr (instr-list l-fits) P fs) (flat-exec-instr (instr-list l-fits) E gs)
  step-fits R f = step-id R (instr-list l-fits) f refl refl refl

  -- a halt (and a leave) on both sides
  halt-loc : ∀ {fs gs} (R : Rel C P Sz fs gs) (lf : Bool)
           → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (record (floc fs) { halted = true ; left = lf }) (record (floc gs) { halted = true ; left = lf })
  halt-loc R lf = record
    { l-regs = L.LRel.l-regs (r-loc R) ; l-stack = L.LRel.l-stack (r-loc R) ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
    ; l-halt = refl ; l-fault = L.LRel.l-fault (r-loc R) ; l-left = refl ; l-log = L.LRel.l-log (r-loc R) ; l-ok = L.LRel.l-ok (r-loc R) }

  step-leave : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just (instr-ctrl c-leave)
             → Rel C P Sz (flat-exec-instr (instr-ctrl c-leave) P fs) (flat-exec-instr (instr-ctrl c-leave) E gs)
  step-leave {fs} {gs} R f =
    core-gen R (record { m-pc = r-pc R ; m-ret = r-ret R ; m-link = r-link R ; m-frame = r-frame R ; m-saved = r-saved R
                       ; m-slots = r-slots R ; m-nslot = r-next-slot R ; m-marks = r-marks R
                       ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
                       ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl })
      (halt-loc R true) (r-clo R) (λ q _ → refl)

  open FlatMachine {FS} using (find-label; do-jump; fl-go)
  import Once.CCC.Label
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (fl-exp)

  halt-only : ∀ {fs gs} (R : Rel C P Sz fs gs)
            → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (record (floc fs) { halted = true }) (record (floc gs) { halted = true })
  halt-only R = record
    { l-regs = L.LRel.l-regs (r-loc R) ; l-stack = L.LRel.l-stack (r-loc R) ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
    ; l-halt = refl ; l-fault = L.LRel.l-fault (r-loc R) ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R) ; l-ok = L.LRel.l-ok (r-loc R) }

  -- the moves of a jump to a mapped pc (or of nothing but a halt)
  moves-at : ∀ {fs gs} (R : Rel C P Sz fs gs) pc′ → Moves fs gs (record fs { fpc = pc′ }) (record gs { fpc = off C 0 P pc′ })
  moves-at R pc′ = record { m-pc = refl ; m-ret = r-ret R ; m-link = r-link R ; m-frame = r-frame R ; m-saved = r-saved R
                          ; m-slots = r-slots R ; m-nslot = r-next-slot R ; m-marks = r-marks R
                          ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
                          ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl }

  moves-stay : ∀ {fs gs} (R : Rel C P Sz fs gs) (A B : LocState FS) → Moves fs gs (record fs { floc = A }) (record gs { floc = B })
  moves-stay R A B = record { m-pc = r-pc R ; m-ret = r-ret R ; m-link = r-link R ; m-frame = r-frame R ; m-saved = r-saved R
                            ; m-slots = r-slots R ; m-nslot = r-next-slot R ; m-marks = r-marks R
                            ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
                            ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl }

  -- a jump, by the expanded program's scan
  jump-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) (mj : Maybe ℕ)
           → Rel C P Sz (do-jump mj fs) (do-jump (Data.Maybe.map (λ p → 0 + off C 0 P p) mj) gs)
  jump-rel R (just pc′) = core-gen R (moves-at R pc′) (r-loc R) (r-clo R) (λ q _ → refl)
  jump-rel R nothing    = core-gen R (moves-stay R _ _) (halt-only R) (r-clo R) (λ q _ → refl)

  step-jmp : ∀ {fs gs} (R : Rel C P Sz fs gs) l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-jmp l))
           → Rel C P Sz (flat-exec-instr (instr-ctrl (c-jmp l)) P fs) (flat-exec-instr (instr-ctrl (c-jmp l)) E gs)
  step-jmp {fs} {gs} R l pe f =
    subst (λ m → Rel C P Sz (do-jump (find-label P l) fs) (do-jump m gs)) (sym (fl-exp C 0 P l 0 pe)) (jump-rel R (find-label P l))

  open FlatMachine {FS} using (polar; reg-test; opnds-fit; tag-test; flat-read-tag; flat-read-at; do-branch-test; do-branch; do-branch-at; flat-fault)

  -- the renaming keeps a value's tag test
  tag-rv : ∀ (ρ′ : ℕ → ℕ) mv → tag-test (Data.Maybe.map (rv ρ′) mv) ≡ tag-test mv
  tag-rv ρ′ (just (SV-Ptr (AtStack _ _)))  = refl
  tag-rv ρ′ (just (SV-Ptr (AtDynamic _)))  = refl
  tag-rv ρ′ (just (SV-Tag zero))           = refl
  tag-rv ρ′ (just (SV-Tag (suc _)))        = refl
  tag-rv ρ′ (just (SV-Lit _ _))            = refl
  tag-rv ρ′ (just (SV-Code _))             = refl
  tag-rv ρ′ nothing                        = refl

  -- the expanded side's tag test, by the primitive's (which did not fault)
  read-tag-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → ¬ tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ nothing
               → tag-test (flat-read-tag (falloc gs) (floc gs)) ≡ tag-test (flat-read-tag (falloc fs) (floc fs))
  read-tag-rel {fs} {gs} R nn = top (Registers.in1-ok (LocState.regs (floc fs))) refl
    where
      open MemOps {FS} using (readLoc)
      ml = frame-gate (falloc fs) 0 (sv-as-loc (readReg (LocState.regs (floc fs)) Input1))
      mlg = frame-gate (falloc gs) 0 (sv-as-loc (readReg (LocState.regs (floc gs)) Input1))
      go : ∀ m → m ≡ ml → ¬ tag-test (flat-read-at (floc fs) m) ≡ nothing
         → tag-test (flat-read-at (floc gs) (Data.Maybe.map (rloc (ρ R)) m)) ≡ tag-test (flat-read-at (floc fs) m)
      go nothing _ nn′ = refl
      go (just (AtStack f j)) _ nn′ = trans (cong tag-test (L.LRel.l-stack (r-loc R) f j)) (tag-rv (ρ R) (LocState.stackMem (floc fs) f j))
      go (just (AtDynamic hl)) _ nn′ = cell (LocState.heapMem (floc fs) hl) refl nn′
        where
          cell : ∀ mv → LocState.heapMem (floc fs) hl ≡ mv → ¬ tag-test mv ≡ nothing
               → tag-test (LocState.heapMem (floc gs) (rhl (ρ R) hl)) ≡ tag-test (LocState.heapMem (floc fs) hl)
          cell nothing  e nn″ = ⊥-elim (nn″ refl)
          cell (just v) e nn″ =
            trans (cong tag-test (L.LRel.l-heap (r-loc R) hl v (L.LRel.l-live (r-loc R) hl v e) e))
                  (trans (tag-rv (ρ R) (just v)) (cong tag-test (sym e)))
      -- (D769: through `Input1`'s check, which the primitive passed)
      top : ∀ c → Registers.in1-ok (LocState.regs (floc fs)) ≡ c
          → tag-test (flat-read-tag (falloc gs) (floc gs)) ≡ tag-test (flat-read-tag (falloc fs) (floc fs))
      top false e = ⊥-elim (subst (λ c → ¬ tag-test (ifRd c (flat-read-at (floc fs) ml)) ≡ nothing) e nn refl)
      top true e =
        trans (cong (λ c → tag-test (ifRd c (flat-read-at (floc gs) mlg))) (trans (L.LRel.l-ok (r-loc R) Input1) e))
          (trans (cong (λ m → tag-test (flat-read-at (floc gs) m)) (gate-is R Input1 0 e))
            (trans (go ml refl (subst (λ c → ¬ tag-test (ifRd c (flat-read-at (floc fs) ml)) ≡ nothing) e nn))
                   (cong (λ c → tag-test (ifRd c (flat-read-at (floc fs) ml))) (sym e))))

  step-branch : ∀ {fs gs} (R : Rel C P Sz fs gs) l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero l))
              → LocState.faulted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero l)) P fs)) ≡ false
              → Rel C P Sz (flat-exec-instr (instr-ctrl (c-branch-tag-zero l)) P fs) (flat-exec-instr (instr-ctrl (c-branch-tag-zero l)) E gs)
  step-branch {fs} {gs} R l pe f nf =
    go (tag-test (flat-read-tag (falloc fs) (floc fs))) refl nf
    where
      go : ∀ mb → tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ mb
         → LocState.faulted (floc (do-branch-test mb l P fs)) ≡ false
         → Rel C P Sz (do-branch-test (tag-test (flat-read-tag (falloc fs) (floc fs))) l P fs)
                   (do-branch-test (tag-test (flat-read-tag (falloc gs) (floc gs))) l E gs)
      go nothing  _ ()
      go (just b) e _ =
        subst (λ m → Rel C P Sz (do-branch-test (tag-test (flat-read-tag (falloc fs) (floc fs))) l P fs) (do-branch-test m l E gs))
              (sym (trans (read-tag-rel R (λ z → nothing≢ (trans (sym e) z))) e))
              (subst (λ m → Rel C P Sz (do-branch-test m l P fs) (do-branch-test (just b) l E gs)) (sym e) (br b))
        where
          nothing≢ : ¬ (just b ≡ nothing)
          nothing≢ ()
          br : ∀ b′ → Rel C P Sz (do-branch b′ l P fs) (do-branch b′ l E gs)
          br true  = subst (λ m → Rel C P Sz (do-jump (find-label P l) fs) (do-jump m gs)) (sym (fl-exp C 0 P l 0 pe)) (jump-rel R (find-label P l))
          br false = core-gen R (moves-next R _ _ (next-pc R (instr-ctrl (c-branch-tag-zero l)) f refl) refl refl refl refl refl refl refl refl)
                       (r-loc R) (r-clo R) (λ q _ → refl)

  ------------------------------------------------------------------------
  -- Entries, calls and returns
  ------------------------------------------------------------------------

  open FlatMachine {FS} using (do-thunk; grow-frame; enter-call; leave-frame; leave-frame-aux; do-call-at; do-ret; ret-land
                              ; do-call; do-call-sv; do-call-code; find-thunk; find-fn; find-entry; ft-go)
  open MemOps {FS} using (clear-frame; clear-frame-aux)
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (ft-exp)

  -- a frame cleared on both sides
  clear-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) f b
            → ∀ f′ k → clear-frame (LocState.stackMem (floc gs)) f b f′ k ≡ Data.Maybe.map (rv (ρ R)) (clear-frame (LocState.stackMem (floc fs)) f b f′ k)
  clear-rel {fs} {gs} R f b f′ k = aux (FrameSemantics._≟F_ FS f f′) (Data.Nat.Properties._<?_ k b)
    where
      aux : ∀ (df : Relation.Nullary.Dec (f ≡ f′)) (dk : Relation.Nullary.Dec (k < b))
          → clear-frame-aux df dk (LocState.stackMem (floc gs) f′ k) ≡ Data.Maybe.map (rv (ρ R)) (clear-frame-aux df dk (LocState.stackMem (floc fs) f′ k))
      aux (Relation.Nullary.no _)  _                        = L.LRel.l-stack (r-loc R) f′ k
      aux (Relation.Nullary.yes _) (Relation.Nullary.yes _) = refl
      aux (Relation.Nullary.yes _) (Relation.Nullary.no _)  = L.LRel.l-stack (r-loc R) f′ k

  -- the stack replaced by a related one
  stack-loc : ∀ {fs gs} (R : Rel C P Sz fs gs) (m m′ : StackMem FS) → (∀ f k → m′ f k ≡ Data.Maybe.map (rv (ρ R)) (m f k))
            → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (record (floc fs) { stackMem = m }) (record (floc gs) { stackMem = m′ })
  stack-loc R m m′ e = record
    { l-regs = L.LRel.l-regs (r-loc R) ; l-stack = e ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
    ; l-halt = L.LRel.l-halt (r-loc R) ; l-fault = L.LRel.l-fault (r-loc R) ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R) ; l-ok = L.LRel.l-ok (r-loc R) }

  step-entry : ∀ {fs gs} (R : Rel C P Sz fs gs) e b → fetch P (fpc fs) ≡ just (instr-ctrl (c-entry e b))
             → Rel C P Sz (flat-exec-instr (instr-ctrl (c-entry e b)) P fs) (flat-exec-instr (instr-ctrl (c-entry e b)) E gs)
  step-entry {fs} {gs} R e b f =
    core-gen R
      (record { m-pc = trans (sym (next-pc R (instr-ctrl (c-entry e b)) f refl)) refl ; m-ret = r-ret R ; m-link = refl
              ; m-frame = cong (λ c → FrameSemantics.shift-frame FS c b) (r-frame R) ; m-saved = r-saved R ; m-slots = refl ; m-nslot = r-next-slot R ; m-marks = r-marks R
              ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
              ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl })
      (subst (λ c → L.LRel (ρ R) (Live (falloc fs)) (r-inj R)
                      (record (floc fs) { stackMem = clear-frame (LocState.stackMem (floc fs)) (FrameSemantics.shift-frame FS (AllocState.current-frame (falloc fs)) b) b })
                      (record (floc gs) { stackMem = clear-frame (LocState.stackMem (floc gs)) (FrameSemantics.shift-frame FS c b) b }))
             (sym (r-frame R))
             (stack-loc R _ _ (clear-rel R (FrameSemantics.shift-frame FS (AllocState.current-frame (falloc fs)) b) b)))
      (r-clo R) (λ q _ → refl)

  -- a fault on both sides
  fault-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → Rel C P Sz (flat-fault fs) (flat-fault gs)
  fault-rel {fs} {gs} R = core-gen R (moves-stay R _ _)
    (record { l-regs = L.LRel.l-regs (r-loc R) ; l-stack = L.LRel.l-stack (r-loc R) ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
            ; l-halt = refl ; l-fault = refl ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R) ; l-ok = L.LRel.l-ok (r-loc R) })
    (r-clo R) (λ q _ → refl)

  -- a call to a mapped entry (the return address one past the call, on both sides)
  call-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs) → ∀ (mj : Maybe ℕ)
           → Rel C P Sz (do-call-at mj fs) (do-call-at (Data.Maybe.map (λ p → 0 + off C 0 P p) mj) gs)
  call-rel {fs} {gs} R pc (just j) =
    core-gen R
      (record { m-pc = refl ; m-ret = cong₂ _∷_ (sym pc) (r-ret R) ; m-link = cong just (sym pc)
              ; m-frame = cong (λ c → FrameSemantics.shift-frame FS c 1) (r-frame R) ; m-saved = cong₂ _∷_ (cong₂ _,_ (r-frame R) (r-slots R)) (r-saved R)
              ; m-slots = refl ; m-nslot = r-next-slot R ; m-marks = cong (true ∷_) (r-marks R)
              ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
              ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl })
      (r-loc R) (r-clo R) (λ q _ → refl)
  call-rel R pc nothing = fault-rel R

  step-call-fn : ∀ {fs gs} (R : Rel C P Sz fs gs) fn → fetch P (fpc fs) ≡ just (instr-ctrl (c-call-fn fn))
               → Rel C P Sz (flat-exec-instr (instr-ctrl (c-call-fn fn)) P fs) (flat-exec-instr (instr-ctrl (c-call-fn fn)) E gs)
  step-call-fn {fs} {gs} R fn f =
    subst (λ m → Rel C P Sz (do-call-at (find-fn P fn) fs) (do-call-at m gs)) (sym (ft-exp C 0 P (Once.CCC.Label.e-fn fn) 0))
      (call-rel R (next-pc R (instr-ctrl (c-call-fn fn)) f refl) (find-fn P fn))

  open import Once.Memory.HeapAddress using (sucHL)

  rhl-suc : ∀ (ρ′ : ℕ → ℕ) hl → rhl ρ′ (sucHL hl) ≡ sucHL (rhl ρ′ hl)
  rhl-suc ρ′ (heap-loc r o) = refl

  -- a closure's code word, called on both sides
  code-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs) → ∀ mv
           → Rel C P Sz (do-call-code P mv fs) (do-call-code E (Data.Maybe.map (rv (ρ R)) mv) gs)
  code-rel {fs} {gs} R pc (just (SV-Code ℓ)) =
    subst (λ m → Rel C P Sz (do-call-at (find-thunk P ℓ) fs) (do-call-at m gs)) (sym (ft-exp C 0 P (Once.CCC.Label.e-thunk ℓ) 0))
      (call-rel R pc (find-thunk P ℓ))
  code-rel R pc (just (SV-Tag _))   = fault-rel R
  code-rel R pc (just (SV-Lit _ _)) = fault-rel R
  code-rel R pc (just (SV-Ptr (AtStack _ _)))  = fault-rel R
  code-rel R pc (just (SV-Ptr (AtDynamic _)))  = fault-rel R
  code-rel R pc nothing = fault-rel R

  step-call-clo : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just instr-call-closure
                → LocState.faulted (floc (flat-exec-instr instr-call-closure P fs)) ≡ false
                → Rel C P Sz (flat-exec-instr instr-call-closure P fs) (flat-exec-instr instr-call-closure E gs)
  step-call-clo {fs} {gs} R f nf =
    subst (λ c → Rel C P Sz (do-call-sv P (fclosure fs) fs) (do-call-sv E c gs)) (sym (r-clo R)) (go (fclosure fs) nf)
    where
      pc = next-pc R instr-call-closure f refl
      go : ∀ c → LocState.faulted (floc (do-call-sv P c fs)) ≡ false → Rel C P Sz (do-call-sv P c fs) (do-call-sv E (rv (ρ R) c) gs)
      go (SV-Ptr (AtDynamic hl)) nf′ = cell (LocState.heapMem (floc fs) (sucHL hl)) refl nf′
        where
          cell : ∀ mv → LocState.heapMem (floc fs) (sucHL hl) ≡ mv → LocState.faulted (floc (do-call-code P mv fs)) ≡ false
               → Rel C P Sz (do-call-code P (LocState.heapMem (floc fs) (sucHL hl)) fs)
                         (do-call-code E (LocState.heapMem (floc gs) (sucHL (rhl (ρ R) hl))) gs)
          cell nothing  e ()
          cell (just v) e _ =
            subst₂ (λ m m′ → Rel C P Sz (do-call-code P m fs) (do-call-code E m′ gs)) (sym e)
                   (sym (trans (cong (LocState.heapMem (floc gs)) (sym (rhl-suc (ρ R) hl)))
                               (L.LRel.l-heap (r-loc R) (sucHL hl) v (L.LRel.l-live (r-loc R) (sucHL hl) v e) e)))
                   (code-rel R pc (just v))
      go (SV-Ptr (AtStack _ _)) _ = fault-rel R
      go (SV-Tag _)   _ = fault-rel R
      go (SV-Lit _ _) _ = fault-rel R
      go (SV-Code _)  _ = fault-rel R

  -- the frames after leaving one, by the saved frames
  leave-fr : ∀ (al al′ : AllocState {FS}) → AllocState.saved-frames al′ ≡ AllocState.saved-frames al
           → AllocState.current-frame al′ ≡ AllocState.current-frame al → AllocState.frame-slots al′ ≡ AllocState.frame-slots al
           → (AllocState.current-frame (leave-frame al′) ≡ AllocState.current-frame (leave-frame al))
           × (AllocState.saved-frames (leave-frame al′) ≡ AllocState.saved-frames (leave-frame al))
           × (AllocState.frame-slots (leave-frame al′) ≡ AllocState.frame-slots (leave-frame al))
  leave-fr al al′ es ec esl =
    subst (λ sv → (AllocState.current-frame (leave-frame-aux sv al′) ≡ AllocState.current-frame (leave-frame al))
                × (AllocState.saved-frames (leave-frame-aux sv al′) ≡ AllocState.saved-frames (leave-frame al))
                × (AllocState.frame-slots (leave-frame-aux sv al′) ≡ AllocState.frame-slots (leave-frame al)))
          (sym es) (go (AllocState.saved-frames al))
    where
      go : ∀ sv → (AllocState.current-frame (leave-frame-aux sv al′) ≡ AllocState.current-frame (leave-frame-aux sv al))
                × (AllocState.saved-frames (leave-frame-aux sv al′) ≡ AllocState.saved-frames (leave-frame-aux sv al))
                × (AllocState.frame-slots (leave-frame-aux sv al′) ≡ AllocState.frame-slots (leave-frame-aux sv al))
      go []             = ec , es , esl
      go ((f , b) ∷ fs′) = refl , refl , refl

  -- …and the rest of the allocator as it was
  next-leave : ∀ al → AllocState.next-heap-ref (leave-frame al) ≡ AllocState.next-heap-ref al
  next-leave al = go (AllocState.saved-frames al)
    where
      go : ∀ sv → AllocState.next-heap-ref (leave-frame-aux sv al) ≡ AllocState.next-heap-ref al
      go []      = refl
      go (_ ∷ _) = refl
  nslot-leave : ∀ al → AllocState.next-slot (leave-frame al) ≡ AllocState.next-slot al
  nslot-leave al = go (AllocState.saved-frames al)
    where
      go : ∀ sv → AllocState.next-slot (leave-frame-aux sv al) ≡ AllocState.next-slot al
      go []      = refl
      go (_ ∷ _) = refl
  free-leave : ∀ al r → AllocState.freed (leave-frame al) r ≡ AllocState.freed al r
  free-leave al r = go (AllocState.saved-frames al)
    where
      go : ∀ sv → AllocState.freed (leave-frame-aux sv al) r ≡ AllocState.freed al r
      go []      = refl
      go (_ ∷ _) = refl
  size-leave : ∀ al r → AllocState.block-size (leave-frame al) r ≡ AllocState.block-size al r
  size-leave al r = go (AllocState.saved-frames al)
    where
      go : ∀ sv → AllocState.block-size (leave-frame-aux sv al) r ≡ AllocState.block-size al r
      go []      = refl
      go (_ ∷ _) = refl

  -- the moves of a step that leaves a frame (a return, a pop)
  leave-moves : ∀ {fs gs} (R : Rel C P Sz fs gs) {A B : LocState FS} {pf pg rf rg}
              → pg ≡ off C 0 P pf → rg ≡ map (off C 0 P) rf
              → Moves fs gs (record fs { floc = A ; falloc = leave-frame (falloc fs) ; fpc = pf ; fret = rf })
                            (record gs { floc = B ; falloc = leave-frame (falloc gs) ; fpc = pg ; fret = rg })
  leave-moves {fs} {gs} R ep er = record
    { m-pc = ep ; m-ret = er ; m-link = r-link R
    ; m-frame = proj₁ lf ; m-saved = proj₁ (proj₂ lf) ; m-slots = proj₂ (proj₂ lf)
    ; m-nslot = trans (nslot-leave (falloc gs)) (trans (r-next-slot R) (sym (nslot-leave (falloc fs))))
    ; m-marks = marks-leave (AllocState.saved-frames (falloc fs)) (AllocState.saved-frames (falloc gs)) (r-saved R)
    ; m-nextP = next-leave (falloc fs) ; m-freeP = free-leave (falloc fs) ; m-sizeP = size-leave (falloc fs)
    ; m-nextE = next-leave (falloc gs) ; m-freeE = free-leave (falloc gs) ; m-sizeE = size-leave (falloc gs) }
    where
      -- (the marks go with the saved frames, which the two runs agree on)
      marks-leave : ∀ sv sv′ → sv′ ≡ sv → AllocState.marks (leave-frame-aux sv′ (falloc gs)) ≡ AllocState.marks (leave-frame-aux sv (falloc fs))
      marks-leave []      .[]      refl = r-marks R
      marks-leave (_ ∷ _) .(_ ∷ _) refl = cong (FlatMachine.under {FS}) (r-marks R)
      lf = leave-fr (falloc fs) (falloc gs) (r-saved R) (r-frame R) (r-slots R)

  step-ret : ∀ {fs gs} (R : Rel C P Sz fs gs) b → fetch P (fpc fs) ≡ just (instr-ctrl (c-ret b))
           → Rel C P Sz (flat-exec-instr (instr-ctrl (c-ret b)) P fs) (flat-exec-instr (instr-ctrl (c-ret b)) E gs)
  step-ret {fs} {gs} R b f =
    subst (λ rs → Rel C P Sz (do-ret b (fret fs) fs) (do-ret b rs gs)) (sym (r-ret R)) (go (fret fs) refl)
    where
      go : ∀ rs → fret fs ≡ rs → Rel C P Sz (do-ret b rs fs) (do-ret b (map (off C 0 P) rs) gs)
      go []           _ = fault-rel R
      go (pc′ ∷ rest) _ =
        subst (λ bb → Rel C P Sz (ret-land (gate (falloc fs)) pc′ rest fs)
                              (ret-land bb (off C 0 P pc′) (map (off C 0 P) rest) gs))
              (sym (cong₂ (λ m n → FlatMachine.by-call {FS} m Data.Bool.∧ (b Data.Nat.≡ᵇ n)) (r-marks R) (r-slots R))) (land (gate (falloc fs)))
        where
          gate : AllocState {FS} → Bool
          gate al = FlatMachine.by-call {FS} (AllocState.marks al) Data.Bool.∧ (b Data.Nat.≡ᵇ AllocState.frame-slots al)
          land : ∀ bb → Rel C P Sz (ret-land bb pc′ rest fs) (ret-land bb (off C 0 P pc′) (map (off C 0 P) rest) gs)
          land true  = core-gen R
            (leave-moves R refl refl)
            (r-loc R) (r-clo R) (λ q _ → refl)
          land false = fault-rel R

  open FlatMachine {FS} using (do-nz)

  -- (D769: through `Output`'s check, which a run that goes on passed)
  step-nz : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just (instr-reg-op out-nz)
          → LocState.faulted (floc (flat-exec-instr (instr-reg-op out-nz) P fs)) ≡ false
          → Rel C P Sz (flat-exec-instr (instr-reg-op out-nz) P fs) (flat-exec-instr (instr-reg-op out-nz) E gs)
  step-nz {fs} {gs} R f nf =
    subst (λ v → Rel C P Sz (do-nz (readReg (LocState.regs (floc fs)) Output) fs) (do-nz v gs))
          (sym (L.LRel.l-regs (r-loc R) Output oo)) (go (readReg (LocState.regs (floc fs)) Output) refl)
    where
      rf = LocState.regs (floc fs)
      rg = LocState.regs (floc gs)
      by : ∀ b → nz-gate rf ≡ b → LocState.faulted (floc (straight-at b (instr-reg-op out-nz) fs)) ≡ false → nz-gate rf ≡ true
      by true  e _ = e
      by false e ()
      nz-ok : ∀ v → LocState.faulted (floc (do-nz v fs)) ≡ false → nz-gate rf ≡ true
      nz-ok (SV-Lit Once.Type.fits-int _) h = by (nz-gate rf) refl h
      nz-ok (SV-Lit Once.Type.fits-float _) ()
      nz-ok (SV-Tag _) ()
      nz-ok (SV-Ptr _) ()
      nz-ok (SV-Code _) ()
      og = nz-ok (readReg rf Output) nf
      oo = nz-out rf og
      -- D773: the renaming keeps a word
      sw : ∀ v → sv-word (rv (ρ R) v) ≡ sv-word v
      sw (SV-Lit Once.Type.fits-int _)   = refl
      sw (SV-Lit Once.Type.fits-float _) = refl
      sw (SV-Tag _)  = refl
      sw (SV-Ptr _)  = refl
      sw (SV-Code _) = refl
      oog : nz-gate rg ≡ true
      oog = nz-both (trans (L.LRel.l-ok (r-loc R) Output) oo)
              (trans (cong sv-word (L.LRel.l-regs (r-loc R) Output oo)) (trans (sw (readReg rf Output)) (nz-sv rf og)))
      pc = next-pc R (instr-reg-op out-nz) f refl
      flt : Rel C P Sz (flat-fault (record fs { fpc = suc (fpc fs) })) (flat-fault (record gs { fpc = suc (fpc gs) }))
      flt = core-gen R (moves-next R _ _ pc refl refl refl refl refl refl refl refl)
              (record { l-regs = L.LRel.l-regs (r-loc R) ; l-stack = L.LRel.l-stack (r-loc R) ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
                      ; l-halt = refl ; l-fault = refl ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R) ; l-ok = L.LRel.l-ok (r-loc R) })
              (r-clo R) (λ q _ → refl)
      go : ∀ v → readReg (LocState.regs (floc fs)) Output ≡ v → Rel C P Sz (do-nz v fs) (do-nz (rv (ρ R) v) gs)
      go (SV-Lit Once.Type.fits-int w) e =
        subst₂ (Rel C P Sz) (sym (FlatMachine.straight-pass {FS} (instr-reg-op out-nz) fs og)) (sym (FlatMachine.straight-pass {FS} (instr-reg-op out-nz) gs oog)) (
        core-straight R _ _
          (subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op out-nz (floc fs))
                          (record (floc gs) { regs = writeReg (LocState.regs (floc gs)) Output (sv-nz u) }))
                 (sym (trans (L.LRel.l-regs (r-loc R) Output oo) (cong (rv (ρ R)) e)))
                 (subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op out-nz (floc fs))
                                 (record (floc gs) { regs = writeReg (LocState.regs (floc gs)) Output (sv-nz u) }))
                        e (L.const-rel (ρ R) (Live (falloc fs)) (r-inj R) (sv-nz (readReg (LocState.regs (floc fs)) Output)) (nz-fix (readReg (LocState.regs (floc fs)) Output)) (r-loc R))))
          (λ q _ → refl) pc)
        where
          nz-fix : ∀ u → rv (ρ R) (sv-nz u) ≡ sv-nz u
          nz-fix (SV-Lit Once.Type.fits-int _)   = refl
          nz-fix (SV-Lit Once.Type.fits-float _) = refl
          nz-fix (SV-Tag _)  = refl
          nz-fix (SV-Ptr _)  = refl
          nz-fix (SV-Code _) = refl
      go (SV-Lit Once.Type.fits-float _) _ = flt
      go (SV-Tag _)  _ = flt
      go (SV-Ptr (AtStack _ _))  _ = flt
      go (SV-Ptr (AtDynamic _))  _ = flt
      go (SV-Code _) _ = flt

  -- (plan 0.159) `out-z`: the tag flipped; its gate (Output written, a word) the same on both sides, the
  -- flipped tag a constant the renaming keeps
  private
    z-rv : ∀ (ρ′ : ℕ → ℕ) (v : StoredValue FS) → sv-z (rv ρ′ v) ≡ sv-z v
    z-rv ρ′ (SV-Lit Once.Type.fits-int _)   = refl
    z-rv ρ′ (SV-Lit Once.Type.fits-float _) = refl
    z-rv ρ′ (SV-Tag _)  = refl
    z-rv ρ′ (SV-Ptr (AtStack _ _)) = refl
    z-rv ρ′ (SV-Ptr (AtDynamic _)) = refl
    z-rv ρ′ (SV-Code _) = refl

    z-fix : ∀ (ρ′ : ℕ → ℕ) (v : StoredValue FS) → rv ρ′ (sv-z v) ≡ sv-z v
    z-fix ρ′ (SV-Lit Once.Type.fits-int _)   = refl
    z-fix ρ′ (SV-Lit Once.Type.fits-float _) = refl
    z-fix ρ′ (SV-Tag _)  = refl
    z-fix ρ′ (SV-Ptr _)  = refl
    z-fix ρ′ (SV-Code _) = refl

    -- (its domain, a tag or an `Int` word, a constant the renaming keeps)
    z-rvd : ∀ (ρ′ : ℕ → ℕ) (v : StoredValue FS) → FlatMachine.z-dom {FS} (rv ρ′ v) ≡ FlatMachine.z-dom {FS} v
    z-rvd ρ′ (SV-Lit Once.Type.fits-int _)   = refl
    z-rvd ρ′ (SV-Lit Once.Type.fits-float _) = refl
    z-rvd ρ′ (SV-Tag _)  = refl
    z-rvd ρ′ (SV-Ptr (AtStack _ _)) = refl
    z-rvd ρ′ (SV-Ptr (AtDynamic _)) = refl
    z-rvd ρ′ (SV-Code _) = refl

    ∧-l : ∀ {a b} → Data.Bool._∧_ a b ≡ true → a ≡ true
    ∧-l {true}  e = refl
    ∧-l {false} ()

    ∧-r : ∀ {a b} → Data.Bool._∧_ a b ≡ true → b ≡ true
    ∧-r {true}  e = e
    ∧-r {false} ()

    gate-of : ∀ (i : AbstractInstr) (fs′ : FlatState) b → FlatMachine.gate-ok {FS} i (floc fs′) (falloc fs′) ≡ b
            → LocState.faulted (floc (straight-at b i fs′)) ≡ false → FlatMachine.gate-ok {FS} i (floc fs′) (falloc fs′) ≡ true
    gate-of i fs′ true  e _ = e
    gate-of i fs′ false e ()

  step-z : ∀ {fs gs} (R : Rel C P Sz fs gs) → fetch P (fpc fs) ≡ just (instr-reg-op out-z)
         → LocState.faulted (floc (flat-exec-instr (instr-reg-op out-z) P fs)) ≡ false
         → Rel C P Sz (flat-exec-instr (instr-reg-op out-z) P fs) (flat-exec-instr (instr-reg-op out-z) E gs)
  step-z {fs} {gs} R f nf =
    let og  = gate-of (instr-reg-op out-z) fs (Data.Bool._∧_ (Registers.out-ok (LocState.regs (floc fs))) (FlatMachine.z-dom {FS} (Registers.output (LocState.regs (floc fs))))) refl nf
        oo  = ∧-l og
        oog = nz-both (trans (L.LRel.l-ok (r-loc R) Output) oo)
                (trans (cong (FlatMachine.z-dom {FS}) (L.LRel.l-regs (r-loc R) Output oo)) (trans (z-rvd (ρ R) (readReg (LocState.regs (floc fs)) Output)) (∧-r og)))
    in subst₂ (Rel C P Sz) (sym (FlatMachine.straight-pass {FS} (instr-reg-op out-z) fs og)) (sym (FlatMachine.straight-pass {FS} (instr-reg-op out-z) gs oog))
         (core-straight R _ _
           (subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op out-z (floc fs))
                           (record (floc gs) { regs = writeReg (LocState.regs (floc gs)) Output u }))
                  (sym (trans (cong sv-z (L.LRel.l-regs (r-loc R) Output oo)) (z-rv (ρ R) (readReg (LocState.regs (floc fs)) Output))))
                  (L.const-rel (ρ R) (Live (falloc fs)) (r-inj R) (sv-z (readReg (LocState.regs (floc fs)) Output)) (z-fix (ρ R) (readReg (LocState.regs (floc fs)) Output)) (r-loc R)))
           (λ q _ → refl) (next-pc R (instr-reg-op out-z) f refl))

  -- (plan 0.159) the ghost drop: the same drop on both sides keeps the relation
  step-dead : ∀ {fs gs} (R : Rel C P Sz fs gs) d → fetch P (fpc fs) ≡ just (instr-reg-op (r-dead d))
            → Rel C P Sz (flat-exec-instr (instr-reg-op (r-dead d)) P fs) (flat-exec-instr (instr-reg-op (r-dead d)) E gs)
  step-dead {fs} {gs} R d f =
    core-straight R _ _
      (record { l-regs = λ r t → trans (Once.CCC.Machine.DropScratch.drop-read d (LocState.regs (floc gs)) r)
                                   (trans (L.LRel.l-regs (r-loc R) r (Once.CCC.Machine.DropScratch.drop-ok-true d (LocState.regs (floc fs)) r t))
                                          (cong (rv (ρ R)) (sym (Once.CCC.Machine.DropScratch.drop-read d (LocState.regs (floc fs)) r))))
              ; l-stack = L.LRel.l-stack (r-loc R) ; l-heap = L.LRel.l-heap (r-loc R) ; l-live = L.LRel.l-live (r-loc R)
              ; l-halt = L.LRel.l-halt (r-loc R) ; l-fault = L.LRel.l-fault (r-loc R) ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R)
              ; l-ok = Once.CCC.Machine.DropScratch.drop-ok-cong d (LocState.regs (floc gs)) (LocState.regs (floc fs)) (L.LRel.l-ok (r-loc R)) })
      (λ q _ → refl) (next-pc R (instr-reg-op (r-dead d)) f refl)

  ------------------------------------------------------------------------
  -- ★ D635/D639: a register SigOp. Its operand words are the renamed ones (it passed its gate: each is
  -- there), a renamed word decodes alike, and its answer is a literal.
  ------------------------------------------------------------------------

  open FlatMachine {FS} using (straight-go; straight-pass; present; flat-step-straight; opnds-gated)

  private
    MapR : (ℕ → ℕ) → ∀ {X : Set} → Maybe (X × List (StoredValue FS)) → Maybe (X × List (StoredValue FS))
    MapR ρ′ = Data.Maybe.map (λ p → proj₁ p , map (rv ρ′) (proj₂ p))

    present-MapR : ∀ ρ′ {X : Set} (m : Maybe (X × List (StoredValue FS))) → present (MapR ρ′ m) ≡ present m
    present-MapR ρ′ (just _) = refl
    present-MapR ρ′ nothing  = refl

    present-map : ∀ {X Y : Set} (f : X → Y) (m : Maybe X) → present (Data.Maybe.map f m) ≡ present m
    present-map f (just _) = refl
    present-map f nothing  = refl

    -- D645: the expanded side's operands pass the frame gate as the primitive's (`gate-is`)
    -- (D769: through the operands' registers, written: their words are there)
    OpOk : LocState FS → List ROpnd → Set
    OpOk s₀ []               = ⊤
    OpOk s₀ (ro-reg r ∷ os)  = OpOk s₀ os
    OpOk s₀ (ro-at r k ∷ os) = reg-ok (LocState.regs s₀) r ≡ true × OpOk s₀ os
    OpOk s₀ (ro-lit n ∷ os)  = OpOk s₀ os

    gated-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) as → OpOk (floc fs) as → opnds-gated (falloc gs) (floc gs) as ≡ opnds-gated (falloc fs) (floc fs) as
    gated-rel R []               _ = refl
    gated-rel R (ro-reg r ∷ os)  ok = gated-rel R os ok
    gated-rel R (ro-lit n ∷ os)  ok = gated-rel R os ok
    gated-rel R (ro-at r k ∷ os) (okr , ok) =
      cong₂ Data.Bool._∧_ (trans (cong present (gate-is R r k okr)) (present-map (rloc (ρ R)) _)) (gated-rel R os ok)

    dec2-rv : ∀ ρ′ {A B : Type} (a : ⟦ A ⟧) (m : Maybe (⟦ B ⟧ × List (StoredValue FS)))
            → decPair2 {FS} {A} {B} a (MapR ρ′ m) ≡ MapR ρ′ (decPair2 {FS} {A} {B} a m)
    dec2-rv ρ′ a (just _) = refl
    dec2-rv ρ′ a nothing  = refl

    dec-rv : ∀ ρ′ {A} (b : Base ∅ₖ A) ws → decodeWs {FS} b (map (rv ρ′) ws) ≡ MapR ρ′ (decodeWs b ws)
    decp-rv : ∀ ρ′ {A B} (bl : Base ∅ₖ A) (br : Base ∅ₖ B) (m : Maybe (⟦ A ⟧ × List (StoredValue FS)))
            → decPair (decodeWs br) (MapR ρ′ m) ≡ MapR ρ′ (decPair (decodeWs br) m)
    dec-rv ρ′ (b-var _) ws = refl
    dec-rv ρ′ b-Unit    ws = refl
    dec-rv ρ′ b-Void    ws = refl
    dec-rv ρ′ b-Int     [] = refl
    dec-rv ρ′ b-Int     (SV-Lit fits-int _ ∷ ws)   = refl
    dec-rv ρ′ b-Int     (SV-Lit fits-float _ ∷ ws) = refl
    dec-rv ρ′ b-Int     (SV-Ptr _ ∷ ws)  = refl
    dec-rv ρ′ b-Int     (SV-Tag _ ∷ ws)  = refl
    dec-rv ρ′ b-Int     (SV-Code _ ∷ ws) = refl
    dec-rv ρ′ b-Float   [] = refl
    dec-rv ρ′ b-Float   (SV-Lit fits-float _ ∷ ws) = refl
    dec-rv ρ′ b-Float   (SV-Lit fits-int _ ∷ ws)   = refl
    dec-rv ρ′ b-Float   (SV-Ptr _ ∷ ws)  = refl
    dec-rv ρ′ b-Float   (SV-Tag _ ∷ ws)  = refl
    dec-rv ρ′ b-Float   (SV-Code _ ∷ ws) = refl
    dec-rv ρ′ (b-* bl br) ws = trans (cong (decPair (decodeWs br)) (dec-rv ρ′ bl ws)) (decp-rv ρ′ bl br (decodeWs bl ws))
    dec-rv ρ′ (b-+ _ _) ws = refl
    decp-rv ρ′ bl br (just (a , ws)) = trans (cong (decPair2 a) (dec-rv ρ′ br ws)) (dec2-rv ρ′ a (decodeWs br ws))
    decp-rv ρ′ bl br nothing         = refl

    -- the answer reads the decoded value alone
    rsv-rv : ∀ ρ′ {A B} (si : SigOpInfo A B) e mf (m : Maybe (⟦ A ⟧ × List (StoredValue FS)))
           → rSigopVal si e mf (MapR ρ′ m) ≡ rSigopVal si e mf m
    rsv-rv ρ′ si Pure      (just f) (just _) = refl
    rsv-rv ρ′ si Pure      (just f) nothing  = refl
    rsv-rv ρ′ si Pure      nothing  m        = rsv-n m
      where rsv-n : ∀ (m : Maybe (_ × List (StoredValue FS))) → rSigopVal si Pure nothing (MapR ρ′ m) ≡ rSigopVal si Pure nothing m
            rsv-n (just _) = refl
            rsv-n nothing  = refl
    rsv-rv ρ′ si (Emits _) mf m = refl
    rsv-rv ρ′ si (Halts _) mf m = refl
    rsv-rv ρ′ si Answers   mf m = refl

    -- …a literal, which the renaming keeps
    rsv-fix : ∀ ρ′ {A B} (si : SigOpInfo A B) e mf (m : Maybe (⟦ A ⟧ × List (StoredValue FS)))
            → rv ρ′ (rSigopVal si e mf m) ≡ rSigopVal si e mf m
    rsv-fix ρ′ si Pure      (just f) (just (a , _)) = res (semM (fs-ffi FS) si (fs-numerics FS) a)
      where res : ∀ r → rv ρ′ (rSigopRes {FS} f r) ≡ rSigopRes f r
            res (returns _) = refl
            res stopped     = refl
    rsv-fix ρ′ si Pure      (just f) nothing  = refl
    rsv-fix ρ′ si Pure      nothing  m        = rsv-n m
      where rsv-n : ∀ (m : Maybe (_ × List (StoredValue FS))) → rv ρ′ (rSigopVal si Pure nothing m) ≡ rSigopVal si Pure nothing m
            rsv-n (just _) = refl
            rsv-n nothing  = refl
    rsv-fix ρ′ si (Emits _) mf m = refl
    rsv-fix ρ′ si (Halts _) mf m = refl
    rsv-fix ρ′ si Answers   mf m = refl

    consW-just : ∀ {mw : Maybe (StoredValue FS)} {mws ws} → consW mw mws ≡ just ws
               → Σ (StoredValue FS) λ w → Σ (List (StoredValue FS)) λ ws′ → (mw ≡ just w) × (mws ≡ just ws′) × (ws ≡ w ∷ ws′)
    consW-just {just w} {just ws′} refl = w , ws′ , refl , refl , refl
    consW-just {just w} {nothing}  ()
    consW-just {nothing}           ()

    ifRd-t : ∀ {X : Set} b′ (m : Maybe X) {w} → ifRd b′ m ≡ just w → b′ ≡ true
    ifRd-t true  m _ = refl
    ifRd-t false m ()

    -- the operands' words there: their registers written
    ops-ok : ∀ (s₀ : LocState FS) as {ws} → opndWords s₀ as ≡ just ws → OpOk s₀ as
    ops-ok s₀ []               e = tt
    ops-ok s₀ (ro-reg r ∷ os)  e = ops-ok s₀ os (proj₁ (proj₂ (proj₂ (proj₂ (consW-just e)))))
    ops-ok s₀ (ro-lit n ∷ os)  e = ops-ok s₀ os (proj₁ (proj₂ (proj₂ (proj₂ (consW-just e)))))
    ops-ok s₀ (ro-at r k ∷ os) e =
      rd-ok s₀ r (ifRd-t (regRd s₀ r) _ (proj₁ (proj₂ (proj₂ (consW-just e))))) , ops-ok s₀ os (proj₁ (proj₂ (proj₂ (proj₂ (consW-just e)))))

  module _ {fs gs} (R : Rel C P Sz fs gs) where
    private
      LRr = r-loc R
      ρr  = ρ R

    -- an operand's word, the renamed one
    -- (D641: the register check, the same on both: the validity bits agree)
    rd-rel : ∀ r → regRd (floc gs) r ≡ regRd (floc fs) r
    rd-rel r = cong (Data.Bool._∧_ (regIn FS r)) (L.LRel.l-ok LRr r)

    ifRd-rel : ∀ b b′ (m m′ : Maybe (StoredValue FS)) {w} → b′ ≡ b → (b ≡ true → m ≡ just w → m′ ≡ just (rv ρr w))
             → ifRd b m ≡ just w → ifRd b′ m′ ≡ just (rv ρr w)
    ifRd-rel true  .true  m m′ refl k e = k refl e
    ifRd-rel false .false m m′ refl k ()

    word-rel : ∀ o {w} → opndWord (floc fs) o ≡ just w → opndWord (floc gs) o ≡ just (rv ρr w)
    word-rel (ro-lit n) refl = refl
    word-rel (ro-reg r)  e = ifRd-rel (regRd (floc fs) r) _ _ _ (rd-rel r) (λ t → λ { refl → cong just (L.LRel.l-regs LRr r (∧r (regIn FS r) _ t)) }) e
    word-rel (ro-at r k) {w} e =
      ifRd-rel (regRd (floc fs) r) _ _ _ (rd-rel r)
        (λ t e′ → trans (cong (atWord (floc gs) k) (L.LRel.l-regs LRr r (∧r (regIn FS r) _ t))) (at (readReg (LocState.regs (floc fs)) r) e′)) e
      where
        at : ∀ v → atWord (floc fs) k v ≡ just w → atWord (floc gs) k (rv ρr v) ≡ just (rv ρr w)
        at (SV-Ptr (AtStack f j)) e′ = trans (L.LRel.l-stack LRr f (k + j)) (cong (Data.Maybe.map (rv ρr)) e′)
        at (SV-Ptr (AtDynamic (heap-loc hr o))) e′ =
          L.LRel.l-heap LRr (heap-loc hr (k + o)) w (L.LRel.l-live LRr (heap-loc hr (k + o)) w e′) e′
        at (SV-Tag _)  ()
        at (SV-Lit _ _) ()
        at (SV-Code _) ()

    words-rel : ∀ os {ws} → opndWords (floc fs) os ≡ just ws → opndWords (floc gs) os ≡ just (map (rv ρr) ws)
    words-rel []       refl = refl
    words-rel (o ∷ os) e =
      let (w , ws′ , ew , ews , eq) = consW-just {opndWord (floc fs) o} {opndWords (floc fs) os} e
      in subst (λ z → opndWords (floc gs) (o ∷ os) ≡ just (map (rv ρr) z)) (sym eq)
               (cong₂ consW (word-rel o ew) (words-rel os ews))

  ------------------------------------------------------------------------
  -- Plan 0.159: a word pushed and popped, a word that is 0 or 1 as a tag, a call from the top frame
  ------------------------------------------------------------------------

  open FlatMachine {FS} using (do-push; do-push-at; do-pop; push-if; push-word; pop-at; pop-mem; enter-frame)

  push-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs) → ∀ v
           → Rel C P Sz (push-word v fs) (push-word (rv (ρ R) v) gs)
  push-rel {fs} {gs} R pc v =
    core-gen R
      (record { m-pc = sym pc ; m-ret = r-ret R ; m-link = r-link R
              ; m-frame = cong (λ c → FrameSemantics.shift-frame FS c 1) (r-frame R) ; m-saved = cong₂ _∷_ (cong₂ _,_ (r-frame R) (r-slots R)) (r-saved R)
              ; m-slots = refl ; m-nslot = r-next-slot R ; m-marks = cong (false ∷_) (r-marks R)
              ; m-nextP = refl ; m-freeP = λ _ → refl ; m-sizeP = λ _ → refl
              ; m-nextE = refl ; m-freeE = λ _ → refl ; m-sizeE = λ _ → refl })
      (subst (λ c → L.LRel (ρ R) (Live (falloc fs)) (r-inj R)
                      (MemOps.writeLocToStack {FS} (floc fs) (FrameSemantics.shift-frame FS (AllocState.current-frame (falloc fs)) 1) 0 v)
                      (MemOps.writeLocToStack {FS} (floc gs) (FrameSemantics.shift-frame FS c 1) 0 (rv (ρ R) v)))
             (sym (r-frame R))
             (L.lrel-stack-write (ρ R) (Live (falloc fs)) (r-inj R) _ 0 v (r-loc R)))
      (r-clo R) (λ q _ → refl)

  -- by the test and the word, which the two runs agree on where the primitive's goes on
  push-if-rel : ∀ {fs gs} (R : Rel C P Sz fs gs) → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs) → ∀ t w
              → Rel C P Sz (push-if t w fs) (push-if t (Data.Maybe.map (rv (ρ R)) w) gs)
  push-if-rel R pc (just true)  w        = core-straight R _ _ (r-loc R) (λ q _ → refl) pc
  push-if-rel R pc (just false) (just v) = push-rel R pc v
  push-if-rel R pc (just false) nothing  = fault-rel R
  push-if-rel R pc nothing      w        = fault-rel R

  step-push : ∀ {fs gs} (R : Rel C P Sz fs gs) r → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
            → LocState.faulted (floc (do-push r fs)) ≡ false → Rel C P Sz (do-push r fs) (do-push r gs)
  step-push {fs} {gs} R r pc nf = go (opndWord (floc fs) (ro-reg r)) refl nf
    where
      go : ∀ w → opndWord (floc fs) (ro-reg r) ≡ w → LocState.faulted (floc (push-if (just false) w fs)) ≡ false → Rel C P Sz (do-push r fs) (do-push r gs)
      go nothing  e ()
      go (just v) e _ = subst₂ (λ a b → Rel C P Sz (push-if (just false) a fs) (push-if (just false) b gs)) (sym e) (sym (word-rel R (ro-reg r) e))
                          (push-if-rel R pc (just false) (just v))

  step-pop : ∀ {fs gs} (R : Rel C P Sz fs gs) r → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs) → Rel C P Sz (do-pop r fs) (do-pop r gs)
  step-pop {fs} {gs} R r pc =
    subst (λ b → Rel C P Sz (do-pop r fs) (pop-at b r gs)) (sym gate-eq) (go (FlatMachine.pop-ok {FS} r (falloc fs)))
    where
      gate-eq : FlatMachine.pop-ok {FS} r (falloc gs) ≡ FlatMachine.pop-ok {FS} r (falloc fs)
      gate-eq = cong₂ (λ n p → regIn FS r Data.Bool.∧ (n Data.Nat.≡ᵇ 1) Data.Bool.∧ p) (r-slots R) (cong₂ (FlatMachine.by-push {FS}) (r-saved R) (r-marks R))
      word : LocState.stackMem (floc gs) (AllocState.current-frame (falloc gs)) 0
           ≡ Data.Maybe.map (rv (ρ R)) (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0)
      word = trans (cong (λ f → LocState.stackMem (floc gs) f 0) (r-frame R)) (L.LRel.l-stack (r-loc R) _ 0)
      mem : ∀ mv → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (pop-mem r mv (floc fs)) (pop-mem r (Data.Maybe.map (rv (ρ R)) mv) (floc gs))
      mem (just v) = L.lrel-reg (ρ R) (Live (falloc fs)) (r-inj R) r v (r-loc R)
      mem nothing  = L.lrel-fault (ρ R) (Live (falloc fs)) (r-inj R) (r-loc R)
      heap : ∀ mv q → LocState.heapMem (pop-mem r mv (floc gs)) q ≡ LocState.heapMem (floc gs) q
      heap (just v) q = refl
      heap nothing  q = refl
      go : ∀ b → Rel C P Sz (pop-at b r fs) (pop-at b r gs)
      go true  = core-gen R (leave-moves R (sym pc) (r-ret R))
                   (subst (λ m → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (pop-mem r (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0) (floc fs))
                                   (pop-mem r m (floc gs))) (sym word) (mem (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0)))
                   (r-clo R) (λ q _ → heap (LocState.stackMem (floc gs) (AllocState.current-frame (falloc gs)) 0) q)
      go false = fault-rel R

  step-call-top : ∀ {fs gs} (R : Rel C P Sz fs gs) fn → fetch P (fpc fs) ≡ just (instr-ctrl (c-call-top fn))
                → Rel C P Sz (flat-exec-instr (instr-ctrl (c-call-top fn)) P fs) (flat-exec-instr (instr-ctrl (c-call-top fn)) E gs)
  step-call-top {fs} {gs} R fn f =
    subst (λ m → Rel C P Sz (do-call-at (find-fn P fn) fs) (do-call-at m gs)) (sym (ft-exp C 0 P (Once.CCC.Label.e-fn fn) 0))
      (call-rel R (next-pc R (instr-ctrl (c-call-top fn)) f refl) (find-fn P fn))

  private
    -- a word that is 0 or 1 is an `Int`, which the renaming keeps; its tag too
    bit-rv : ∀ (ρ′ : ℕ → ℕ) (v : StoredValue FS) → FlatMachine.bit-dom {FS} v ≡ true → rv ρ′ v ≡ v
    bit-rv ρ′ (SV-Lit fits-int w)   e = refl
    bit-rv ρ′ (SV-Lit fits-float w) ()
    bit-rv ρ′ (SV-Tag _)  ()
    bit-rv ρ′ (SV-Ptr _)  ()
    bit-rv ρ′ (SV-Code _) ()

    nz-tag : ∀ (ρ′ : ℕ → ℕ) (v : StoredValue FS) → rv ρ′ (sv-nz v) ≡ sv-nz v
    nz-tag ρ′ (SV-Lit fits-int _)   = refl
    nz-tag ρ′ (SV-Lit fits-float _) = refl
    nz-tag ρ′ (SV-Tag _)  = refl
    nz-tag ρ′ (SV-Ptr _)  = refl
    nz-tag ρ′ (SV-Code _) = refl

  step-bit : ∀ {fs gs} (R : Rel C P Sz fs gs) d → fetch P (fpc fs) ≡ just (instr-reg-op (r-bit d))
           → LocState.faulted (floc (flat-exec-instr (instr-reg-op (r-bit d)) P fs)) ≡ false
           → Rel C P Sz (flat-exec-instr (instr-reg-op (r-bit d)) P fs) (flat-exec-instr (instr-reg-op (r-bit d)) E gs)
  step-bit {fs} {gs} R d f nf =
    subst₂ (Rel C P Sz) (sym (straight-pass (instr-reg-op (r-bit d)) fs og)) (sym (straight-pass (instr-reg-op (r-bit d)) gs og′))
      (core-straight R _ _
        (subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op (r-bit d) (floc fs))
                        (record (floc gs) { regs = writeReg (LocState.regs (floc gs)) d (sv-nz u) }))
               (sym same)
               (L.const-to (ρ R) (Live (falloc fs)) (r-inj R) d (sv-nz v) (nz-tag (ρ R) v) (r-loc R)))
        (λ q _ → refl) (next-pc R (instr-reg-op (r-bit d)) f refl))
    where
      v = readReg (LocState.regs (floc fs)) d
      og = gate-of (instr-reg-op (r-bit d)) fs _ refl nf
      same : readReg (LocState.regs (floc gs)) d ≡ v
      same = trans (L.LRel.l-regs (r-loc R) d (∧r (regIn FS d) _ (∧-l og))) (bit-rv (ρ R) v (∧-r og))
      og′ : FlatMachine.gate-ok {FS} (instr-reg-op (r-bit d)) (floc gs) (falloc gs) ≡ true
      og′ = trans (cong₂ Data.Bool._∧_ (rd-rel R d) (cong (FlatMachine.bit-dom {FS}) same)) og

  -- D629: a register's test, the tag branch's shape (the register's word the renamed one, its test the same)
  -- (plan 0.165 C1: or a comparison's, its words the renamed ones, `Int`s that the renaming keeps)
  module _ {fs gs} (R : Rel C P Sz fs gs) where
    private
      int-rv : ∀ (w : StoredValue FS) → intOf (rv (ρ R) w) ≡ intOf w
      int-rv (SV-Ptr _)           = refl
      int-rv (SV-Tag _)           = refl
      int-rv (SV-Lit fits-int _)   = refl
      int-rv (SV-Lit fits-float _) = refl
      int-rv (SV-Code _)          = refl

      -- a word read, renamed: the same `Int`
      int-rel : ∀ (m m′ : Maybe (StoredValue FS)) → (∀ {w} → m ≡ just w → m′ ≡ just (rv (ρ R) w))
              → ∀ {x} → Data.Maybe.maybe′ intOf nothing m ≡ just x → Data.Maybe.maybe′ intOf nothing m′ ≡ just x
      int-rel (just w) m′ k e = trans (cong (Data.Maybe.maybe′ intOf nothing) (k refl)) (trans (int-rv w) e)
      int-rel nothing  m′ k ()

      -- a comparison over two `Int`s read, as `cmpTest` takes them
      cmpI : CmpOp → Maybe ℕ → Maybe ℕ → Maybe Bool
      cmpI o ma mb = Data.Maybe.maybe′ (λ x → Data.Maybe.maybe′ (λ y → just (Data.Bool.not (cmp-word (TargetNum.int-bits (fs-numerics FS)) o x y))) nothing mb) nothing ma

      cmpI-rel : ∀ o ma ma′ mb mb′ {t} → (∀ {x} → ma ≡ just x → ma′ ≡ just x) → (∀ {y} → mb ≡ just y → mb′ ≡ just y)
               → cmpI o ma mb ≡ just t → cmpI o ma′ mb′ ≡ just t
      cmpI-rel o (just x) ma′ (just y) mb′ ka kb e = trans (cong₂ (cmpI o) (ka refl) (kb refl)) e
      cmpI-rel o (just x) ma′ nothing  mb′ ka kb ()
      cmpI-rel o nothing  ma′ mb       mb′ ka kb ()

      no-answer : ∀ z′ l′ → LocState.faulted (floc (do-branch-test (polar z′ nothing) l′ P fs)) ≡ false → Data.Empty.⊥
      no-answer true  l′ ()
      no-answer false l′ ()

      ifRd-split : ∀ {X : Set} b {m : Maybe X} {t} → ifRd b m ≡ just t → (b ≡ true) × (m ≡ just t)
      ifRd-split true  e = refl , e
      ifRd-split false ()

      -- the comparison answered: its operand was read
      cmpI-b : ∀ o ma mb {t} → cmpI o ma mb ≡ just t → Σ ℕ λ y → mb ≡ just y
      cmpI-b o (just x) (just y) e = y , refl
      cmpI-b o (just x) nothing  ()
      cmpI-b o nothing  mb       ()

      read-of : ∀ (B : Maybe (StoredValue FS)) → (Σ ℕ λ y → Data.Maybe.maybe′ intOf nothing B ≡ just y) → Σ (StoredValue FS) λ w → B ≡ just w
      read-of (just w) _ = w , refl
      read-of nothing  (_ , ())

      cmp-read : ∀ o (A B : Maybe (StoredValue FS)) {t} → cmpTest o A B ≡ just t → Σ (StoredValue FS) λ w → B ≡ just w
      cmp-read o A B e = read-of B (cmpI-b o (Data.Maybe.maybe′ intOf nothing A) (Data.Maybe.maybe′ intOf nothing B) e)

      tag-read : ∀ (m : Maybe (StoredValue FS)) {t} → tag-test m ≡ just t → Σ (StoredValue FS) λ w → m ≡ just w
      tag-read (just w) e = w , refl
      tag-read nothing  ()

      -- an operand read: its register's check passed (the gate's own premise, `gated-rel`)
      opok-of : ∀ x {w} → opndWord (floc fs) x ≡ just w → OpOk (floc fs) (x ∷ [])
      opok-of (ro-reg r)  e = tt
      opok-of (ro-lit n)  e = tt
      opok-of (ro-at r k) e = ∧r (regIn FS r) (reg-ok (LocState.regs (floc fs)) r) (proj₁ (ifRd-split (regRd (floc fs) r) e)) , tt

    -- ★ the test, the same on both sides where the primitive's has an answer
    test-rel : ∀ c {t} → reg-test (falloc fs) (floc fs) c ≡ just t → reg-test (falloc gs) (floc gs) c ≡ just t
    test-rel (cd-tag r) {t} e =
      trans (cong (λ x → ifRd x (tag-test (just (readReg (LocState.regs (floc gs)) r)))) (cong (Data.Bool._∧_ (regIn FS r)) (L.LRel.l-ok (r-loc R) r)))
            (trans (ifRd-cong (regIn FS r Data.Bool.∧ reg-ok (LocState.regs (floc fs)) r)
                      (λ t′ → trans (cong (λ v → tag-test (just v)) (L.LRel.l-regs (r-loc R) r (∧r (regIn FS r) _ t′)))
                                    (tag-rv (ρ R) (just (readReg (LocState.regs (floc fs)) r)))))
                   e)
    test-rel (cd-cmp o r x) e =
      let F = opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ [])
          S = ifRd-split (opnds-gated (falloc fs) (floc fs) (x ∷ []) Data.Bool.∧ F) e
          W = cmp-read o (ifRd (regRd (floc fs) r) (just (readReg (LocState.regs (floc fs)) r))) (opndWord (floc fs) x) (proj₂ S)
          T = cmpI-rel o _ _ _ _ (int-rel (opndWord (floc fs) (ro-reg r)) (opndWord (floc gs) (ro-reg r)) (word-rel R (ro-reg r)))
                                 (int-rel (opndWord (floc fs) x) (opndWord (floc gs) x) (word-rel R x)) (proj₂ S)
      in trans (cong (λ g → ifRd (g Data.Bool.∧ F) (cmpTest o (ifRd (regRd (floc gs) r) (just (readReg (LocState.regs (floc gs)) r))) (opndWord (floc gs) x)))
                     (gated-rel R (x ∷ []) (opok-of x (proj₂ W))))
               (trans (cong (λ q → ifRd q (cmpTest o (ifRd (regRd (floc gs) r) (just (readReg (LocState.regs (floc gs)) r))) (opndWord (floc gs) x))) (proj₁ S)) T)

    -- (decision B) a zero test: the compare with 0, without an operand gate (`zfTest`)
    test-rel (cd-zf r) e =
      cmpI-rel Once.Arith.CmpOp.c-eq _ _ _ _ (int-rel (opndWord (floc fs) (ro-reg r)) (opndWord (floc gs) (ro-reg r)) (word-rel R (ro-reg r)))
                            (int-rel (opndWord (floc fs) (ro-lit 0)) (opndWord (floc gs) (ro-lit 0)) (word-rel R (ro-lit 0))) e

    -- (plan 0.159 C3) a word in memory as a tag: read past the gate, the renamed one, its test the same
    test-rel (cd-mem r k) e =
      let x = ro-at r k
          S = ifRd-split (opnds-gated (falloc fs) (floc fs) (x ∷ [])) e
          W = tag-read (opndWord (floc fs) x) (proj₂ S)
      in trans (cong (λ g → ifRd g (tag-test (opndWord (floc gs) x))) (gated-rel R (x ∷ []) (opok-of x (proj₂ W))))
               (trans (cong (λ q → ifRd q (tag-test (opndWord (floc gs) x))) (proj₁ S))
                      (trans (cong tag-test (word-rel R x (proj₂ W)))
                             (trans (tag-rv (ρ R) (just (proj₁ W))) (trans (cong tag-test (sym (proj₂ W))) (proj₂ S)))))

    -- the branch taken alike
    branch-rel : ∀ c z l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z l))
               → ∀ b′ → Rel C P Sz (do-branch b′ l P fs) (do-branch b′ l E gs)
    branch-rel c z l pe f true  = subst (λ m → Rel C P Sz (do-jump (find-label P l) fs) (do-jump m gs)) (sym (fl-exp C 0 P l 0 pe)) (jump-rel R (find-label P l))
    branch-rel c z l pe f false = core-gen R (moves-next R _ _ (next-pc R (instr-ctrl (c-branch-reg c z l)) f refl) refl refl refl refl refl refl refl refl)
                                    (r-loc R) (r-clo R) (λ q _ → refl)

    polar-rel : ∀ c z l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z l))
              → ∀ z′ b → Rel C P Sz (do-branch-test (polar z′ (just b)) l P fs) (do-branch-test (polar z′ (just b)) l E gs)
    polar-rel c z l pe f true  b = branch-rel c z l pe f b
    polar-rel c z l pe f false b = branch-rel c z l pe f (Data.Bool.not b)

    test-step : ∀ c z l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z l))
              → ∀ mb → reg-test (falloc fs) (floc fs) c ≡ mb → LocState.faulted (floc (do-branch-test (polar z mb) l P fs)) ≡ false
              → Rel C P Sz (do-branch-test (polar z (reg-test (falloc fs) (floc fs) c)) l P fs) (do-branch-test (polar z (reg-test (falloc gs) (floc gs) c)) l E gs)
    test-step c z l pe f nothing  e nf′ = Data.Empty.⊥-elim (no-answer z l nf′)
    test-step c z l pe f (just b) e _ =
      subst (λ m → Rel C P Sz (do-branch-test (polar z m) l P fs) (do-branch-test (polar z (reg-test (falloc gs) (floc gs) c)) l E gs)) (sym e)
        (subst (λ m → Rel C P Sz (do-branch-test (polar z (just b)) l P fs) (do-branch-test (polar z m) l E gs)) (sym (test-rel c e)) (polar-rel c z l pe f z b))

  step-branch-reg : ∀ {fs gs} (R : Rel C P Sz fs gs) c z l → ImgL l → fetch P (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z l))
                  → LocState.faulted (floc (flat-exec-instr (instr-ctrl (c-branch-reg c z l)) P fs)) ≡ false
                  → Rel C P Sz (flat-exec-instr (instr-ctrl (c-branch-reg c z l)) P fs) (flat-exec-instr (instr-ctrl (c-branch-reg c z l)) E gs)
  step-branch-reg {fs} {gs} R c z l pe f nf = test-step R c z l pe f (reg-test (falloc fs) (floc fs) c) refl nf

  -- (the other tree walks W4) a word in memory pushed unless a null: its test a memory branch's (`test-rel`), the same
  -- on both sides, its word the renamed one
  step-push-at : ∀ {fs gs} (R : Rel C P Sz fs gs) r k → off C 0 P (suc (fpc fs)) ≡ suc (fpc gs)
               → LocState.faulted (floc (do-push-at r k fs)) ≡ false → Rel C P Sz (do-push-at r k fs) (do-push-at r k gs)
  step-push-at {fs} {gs} R r k pc nf =
    go (reg-test (falloc fs) (floc fs) (cd-mem r k)) refl (opndWord (floc fs) (ro-at r k)) refl nf
    where
      no-word : ∀ g {b} → ifRd g (tag-test nothing) ≡ just b → Data.Empty.⊥
      no-word true  ()
      no-word false ()
      go : ∀ t → reg-test (falloc fs) (floc fs) (cd-mem r k) ≡ t → ∀ w → opndWord (floc fs) (ro-at r k) ≡ w
         → LocState.faulted (floc (push-if t w fs)) ≡ false → Rel C P Sz (do-push-at r k fs) (do-push-at r k gs)
      go nothing  et w        ew ()
      go (just b) et nothing  ew _ =
        Data.Empty.⊥-elim (no-word (opnds-gated (falloc fs) (floc fs) (ro-at r k ∷ []))
                             (subst (λ w → ifRd (opnds-gated (falloc fs) (floc fs) (ro-at r k ∷ [])) (tag-test w) ≡ just b) ew et))
      go (just b) et (just v) ew _ =
        subst₂ (λ a c → Rel C P Sz (push-if a (opndWord (floc fs) (ro-at r k)) fs) (push-if c (opndWord (floc gs) (ro-at r k)) gs))
               (sym et) (sym (test-rel R (cd-mem r k) et))
          (subst₂ (λ a c → Rel C P Sz (push-if (just b) a fs) (push-if (just b) c gs)) (sym ew) (sym (word-rel R (ro-at r k) ew))
             (push-if-rel R pc (just b) (just v)))

  step-rsigop : ∀ {fs gs} (R : Rel C P Sz fs gs) {A B} (si : SigOpInfo A B) as d → fetch P (fpc fs) ≡ just (instr-reg-op (r-sigop si as d))
              → LocState.faulted (floc (flat-exec-instr (instr-reg-op (r-sigop si as d)) P fs)) ≡ false
              → Rel C P Sz (flat-exec-instr (instr-reg-op (r-sigop si as d)) P fs) (flat-exec-instr (instr-reg-op (r-sigop si as d)) E gs)
  step-rsigop {fs} {gs} R {A} {B} si as d f nf = go (opndWords (floc fs) as) refl
    where
      i = instr-reg-op (r-sigop si as d)
      b = SigOpInfo.baseA si
      vF : Maybe (List (StoredValue FS)) → StoredValue FS
      vF m = rSigopVal si (effect si) (fits-in-reg? B) (decodeM b m)
      t≢f : true ≡ false → Data.Empty.⊥
      t≢f ()
      -- (D645: the operands pass the frame gate; D644: the words decode; D641: the destination is a
      -- register the target has; D643: the body is inline)
      gate-true : ∀ x → LocState.faulted (floc (FlatMachine.straight-at {FS} x i fs)) ≡ false → x ≡ true
      gate-true true  _ = refl
      gate-true false e = Data.Empty.⊥-elim (t≢f e)
      ∧-tt : ∀ x y → (x Data.Bool.∧ y) ≡ true → (x ≡ true) × (y ≡ true)
      ∧-tt true  y e = refl , e
      ∧-tt false y ()
      allT = gate-true (opnds-gated (falloc fs) (floc fs) as Data.Bool.∧ (present (decodeM b (opndWords (floc fs) as)) Data.Bool.∧ (regIn FS d Data.Bool.∧ (FrameSemantics.fs-rsig FS si (Once.CCC.Machine.Flat.litsOf as) Data.Bool.∧ (FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as Data.Bool.∧ Once.CCC.Machine.Flat.rk-ok (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) as d))))) nf
      gT : opnds-gated (falloc fs) (floc fs) as ≡ true
      gT = proj₁ (∧-tt (opnds-gated (falloc fs) (floc fs) as) _ allT)
      rest : (present (decodeM b (opndWords (floc fs) as)) Data.Bool.∧ (regIn FS d Data.Bool.∧ (FrameSemantics.fs-rsig FS si (Once.CCC.Machine.Flat.litsOf as) Data.Bool.∧ (FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as Data.Bool.∧ Once.CCC.Machine.Flat.rk-ok (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) as d)))) ≡ true
      rest = proj₂ (∧-tt (opnds-gated (falloc fs) (floc fs) as) _ allT)
      xT : present (decodeM b (opndWords (floc fs) as)) ≡ true
      xT = proj₁ (∧-tt (present (decodeM b (opndWords (floc fs) as))) _ rest)
      dIn : (regIn FS d Data.Bool.∧ (FrameSemantics.fs-rsig FS si (Once.CCC.Machine.Flat.litsOf as) Data.Bool.∧ (FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as Data.Bool.∧ Once.CCC.Machine.Flat.rk-ok (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) as d))) ≡ true
      dIn = proj₂ (∧-tt (present (decodeM b (opndWords (floc fs) as))) _ rest)
      go : ∀ m → opndWords (floc fs) as ≡ m → Rel C P Sz (flat-step-straight i fs) (flat-step-straight i gs)
      go nothing  e = Data.Empty.⊥-elim (t≢f (trans (sym xT) (cong (λ z → present (decodeM b z)) e)))
      go (just ws) e =
        Relation.Binary.PropositionalEquality.subst₂ (Rel C P Sz)
          (sym (straight-pass i fs (cong₂ Data.Bool._∧_ gT (cong₂ Data.Bool._∧_ xT dIn))))
          (sym (straight-pass i gs (cong₂ Data.Bool._∧_ (trans (gated-rel R as (ops-ok (floc fs) as e)) gT) (cong₂ Data.Bool._∧_ xG dIn))))
          (core-straight R _ _ LR (λ q _ → refl) (next-pc R i f refl))
        where
          eG = words-rel R as e
          xG : present (decodeM b (opndWords (floc gs) as)) ≡ true
          xG = trans (cong (λ z → present (decodeM b z)) eG)
                 (trans (cong present (dec-rv (ρ R) b ws))
                   (trans (present-MapR (ρ R) (decodeWs b ws)) (trans (cong (λ z → present (decodeM b z)) (sym e)) xT)))
          -- the expanded side's answer: the primitive's, renamed
          vG : vF (just (map (rv (ρ R)) ws)) ≡ rv (ρ R) (vF (just ws))
          vG = trans (cong (rSigopVal si (effect si) (fits-in-reg? B)) (dec-rv (ρ R) b ws))
                     (trans (rsv-rv (ρ R) si (effect si) (fits-in-reg? B) (decodeWs b ws))
                            (sym (rsv-fix (ρ R) si (effect si) (fits-in-reg? B) (decodeWs b ws))))
          LR : L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op (r-sigop si as d) (floc fs)) (exec-reg-op (r-sigop si as d) (floc gs))
          LR = subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R) (exec-reg-op (r-sigop si as d) (floc fs))
                                (record (floc gs) { regs = writeReg (rkill (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) (LocState.regs (floc gs))) d u }))
                     (sym (trans (cong vF eG) vG))
                     (subst (λ u → L.LRel (ρ R) (Live (falloc fs)) (r-inj R)
                                     (record (floc fs) { regs = writeReg (rkill (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) (LocState.regs (floc fs))) d (vF u) })
                                     (record (floc gs) { regs = writeReg (rkill (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) (LocState.regs (floc gs))) d (rv (ρ R) (vF (just ws))) }))
                            (sym e) (L.lrel-reg (ρ R) (Live (falloc fs)) (r-inj R) d (vF (just ws)) (L.lrel-kill (ρ R) (Live (falloc fs)) (r-inj R) (FrameSemantics.fs-rkill FS si (Once.CCC.Machine.Flat.litsOf as)) (r-loc R))))

  ------------------------------------------------------------------------
  -- ★ A SigOp: its effects alike, its answer in a frame
  ------------------------------------------------------------------------

  open import Once.CCC.Codegen.AllocExpandSigop {FS} using (module Sig; module Heap)

  step-sigop : ∀ {fs gs} (R : Rel C P Sz fs gs) {A B} (si : SigOpInfo A B) → fetch P (fpc fs) ≡ just (instr-sigop si)
             → LocState.faulted (floc (flat-exec-instr (instr-sigop si) P fs)) ≡ false
             → Rel C P Sz (flat-exec-instr (instr-sigop si) P fs) (flat-exec-instr (instr-sigop si) E gs)
  step-sigop {fs} {gs} R si f nf =
    core-straight R _ _ (SE.step-rel)
      (λ q _ → cong (λ h → h q) (Heap.store-heap si (floc gs) (live-frames (falloc gs)) SE.ans-t))
      (next-pc R (instr-sigop si) f refl)
    where
      module SE = Sig.E (ρ R) (Live (falloc fs)) (r-inj R) (r-loc R) si (falloc fs) (falloc gs) (frames-eq R) nf
