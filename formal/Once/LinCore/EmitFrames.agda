-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitFrames — plan 0.159 R4 (g) (D569): ★ A STRAIGHT FLAT
-- STEP WRITES THE STACK ONLY IN ITS FRAME — the base of the suspended
-- callers' relation (D568 (2)).
--
-- `Other f s s′`: every stack cell of every frame but `f` is kept. A straight
-- instruction writes the stack at a slot of the current frame, at the pointer
-- a register holds (`p-at`), or, a sigop, where `Output` points — so it keeps
-- the other frames when that pointer is into the current frame or off the
-- stack (`Ok`, a fact of the state where the instruction runs; `⊤` for every
-- form that stores through no pointer). A stretch keeps them when each of its
-- instructions does where it runs (`OkRun`, `runS-other`); a stretch of
-- pointer-free forms always does (`Free`, `free-run`).
--
-- The pointer facts are what the NS extension point (D551) owns: today a
-- name's word is no stack pointer, so a name's pointer is off the stack;
-- stack-allocated aggregates later make it a pointer into the current frame,
-- which `Ok` already admits.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Spec.Type as Ty
import Data.Nat

module Once.LinCore.EmitFrames {FS : FrameSemantics} where

open FrameSemantics FS using (Frame)
open MemOps {FS} using (writeLoc; readLoc)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; exec-load-via-resolved; exec-addr-at-resolved;
                          exec-addr-in-block; exec-store-at-resolved; exec-store-in-block; exec-store-via-resolved;
                          frame-gate; stack-gate; rec-at; in-block?; in-window; live-frames; live-size; heap-gate)
open AbstractExec {FS} using (exec-abstract; load-src; store-place; reg-guard; sigop-store-at; writeTyped; writeZeros; zero-word; tsize; sigop-answer; store-ok?; load-ok?)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-ok)
open FlatState using (floc; falloc; fpc)
open LocState using (stackMem; regs)
open AllocState using (current-frame)
open import Once.LinCore.Moves {FS} using (store-frame)
open import Once.LinCore.EmitFlat {FS} using (runS)

----------------------------------------------------------------------
-- ★ the other frames kept
----------------------------------------------------------------------

Other : Frame → LocState FS → LocState FS → Set
Other f s s′ = ∀ g j → ¬ f ≡ g → stackMem s′ g j ≡ stackMem s g j

other-refl : ∀ f s → Other f s s
other-refl f s g j ne = refl

other-trans : ∀ f s₀ s₁ s₂ → Other f s₁ s₂ → Other f s₀ s₁ → Other f s₀ s₂
other-trans f s₀ s₁ s₂ p q g j ne = trans (p g j ne) (q g j ne)

-- a location in frame `f` or off the stack
InF : Frame → Maybe (ValueLocation FS) → Set
InF f (just (AtStack g _))  = f ≡ g
InF f (just (AtDynamic _))  = ⊤
InF f nothing               = ⊤

private
  -- a heap write keeps the stack
  heap-stack : ∀ s hl v → stackMem (writeLoc s (AtDynamic hl) v) ≡ stackMem s
  heap-stack s hl (SV-Ptr (AtStack _ _))   = refl
  heap-stack s hl (SV-Ptr (AtDynamic _))   = refl
  heap-stack s hl (SV-Tag _)               = refl
  heap-stack s hl (SV-Lit _ _)             = refl
  heap-stack s hl (SV-Code _)              = refl

  by-eq : ∀ f s s′ → stackMem s′ ≡ stackMem s → Other f s s′
  by-eq f s s′ e g j ne = cong (λ m → m g j) e

-- ★ a write at a location of `f` or the heap
write-other : ∀ f s loc v → InF f (just loc) → Other f s (writeLoc s loc v)
write-other f s (AtStack g k)  v p g′ j ne = store-frame s g k v g′ j (λ e → ne (trans p e))
write-other f s (AtDynamic hl) v p         = by-eq f s (writeLoc s (AtDynamic hl) v) (heap-stack s hl v)

inf-off : ∀ f loc n → InF f (just loc) → InF f (just (offsetLoc loc n))
inf-off f (AtStack g k)  n p = p
inf-off f (AtDynamic hl) n p = tt

inf-suc : ∀ f loc → InF f (just loc) → InF f (just (sucLoc loc))
inf-suc f (AtStack g k)  p = p
inf-suc f (AtDynamic hl) p = tt

zeros-other : ∀ f n loc s → InF f (just loc) → Other f s (writeZeros n loc s)
zeros-other f zero    loc s p = other-refl f s
zeros-other f (suc n) loc s p =
  other-trans f s (writeLoc s loc zero-word) (writeZeros n (sucLoc loc) (writeLoc s loc zero-word)) (zeros-other f n (sucLoc loc) (writeLoc s loc zero-word) (inf-suc f loc p)) (write-other f s loc zero-word p)

-- ★ a value written in place, at a location of `f` or the heap
typed-other : ∀ f (A : Ty.Type) v loc s → InF f (just loc) → Other f s (writeTyped A v loc s)
typed-other f (Ty.var ())   v       loc s p
typed-other f Ty.Unit       v       loc s p = other-refl f s
typed-other f Ty.Void       v       loc s p = other-refl f s
typed-other f Ty.Int        v       loc s p = write-other f s loc _ p
typed-other f Ty.Float      v       loc s p = write-other f s loc _ p
typed-other f (A Ty.* B)    (a , b) loc s p =
  other-trans f s (writeTyped A a loc s) (writeTyped B b (offsetLoc loc (tsize A)) (writeTyped A a loc s)) (typed-other f B b (offsetLoc loc (tsize A)) (writeTyped A a loc s) (inf-off f loc (tsize A) p))
                  (typed-other f A a loc s p)
typed-other f (A Ty.+ B)    (inj₁ a) loc s p =
  other-trans f s (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0))) (writeZeros ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize A) (offsetLoc loc (suc (tsize A))) (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0)))) (zeros-other f ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize A) (offsetLoc loc (suc (tsize A)))
                     (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0))) (inf-off f loc (suc (tsize A)) p))
    (other-trans f s (writeLoc s loc (SV-Tag 0)) (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0))) (typed-other f A a (sucLoc loc) (writeLoc s loc (SV-Tag 0)) (inf-suc f loc p)) (write-other f s loc (SV-Tag 0) p))
typed-other f (A Ty.+ B)    (inj₂ b) loc s p =
  other-trans f s (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1))) (writeZeros ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize B) (offsetLoc loc (suc (tsize B))) (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1)))) (zeros-other f ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize B) (offsetLoc loc (suc (tsize B)))
                     (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1))) (inf-off f loc (suc (tsize B)) p))
    (other-trans f s (writeLoc s loc (SV-Tag 1)) (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1))) (typed-other f B b (sucLoc loc) (writeLoc s loc (SV-Tag 1)) (inf-suc f loc p)) (write-other f s loc (SV-Tag 1) p))
typed-other f (A Ty.⇒[ k ] B) v     loc s p = other-refl f s
typed-other f (Ty.μ F)      v       loc s p = other-refl f s
typed-other f (Ty.ν F n)    v       loc s p = other-refl f s

-- the sigop's store
sigop-other : ∀ f (B : Ty.Type) mb ml ma s → InF f ml → Other f s (sigop-store-at {B = B} mb ml ma s)
sigop-other f B false ml         ma       s p = other-refl f s
sigop-other f B true  (just loc) (just v) s p = typed-other f B v loc s p
sigop-other f B true  (just loc) nothing  s p = other-refl f s
sigop-other f B true  nothing    ma       s p = other-refl f s

----------------------------------------------------------------------
-- ★ the instruction forms
----------------------------------------------------------------------

-- what an instruction needs, where it runs, to keep the other frames: its pointer into `f` or off the stack
Ok : AbstractInstr → LocState FS → Frame → Set
Ok (instr-load _ _)               s f = ⊤
Ok (instr-store r (p-slot _))     s f = ⊤
Ok (instr-store r (p-at r′ _))    s f = InF f (sv-as-loc (readReg (regs s) r′))
Ok (instr-store r (p-rec _))      s f = ⊤
Ok instr-call-closure             s f = ⊤
Ok (instr-sigop si)               s f = InF f (sv-as-loc (readReg (regs s) Output))
Ok instr-save-closure-reg         s f = ⊤
Ok (instr-alloc-heap _)           s f = ⊤
Ok (instr-reg-op _)               s f = ⊤
Ok (instr-ctrl _)                 s f = ⊤
Ok (instr-free-heap _)            s f = ⊤
Ok (instr-room _)                 s f = ⊤

private
  guard-other : ∀ f b s x → Other f s x → Other f s (reg-guard b s x)
  guard-other f true  s x p = p
  guard-other f false s x p = other-refl f s

  with-value : ∀ f r mv s → Other f s (exec-load-with-value r mv s)
  with-value f r (just v) s = other-refl f s
  with-value f r nothing  s = other-refl f s

  at-resolved : ∀ f k r ml s → Other f s (exec-load-at-resolved k r ml s)
  at-resolved f k r (just loc) s = with-value f r (readLoc s (offsetLoc loc k)) s
  at-resolved f k r nothing    s = other-refl f s

  via-resolved : ∀ f r ml s → Other f s (exec-load-via-resolved r ml s)
  via-resolved f r (just loc) s = with-value f r (readLoc s loc) s
  via-resolved f r nothing    s = other-refl f s

  addr-block : ∀ f r b loc s → Other f s (exec-addr-in-block r b loc s)
  addr-block f r true  loc s = other-refl f s
  addr-block f r false loc s = other-refl f s

  addr-resolved : ∀ f r bs k ml s → Other f s (exec-addr-at-resolved r bs k ml s)
  addr-resolved f r bs k (just loc) s = addr-block f r (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s
  addr-resolved f r bs k nothing    s = other-refl f s

  load-other : ∀ f src r s al → Other f s (load-src src r s al)
  load-other f (s-reg r′)           r s al = other-refl f s
  load-other f (s-word (p-slot k))  r s al = with-value f r (readLoc s (AtStack (current-frame al) k)) s
  load-other f (s-word (p-at r′ k)) r s al = at-resolved f k r (frame-gate al k (sv-as-loc (readReg (regs s) r′))) s
  load-other f (s-word (p-rec k))   r s al = via-resolved f r (rec-at (AllocState.next-heap-ref al) k) s
  load-other f (s-addr-slot k)      r s al = other-refl f s
  load-other f (s-addr-at r′ k)     r s al = addr-resolved f r (AllocState.block-size al) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s
  load-other f (s-tag n)            r s al = other-refl f s
  load-other f (s-const p v)        r s al = other-refl f s
  load-other f (s-code ℓ)           r s al = other-refl f s

  in-block-other : ∀ f b loc v s → InF f (just loc) → Other f s (exec-store-in-block b loc v s)
  in-block-other f true  loc v s p = write-other f s loc v p
  in-block-other f false loc v s p = other-refl f s

  store-at-other : ∀ f bs k ml v s → InF f ml → Other f s (exec-store-at-resolved bs k ml v s)
  store-at-other f bs k (just loc) v s p = in-block-other f (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s (inf-off f loc k p)
  store-at-other f bs k nothing    v s p = other-refl f s

  gate-inf : ∀ f al k ml → InF f ml → InF f (frame-gate al k ml)
  gate-inf f al k (just (AtStack g j))  p = st (in-window (live-frames al) g (k + j))
    where
      st : ∀ b → InF f (stack-gate b (AtStack g j))
      st true  = p
      st false = tt
  gate-inf f al k (just (AtDynamic hl)) p = tt
  gate-inf f al k nothing               p = tt

  via-store : ∀ f ml v s → InF f ml → Other f s (exec-store-via-resolved ml v s)
  via-store f (just loc) v s p = write-other f s loc v p
  via-store f nothing    v s p = other-refl f s

  rec-inf : ∀ f n k → InF f (rec-at n k)
  rec-inf f zero    k = tt
  rec-inf f (suc n) k = tt

  store-other : ∀ r p s al → Ok (instr-store r p) s (current-frame al) → Other (current-frame al) s (store-place r p s al)
  store-other r (p-slot k)  s al o = write-other (current-frame al) s (AtStack (current-frame al) k) (readReg (regs s) r) refl
  store-other r (p-at r′ k) s al o = store-at-other (current-frame al) (live-size al) k (frame-gate al k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s (gate-inf (current-frame al) al k (sv-as-loc (readReg (regs s) r′)) o)
  store-other r (p-rec k)   s al o = via-store (current-frame al) (rec-at (AllocState.next-heap-ref al) k) (readReg (regs s) r) s (rec-inf (current-frame al) (AllocState.next-heap-ref al) k)

-- ★ an instruction keeps the other frames, its pointer into the current frame or off the stack
exec-other : ∀ i s al → Ok i s (current-frame al) → Other (current-frame al) s (proj₁ (exec-abstract i s al))
exec-other (instr-load src r)       s al o = guard-other _ (load-ok? src r s) s (load-src src r s al) (load-other _ src r s al)
exec-other (instr-store r p)        s al o = guard-other _ (store-ok? r p s) s (store-place r p s al) (store-other r p s al o)
exec-other instr-call-closure       s al o = other-refl _ s
exec-other (instr-sigop {B = B} si) s al o = sigop-other _ B (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s) s o
exec-other instr-save-closure-reg   s al o = other-refl _ s
exec-other (instr-alloc-heap n)     s al o = other-refl _ s
exec-other (instr-reg-op op)        s al o = other-refl _ s
exec-other (instr-ctrl c)           s al o = other-refl _ s
exec-other (instr-free-heap n)      s al o = other-refl _ s
exec-other (instr-room k)           s al o = other-refl _ s

-- …a flat straight step, on its fault as well
step-other : ∀ i fs → Ok i (floc fs) (current-frame (falloc fs)) → Other (current-frame (falloc fs)) (floc fs) (floc (flat-step-straight i fs))
step-other i fs o = go (gate-ok i (floc fs) (falloc fs))
  where
    go : ∀ b → Other (current-frame (falloc fs)) (floc fs) (floc (straight-at b i fs))
    go true  = exec-other i (floc fs) (falloc fs) o
    go false = other-refl _ (floc fs)

----------------------------------------------------------------------
-- ★ a stretch
----------------------------------------------------------------------

-- each instruction's pointer fact where it runs
OkRun : AbstractTrace → FlatState → Set
OkRun []      fs = ⊤
OkRun (i ∷ t) fs = Ok i (floc fs) (current-frame (falloc fs)) × OkRun t (flat-step-straight i fs)

-- an instruction keeping the current frame (`EmitJoint.Keeps.k-cur`)
KeepsCur : AbstractInstr → Set
KeepsCur i = ∀ fs → current-frame (falloc (flat-step-straight i fs)) ≡ current-frame (falloc fs)

runS-other : ∀ t fs → All KeepsCur t → OkRun t fs → Other (current-frame (falloc fs)) (floc fs) (floc (runS t fs))
runS-other []      fs []       o        = other-refl _ (floc fs)
runS-other (i ∷ t) fs (K ∷ Ks) (o , os) = go (LocState.halted (floc fs))
  where
    fs₁ = flat-step-straight i fs
    go : ∀ b → Other (current-frame (falloc fs)) (floc fs) (floc (if b then fs else runS t fs₁))
    go true  = other-refl _ (floc fs)
    go false g j ne = trans (runS-other t fs₁ Ks os g j (λ e → ne (trans (sym (K fs)) e))) (step-other i fs o g j ne)

-- ★ a form storing through no pointer keeps them wherever it runs
Free : AbstractInstr → Set
Free i = ∀ s f → Ok i s f

free-run : ∀ t → All Free t → ∀ fs → OkRun t fs
free-run []      []       fs = tt
free-run (i ∷ t) (F ∷ Fs) fs = F (floc fs) _ , free-run t Fs _
