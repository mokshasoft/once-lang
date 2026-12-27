-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Frames (was `EmitFrames`, T4b) — plan 0.159 R4 (g) (D569): ★ A STRAIGHT FLAT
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

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Once.CCC.Machine.ListOpKeeps
import Data.Nat.Properties as NP
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Empty using (⊥)
import Once.LinCore.VCode.Compile.Bounds
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Spec.Type as Ty
import Data.Nat

module Once.LinCore.VCode.Emit.Frames {FS : FrameSemantics} where

open FrameSemantics FS using (Frame; _≟F_)
open MemOps {FS} using (writeLoc; readLoc)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; exec-load-via-resolved; exec-addr-at-resolved;
                          exec-addr-in-block; exec-store-at-resolved; exec-store-in-block; exec-store-via-resolved;
                          frame-gate; stack-gate; rec-at; in-block?; in-window; live-frames; live-size; heap-gate)
open AbstractExec {FS} using (exec-abstract; load-src; store-place; reg-guard; sigop-store-at; writeTyped; writeZeros; zero-word; tsize; sigop-answer; store-ok?; load-ok?; chainFree; chainStep; baseOk; sameBlock; heapRefOf; linkOf; freeBlock; chain-alloc)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-ok)
open FlatState using (floc; falloc; fpc)
open LocState using (stackMem; regs)
open AllocState using (current-frame)
open import Once.LinCore.Moves {FS} using (store-frame; store-other)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)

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

-- a heap write keeps the stack
heap-stack : ∀ s hl v → stackMem (writeLoc s (AtDynamic hl) v) ≡ stackMem s
heap-stack s hl (SV-Ptr (AtStack _ _))   = refl
heap-stack s hl (SV-Ptr (AtDynamic _))   = refl
heap-stack s hl (SV-Tag _)               = refl
heap-stack s hl (SV-Lit _ _)             = refl
heap-stack s hl (SV-Code _)              = refl

private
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
sigop-other : ∀ f (B : Ty.Type) mb ml ma s → (mb ≡ true → InF f ml) → Other f s (sigop-store-at {B = B} mb ml ma s)
sigop-other f B false ml         ma       s p = other-refl f s
sigop-other f B true  (just loc) (just v) s p = typed-other f B v loc s (p refl)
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
Ok (instr-sigop {B = B} si)       s f = in-memory? B ≡ true → InF f (sv-as-loc (readReg (regs s) Output))
Ok instr-save-closure-reg         s f = ⊤
Ok (instr-alloc-heap ar _)           s f = ⊤
Ok (instr-reg-op _)               s f = ⊤
Ok (instr-ctrl _)                 s f = ⊤
Ok (instr-free-heap _)            s f = ⊤
Ok (instr-free-chain _ _ _)           s f = ⊤
Ok (instr-room _)                 s f = ⊤
Ok (instr-list _)                 s f = ⊤

private
  guard-other : ∀ f b s x → Other f s x → Other f s (reg-guard b s x)
  guard-other f true  s x p = p
  guard-other f false s x p = other-refl f s

  -- a load keeps the whole stack
  Same : LocState FS → LocState FS → Set
  Same s x = stackMem x ≡ stackMem s

  with-value : ∀ r mv s → Same s (exec-load-with-value r mv s)
  with-value r (just v) s = refl
  with-value r nothing  s = refl

  at-resolved : ∀ k r ml s → Same s (exec-load-at-resolved k r ml s)
  at-resolved k r (just loc) s = with-value r (readLoc s (offsetLoc loc k)) s
  at-resolved k r nothing    s = refl

  via-resolved : ∀ r ml s → Same s (exec-load-via-resolved r ml s)
  via-resolved r (just loc) s = with-value r (readLoc s loc) s
  via-resolved r nothing    s = refl

  -- D769: a record word's load, its bit cleared or set
  rec-value : ∀ r mv d s → Same s (ExecFinal.rec-load-value r mv d s)
  rec-value r (just v) d     s = refl
  rec-value r nothing  true  s = refl
  rec-value r nothing  false s = refl

  rec-loaded : ∀ r k ml s → Same s (ExecFinal.rec-load r k ml s)
  rec-loaded r k (just loc) s = rec-value r (readLoc s loc) (LocState.rdead s k) s
  rec-loaded r k nothing    s = refl

  addr-block : ∀ r b loc s → Same s (exec-addr-in-block r b loc s)
  addr-block r true  loc s = refl
  addr-block r false loc s = refl

  addr-resolved : ∀ r bs k ml s → Same s (exec-addr-at-resolved r bs k ml s)
  addr-resolved r bs k (just loc) s = addr-block r (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s
  addr-resolved r bs k nothing    s = refl

  load-same : ∀ src r s al → Same s (load-src src r s al)
  load-same (s-reg r′)           r s al = refl
  load-same (s-word (p-slot k))  r s al = with-value r (readLoc s (AtStack (current-frame al) k)) s
  load-same (s-word (p-at r′ k)) r s al = at-resolved k r (frame-gate al k (sv-as-loc (readReg (regs s) r′))) s
  load-same (s-word (p-rec k))   r s al = rec-loaded r k (rec-at (AllocState.next-heap-ref al) k) s
  load-same (s-addr-slot k)      r s al = refl
  load-same (s-addr-at r′ k)     r s al = addr-resolved r (AllocState.block-size al) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s
  load-same (s-tag n)            r s al = refl
  load-same (s-const p v)        r s al = refl
  load-same (s-code ℓ)           r s al = refl

  load-other : ∀ f src r s al → Other f s (load-src src r s al)
  load-other f src r s al = by-eq f s (load-src src r s al) (load-same src r s al)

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

  -- D769: a record store, the word or (an unwritten register) none; the stack kept either way
  rec-st : ∀ f k ml b v s → InF f ml → Other f s (ExecFinal.rec-store k ml b v s)
  rec-st f k ml                    true  v s p = via-store f ml v s p
  rec-st f k (just (AtDynamic hl)) false v s p = other-refl f s
  rec-st f k (just (AtStack _ _))  false v s p = other-refl f s
  rec-st f k nothing               false v s p = other-refl f s

  rec-inf : ∀ f n k → InF f (rec-at n k)
  rec-inf f zero    k = tt
  rec-inf f (suc n) k = tt

  place-other : ∀ r p s al → Ok (instr-store r p) s (current-frame al) → Other (current-frame al) s (store-place r p s al)
  place-other r (p-slot k)  s al o = write-other (current-frame al) s (AtStack (current-frame al) k) (readReg (regs s) r) refl
  place-other r (p-at r′ k) s al o = store-at-other (current-frame al) (live-size al) k (frame-gate al k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s (gate-inf (current-frame al) al k (sv-as-loc (readReg (regs s) r′)) o)
  place-other r (p-rec k)   s al o = rec-st (current-frame al) k (rec-at (AllocState.next-heap-ref al) k) (reg-ok (regs s) r) (readReg (regs s) r) s (rec-inf (current-frame al) (AllocState.next-heap-ref al) k)

  -- the chain free writes the heap alone
  chain-stack : ∀ n f v l s al → Same s (proj₁ (chainFree n f v l s al))
  step-stack  : ∀ n f v l g b mn s al → Same s (proj₁ (chainStep n f v l g b mn s al))
  chain-stack n zero    v l s al = refl
  chain-stack n (suc f) v l s al = step-stack n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al
  step-stack n f v l false b     mn        s al = refl
  step-stack n f v l true  true  mn        s al = refl
  step-stack n f v l true  false (just nx) s al = chain-stack n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al))
  step-stack n f v l true  false nothing   s al = refl

-- ★ an instruction keeps the other frames, its pointer into the current frame or off the stack
exec-other : ∀ i s al → Ok i s (current-frame al) → Other (current-frame al) s (proj₁ (exec-abstract i s al))
exec-other (instr-load src r)       s al o = guard-other _ (load-ok? src r s) s (load-src src r s al) (load-other _ src r s al)
exec-other (instr-store r p)        s al o = guard-other _ (store-ok? r p s) s (store-place r p s al) (place-other r p s al o)
exec-other instr-call-closure       s al o = other-refl _ s
exec-other (instr-sigop {B = B} si) s al o = sigop-other _ B (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s) s o
exec-other instr-save-closure-reg   s al o = other-refl _ s
exec-other (instr-alloc-heap ar n)     s al o = other-refl _ s
exec-other (instr-reg-op op)        s al o = other-refl _ s
exec-other (instr-ctrl c)           s al o = other-refl _ s
exec-other (instr-free-heap n)      s al o = other-refl _ s
exec-other (instr-free-chain n cf cl)     s al o = by-eq _ s (proj₁ (exec-abstract (instr-free-chain n cf cl) s al)) (chain-stack n (suc (AllocState.next-heap-ref al)) (readReg (regs s) cf) (readReg (regs s) cl) s al)
exec-other (instr-room k)           s al o = other-refl _ s
exec-other (instr-list k)           s al o = by-eq _ s (proj₁ (exec-abstract (instr-list k) s al)) (Once.CCC.Machine.ListOpKeeps.list-keeps stackMem (λ _ _ → refl) (λ _ _ _ → refl) (λ _ → refl) k s al)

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

-- an instruction keeping the current frame (`VCode.Emit.Joint.Keeps.k-cur`)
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

----------------------------------------------------------------------
-- ★ (D570) the current frame's slot `b` kept as well — a callee's saved
-- buffer address (`store-at-slot B` at its entry, `restore-input B` at its
-- return): no straight instruction of a body writes it
----------------------------------------------------------------------

-- `b` outside the `n` cells from `a`
Out : ℕ → ℕ → ℕ → Set
Out b a n = a + n ≤ b ⊎ b < a

-- a write of `n` cells at a location: in frame `f`, away from slot `b`
Away : Frame → ℕ → ℕ → Maybe (ValueLocation FS) → Set
Away f b n (just (AtStack g a)) = f ≡ g → Out b a n
Away f b n (just (AtDynamic _)) = ⊤
Away f b n nothing              = ⊤

SlotKept : Frame → ℕ → LocState FS → LocState FS → Set
SlotKept f b s s′ = stackMem s′ f b ≡ stackMem s f b

private
  out-ne : ∀ b a → Out b a 1 → ¬ a ≡ b
  out-ne b a (inj₁ le) refl = NP.<-irrefl refl (subst (_≤ a) (NP.+-comm a 1) le)
  out-ne b a (inj₂ lt) refl = NP.<-irrefl refl lt

  -- a narrower region inside
  out-in : ∀ b a n a′ n′ → a ≤ a′ → a′ + n′ ≤ a + n → Out b a n → Out b a′ n′
  out-in b a n a′ n′ le₁ le₂ (inj₁ p) = inj₁ (NP.≤-trans le₂ p)
  out-in b a n a′ n′ le₁ le₂ (inj₂ p) = inj₂ (NP.<-≤-trans p le₁)

slot-write : ∀ f b s loc v → Away f b 1 (just loc) → SlotKept f b s (writeLoc s loc v)
slot-write f b s (AtStack g a) v p = dec (f ≟F g)
  where
    dec : Dec (f ≡ g) → stackMem (writeLoc s (AtStack g a) v) f b ≡ stackMem s f b
    dec (yes refl) = store-other s g a v b (out-ne b a (p refl))
    dec (no ne)    = store-frame s g a v f b (λ e → ne (sym e))
slot-write f b s (AtDynamic hl) v p = cong (λ m → m f b) (heap-stack s hl v)

-- a sub-region's
away-sub : ∀ f b loc n i m → i + m ≤ n → Away f b n (just loc) → Away f b m (just (offsetLoc loc i))
away-sub f b (AtStack g a)  n i m le p e = out-in b a n (i + a) m (NP.m≤n+m a i) le′ (p e)
  where
    le′ : i + a + m ≤ a + n
    le′ = NP.≤-trans (NP.≤-reflexive (trans (cong (_+ m) (NP.+-comm i a)) (NP.+-assoc a i m))) (NP.+-monoʳ-≤ a le)
away-sub f b (AtDynamic hl) n i m le p = tt

away-pre : ∀ f b loc n m → m ≤ n → Away f b n (just loc) → Away f b m (just loc)
away-pre f b (AtStack g a)  n m le p e = out-in b a n a m NP.≤-refl (NP.+-monoʳ-≤ a le) (p e)
away-pre f b (AtDynamic hl) n m le p = tt

away-suc : ∀ f b loc n m → suc m ≤ n → Away f b n (just loc) → Away f b m (just (sucLoc loc))
away-suc f b (AtStack g a)  n m le p = away-sub f b (AtStack g a) n 1 m le p
away-suc f b (AtDynamic hl) n m le p = tt

pad : ∀ x M → x ≤ M → suc x + (M Data.Nat.∸ x) ≤ suc M
pad x M le = NP.≤-reflexive (cong suc (NP.m+[n∸m]≡n le))

zeros-slot : ∀ f b n loc s → Away f b n (just loc) → SlotKept f b s (writeZeros n loc s)
zeros-slot f b zero    loc s p = refl
zeros-slot f b (suc n) loc s p =
  trans (zeros-slot f b n (sucLoc loc) (writeLoc s loc zero-word) (away-suc f b loc (suc n) n NP.≤-refl p))
        (slot-write f b s loc zero-word (away-pre f b loc (suc n) 1 (s≤s z≤n) p))

typed-slot : ∀ f b (A : Ty.Type) v loc s → Away f b (tsize A) (just loc) → SlotKept f b s (writeTyped A v loc s)
typed-slot f b (Ty.var ())   v       loc s p
typed-slot f b Ty.Unit       v       loc s p = refl
typed-slot f b Ty.Void       v       loc s p = refl
typed-slot f b Ty.Int        v       loc s p = slot-write f b s loc _ p
typed-slot f b Ty.Float      v       loc s p = slot-write f b s loc _ p
typed-slot f b (A Ty.* B)    (x , y) loc s p =
  trans (typed-slot f b B y (offsetLoc loc (tsize A)) (writeTyped A x loc s) (away-sub f b loc (tsize A + tsize B) (tsize A) (tsize B) NP.≤-refl p))
        (typed-slot f b A x loc s (away-pre f b loc (tsize A + tsize B) (tsize A) (NP.m≤m+n (tsize A) (tsize B)) p))
typed-slot f b (A Ty.+ B)    (inj₁ x) loc s p =
  trans (zeros-slot f b ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize A) (offsetLoc loc (suc (tsize A)))
                    (writeTyped A x (sucLoc loc) (writeLoc s loc (SV-Tag 0)))
                    (away-sub f b loc (tsize (A Ty.+ B)) (suc (tsize A)) ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize A) (pad (tsize A) (tsize A Data.Nat.⊔ tsize B) (NP.m≤m⊔n (tsize A) (tsize B))) p))
    (trans (typed-slot f b A x (sucLoc loc) (writeLoc s loc (SV-Tag 0)) (away-suc f b loc _ (tsize A) (s≤s (NP.m≤m⊔n (tsize A) (tsize B))) p))
           (slot-write f b s loc (SV-Tag 0) (away-pre f b loc _ 1 (s≤s z≤n) p)))
typed-slot f b (A Ty.+ B)    (inj₂ y) loc s p =
  trans (zeros-slot f b ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize B) (offsetLoc loc (suc (tsize B)))
                    (writeTyped B y (sucLoc loc) (writeLoc s loc (SV-Tag 1)))
                    (away-sub f b loc (tsize (A Ty.+ B)) (suc (tsize B)) ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize B) (pad (tsize B) (tsize A Data.Nat.⊔ tsize B) (NP.m≤n⊔m (tsize A) (tsize B))) p))
    (trans (typed-slot f b B y (sucLoc loc) (writeLoc s loc (SV-Tag 1)) (away-suc f b loc _ (tsize B) (s≤s (NP.m≤n⊔m (tsize A) (tsize B))) p))
           (slot-write f b s loc (SV-Tag 1) (away-pre f b loc _ 1 (s≤s z≤n) p)))
typed-slot f b (A Ty.⇒[ k ] B) v     loc s p = refl
typed-slot f b (Ty.μ F)      v       loc s p = refl
typed-slot f b (Ty.ν F n)    v       loc s p = refl

sigop-slot : ∀ f b (B : Ty.Type) mb ml ma s → (mb ≡ true → ∀ loc → ml ≡ just loc → Away f b (tsize B) (just loc))
           → SlotKept f b s (sigop-store-at {B = B} mb ml ma s)
sigop-slot f b B false ml         ma       s p = refl
sigop-slot f b B true  (just loc) (just v) s p = typed-slot f b B v loc s (p refl loc refl)
sigop-slot f b B true  (just loc) nothing  s p = refl
sigop-slot f b B true  nothing    ma       s p = refl

-- what an instruction needs, where it runs, to keep slot `b` of the frame `f`
OkB : AbstractInstr → LocState FS → Frame → ℕ → Set
OkB (instr-load _ _)               s f b = ⊤
OkB (instr-store r (p-slot k))     s f b = ¬ k ≡ b
OkB (instr-store r (p-at r′ j))    s f b = ∀ loc → sv-as-loc (readReg (regs s) r′) ≡ just loc → Away f b 1 (just (offsetLoc loc j))
OkB (instr-store r (p-rec _))      s f b = ⊤
OkB instr-call-closure             s f b = ⊤
OkB (instr-sigop {B = B} si)       s f b = in-memory? B ≡ true → ∀ loc → sv-as-loc (readReg (regs s) Output) ≡ just loc → Away f b (tsize B) (just loc)
OkB instr-save-closure-reg         s f b = ⊤
OkB (instr-alloc-heap ar _)           s f b = ⊤
OkB (instr-reg-op _)               s f b = ⊤
OkB (instr-ctrl _)                 s f b = ⊤
OkB (instr-free-heap _)            s f b = ⊤
OkB (instr-free-chain _ _ _)           s f b = ⊤
OkB (instr-room _)                 s f b = ⊤
OkB (instr-list _)                 s f b = ⊤

private
  guard-slot : ∀ f b c s x → SlotKept f b s x → SlotKept f b s (reg-guard c s x)
  guard-slot f b true  s x p = p
  guard-slot f b false s x p = refl

  gate-just : ∀ al j ml loc → frame-gate al j ml ≡ just loc → ml ≡ just loc
  gate-just al j (just (AtStack g a))  loc e = st (in-window (live-frames al) g (j + a)) e
    where
      st : ∀ c → stack-gate c (AtStack g a) ≡ just loc → just (AtStack g a) ≡ just loc
      st true  e′ = e′
      st false ()
  gate-just al j (just (AtDynamic hl)) loc e = e
  gate-just al j nothing               loc ()

  block-slot : ∀ f b c loc v s → Away f b 1 (just loc) → SlotKept f b s (exec-store-in-block c loc v s)
  block-slot f b true  loc v s p = slot-write f b s loc v p
  block-slot f b false loc v s p = refl

  at-slot : ∀ f b bs j ml v s → (∀ loc → ml ≡ just loc → Away f b 1 (just (offsetLoc loc j)))
          → SlotKept f b s (exec-store-at-resolved bs j ml v s)
  at-slot f b bs j (just loc) v s p = block-slot f b (in-block? bs (offsetLoc loc j)) (offsetLoc loc j) v s (p loc refl)
  at-slot f b bs j nothing    v s p = refl

  rec-slot : ∀ f b n j v s → SlotKept f b s (exec-store-via-resolved (rec-at n j) v s)
  rec-slot f b zero    j v s = refl
  rec-slot f b (suc n) j v s = cong (λ m → m f b) (heap-stack s _ v)

  -- D769: a record store, its bit `ok` (unset: the word forgotten, on the heap)
  rec-slot-ok : ∀ f b n j ok v s → SlotKept f b s (ExecFinal.rec-store j (rec-at n j) ok v s)
  rec-slot-ok f b n       j true  v s = rec-slot f b n j v s
  rec-slot-ok f b zero    j false v s = refl
  rec-slot-ok f b (suc n) j false v s = refl

  store-slot : ∀ b r p s al → OkB (instr-store r p) s (current-frame al) b → SlotKept (current-frame al) b s (store-place r p s al)
  store-slot b r (p-slot k)  s al o = store-other s (current-frame al) k (readReg (regs s) r) b o
  store-slot b r (p-at r′ j) s al o =
    at-slot (current-frame al) b (live-size al) j (frame-gate al j (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s
            (λ loc e → o loc (gate-just al j (sv-as-loc (readReg (regs s) r′)) loc e))
  store-slot b r (p-rec j)   s al o = rec-slot-ok (current-frame al) b (AllocState.next-heap-ref al) j (reg-ok (regs s) r) (readReg (regs s) r) s

-- ★ an instruction keeps slot `b` of the current frame
exec-slot : ∀ b i s al → OkB i s (current-frame al) b → SlotKept (current-frame al) b s (proj₁ (exec-abstract i s al))
exec-slot b (instr-load src r)       s al o = guard-slot _ b (load-ok? src r s) s (load-src src r s al) (cong (λ m → m (current-frame al) b) (load-same src r s al))
exec-slot b (instr-store r p)        s al o = guard-slot _ b (store-ok? r p s) s (store-place r p s al) (store-slot b r p s al o)
exec-slot b instr-call-closure       s al o = refl
exec-slot b (instr-sigop {B = B} si) s al o = sigop-slot _ b B (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s) s o
exec-slot b instr-save-closure-reg   s al o = refl
exec-slot b (instr-alloc-heap ar n)     s al o = refl
exec-slot b (instr-reg-op op)        s al o = refl
exec-slot b (instr-ctrl c)           s al o = refl
exec-slot b (instr-free-heap n)      s al o = refl
exec-slot b (instr-free-chain n cf cl)     s al o = cong (λ m → m (current-frame al) b) (chain-stack n (suc (AllocState.next-heap-ref al)) (readReg (regs s) cf) (readReg (regs s) cl) s al)
exec-slot b (instr-room k)           s al o = refl
exec-slot b (instr-list k)           s al o = cong (λ m → m (current-frame al) b) (Once.CCC.Machine.ListOpKeeps.list-keeps stackMem (λ _ _ → refl) (λ _ _ _ → refl) (λ _ → refl) k s al)

step-slot : ∀ b i fs → OkB i (floc fs) (current-frame (falloc fs)) b
          → SlotKept (current-frame (falloc fs)) b (floc fs) (floc (flat-step-straight i fs))
step-slot b i fs o = go (gate-ok i (floc fs) (falloc fs))
  where
    go : ∀ c → SlotKept (current-frame (falloc fs)) b (floc fs) (floc (straight-at c i fs))
    go true  = exec-slot b i (floc fs) (falloc fs) o
    go false = refl

OkBRun : ℕ → AbstractTrace → FlatState → Set
OkBRun b []      fs = ⊤
OkBRun b (i ∷ t) fs = OkB i (floc fs) (current-frame (falloc fs)) b × OkBRun b t (flat-step-straight i fs)

runS-slot : ∀ b t fs → All KeepsCur t → OkBRun b t fs → SlotKept (current-frame (falloc fs)) b (floc fs) (floc (runS t fs))
runS-slot b []      fs []       o        = refl
runS-slot b (i ∷ t) fs (K ∷ Ks) (o , os) = go (LocState.halted (floc fs))
  where
    fs₁ = flat-step-straight i fs
    go : ∀ c → SlotKept (current-frame (falloc fs)) b (floc fs) (floc (if c then fs else runS t fs₁))
    go true  = refl
    go false = trans (subst (λ f → stackMem (floc (runS t fs₁)) f b ≡ stackMem (floc fs₁) f b) (K fs) (runS-slot b t fs₁ Ks os))
                     (step-slot b i fs o)

-- ★ a form needing no fact of the state to keep slot `b`
FreeB : ℕ → AbstractInstr → Set
FreeB b i = ∀ s f → OkB i s f b

freeB-run : ∀ b t → All (FreeB b) t → ∀ fs → OkBRun b t fs
freeB-run b []      []       fs = tt
freeB-run b (i ∷ t) (F ∷ Fs) fs = F (floc fs) _ , freeB-run b t Fs _

----------------------------------------------------------------------
-- ★ (D570) the saved frames, their marks and the return stack: no straight step moves them
----------------------------------------------------------------------

exec-saved : ∀ i s al → savedOf (proj₂ (exec-abstract i s al)) ≡ savedOf al
exec-saved (instr-load src r)     s al = refl
exec-saved (instr-store r p)      s al = refl
exec-saved instr-call-closure     s al = refl
exec-saved (instr-sigop si)       s al = refl
exec-saved instr-save-closure-reg s al = refl
exec-saved (instr-alloc-heap ar n)   s al = refl
exec-saved (instr-reg-op op)      s al = refl
exec-saved (instr-ctrl c)         s al = refl
exec-saved (instr-free-heap n)    s al = refl
exec-saved (instr-free-chain n cf cl)   s al = cong savedOf (proj₂ (chain-alloc n (suc (AllocState.next-heap-ref al)) (readReg (regs s) cf) (readReg (regs s) cl) s al))
exec-saved (instr-room k)         s al = refl
exec-saved (instr-list k)      s al = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ savedOf (λ _ _ _ → refl) k s al

step-saved : ∀ i fs → savedOf (falloc (flat-step-straight i fs)) ≡ savedOf (falloc fs)
step-saved i fs = go (gate-ok i (floc fs) (falloc fs))
  where
    go : ∀ c → savedOf (falloc (straight-at c i fs)) ≡ savedOf (falloc fs)
    go true  = exec-saved i (floc fs) (falloc fs)
    go false = refl

step-fret : ∀ i fs → FlatState.fret (flat-step-straight i fs) ≡ FlatState.fret fs
step-fret i fs = go (gate-ok i (floc fs) (falloc fs))
  where
    go : ∀ c → FlatState.fret (straight-at c i fs) ≡ FlatState.fret fs
    go true  = refl
    go false = refl

runS-saved : ∀ t fs → savedOf (falloc (runS t fs)) ≡ savedOf (falloc fs)
runS-saved []      fs = refl
runS-saved (i ∷ t) fs = go (LocState.halted (floc fs))
  where
    go : ∀ c → savedOf (falloc (if c then fs else runS t (flat-step-straight i fs))) ≡ savedOf (falloc fs)
    go true  = refl
    go false = trans (runS-saved t (flat-step-straight i fs)) (step-saved i fs)

runS-fret : ∀ t fs → FlatState.fret (runS t fs) ≡ FlatState.fret fs
runS-fret []      fs = refl
runS-fret (i ∷ t) fs = go (LocState.halted (floc fs))
  where
    go : ∀ c → FlatState.fret (if c then fs else runS t (flat-step-straight i fs)) ≡ FlatState.fret fs
    go true  = refl
    go false = trans (runS-fret t (flat-step-straight i fs)) (step-fret i fs)

----------------------------------------------------------------------
-- ★ (plan 0.159 arm 2) a bare function's straight code keeps every stack cell: frameless (no slot, no sigop), and
-- storing through no pointer (a `p-at` store is the vst's, kept by NS where it runs)
----------------------------------------------------------------------

NoPtrStore : AbstractInstr → Set
NoPtrStore (instr-load _ _)            = ⊤
NoPtrStore (instr-store r (p-slot _))  = ⊤
NoPtrStore (instr-store r (p-at r′ j)) = ⊥
NoPtrStore (instr-store r (p-rec _))   = ⊤
NoPtrStore instr-call-closure          = ⊤
NoPtrStore (instr-sigop si)            = ⊤
NoPtrStore instr-save-closure-reg      = ⊤
NoPtrStore (instr-alloc-heap ar _)     = ⊤
NoPtrStore (instr-reg-op _)            = ⊤
NoPtrStore (instr-ctrl _)              = ⊤
NoPtrStore (instr-free-heap _)         = ⊤
NoPtrStore (instr-free-chain _ _ _)    = ⊤
NoPtrStore (instr-room _)              = ⊤
NoPtrStore (instr-list _)              = ⊤

fl-freeB : ∀ b i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true → NoPtrStore i → FreeB b i
fl-freeB b (instr-load _ _)            fl np s f = tt
fl-freeB b (instr-store r (p-slot k))  () np s f
fl-freeB b (instr-store r (p-at r′ j)) fl () s f
fl-freeB b (instr-store r (p-rec _))   fl np s f = tt
fl-freeB b instr-call-closure          fl np s f = tt
fl-freeB b (instr-sigop si)            () np s f
fl-freeB b instr-save-closure-reg      fl np s f = tt
fl-freeB b (instr-alloc-heap ar _)     fl np s f = tt
fl-freeB b (instr-reg-op _)            fl np s f = tt
fl-freeB b (instr-ctrl _)              fl np s f = tt
fl-freeB b (instr-free-heap _)         fl np s f = tt
fl-freeB b (instr-free-chain _ _ _)    fl np s f = tt
fl-freeB b (instr-room _)              fl np s f = tt
fl-freeB b (instr-list _)              fl np s f = tt

-- a straight run keeping its frame's slot `b` and the other frames keeps slot `b` of every frame
stack-kept-run : ∀ b t fs → All KeepsCur t → OkRun t fs → OkBRun b t fs
               → ∀ g → stackMem (floc (runS t fs)) g b ≡ stackMem (floc fs) g b
stack-kept-run b t fs K o ob g = go (current-frame (falloc fs) ≟F g)
  where
    go : Dec (current-frame (falloc fs) ≡ g) → stackMem (floc (runS t fs)) g b ≡ stackMem (floc fs) g b
    go (yes refl) = runS-slot b t fs K ob
    go (no ne)    = runS-other t fs K o g b ne

fl-free : ∀ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true → NoPtrStore i → Free i
fl-free (instr-load _ _)            fl np s f = tt
fl-free (instr-store r (p-slot k))  () np s f
fl-free (instr-store r (p-at r′ j)) fl () s f
fl-free (instr-store r (p-rec _))   fl np s f = tt
fl-free instr-call-closure          fl np s f = tt
fl-free (instr-sigop si)            () np s f
fl-free instr-save-closure-reg      fl np s f = tt
fl-free (instr-alloc-heap ar _)     fl np s f = tt
fl-free (instr-reg-op _)            fl np s f = tt
fl-free (instr-ctrl _)              fl np s f = tt
fl-free (instr-free-heap _)         fl np s f = tt
fl-free (instr-free-chain _ _ _)    fl np s f = tt
fl-free (instr-room _)              fl np s f = tt
fl-free (instr-list _)              fl np s f = tt

-- one instruction's execution, kept where it is `Ok` and `OkB` at slot `b`: slot `b` of every frame
exec-stack : ∀ b i s al → Ok i s (current-frame al) → OkB i s (current-frame al) b
           → ∀ g → stackMem (proj₁ (exec-abstract i s al)) g b ≡ stackMem s g b
exec-stack b i s al o ob g = go (current-frame al ≟F g)
  where
    go : Dec (current-frame al ≡ g) → stackMem (proj₁ (exec-abstract i s al)) g b ≡ stackMem s g b
    go (yes refl) = exec-slot b i s al ob
    go (no ne)    = exec-other i s al o g b ne
