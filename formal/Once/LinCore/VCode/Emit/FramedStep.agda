-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedStep — plan 0.159 step 4a (x86-32's tree walks): ★ A FUNCTION THAT PUSHES AND HAS A FRAME
-- (D809, `Emit.EmitAt.viaF`) STEPS AS THE SAME CODE WITH THE PUSHED WORDS PEELED OFF.
--
-- While words are pushed the current frame is a pushed one, so the function's slots are reached through the register
-- `rF`, which holds its own frame's slot 0. `onto A fs` is `fs` with the frames of `A`: a pushed state is `onto A fs` of
-- the state `fs` whose current frame is the function's. A slot's load, store and address through `rF` at `onto A fs` are
-- those at the slot itself at `fs`, put back onto `A` (`load-via`, `store-via`, `addr-via`), where `A` has the
-- function's frame live (`Under`); every other straight instruction of such a function steps alike at both (`NoFrame`,
-- `load-heap`, `store-heap`), so a stretch of them does (`runS-onto`). So what is proved of the code without the register (`Joint`) is read at the peeled state.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (FitsInReg)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)

module Once.LinCore.VCode.Emit.FramedStep (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_)
open import Data.Nat.Properties using (+-identityʳ)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf; rk-ok)
open FrameSemantics FS using (Frame)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; gate-ns)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open ExecFinal {FS} using (live-frames; in-window; stack-gate; frame-gate; exec-load-at-resolved; exec-store-at-resolved; exec-load-with-value; live-size)
open MemOps {FS} using (readLoc; writeLoc)
open AbstractExec {FS} using (reg-guard; reg-rd; reg-in; mv-rd; chainFree; chainStep; baseOk; sameBlock; heapRefOf; linkOf; freeBlock)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; straight-go; gate-ok; opnds-gated; present)
open FlatState using (floc; falloc; fpc)
open LocState using (regs)
open AllocState using (current-frame; frame-slots; saved-frames; marks)

-- the frames and marks of an allocator's state
record Frames : Set where
  constructor frames
  field
    cur   : Frame
    slots : ℕ
    saved : List (Frame × ℕ)
    how   : List Bool

-- a state with the frames `A` for its own
ontoA : Frames → AllocState {FS} → AllocState {FS}
ontoA A al = record al { current-frame = Frames.cur A ; frame-slots = Frames.slots A ; saved-frames = Frames.saved A ; marks = Frames.how A }

onto : Frames → FlatState → FlatState
onto A fs = record fs { falloc = ontoA A (falloc fs) }

-- the frame `f`, of `n` slots, is live in `A`
Under : Frames → Frame → ℕ → Set
Under A f n = ∀ j → (j <ᵇ n) ≡ true → in-window ((Frames.cur A , Frames.slots A) ∷ Frames.saved A) f j ≡ true

-- ★ what an instruction through `rF` reads: `rF` a register read holding the slot 0 of `fs`'s current frame, that frame
-- live in `A`
record Based (rF : AbstractReg) (A : Frames) (fs : FlatState) : Set where
  constructor based
  field
    word  : readReg (regs (floc fs)) rF ≡ SV-Ptr (AtStack (current-frame (falloc fs)) 0)
    rd    : reg-rd (floc fs) rF ≡ true
    under : Under A (current-frame (falloc fs)) (frame-slots (falloc fs))

module _ {rF : AbstractReg} {A : Frames} {fs : FlatState} (b : Based rF A fs) where
  open Based b
  private
    s  = floc fs
    al = falloc fs
    f  = current-frame al
    alA = ontoA A al

    -- the register's word resolves to the frame's slot 0
    at0 : ∀ j → (j <ᵇ frame-slots al) ≡ true → frame-gate alA j (sv-as-loc (readReg (regs s) rF)) ≡ just (AtStack f 0)
    at0 j lt = trans (cong (λ v → frame-gate alA j (sv-as-loc v)) word)
                 (cong (λ c → stack-gate c (AtStack f 0)) (trans (cong (in-window (live-frames alA) f) (+-identityʳ j)) (under j lt)))

    go : LocState FS → FlatState
    go l = record fs { floc = l ; falloc = alA ; fpc = suc (fpc fs) }

  -- ★ a slot's word loaded through the register
  load-via : ∀ j r → (j <ᵇ frame-slots al) ≡ true
           → flat-step-straight (instr-load (s-word (p-at rF j)) r) (onto A fs) ≡ onto A (flat-step-straight (instr-load (s-word (p-slot j)) r) fs)
  load-via j r lt =
    trans (cong go (cong₂ (λ c l → reg-guard (c ∧ reg-in r) s l) rd
                      (trans (cong (λ m → exec-load-at-resolved j r m s) (at0 j lt)) (cong (λ k → exec-load-with-value r (readLoc s (AtStack f k)) s) (+-identityʳ j)))))
      (cong (λ c → onto A (straight-at c (instr-load (s-word (p-slot j)) r) fs)) (sym lt))

  -- ★ a register's word stored into a slot through the register
  store-via : ∀ j r → (j <ᵇ frame-slots al) ≡ true
            → flat-step-straight (instr-store r (p-at rF j)) (onto A fs) ≡ onto A (flat-step-straight (instr-store r (p-slot j)) fs)
  store-via j r lt =
    trans (cong go (cong₂ (λ c l → reg-guard (reg-rd s r ∧ c) s l) rd
                      (trans (cong (λ m → exec-store-at-resolved (live-size alA) j m (readReg (regs s) r) s) (at0 j lt))
                             (cong (λ k → writeLoc s (AtStack f k) (readReg (regs s) r)) (+-identityʳ j)))))
      (cong (λ c → onto A (straight-at c (instr-store r (p-slot j)) fs)) (sym lt))

  -- ★ the slot 0's address moved out of the register (`viaF` of `s-addr-slot 0`), into an allocatable one
  addr-via : ∀ r → (0 <ᵇ frame-slots al) ≡ true → mv-rd s rF r ≡ reg-rd s rF → mv-reg (regs s) rF r ≡ writeReg (regs s) r (readReg (regs s) rF)
           → flat-step-straight (instr-load (s-reg rF) r) (onto A fs) ≡ onto A (flat-step-straight (instr-load (s-addr-slot 0) r) fs)
  addr-via r lt mr mv =
    trans (cong go (cong₂ (λ c g → reg-guard (c ∧ reg-in r) s (record s { regs = g })) (trans mr rd)
                      (trans mv (cong (writeReg (regs s) r) word))))
      (cong (λ c → onto A (straight-at c (instr-load (s-addr-slot 0) r) fs)) (sym lt))

-- ★ an instruction that neither names a slot nor reads which frames are live steps alike at either
private
  -- (whatever its gate says)
  any : ∀ i A fs → straight-go i (onto A fs) ≡ onto A (straight-go i fs) → ∀ b → straight-at b i (onto A fs) ≡ onto A (straight-at b i fs)
  any i A fs e true  = e
  any i A fs e false = refl

NoFrame : AbstractInstr → Set
NoFrame i = ∀ A fs → flat-step-straight i (onto A fs) ≡ onto A (flat-step-straight i fs)

nf-reg : ∀ r′ r → NoFrame (instr-load (s-reg r′) r)
nf-reg r′ r A fs = refl

nf-tag : ∀ n r → NoFrame (instr-load (s-tag n) r)
nf-tag n r A fs = refl

nf-const : ∀ {b} (p : FitsInReg b) v r → NoFrame (instr-load (s-const p v) r)
nf-const p v r A fs = refl

nf-code : ∀ ℓ r → NoFrame (instr-load (s-code ℓ) r)
nf-code ℓ r A fs = refl

nf-rec : ∀ k r → NoFrame (instr-load (s-word (p-rec k)) r)
nf-rec k r A fs = refl

nf-addr : ∀ r′ k r → NoFrame (instr-load (s-addr-at r′ k) r)
nf-addr r′ k r A fs = refl

nf-srec : ∀ r k → NoFrame (instr-store r (p-rec k))
nf-srec r k A fs = refl

nf-alloc : ∀ r n → NoFrame (instr-alloc-heap r n)
nf-alloc r n A fs = any (instr-alloc-heap r n) A fs refl (gate-ok (instr-alloc-heap r n) (floc fs) (falloc fs))

nf-link : ∀ r h → NoFrame (instr-list (l-link r h))
nf-link r h A fs = any (instr-list (l-link r h)) A fs refl (gate-ok (instr-list (l-link r h)) (floc fs) (falloc fs))

nf-next : ∀ r h → NoFrame (instr-list (l-next r h))
nf-next r h A fs = any (instr-list (l-next r h)) A fs refl (gate-ok (instr-list (l-next r h)) (floc fs) (falloc fs))

nf-bump : ∀ r n → NoFrame (instr-list (l-bump r n))
nf-bump r n A fs = any (instr-list (l-bump r n)) A fs refl (gate-ok (instr-list (l-bump r n)) (floc fs) (falloc fs))

-- ★ a word of a heap block, its pointer no stack address (`Stop.NS`: no name's word is one)
load-heap : ∀ A fs r′ j r → NS (readReg (regs (floc fs)) r′)
          → flat-step-straight (instr-load (s-word (p-at r′ j)) r) (onto A fs) ≡ onto A (flat-step-straight (instr-load (s-word (p-at r′ j)) r) fs)
load-heap A fs r′ j r n =
  cong (λ m → record fs { floc = reg-guard (reg-rd (floc fs) r′ ∧ reg-in r) (floc fs) (exec-load-at-resolved j r m (floc fs)) ; falloc = ontoA A (falloc fs) ; fpc = suc (fpc fs) })
       (trans (gate-ns n (ontoA A (falloc fs)) j) (sym (gate-ns n (falloc fs) j)))

store-heap : ∀ A fs r r′ j → NS (readReg (regs (floc fs)) r′)
           → flat-step-straight (instr-store r (p-at r′ j)) (onto A fs) ≡ onto A (flat-step-straight (instr-store r (p-at r′ j)) fs)
store-heap A fs r r′ j n =
  cong (λ m → record fs { floc = reg-guard (reg-rd (floc fs) r ∧ reg-rd (floc fs) r′) (floc fs)
                                   (exec-store-at-resolved (live-size (falloc fs)) j m (readReg (regs (floc fs)) r) (floc fs))
                        ; falloc = ontoA A (falloc fs) ; fpc = suc (fpc fs) })
       (trans (gate-ns n (ontoA A (falloc fs)) j) (sym (gate-ns n (falloc fs) j)))

-- ★ a chain of blocks freed (D633): the walk reads no frame
private
  Onto2 : Frames → LocState FS × AllocState {FS} → LocState FS × AllocState {FS}
  Onto2 A (s , al) = s , ontoA A al

  chain-onto : ∀ A n f v l s al → chainFree n f v l s (ontoA A al) ≡ Onto2 A (chainFree n f v l s al)
  cstep-onto : ∀ A n f v l g b mn s al → chainStep n f v l g b mn s (ontoA A al) ≡ Onto2 A (chainStep n f v l g b mn s al)
  chain-onto A n zero    v l s al = refl
  chain-onto A n (suc f) v l s al = cstep-onto A n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al
  cstep-onto A n f v l false b     mn        s al = refl
  cstep-onto A n f v l true  true  mn        s al = refl
  cstep-onto A n f v l true  false (just nx) s al = chain-onto A n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al))
  cstep-onto A n f v l true  false nothing   s al = refl

nf-chain : ∀ n f l → NoFrame (instr-free-chain n f l)
nf-chain n f l A fs = any (instr-free-chain n f l) A fs
  (cong (λ q → record fs { floc = proj₁ q ; falloc = proj₂ q ; fpc = suc (fpc fs) })
        (chain-onto A n (suc (AllocState.next-heap-ref (falloc fs))) (readReg (regs (floc fs)) f) (readReg (regs (floc fs)) l) (floc fs) (falloc fs)))
  (gate-ok (instr-free-chain n f l) (floc fs) (falloc fs))

nf-bumpt : ∀ r n → NoFrame (instr-list (l-bumpt r n))
nf-bumpt r n A fs = any (instr-list (l-bumpt r n)) A fs refl (gate-ok (instr-list (l-bumpt r n)) (floc fs) (falloc fs))

nf-z : NoFrame (instr-reg-op out-z)
nf-z A fs = any (instr-reg-op out-z) A fs refl (gate-ok (instr-reg-op out-z) (floc fs) (falloc fs))

nf-bit : ∀ d → NoFrame (instr-reg-op (r-bit d))
nf-bit d A fs = any (instr-reg-op (r-bit d)) A fs refl (gate-ok (instr-reg-op (r-bit d)) (floc fs) (falloc fs))

nf-fits : NoFrame (instr-list l-fits)
nf-fits A fs = refl

nf-room : ∀ n → NoFrame (instr-list (l-room n))
nf-room n A fs = refl

-- ★ a sigop on registers, the words it reads in memory behind no stack address
OpNS : LocState FS → List ROpnd → Set
OpNS l []               = ⊤
OpNS l (ro-reg r ∷ os)  = OpNS l os
OpNS l (ro-at r j ∷ os) = NS (readReg (regs l) r) × OpNS l os
OpNS l (ro-lit n ∷ os)  = OpNS l os

private
  gated-onto : ∀ A al l os → OpNS l os → opnds-gated (ontoA A al) l os ≡ opnds-gated al l os
  gated-onto A al l []               n       = refl
  gated-onto A al l (ro-reg r ∷ os)  n       = gated-onto A al l os n
  gated-onto A al l (ro-at r j ∷ os) (n , m) =
    cong₂ (λ g b → present g ∧ b) (trans (gate-ns n (ontoA A al) j) (sym (gate-ns n al j))) (gated-onto A al l os m)
  gated-onto A al l (ro-lit n ∷ os)  m       = gated-onto A al l os m

sigop-onto : ∀ A fs {X Y} (si : SigOpInfo X Y) as d → OpNS (floc fs) as
           → flat-step-straight (instr-reg-op (r-sigop si as d)) (onto A fs) ≡ onto A (flat-step-straight (instr-reg-op (r-sigop si as d)) fs)
sigop-onto A fs si as d n =
  trans (cong (λ g → straight-at (g ∧ present (decodeM (SigOpInfo.baseA si) (opndWords (floc fs) as)) ∧ regIn FS d
                                  ∧ (FrameSemantics.fs-rsig FS si (litsOf as)
                                     ∧ (ropnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as
                                        ∧ rk-ok (FrameSemantics.fs-rkill FS si (litsOf as)) as d)))
                                 (instr-reg-op (r-sigop si as d)) (onto A fs)) (gated-onto A (falloc fs) (floc fs) as n))
        (any (instr-reg-op (r-sigop si as d)) A fs refl (gate-ok (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs)))

-- ★★ A STRETCH: code `t′` run with the pushed frames on is `t` run without them, the frames put back, where each of its
-- instructions is (asked only where the run gets to it, the state there `t`'s own)
Alike : Frames → AbstractTrace → AbstractTrace → FlatState → Set
Alike A []      []        fs = ⊤
Alike A (i ∷ t) (i′ ∷ t′) fs =
  LocState.halted (floc fs) ≡ false
  → (flat-step-straight i′ (onto A fs) ≡ onto A (flat-step-straight i fs)) × Alike A t t′ (flat-step-straight i fs)
Alike A []      (_ ∷ _)   fs = ⊥
Alike A (_ ∷ _) []        fs = ⊥

runS-onto : ∀ A t t′ fs → Alike A t t′ fs → runS t′ (onto A fs) ≡ onto A (runS t fs)
runS-onto A []      []        fs a = refl
runS-onto A []      (_ ∷ _)   fs ()
runS-onto A (_ ∷ _) []        fs ()
runS-onto A (i ∷ t) (i′ ∷ t′) fs a = by (LocState.halted (floc fs)) refl
  where
    by : ∀ h → LocState.halted (floc fs) ≡ h
       → (if h then onto A fs else runS t′ (flat-step-straight i′ (onto A fs))) ≡ onto A (if h then fs else runS t (flat-step-straight i fs))
    by true  e = refl
    by false e = trans (cong (runS t′) (proj₁ (a e))) (runS-onto A t t′ (flat-step-straight i fs) (proj₂ (a e)))
