{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Plan 0.159 R4 (g) (D567): a branch on a tag word, in the joint.
--
-- `VEmit.codeC`'s `brt t l₀ a₀ l₁ a₁`: the tag word's address into
-- `Input1` (a register's word through the buffer's first slot, a slot's in
-- place: `pre t`, then `mov-to-input`), the flat machine's
-- `c-branch-tag-zero` to the branch's own label, then each arm a jump
-- (`EmitJump.jump-tail`). The VCode machine tests the name's word
-- (`tag-test`): a zero tag the first arm, another tag or a heap pointer
-- the second, anything else a fault — as the flat machine does, reading
-- the same word (`TagIn`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary using (yes; no; ¬_)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)

module Once.LinCore.EmitBranch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VEmit
open import Once.LinCore.VCode fmt using (module Step; module Machine; VFun; VBlock; module VBlock; VCode; brt; leave)
open import Once.LinCore.VCheck fmt using (apart; module Defd)
open import Once.LinCore.VAlloc fmt using (memN; minusN; unionN; module Walk)
open import Once.LinCore.EmitLit fmt {FS} using (module Rel)
open import Once.LinCore.EmitPost fmt {FS} using (module P)
open import Once.LinCore.EmitBuf fmt {FS} using (module BufStep; Holds)
open import Once.LinCore.EmitStore fmt {FS} using (module StoreStep)
open import Once.LinCore.EmitNames fmt using (module Def; mem-unionˡ; mem-unionʳ; ∧-r; refl-ᵇ)
open import Once.LinCore.EmitJoint fmt {FS} using (module Joint; Keeps; kp-load)
open import Once.LinCore.EmitJump fmt {FS} using (module JointJmp; module JumpBlock; module Differ)
open import Once.LinCore.EmitEnter fmt {FS} using (module ToBufFrames)
open import Once.LinCore.EmitRet fmt {FS} using (module FromBufFrames)
open import Once.LinCore.EmitFrames {FS} using (Free; FreeB)
open import Once.LinCore.EmitOp fmt {FS} using (module OpStep)
open import Once.LinCore.EmitFlat {FS} using (runS; runS-++; At; At-++ˡ; At-++ʳ; At-∷; Straight)
open import Once.LinCore.EmitStop fmt {FS} using (module Stopped)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump; do-branch-test; tag-test; flat-read-tag;
                             flat-step-straight; flat-fault)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

module JointBrt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (suc (B + col n) <ᵇ FR) ≡ true)
                (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets; use; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt; jumpS; faultS)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit bufit
    using (JumpAt; jump-tail; jump-eq; LS; LK)
  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image using (BlockAt)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (toBuf; fromBuf; differ; toSlot; jumpTo; codeC; lab; gp; sl)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (BufW; module BufW; toBuf-core)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; lea-eqF; toBuf-all; fromBuf-all)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB)
  open Differ ldConst k ro B owner fb col us using (differ-len)
  open Defd LI Pm using (codeD; jumpD)
  open Walk LI Pm using (walk; jlive)
  open Stopped ldConst using (Stop)

  W = StoredValue FS

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    ∧-l : ∀ b {c} → b ∧ c ≡ true → b ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  -- the tag word's address into `Output` (a register's word through the buffer's first slot)
  pre : ℕ → AbstractTrace
  pre t = if col t <ᵇ k then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ []

  pre-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ t → All Q (pre t)
  pre-all {Q} L t = go (col t <ᵇ k)
    where
      go : ∀ b → All Q (if b then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ [])
      go true  = LSQ.q-st L _ _ ∷ LSQ.q-ld L _ _ ∷ []
      go false = LSQ.q-ld L _ _ ∷ []

  -- the relation reads no pc and no role register
  rel-pc : ∀ {m fs} → MemRel B m fs → ∀ n → MemRel B m (record fs { fpc = n })
  rel-pc R n = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                      ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }

  -- the current frame's own slots are in its window
  in-cur : ∀ (al : AllocState {FS}) j → (j <ᵇ AllocState.frame-slots al) ≡ true
         → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} al) (AllocState.current-frame al) j ≡ true
  in-cur al j lt = go (FrameSemantics._≟F_ FS (AllocState.current-frame al) (AllocState.current-frame al))
    where
      go : (d : Relation.Nullary.Dec (AllocState.current-frame al ≡ AllocState.current-frame al))
         → win-pick d (j <ᵇ AllocState.frame-slots al) (ExecFinal.in-window {FS} (AllocState.saved-frames al) (AllocState.current-frame al) j) ≡ true
      go (yes _) = subst (λ b → (b Data.Bool.∨ ExecFinal.in-window {FS} (AllocState.saved-frames al) (AllocState.current-frame al) j) ≡ true) (sym lt) refl
      go (no ne) = ⊥-elim (ne refl)

  ----------------------------------------------------------------------
  -- ★ the tag word read where the branch reads it
  ----------------------------------------------------------------------

  record TagIn (m : Mem) (fs fs′ : FlatState) (x : W) : Set where
    field
      rel    : MemRel B m fs′
      runs   : LocState.halted (floc fs′) ≡ false
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      alloc  : falloc fs′ ≡ falloc fs
      tag    : flat-read-tag (falloc fs′) (floc fs′) ≡ just x

  -- `Input1 := Output`, as the flat machine steps it
  mov-eqF : ∀ fs → LocState.halted (floc fs) ≡ false
          → runS (mov-to-input ∷ []) fs
            ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 (readReg (LocState.regs (floc fs)) Output) } ; fpc = suc (fpc fs) }
  mov-eqF fs h = cong (λ b → if b then fs else flat-step-straight mov-to-input fs) h

  -- a stack address in `Output`, its slot holding `x`: moved into `Input1`, read by the branch
  addr-in : ∀ m fs j x → MemRel B m fs → LocState.halted (floc fs) ≡ false
          → readReg (LocState.regs (floc fs)) Output ≡ SV-Ptr (AtStack (cur (falloc fs)) j)
          → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
          → readLoc (floc fs) (AtStack (cur (falloc fs)) j) ≡ just x
          → TagIn m fs (runS (mov-to-input ∷ []) fs) x
  addr-in m fs j x R h ro bj rx = subst (λ z → TagIn m fs z x) (sym (mov-eqF fs h)) record
    { rel    = rel-flat R rg′ (suc (fpc fs))
    ; runs   = h
    ; others = λ c → refl
    ; alloc  = refl
    ; tag    = trans (cong (λ v → flat-read-at′ (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc v))) ro)
                     (trans (cong (λ b → flat-read-at′ (ExecFinal.stack-gate {FS} b (AtStack (cur (falloc fs)) j))) (in-cur (falloc fs) j bj))
                            (trans (rd-regs (floc fs) rg′ (AtStack (cur (falloc fs)) j)) rx)) }
    where
      rg′ = writeReg (LocState.regs (floc fs)) Input1 (readReg (LocState.regs (floc fs)) Output)
      flat-read-at′ : Maybe (ValueLocation FS) → Maybe W
      flat-read-at′ = FlatMachine.flat-read-at {FS} (record (floc fs) { regs = rg′ })

  tag-from : ∀ {m fs fs′ fs″ x} → TagIn m fs′ fs″ x → (∀ c → rdC fs′ c ≡ rdC fs c) → falloc fs′ ≡ falloc fs → TagIn m fs fs″ x
  tag-from T o a = record { rel = TagIn.rel T ; runs = TagIn.runs T ; others = λ c → trans (TagIn.others T c) (o c)
                          ; alloc = trans (TagIn.alloc T) a ; tag = TagIn.tag T }

  -- ★ the prefix: the tag word's address into `Input1`
  tag-in : ∀ t x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
         → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true) → rdC fs (col t) ≡ just x
         → TagIn m fs (runS (mov-to-input ∷ []) (runS (pre t) fs)) x
  tag-in t x m fs R h F bf rx = go (col t <ᵇ k) refl
    where
      rgOf : FlatState → ℕ → Registers FS
      rgOf z j = writeReg (LocState.regs (floc z)) Output (SV-Ptr (AtStack (cur (falloc z)) j))
      leaOf : FlatState → ℕ → FlatState
      leaOf z j = record z { floc = record (floc z) { regs = rgOf z j } ; fpc = suc (fpc z) }
      go : ∀ b → (col t <ᵇ k) ≡ b → TagIn m fs (runS (mov-to-input ∷ []) (runS (pre t) fs)) x
      go true q = subst (λ z → TagIn m fs (runS (mov-to-input ∷ []) z) x) (sym pre-eq) (tag-from T₂ (BufW.others BW₁) al₁)
        where
          fs₁ = runS (instr-store (gp t) (p-slot 0) ∷ []) fs
          eqT : runS (toBuf 0 (t ∷ [])) fs ≡ fs₁
          eqT = trans (runS-++ (toSlot t 0) [] fs)
                      (cong (λ b → runS (if b then instr-store (gp t) (p-slot 0) ∷ [] else load-from-slot (sl t) ∷ store-at-slot 0 ∷ []) fs) q)
          BW₁ : BufW m fs fs₁ 0 (x ∷ [])
          BW₁ = subst (λ z → BufW m fs z 0 (x ∷ [])) eqT (toBuf-core 0 (t ∷ []) (x ∷ []) m fs R h F bf (Data.Nat.s≤s Data.Nat.z≤n) (rx , tt))
          al₁ = BufW.alloc BW₁
          h₁ = BufW.runs BW₁
          bj₁ : (0 <ᵇ AllocState.frame-slots (falloc fs₁)) ≡ true
          bj₁ = subst (λ a → (0 <ᵇ AllocState.frame-slots a) ≡ true) (sym al₁) (bf 0 (Data.Nat.s≤s Data.Nat.z≤n))
          hx : readLoc (floc fs₁) (AtStack (cur (falloc fs₁)) 0) ≡ just x
          hx = subst (λ a → readLoc (floc fs₁) (AtStack (cur a) 0) ≡ just x) (sym al₁) (proj₁ (BufW.holds BW₁))
          fs₂ = leaOf fs₁ 0
          pre-eq : runS (pre t) fs ≡ fs₂
          pre-eq = trans (cong (λ b → runS (if b then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ []) fs) q)
                         (trans (runS-++ (instr-store (gp t) (p-slot 0) ∷ []) (lea-slot 0 ∷ []) fs) (lea-eqF 0 fs₁ h₁ bj₁))
          T₂ : TagIn m fs₂ (runS (mov-to-input ∷ []) fs₂) x
          T₂ = addr-in m fs₂ 0 x (rel-flat (BufW.rel BW₁) (rgOf fs₁ 0) (suc (fpc fs₁))) h₁ refl bj₁ (trans (rd-regs (floc fs₁) (rgOf fs₁ 0) (AtStack (cur (falloc fs₁)) 0)) hx)
      go false q = subst (λ z → TagIn m fs (runS (mov-to-input ∷ []) z) x) (sym pre-eq) (tag-from T₂ (λ c → refl) refl)
        where
          bj : (sl t <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
          bj = proj₂ (F t) q
          hx : readLoc (floc fs) (AtStack (cur (falloc fs)) (sl t)) ≡ just x
          hx = trans (sym (cong (λ b → if b then (if reg-ok (LocState.regs (floc fs)) (Gp (col t)) then just (readReg (LocState.regs (floc fs)) (Gp (col t))) else nothing)
                                           else readLoc (floc fs) (AtStack (cur (falloc fs)) (suc (B + col t)))) q)) rx
          fs₂ = leaOf fs (sl t)
          pre-eq : runS (pre t) fs ≡ fs₂
          pre-eq = trans (cong (λ b → runS (if b then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ []) fs) q) (lea-eqF (sl t) fs h bj)
          T₂ : TagIn m fs₂ (runS (mov-to-input ∷ []) fs₂) x
          T₂ = addr-in m fs₂ (sl t) x (rel-flat R (rgOf fs (sl t)) (suc (fpc fs))) h refl bj (trans (rd-regs (floc fs) (rgOf fs (sl t)) (AtStack (cur (falloc fs)) (sl t))) hx)

  ----------------------------------------------------------------------
  -- ★★★ (D567) `brt` IN THE JOINT
  ----------------------------------------------------------------------

  -- an arm's target, as `joint-jmp` asks it
  record Arm (bl : List (VBlock ℕ)) (e : Env) (l : ℕ) (as : List ℕ) : Set where
    field
      blk : VBlock ℕ
      wds : List W
      bq  : blockAt bl l ≡ just blk
      g   : gets e as ≡ just wds
      BA  : BlockAt l blk
      lp  : length as ≡ length (VBlock.params blk)
      lb  : length as ≤ B

  -- ★ (D580) what a branch keeps, whatever it is (the frames below, `EmitCall.Frames`): kept by a straight run
  -- that keeps the frame and writes only the current frame below slot `B`, a pc's move, a fault
  record Kept (Q : FlatState → Set) : Set₁ where
    field
      k-run : ∀ t fs₀ → All Keeps t → All Free t → All (FreeB B) t → Q fs₀ → Q (runS t fs₀)
      k-pc  : ∀ fs₀ n → Q fs₀ → Q (record fs₀ { fpc = n })
      k-flt : ∀ fs₀ → Q fs₀ → Q (flat-fault fs₀)

  private
    ne-B : ∀ c → ¬ suc (B + c) ≡ B
    ne-B c e = Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n B c))

    pre-free : ∀ t → All Free (pre t)
    pre-free t = go (col t <ᵇ k)
      where
        go : ∀ b → All Free (if b then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ [])
        go true  = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []
        go false = (λ _ _ → tt) ∷ []

    pre-freeB : 0 < B → ∀ t → All (FreeB B) (pre t)
    pre-freeB bp t = go (col t <ᵇ k)
      where
        go : ∀ b → All (FreeB B) (if b then instr-store (gp t) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl t) ∷ [])
        go true  = (λ _ _ e → Data.Nat.Properties.<-irrefl e bp) ∷ (λ _ _ → tt) ∷ []
        go false = (λ _ _ → tt) ∷ []

  -- an arm's jump keeps it
  jump-kept : ∀ {Q} → Kept Q → ∀ l as fs₀ n → length as ≤ B → Q fs₀
            → Q (record (runS (fromBuf 0 (proj₂ (differ as (ps l)))) (runS (toBuf 0 (proj₁ (differ as (ps l)))) fs₀)) { fpc = n })
  jump-kept KQ l as fs₀ n lb q =
    Kept.k-pc KQ _ _ (Kept.k-run KQ t₂ _ (fromBuf-all LK 0 ps′) (fromBuf-free 0 ps′) (fromBuf-freeB 0 ps′)
                        (Kept.k-run KQ t₁ fs₀ (toBuf-all LK 0 as′) (toBuf-free 0 as′)
                                    (toBuf-freeB 0 as′ (Data.Nat.Properties.≤-trans (differ-len as (ps l)) lb)) q))
    where
      as′ = proj₁ (differ as (ps l))
      ps′ = proj₂ (differ as (ps l))
      t₁ = toBuf 0 as′
      t₂ = fromBuf 0 ps′

  one-≤ : ∀ c₁ X → 1 ≤ X → 1 ≤ c₁ + X
  one-≤ c₁ X p = Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m X c₁)

  joint-brt : ∀ t l₀ a₀ l₁ a₁ frm bl e m st fs (Rn : Run (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
            → find-label image (lab (Run.lab Rn)) ≡ just (suc (suc (fpc fs + length (pre t))) + length (jumpTo ps l₁ a₁))
            → Arm bl e l₀ a₀ → Arm bl e l₁ a₁ → ∀ {Q} → Kept Q → Q fs → 0 < B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Ends (stepS VP (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)) fs′ × 1 ≤ chain-ctrls ch × Q fs′
  joint-brt t l₀ a₀ l₁ a₁ frm bl e m st fs Rn fl A₀ A₁ {Q} KQ q₀ bp = go (tag-test (just x)) refl
    where
      σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st
      mL = Run.lab Rn
      J₀ = jumpTo ps l₀ a₀
      J₁ = jumpTo ps l₁ a₁
      br = instr-ctrl (c-branch-tag-zero (lab mL))
      lbl = instr-ctrl (c-label (lab mL))
      at₀ : At image (fpc fs) (pre t ++ mov-to-input ∷ br ∷ J₁ ++ lbl ∷ J₀)
      at₀ = Run.at Rn
      D = Run.D Rn
      dd = Run.defd Rn
      tD : memN t D ≡ true
      tD = ∧-l (memN t D) dd
      jd₀ : jumpD D l₀ a₀ ≡ true
      jd₀ = ∧-l (jumpD D l₀ a₀) (∧-r (memN t D) dd)
      jd₁ : jumpD D l₁ a₁ ≡ true
      jd₁ = ∧-r (jumpD D l₀ a₀) (∧-r (memN t D) dd)
      xw = Run.dfn Rn t tD
      x = proj₁ xw
      et : e t ≡ just x
      et = proj₂ xw
      Lb = proj₁ (walk (brt t l₀ a₀ l₁ a₁))
      tL : memN t Lb ≡ true
      tL = mem-unionˡ t (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (cong (Data.Bool._∨ false) (refl-ᵇ t))
      rx : rdC fs (col t) ≡ just x
      rx = Run.names Rn t tL x et
      bf₀ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      bf₀ j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym (Run.slots Rn)) (bufit j′ lt)
      -- ★ the flat prefix
      fs₁ = runS (pre t) fs
      fs₂ = runS (mov-to-input ∷ []) fs₁
      F₁ : Flat fs fs₁ (length (pre t))
      F₁ = straight-flat (pre t) fs (λ _ → At-++ˡ image (fpc fs) (pre t) (mov-to-input ∷ br ∷ J₁ ++ lbl ∷ J₀) at₀) (pre-all LS t) (pre-all LK t)
      at₁ : At image (fpc fs + length (pre t)) (mov-to-input ∷ br ∷ J₁ ++ lbl ∷ J₀)
      at₁ = At-++ʳ image (fpc fs) (pre t) (mov-to-input ∷ br ∷ J₁ ++ lbl ∷ J₀) at₀
      F₂ : Flat fs₁ fs₂ 1
      F₂ = straight-flat (mov-to-input ∷ []) fs₁
             (λ h₁ → subst (λ p → At image p (mov-to-input ∷ [])) (sym (Flat.e-pc F₁ h₁))
                           (At-++ˡ image (fpc fs + length (pre t)) (mov-to-input ∷ []) (br ∷ J₁ ++ lbl ∷ J₀) at₁))
             (LSQ.q-ld LS _ _ ∷ []) (LSQ.q-ld LK _ _ ∷ [])
      TI : TagIn m fs fs₂ x
      TI = tag-in t x m fs (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) bf₀ rx
      h₂ = TagIn.runs TI
      F₁₂ = flat-++ F₁ F₂
      ch₁ = Flat.e-chain F₁₂
      pc₂ : fpc fs₂ ≡ suc (fpc fs + length (pre t))
      pc₂ = trans (Flat.e-pc F₁₂ h₂) (trans (sym (Data.Nat.Properties.+-assoc (fpc fs) (length (pre t)) 1))
                                            (Data.Nat.Properties.+-comm (fpc fs + length (pre t)) 1))
      at₂ : At image (suc (fpc fs + length (pre t))) (br ∷ J₁ ++ lbl ∷ J₀)
      at₂ = At-∷ image (fpc fs + length (pre t)) mov-to-input (br ∷ J₁ ++ lbl ∷ J₀) at₁
      fetch-br : fetch image (fpc fs₂) ≡ just br
      fetch-br = subst (λ p → fetch image p ≡ just br) (trans (Data.Nat.Properties.+-identityʳ _) (sym pc₂)) (at₂ 0 br refl)
      at₃ : At image (suc (suc (fpc fs + length (pre t)))) (J₁ ++ lbl ∷ J₀)
      at₃ = At-∷ image (suc (fpc fs + length (pre t))) br (J₁ ++ lbl ∷ J₀) at₂
      posL = suc (suc (fpc fs + length (pre t))) + length J₁
      atL : At image posL (lbl ∷ J₀)
      atL = At-++ʳ image (suc (suc (fpc fs + length (pre t)))) J₁ (lbl ∷ J₀) at₃
      fetch-lb : fetch image posL ≡ just lbl
      fetch-lb = subst (λ p → fetch image p ≡ just lbl) (Data.Nat.Properties.+-identityʳ posL) (atL 0 lbl refl)
      -- ★ the VCode step
      K : Bool → VState
      K z = if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁
      s-eq : stepS VP σ ≡ Data.Maybe.maybe′ K (faultS σ) (tag-test (just x))
      s-eq = trans (step-eq {σ} {use e t m (λ x′ → Data.Maybe.maybe′ K (faultS σ) (tag-test (just x′))) (λ m′ → record σ { vmem = m′ })} refl (vm-runs Rn))
                   (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ K (faultS σ) (tag-test (just x′))) (record σ { vmem = faultM m })) et)
      -- ★ an arm's jump, from the flat state at its code
      ja : ∀ l as p → jumpD D l as ≡ true → (∀ n → memN n (jlive l as) ≡ true → memN n Lb ≡ true) → At image p (jumpTo ps l as)
         → JumpAt e m (record fs₂ { fpc = p }) l as
      ja l as p jd sb at = record
        { rel = rel-pc (TagIn.rel TI) p ; runs = h₂ ; slots = trans (cong AllocState.frame-slots (TagIn.alloc TI)) (Run.slots Rn)
        ; names = keep-step {e} {fs} {record fs₂ { fpc = p }} {Lin = Lb} {out = jlive l as} (Run.names Rn) (TagIn.others TI) sb
        ; D = D ; jd = jd ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn ; at = at }
      sb₀ : ∀ n → memN n (jlive l₀ a₀) ≡ true → memN n Lb ≡ true
      sb₀ n mn = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) mn)
      sb₁ : ∀ n → memN n (jlive l₁ a₁) ≡ true → memN n Lb ≡ true
      sb₁ n mn = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) mn)
      ft : ∀ {r} → tag-test (just x) ≡ r → tag-test (flat-read-tag (falloc fs₂) (floc fs₂)) ≡ r
      ft q = trans (cong tag-test (TagIn.tag TI)) q
      Goal = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP σ) fs′ × 1 ≤ chain-ctrls ch × Q fs′
      -- ★ (D580) the kept property at the branch
      q₂ : Q fs₂
      q₂ = Kept.k-run KQ (mov-to-input ∷ []) fs₁ (kp-load _ _ ∷ []) ((λ _ _ → tt) ∷ []) ((λ _ _ → tt) ∷ [])
             (Kept.k-run KQ (pre t) fs (pre-all LK t) (pre-free t) (pre-freeB bp t) q₀)
      go : ∀ r → tag-test (just x) ≡ r → Goal
      go (just true) q =
        Flat.e-M F₁₂ + (2 + proj₁ T) , proj₁ (proj₂ T) , FlatSteps-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T))))
        , inj₁ (subst (λ σ₀ → Run σ₀ (proj₁ (proj₂ T))) (sym v-eq) (proj₁ (proj₂ (proj₂ (proj₂ T))))) , ctl
        , jump-kept KQ l₀ a₀ fs₄ _ lb (Kept.k-pc KQ fs₂ _ q₂)
        where
          open Arm A₀
          fs₄ = record fs₂ { fpc = suc posL }
          T = jump-tail l₀ a₀ frm bl e m st fs₄ {blk} {wds} g BA (ja l₀ a₀ (suc posL) jd₀ sb₀ (At-∷ image posL lbl J₀ atL)) lp (Data.Nat.Properties.m≤n⇒m≤1+n lb)
          after : flat-exec-instr br image fs₂ ≡ record fs₂ { fpc = posL }
          after = trans (cong (λ z → do-branch-test z (lab mL) image fs₂) (ft q)) (cong (λ z → do-jump z fs₂) fl)
          ch-br : FlatSteps image 2 fs₂ fs₄
          ch-br = (h₂ , fetch-br) ∷ subst (λ z → FlatSteps image 1 z fs₄) (sym after) ((h₂ , fetch-lb) ∷ [])
          v-eq : stepS VP σ ≡ vstate frm bl (VBlock.body blk) (sets e (VBlock.params blk) wds) m st
          v-eq = trans s-eq (trans (cong (Data.Maybe.maybe′ K (faultS σ)) q) (jump-eq σ l₀ a₀ bq g))
          ctl : 1 ≤ chain-ctrls (FlatSteps-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T)))))
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T))))))
                      (one-≤ (chain-ctrls ch₁) _ (subst (1 ≤_) (sym (chain-ctrls-++ ch-br (proj₁ (proj₂ (proj₂ T))))) (Data.Nat.s≤s Data.Nat.z≤n)))
      go (just false) q =
        Flat.e-M F₁₂ + (1 + proj₁ T) , proj₁ (proj₂ T) , FlatSteps-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T))))
        , inj₁ (subst (λ σ₀ → Run σ₀ (proj₁ (proj₂ T))) (sym v-eq) (proj₁ (proj₂ (proj₂ (proj₂ T))))) , ctl
        , jump-kept KQ l₁ a₁ fs₄ _ lb (Kept.k-pc KQ fs₂ _ q₂)
        where
          open Arm A₁
          fs₄ = record fs₂ { fpc = suc (fpc fs₂) }
          atJ : At image (suc (fpc fs₂)) J₁
          atJ = subst (λ p → At image (suc p) J₁) (sym pc₂) (At-++ˡ image (suc (suc (fpc fs + length (pre t)))) J₁ (lbl ∷ J₀) at₃)
          T = jump-tail l₁ a₁ frm bl e m st fs₄ {blk} {wds} g BA (ja l₁ a₁ (suc (fpc fs₂)) jd₁ sb₁ atJ) lp (Data.Nat.Properties.m≤n⇒m≤1+n lb)
          after : flat-exec-instr br image fs₂ ≡ fs₄
          after = cong (λ z → do-branch-test z (lab mL) image fs₂) (ft q)
          ch-br : FlatSteps image 1 fs₂ fs₄
          ch-br = (h₂ , fetch-br) ∷ subst (λ z → FlatSteps image 0 z fs₄) (sym after) []
          v-eq : stepS VP σ ≡ vstate frm bl (VBlock.body blk) (sets e (VBlock.params blk) wds) m st
          v-eq = trans s-eq (trans (cong (Data.Maybe.maybe′ K (faultS σ)) q) (jump-eq σ l₁ a₁ bq g))
          ctl : 1 ≤ chain-ctrls (FlatSteps-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T)))))
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ ch₁ (FlatSteps-++ ch-br (proj₁ (proj₂ (proj₂ T))))))
                      (one-≤ (chain-ctrls ch₁) _ (subst (1 ≤_) (sym (chain-ctrls-++ ch-br (proj₁ (proj₂ (proj₂ T))))) (Data.Nat.s≤s Data.Nat.z≤n)))
      go nothing q =
        Flat.e-M F₁₂ + 1 , flat-fault fs₂ , FlatSteps-++ ch₁ ch-br
        , inj₂ (subst (λ σ₀ → Stop (VState.vmem σ₀) (flat-fault fs₂)) (sym v-eq) stp) , ctl , Kept.k-flt KQ fs₂ q₂
        where
          after : flat-exec-instr br image fs₂ ≡ flat-fault fs₂
          after = cong (λ z → do-branch-test z (lab mL) image fs₂) (ft q)
          ch-br : FlatSteps image 1 fs₂ (flat-fault fs₂)
          ch-br = (h₂ , fetch-br) ∷ subst (λ z → FlatSteps image 0 z (flat-fault fs₂)) (sym after) []
          v-eq : stepS VP σ ≡ faultS σ
          v-eq = trans s-eq (cong (Data.Maybe.maybe′ K (faultS σ)) q)
          R₂ = TagIn.rel TI
          stp : Stop (faultM m) (flat-fault fs₂)
          stp = record { v-halted = refl ; f-halted = refl
                       ; end-eq = cong (λ l′ → l′ , true) (MemRel.lft-eq R₂) ; log-eq = MemRel.log-eq R₂ }
          ctl : 1 ≤ chain-ctrls (FlatSteps-++ ch₁ ch-br)
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ ch₁ ch-br)) (one-≤ (chain-ctrls ch₁) _ (Data.Nat.s≤s Data.Nat.z≤n))

  ----------------------------------------------------------------------
  -- ★★★ (D567) `leave` IN THE JOINT: both machines halt, having left
  ----------------------------------------------------------------------

  joint-leave : ∀ frm bl e m st fs → Run (vstate frm bl leave e m st) fs
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Ends (stepS VP (vstate frm bl leave e m st)) fs′ × 1 ≤ chain-ctrls ch
  joint-leave frm bl e m st fs Rn =
    1 , fs′ , ((Run.runs Rn , fetch-lv) ∷ []) , inj₂ (subst (λ σ₀ → Stop (VState.vmem σ₀) fs′) (sym v-eq) stp) , Data.Nat.s≤s Data.Nat.z≤n
    where
      σ = vstate frm bl leave e m st
      R = Run.rel Rn
      fs′ = record fs { floc = record (floc fs) { halted = true ; left = true } }
      fetch-lv : fetch image (fpc fs) ≡ just (instr-ctrl c-leave)
      fetch-lv = subst (λ p → fetch image p ≡ just (instr-ctrl c-leave)) (Data.Nat.Properties.+-identityʳ (fpc fs)) (Run.at Rn 0 (instr-ctrl c-leave) refl)
      m′ : Mem
      m′ = record m { loc = record (Mem.loc m) { halted = true ; left = true } }
      v-eq : stepS VP σ ≡ record σ { vmem = m′ }
      v-eq = step-eq {σ} {record σ { vmem = m′ }} refl (vm-runs Rn)
      stp : Stop m′ fs′
      stp = record { v-halted = refl ; f-halted = refl
                   ; end-eq = cong (λ f → true , f) (MemRel.flt-eq R) ; log-eq = MemRel.log-eq R }
