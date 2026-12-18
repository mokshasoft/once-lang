-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FreeLeaves — plan 0.111 (free frames, the user 2026-12-11):
-- ★ THE `--vcode` IMAGE'S LEAF POINTS ARE ITS FREE FUNCTIONS' CODE.
--
-- A function is free when it reaches no external call (`Compile.FreeFunctions`); its frame is
-- not rounded (`Emit.Prog.frOf`). `CCC.Machine.LeafPoints.Leaves` asks where the stack pointer
-- may be off the alignment: a point of the image is a leaf point when its OWNER (the scan
-- `StackDepth.owner-from`: the last entry before it, main's code before the first) is free.
-- Main is never free (`FreeFunctions.valid`), so main's code is no leaf point.
--   * an entry off the leaf points is its function's, not free: its frame rounded; the start
--     is main's, rounded;
--   * a closure call or an external SigOp is in a function that is not free (the check:
--     `freeV`), a direct call in a free function names a free one, whose entry is a leaf point;
--   * what falls through stays in its function (nothing falls into an entry: `Guarded`, and a
--     VCode label is never the allocator's skip label, which resets the owner), and a jump
--     names its own function's label (`OwnLabels.seg-lab`), whose owner is its function.
-- Per instruction, the facts come from the emission's forms (`EveryInstruction`), for ANY
-- main and functions (no program evaluated, D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Nat using (ℕ)

module Once.LinCore.VCode.Image.FreeLeaves (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat using (zero; suc; _+_)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; _≡ᵇᴵ_; ≢⇒≡ᵇᴵfalse)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Leaves; Falls; Words; wd-push; wd-pop)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Codegen.StackDepth using (Owner; o-start; o-entry; own; owner-from)
open import Once.CCC.Codegen.AllocExpand using (skip-label)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VIns; VCode; _⨾_; jmp; brt; ret; leave;
         vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; vcallt; vpush; vpop; vpushz; vkeep; vtake; vgive; vbump; vbumpt; vfits; vroom)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF)
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (freeV; freeC; freeF; valid; external-not-internal)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC; AllC; AllF; allF-any; allF-map; allF-zip; Plain; p-lreg; p-lslot; p-lat; p-const; p-lads; p-lada; p-sslot; p-sat; p-op; p-sv;
         SForm; x-plain; x-tag; x-code; x-alloc; x-free; x-chain; x-sig; x-fn; x-top; x-clos; x-stack; x-list; StackOf; so-push; so-pushz; so-keep; so-pop;
         BForm; x-s; x-jmp; x-br; x-ret; x-lv; x-lab; module Forms)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (module E)
open import Once.LinCore.VCode.Image.OwnLabels fmt ans bw {FS} using (seg-lab)
open import Once.LinCore.Image.LabelNames {FS} using (names; fetch-split)
import Once.LinCore.VCode.Compile.Emit
import Data.Nat
import Data.List
import Data.Bool.ListAction
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)
import Once.LinCore.VCode.Compile.FrameSize
import Once.LinCore.VCode.Image.SymbolsAny
import Once.LinCore.VCode.Image.Guarded
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; fetch-All; label-of?; entry-of?; find-label; find-label-sound; find-fn; find-entry-sound)
open Once.LinCore.VCode.Image.SymbolsAny fmt ans bw {FS} using (OwnL; module OwnL)

------------------------------------------------------------------------
-- Booleans, lists
------------------------------------------------------------------------

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  not-true : ∀ b → (b ≡ true → ⊥) → b ≡ false
  not-true true  h = ⊥-elim (h refl)
  not-true false h = refl

  not-f : ∀ b → not b ≡ true → b ≡ false
  not-f false e = refl

  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e

  ∨-not : ∀ a {b} → not a ∨ b ≡ true → a ≡ true → b ≡ true
  ∨-not true e refl = e

  allB : ∀ {A : Set} (p : A → Bool) xs → all p xs ≡ true → All (λ x → p x ≡ true) xs
  allB p []       e = []
  allB p (x ∷ xs) e = ∧-l {p x} e ∷ allB p xs (∧-r {p x} e)

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  tail-all : ∀ {P : AbstractInstr → Set} {x xs} → All P (x ∷ xs) → All P xs
  tail-all (_ ∷ a) = a

------------------------------------------------------------------------
-- What the check gives: every instruction of a free function passes it
------------------------------------------------------------------------

freeC-all : ∀ S c → freeC S c ≡ true → AllC (λ i → freeV S i ≡ true) c
freeC-all S (i ⨾ c)             e = ∧-l {freeV S i} e , freeC-all S c (∧-r {freeV S i} e)
freeC-all S (jmp l as)          e = tt
freeC-all S (brt t l₀ a₀ l₁ a₁) e = tt
freeC-all S (ret xs)            e = tt
freeC-all S leave               e = tt

freeF-all : ∀ S f → freeF S f ≡ true → AllF (λ i → freeV S i ≡ true) f
freeF-all S f e =
  freeC-all S (VFun.entry f) (∧-l {freeC S (VFun.entry f)} e)
  , Data.List.Relation.Unary.All.map (λ {b} → freeC-all S (VBlock.body b))
      (allB (λ b → freeC S (VBlock.body b)) (VFun.blocks f) (∧-r {freeC S (VFun.entry f)} e))

-- under a Boolean: what holds when it is true
under : ∀ {R : VIns ℕ → Set} (b : Bool) f → (b ≡ true → AllF R f) → AllF (λ i → b ≡ true → R i) f
under true  f h = allF-map (λ i r _ → r) f (h refl)
under false f h = allF-any (λ i ()) f

------------------------------------------------------------------------
-- The owner scan, over `fetch`
------------------------------------------------------------------------

ownAll : Owner → AbstractTrace → Owner
ownAll o []       = o
ownAll o (x ∷ xs) = ownAll (own o x) xs

o-suc : ∀ o (t : AbstractTrace) pc {x} → fetch t (suc pc) ≡ just x → owner-from o t (suc pc) ≡ own (owner-from o t pc) x
o-suc o (y ∷ r)        (suc pc) f   = o-suc (own o y) r pc f
o-suc o (y ∷ (x′ ∷ r)) zero    refl = refl

o-end : ∀ o (t : AbstractTrace) pc → fetch t (suc pc) ≡ nothing → owner-from o t (suc pc) ≡ owner-from o t pc
o-end o []             pc       _ = refl
o-end o (y ∷ r)        (suc pc) f = o-end (own o y) r pc f
o-end o (y ∷ [])       zero     _ = refl

o-ent : ∀ o (t : AbstractTrace) pc {e b} → fetch t pc ≡ just (instr-ctrl (c-entry e b)) → owner-from o t pc ≡ o-entry e
o-ent o (x ∷ r) zero    refl = refl
o-ent o (x ∷ r) (suc pc) f   = o-ent (own o x) r pc f

o-pre : ∀ o xs ys q {x} → fetch xs q ≡ just x → owner-from o (xs ++ ys) q ≡ owner-from o xs q
o-pre o (y ∷ xs) ys zero    e = refl
o-pre o (y ∷ xs) ys (suc q) e = o-pre (own o y) xs ys q e

o-post : ∀ o xs ys q → owner-from o (xs ++ ys) (length xs + q) ≡ owner-from (ownAll o xs) ys q
o-post o []       ys q = refl
o-post o (x ∷ xs) ys q = o-post (own o x) xs ys q

-- an instruction that keeps every owner
Keeps : AbstractInstr → Set
Keeps x = ∀ o → own o x ≡ o

o-keep : ∀ o r → All Keeps r → ∀ q → owner-from o r q ≡ o
o-keep o []      []       q       = refl
o-keep o (x ∷ r) (k ∷ ks) zero    = k o
o-keep o (x ∷ r) (k ∷ ks) (suc q) = trans (cong (λ o′ → owner-from o′ r q) (k o)) (o-keep o r ks q)

-- no entry, and no label but some other than the skip label, keeps the owner
keep : ∀ x → entry-of? x ≡ nothing → (∀ m → label-of? x ≡ just m → (m ≡ᵇᴵ skip-label) ≡ false) → Keeps x
keep (instr-ctrl (c-label m))              ne h o = cong (λ b → if b then o-start else o) (h m refl)
keep (instr-ctrl (c-entry e b))            () h o
keep (instr-ctrl (c-jmp _))                ne h o = refl
keep (instr-ctrl (c-branch-tag-zero _))    ne h o = refl
keep (instr-ctrl (c-branch-reg _ _ _))     ne h o = refl
keep (instr-ctrl (c-ret _))                ne h o = refl
keep (instr-ctrl c-leave)                  ne h o = refl
keep (instr-ctrl (c-call-fn _))            ne h o = refl
keep (instr-ctrl (c-start _ _))            ne h o = refl
keep (instr-load _ _)                      ne h o = refl
keep (instr-store _ _)                     ne h o = refl
keep instr-call-closure                    ne h o = refl
keep (instr-sigop _)                       ne h o = refl
keep instr-save-closure-reg                ne h o = refl
keep (instr-alloc-heap ar _)                  ne h o = refl
keep (instr-reg-op _)                      ne h o = refl
keep (instr-free-heap _)                   ne h o = refl
keep (instr-room _)                        ne h o = refl
keep (instr-free-chain _ _ _)                ne h o = refl
keep (instr-ctrl (c-push _)) ne h o = refl
keep (instr-ctrl (c-pop _)) ne h o = refl
keep (instr-ctrl (c-push-at _ _)) ne h o = refl
keep (instr-ctrl (c-keep _)) ne h o = refl
keep (instr-ctrl (c-call-top _)) ne h o = refl
keep (instr-list _) ne h o = refl

-- an instruction is an entry or not
entry-dec : ∀ x → entry-of? x ≡ nothing ⊎ Σ EntryId (λ e → Σ ℕ (λ b → x ≡ instr-ctrl (c-entry e b)))
entry-dec (instr-ctrl (c-entry e b))         = inj₂ (e , b , refl)
entry-dec (instr-ctrl (c-label _))           = inj₁ refl
entry-dec (instr-ctrl (c-jmp _))             = inj₁ refl
entry-dec (instr-ctrl (c-branch-tag-zero _)) = inj₁ refl
entry-dec (instr-ctrl (c-branch-reg _ _ _))  = inj₁ refl
entry-dec (instr-ctrl (c-ret _))             = inj₁ refl
entry-dec (instr-ctrl c-leave)               = inj₁ refl
entry-dec (instr-ctrl (c-call-fn _))         = inj₁ refl
entry-dec (instr-ctrl (c-start _ _))         = inj₁ refl
entry-dec (instr-load _ _)                   = inj₁ refl
entry-dec (instr-store _ _)                  = inj₁ refl
entry-dec instr-call-closure                 = inj₁ refl
entry-dec (instr-sigop _)                    = inj₁ refl
entry-dec instr-save-closure-reg             = inj₁ refl
entry-dec (instr-alloc-heap ar _)               = inj₁ refl
entry-dec (instr-reg-op _)                   = inj₁ refl
entry-dec (instr-free-heap _)                = inj₁ refl
entry-dec (instr-room _)                     = inj₁ refl
entry-dec (instr-free-chain _ _ _)             = inj₁ refl
entry-dec (instr-ctrl (c-push _)) = inj₁ refl
entry-dec (instr-ctrl (c-pop _)) = inj₁ refl
entry-dec (instr-ctrl (c-push-at _ _)) = inj₁ refl
entry-dec (instr-ctrl (c-keep _)) = inj₁ refl
entry-dec (instr-ctrl (c-call-top _)) = inj₁ refl
entry-dec (instr-list _) = inj₁ refl

-- what a jump, a branch or a label names
ol-names : ∀ x {l} → once-label-of x ≡ just l → names x ≡ just l
ol-names (instr-ctrl (c-label _))           refl = refl
ol-names (instr-ctrl (c-jmp _))             refl = refl
ol-names (instr-ctrl (c-branch-tag-zero _)) refl = refl
ol-names (instr-ctrl (c-branch-reg _ _ _))  refl = refl
ol-names (instr-ctrl (c-entry _ _))         ()
ol-names (instr-ctrl (c-ret _))             ()
ol-names (instr-ctrl c-leave)               ()
ol-names (instr-ctrl (c-call-fn _))         ()
ol-names (instr-ctrl (c-start _ _))         ()
ol-names (instr-load _ _)                   ()
ol-names (instr-store _ _)                  ()
ol-names instr-call-closure                 ()
ol-names (instr-sigop _)                    ()
ol-names instr-save-closure-reg             ()
ol-names (instr-alloc-heap ar _)               ()
ol-names (instr-reg-op _)                   ()
ol-names (instr-free-heap _)                ()
ol-names (instr-room _)                     ()
ol-names (instr-free-chain _ _ _)             ()
ol-names (instr-ctrl (c-push _)) ()
ol-names (instr-ctrl (c-pop _)) ()
ol-names (instr-ctrl (c-push-at _ _)) ()
ol-names (instr-ctrl (c-keep _)) ()
ol-names (instr-ctrl (c-call-top _)) ()
ol-names (instr-list _) ()

lab-ol : ∀ x {l} → label-of? x ≡ just l → once-label-of x ≡ just l
lab-ol (instr-ctrl (c-label _))           refl = refl
lab-ol (instr-ctrl (c-entry _ _))         ()
lab-ol (instr-ctrl (c-jmp _))             ()
lab-ol (instr-ctrl (c-branch-tag-zero _)) ()
lab-ol (instr-ctrl (c-branch-reg _ _ _))  ()
lab-ol (instr-ctrl (c-ret _))             ()
lab-ol (instr-ctrl c-leave)               ()
lab-ol (instr-ctrl (c-call-fn _))         ()
lab-ol (instr-ctrl (c-start _ _))         ()
lab-ol (instr-load _ _)                   ()
lab-ol (instr-store _ _)                  ()
lab-ol instr-call-closure                 ()
lab-ol (instr-sigop _)                    ()
lab-ol instr-save-closure-reg             ()
lab-ol (instr-alloc-heap ar _)               ()
lab-ol (instr-reg-op _)                   ()
lab-ol (instr-free-heap _)                ()
lab-ol (instr-room _)                     ()
lab-ol (instr-free-chain _ _ _)             ()
lab-ol (instr-ctrl (c-push _)) ()
lab-ol (instr-ctrl (c-pop _)) ()
lab-ol (instr-ctrl (c-push-at _ _)) ()
lab-ol (instr-ctrl (c-keep _)) ()
lab-ol (instr-ctrl (c-call-top _)) ()
lab-ol (instr-list _) ()

-- a VCode label is never the allocator's skip label (its index is a successor)
labOf-not-skip : ∀ o t → (labOf o t ≡ᵇᴵ skip-label) ≡ false
labOf-not-skip (e-fn f)                 t = ≢⇒≡ᵇᴵfalse (labOf (e-fn f) t) skip-label (λ ())
labOf-not-skip (Once.CCC.Label.e-thunk ℓ) t = ≢⇒≡ᵇᴵfalse (labOf (Once.CCC.Label.e-thunk ℓ) t) skip-label (λ ())

-- the owner's name: main's before any entry
nameO : EntryId → Owner → EntryId
nameO m o-start     = m
nameO m (o-entry e) = e

------------------------------------------------------------------------
-- ★ At the emitter
------------------------------------------------------------------------

-- an instruction that pushes or pops a word, or calls from words pushed
StackI : VIns ℕ → Bool
StackI (vpush s)        = true
StackI (vpop d)         = true
StackI (vpushz p j)     = true
StackI (vkeep s)        = true
StackI (vcallt f as rs) = true
{-# CATCHALL #-}
StackI i                = false

module F (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; usesF; pushesV; pushesF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; allocOf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf; alignOf; bare)
  open Once.LinCore.VCode.Image.SymbolsAny.F fmt ans bw {FS} ldConst ld k ro H free using (module IF; bodyOwn; funOwn; funCl)
  private
    module FO = Forms ldConst ld k ro H free using (bodyO; restO)
  private
    module EE = E ldConst ld k ro H free
  private
    module GD = Once.LinCore.VCode.Image.Guarded.G fmt {FS} ldConst ld k ro H free

  A : ℕ
  A = RegOps.align-1 ro

  -- ★ a function that pushes or pops is free: it calls nothing external, and its frame is not asked to be rounded
  StackFree : VFun ℕ → Set
  StackFree f = AllF (λ i → StackI i ≡ true → free (VFun.name f) ≡ true) f

  private
    ∨-f : ∀ {a b} → a ≡ false → b ≡ false → a ∨ b ≡ false
    ∨-f refl q = q

    push-c : ∀ n c → AllC (λ i → StackI i ≡ true → free n ≡ true) c → free n ≡ false → pushesV c ≡ false
    push-c n (vpush _ ⨾ c)        (p , a) nf = ⊥-elim (t≢f (trans (sym (p refl)) nf))
    push-c n (vpushz _ _ ⨾ c)     (p , a) nf = ⊥-elim (t≢f (trans (sym (p refl)) nf))
    push-c n (vkeep _ ⨾ c)        (p , a) nf = ⊥-elim (t≢f (trans (sym (p refl)) nf))
    push-c n (vcallt _ _ _ ⨾ c)   (p , a) nf = ⊥-elim (t≢f (trans (sym (p refl)) nf))
    push-c n (vpop _ ⨾ c)         (p , a) nf = push-c n c a nf
    push-c n (vmov _ _ ⨾ c)       (p , a) nf = push-c n c a nf
    push-c n (vld _ _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vst _ _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vaddr _ _ _ ⨾ c)    (p , a) nf = push-c n c a nf
    push-c n (valloc _ _ ⨾ c)     (p , a) nf = push-c n c a nf
    push-c n (vfree _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vfreec _ _ _ ⨾ c)   (p , a) nf = push-c n c a nf
    push-c n (vlit _ _ ⨾ c)       (p , a) nf = push-c n c a nf
    push-c n (vtag _ _ ⨾ c)       (p , a) nf = push-c n c a nf
    push-c n (vcode _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vop _ _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vnz _ _ ⨾ c)        (p , a) nf = push-c n c a nf
    push-c n (vz _ _ ⨾ c)         (p , a) nf = push-c n c a nf
    push-c n (vcall _ _ _ ⨾ c)    (p , a) nf = push-c n c a nf
    push-c n (vcallc _ _ _ _ ⨾ c) (p , a) nf = push-c n c a nf
    push-c n (vtake _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vgive _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vbump _ _ ⨾ c)      (p , a) nf = push-c n c a nf
    push-c n (vbumpt _ _ ⨾ c)     (p , a) nf = push-c n c a nf
    push-c n (vfits ⨾ c)          (p , a) nf = push-c n c a nf
    push-c n (vroom _ ⨾ c)        (p , a) nf = push-c n c a nf
    push-c n (jmp _ _)            a       nf = refl
    push-c n (brt _ _ _ _ _)      a       nf = refl
    push-c n (ret _)              a       nf = refl
    push-c n leave                a       nf = refl

    push-f : ∀ f → StackFree f → free (VFun.name f) ≡ false → pushesF f ≡ false
    push-f f (ae , ab) nf = ∨-f (push-c n (VFun.entry f) ae nf) (go (VFun.blocks f) ab)
      where
        n = VFun.name f
        go : ∀ bs → All (λ b → AllC (λ i → StackI i ≡ true → free n ≡ true) (VBlock.body b)) bs
           → Data.Bool.ListAction.any pushesV (Data.List.map VBlock.body bs) ≡ false
        go []       []       = refl
        go (b ∷ bs) (a ∷ as) = ∨-f (push-c n (VBlock.body b) a nf) (go bs as)

  -- a frame of a function not free is rounded, its call's return word counted
  rnd : ∀ f → StackFree f → free (VFun.name f) ≡ false → Multiple (suc A) (VFun.retw f + frOf f)
  rnd f sf nf =
    subst (λ b → Multiple (suc A) (VFun.retw f + (if b then 0 else full))) (sym nb)
      (subst (λ bb → Multiple (suc (if bb then 0 else A)) (VFun.retw f + full)) nf
         (Once.LinCore.VCode.Compile.FrameSize.round-aligned (alignOf f) (VFun.retw f) need))
    where
      need full : ℕ
      need = suc (bufOf f) + ((proj₂ (allocOf f) Data.Nat.⊔ (1 Data.Nat.∸ k)) Data.Nat.∸ k)
      full = Once.LinCore.VCode.Compile.FrameSize.round (alignOf f) (VFun.retw f) need
      nb : bare f ≡ false
      nb = go (push-f f sf nf)
        where go : ∀ {b r} → b ≡ false → b ∧ r ≡ false
              go refl = refl

  -- ★ the facts of an instruction of function `n`'s code
  Qg : EntryId → AbstractInstr → Set
  Qg n instr-call-closure = free n ≡ false
  Qg n (instr-sigop si)   = External (SigOpInfo.sem si) → free n ≡ false
  Qg n (instr-ctrl c)     = (∀ f → FnCall (instr-ctrl c) f → free n ≡ true → free (e-fn f) ≡ true) × (Words (instr-ctrl c) → free n ≡ true)
  {-# CATCHALL #-}
  Qg n _                  = ⊤

  Pg : EntryId → VIns ℕ → Set
  Pg n i = (free n ≡ true → freeV free i ≡ true) × (StackI i ≡ true → free n ≡ true)

  private
    q-plain : ∀ {n i} → Plain i → Qg n i
    q-plain (p-lreg _ _)    = tt
    q-plain (p-lslot _ _)   = tt
    q-plain (p-lat _ _ _)   = tt
    q-plain (p-const _ _ _) = tt
    q-plain (p-lads _ _)    = tt
    q-plain (p-lada _ _ _)  = tt
    q-plain (p-sslot _ _)   = tt
    q-plain (p-sat _ _ _)   = tt
    q-plain (p-op _)        = tt
    q-plain p-sv            = tt

  -- from the emission's forms
  q-s : ∀ n {i} → SForm ro (Pg n) i → Qg n i
  q-s n (x-plain p)                  = q-plain {n} p
  q-s n (x-tag _ _)                  = tt
  q-s n (x-code _ _)                 = tt
  q-s n (x-alloc _ _ _)              = tt
  q-s n (x-free _)                   = tt
  q-s n (x-chain _ _ _)                  = tt
  q-s n (x-sig (p , _))              = λ ext → not-true (free n) (λ e → t≢f (trans (sym (p e)) (external-not-internal ext)))
  q-s n (x-fn (p , _))               = (λ { _ fc-fn → p }) , (λ { (wd-push ()) ; (wd-pop _ ()) })
  q-s n (x-top (p , w))              = (λ { _ fc-top → p }) , (λ _ → w refl)
  q-s n (x-clos (p , _))             = not-true (free n) (λ e → t≢f (sym (p e)))
  q-s n (x-stack (_ , w) (so-push _ _))    = (λ _ ()) , (λ _ → w refl)
  q-s n (x-stack (_ , w) (so-pushz _ _ _)) = (λ _ ()) , (λ _ → w refl)
  q-s n (x-stack (_ , w) (so-keep _ _))    = (λ _ ()) , (λ _ → w refl)
  q-s n (x-stack (_ , w) (so-pop _ _))     = (λ _ ()) , (λ _ → w refl)
  q-s n (x-list _ _)                 = tt

  q-b : ∀ n {L i} → BForm ro (Pg n) L i → Qg n i
  q-b n (x-s s)      = q-s n s
  q-b n (x-jmp _)    = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) })
  q-b n (x-br _ _ _) = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) })
  q-b n (x-ret _)    = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) })
  q-b n x-lv         = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) })
  q-b n (x-lab _)    = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) })

  -- ★ what an instruction of the image is, at its owner `n`
  record Ins (n : EntryId) (x : AbstractInstr) : Set where
    field
      i-q   : Qg n x
      i-lab : ∀ l → names x ≡ just l → Σ ℕ λ t → l ≡ labOf n t
      i-ent : ∀ m b → x ≡ instr-ctrl (c-entry m b) → free m ≡ false → Multiple (suc A) (suc b)

  module At (mainF : VFun ℕ) (VP : List (VFun ℕ)) (vd : valid free mainF VP ≡ true)
            (tm : targetsF mainF ≡ true) (ts : All (λ g → targetsF g ≡ true) VP)
            (rm : VFun.retw mainF ≡ 0) (rs : All (λ g → VFun.retw g ≡ 1) VP) (sm₀ : StackFree mainF) (ss : All StackFree VP) where

    prog : AbstractTrace
    prog = progC mainF VP

    bm : AbstractTrace
    bm = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF

    sm : AbstractTrace
    sm = instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bm

    -- main is not free; a free function passes the check
    fm : free (VFun.name mainF) ≡ false
    fm = not-f (free (VFun.name mainF)) (∧-l {not (free (VFun.name mainF))} vd)

    hall : All (λ g → not (free (VFun.name g)) ∨ freeF free g ≡ true) (mainF ∷ VP)
    hall = allB (λ g → not (free (VFun.name g)) ∨ freeF free g) (mainF ∷ VP) (∧-r {not (free (VFun.name mainF))} vd)

    -- ★ a function's code, from any owner before it: its own
    funIns : ∀ g → not (free (VFun.name g)) ∨ freeF free g ≡ true → targetsF g ≡ true → VFun.retw g ≡ 1 → StackFree g
           → ∀ o q {x} → fetch (funC g) q ≡ just x → owner-from o (funC g) q ≡ o-entry (VFun.name g) × Ins (VFun.name g) x
    funIns g hg tg rg sg o q {x} e = own-at q , record { i-q = fetch-All {Qg n} {funC g} {q} QF e ; i-lab = lab ; i-ent = ent q e }
      where
        n  = VFun.name g
        QF : All (Qg n) (funC g)
        QF = ((λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) }))
             ∷ Data.List.Relation.Unary.All.map (q-b n) (FO.restO g (allF-zip g (under (free n) g (λ t → freeF-all free g (∨-not (free n) hg t))) sg))
        ks : All Keeps (Data.List.drop 1 (funC g))
        ks = Data.List.Relation.Unary.All.zipWith
               (λ {y} (ne , ow) → keep y ne (λ m lm → let (t , q′) = OwnL.own-f ow m lm in subst (λ l → (l ≡ᵇᴵ skip-label) ≡ false) (sym q′) (labOf-not-skip n t)))
               (EE.EN.restNE g , tail-all (funOwn g))
        own-at : ∀ q → owner-from o (funC g) q ≡ o-entry n
        own-at zero    = refl
        own-at (suc q) = o-keep (o-entry n) (Data.List.drop 1 (funC g)) ks q
        lab : ∀ l → names x ≡ just l → Σ ℕ λ t → l ≡ labOf n t
        lab l nm = seg-lab (funC g) (funOwn g) (funCl g tg) q l e nm
        ent : ∀ q {y} → fetch (funC g) q ≡ just y → ∀ m b → y ≡ instr-ctrl (c-entry m b) → free m ≡ false → Multiple (suc A) (suc b)
        ent zero    refl m b refl nf = subst (λ w → Multiple (suc A) (w + frOf g)) rg (rnd g sg nf)
        ent (suc q) f    m b refl nf = ⊥-elim (ne-ent (fetch-All {λ y → entry-of? y ≡ nothing} {Data.List.drop 1 (funC g)} {q} (EE.EN.restNE g) f))
          where ne-ent : entry-of? (instr-ctrl (c-entry m b)) ≡ nothing → ⊥
                ne-ent ()

    -- ★ main's code: main's (the start, then main's body)
    mainIns : ∀ q {x} → fetch sm q ≡ just x → owner-from o-start sm q ≡ o-start × Ins (VFun.name mainF) x
    mainIns zero    refl = refl , record { i-q = (λ _ ()) , (λ { (wd-push ()) ; (wd-pop _ ()) }) ; i-lab = λ l () ; i-ent = λ m b () }
    mainIns (suc q) {x} e =
      o-keep o-start bm ks q
      , record { i-q = fetch-All {Qg n} {bm} {q} QM e
               ; i-lab = λ l nm → seg-lab bm (bodyOwn mainF) (IF.bodyCl mainF mainF tm) q l e nm
               ; i-ent = λ m b ex _ → ⊥-elim (ne-ent m b ex (fetch-All {λ y → entry-of? y ≡ nothing} {bm} {q} bne e)) }
      where
        n   = VFun.name mainF
        bne = EE.EN.bodyNE mainF
        QM : All (Qg n) bm
        QM  = Data.List.Relation.Unary.All.map (q-b n) (FO.bodyO mainF (allF-zip mainF (under (free n) mainF (λ t → ⊥-elim (t≢f (trans (sym t) fm)))) sm₀))
        ks : All Keeps bm
        ks = Data.List.Relation.Unary.All.zipWith
               (λ {y} (ne , ow) → keep y ne (λ m lm → let (t , q′) = OwnL.own-f ow m lm in subst (λ l → (l ≡ᵇᴵ skip-label) ≡ false) (sym q′) (labOf-not-skip n t)))
               (bne , bodyOwn mainF)
        ne-ent : ∀ m b {y} → y ≡ instr-ctrl (c-entry m b) → entry-of? y ≡ nothing → ⊥
        ne-ent m b refl ()

    -- ★ the functions' code: each its own
    funsIns : ∀ gs → All (λ g → not (free (VFun.name g)) ∨ freeF free g ≡ true) gs → All (λ g → targetsF g ≡ true) gs
            → All (λ g → VFun.retw g ≡ 1) gs → All StackFree gs
            → ∀ o q {x} → fetch (funsC gs) q ≡ just x → Σ EntryId λ m → owner-from o (funsC gs) q ≡ o-entry m × Ins m x
    funsIns []       []       []       []       []       o q ()
    funsIns (g ∷ gs) (h ∷ hs) (t ∷ ts′) (r ∷ rs′) (w ∷ ws) o q e = go (fetch-split (funC g) (funsC gs) q e)
      where
        go : _ → Σ EntryId λ m → owner-from o (funsC (g ∷ gs)) q ≡ o-entry m × Ins m _
        go (inj₁ e′) = let (ow , ins) = funIns g h t r w o q e′ in VFun.name g , trans (o-pre o (funC g) (funsC gs) q e′) ow , ins
        go (inj₂ (q′ , eq , e′)) =
          let (m , ow , ins) = funsIns gs hs ts′ rs′ ws (ownAll o (funC g)) q′ e′
          in m , trans (cong (owner-from o (funsC (g ∷ gs))) eq) (trans (o-post o (funC g) (funsC gs) q′) ow) , ins

    -- ★★ every instruction of the image, at its owner's name
    nmAt : ℕ → EntryId
    nmAt p = nameO (VFun.name mainF) (owner-from o-start prog p)

    progIns : ∀ q {x} → fetch prog q ≡ just x → Ins (nmAt q) x
    progIns q {x} e = go (fetch-split sm (funsC VP) q e)
      where
        go : _ → Ins (nmAt q) x
        go (inj₁ e′) = subst (λ o → Ins (nameO (VFun.name mainF) o) x)
                         (sym (trans (o-pre o-start sm (funsC VP) q e′) (proj₁ (mainIns q e′)))) (proj₂ (mainIns q e′))
        go (inj₂ (q′ , eq , e′)) =
          let (m , ow , ins) = funsIns VP (tail-hall hall) ts rs ss (ownAll o-start sm) q′ e′
          in subst (λ o → Ins (nameO (VFun.name mainF) o) x)
               (sym (trans (cong (owner-from o-start prog) eq) (trans (o-post o-start sm (funsC VP) q′) ow))) ins
          where tail-hall : ∀ {P : VFun ℕ → Set} {y ys} → All P (y ∷ ys) → All P ys
                tail-hall (_ ∷ a) = a

    -- the start is at 0 only
    start-at : ∀ p b r → fetch prog p ≡ just (instr-ctrl (c-start b r)) → p ≡ 0
    start-at = EE.em-start mainF VP

    -- nothing falls into an entry
    guard : Once.LinCore.VCode.Image.Guarded.GuardAtT fmt {FS} prog
    guard = GD.em-guard mainF VP tm ts

    -- ★★★ THE IMAGE'S LEAF POINTS: its free functions' code
    leafAt : ℕ → Bool
    leafAt p = free (nmAt p)

    lf-entry : ∀ p m b → fetch prog p ≡ just (instr-ctrl (c-entry m b)) → leafAt p ≡ false → Multiple (suc A) (suc b)
    lf-entry p m b e lk =
      Ins.i-ent (progIns p e) m b refl (trans (cong (λ o → free (nameO (VFun.name mainF) o)) (sym (o-ent o-start prog p e))) lk)

    lf-start : ∀ p b r → fetch prog p ≡ just (instr-ctrl (c-start b r)) → (leafAt p ≡ false) × Multiple (suc A) b
    lf-start p b r e = at0 p (start-at p b r e) e
      where
        at0 : ∀ p → p ≡ 0 → fetch prog p ≡ just (instr-ctrl (c-start b r)) → (leafAt p ≡ false) × Multiple (suc A) b
        at0 .0 refl refl = fm , subst (λ w → Multiple (suc A) (w + frOf mainF)) rm (rnd mainF sm₀ fm)

    lf-clos : ∀ p → fetch prog p ≡ just instr-call-closure → leafAt p ≡ false
    lf-clos p e = Ins.i-q (progIns p e)

    lf-sigop : ∀ p {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si) → fetch prog p ≡ just (instr-sigop si) → leafAt p ≡ false
    lf-sigop p si ext e = Ins.i-q (progIns p e) ext

    lf-fn : ∀ p i f j → fetch prog p ≡ just i → FnCall i f → leafAt p ≡ true → find-fn prog f ≡ just j → leafAt j ≡ true
    lf-fn p i f j e c lp fj =
      trans (cong (λ o → free (nameO (VFun.name mainF) o)) (o-ent o-start prog j (proj₂ (find-entry-sound prog (e-fn f) j fj)))) (go c (Ins.i-q (progIns p e)) lp)
      where
        go : ∀ {i} → FnCall i f → Qg (nmAt p) i → free (nmAt p) ≡ true → free (e-fn f) ≡ true
        go fc-fn  q = proj₁ q f fc-fn
        go fc-top q = proj₁ q f fc-top

    -- a word is pushed or popped in a free function
    lf-words : ∀ p i → fetch prog p ≡ just i → Words i → leafAt p ≡ true
    lf-words p i e w = go w (Ins.i-q (progIns p e))
      where
        go : ∀ {i} → Words i → Qg (nmAt p) i → free (nmAt p) ≡ true
        go (wd-pop r refl)  q = proj₂ q (wd-pop r refl)
        go (wd-push p-push) q = proj₂ q (wd-push p-push)
        go (wd-push p-keep) q = proj₂ q (wd-push p-keep)
        go (wd-push p-at)   q = proj₂ q (wd-push p-at)

    -- a jump and the label it names are the same function's
    lf-jump : ∀ p i l j → fetch prog p ≡ just i → once-label-of i ≡ just l → find-label prog l ≡ just j → leafAt j ≡ leafAt p
    lf-jump p i l j e ol fl =
      let (t  , ep) = Ins.i-lab (progIns p e) l (ol-names i ol)
          (t′ , ej) = Ins.i-lab (progIns j (find-label-sound prog l j fl)) l refl
      in cong free (proj₁ (Once.LinCore.VCode.Emit.ImageFacts.labOf-inj fmt {FS} (nmAt j) (nmAt p) t′ t (trans (sym ej) ep)))

    -- what falls through stays in its function
    private
      guard-ne : ∀ p {i} → fetch prog p ≡ just i → Falls i
               → ∀ {x} → fetch prog (suc p) ≡ just x → entry-of? x ≡ nothing
      guard-ne p {i} e fa {x} ex = pick (entry-dec x)
        where
          no : ∀ {mi} → mi ≡ just i → Once.LinCore.VCode.Image.Guarded.IsGuard fmt {FS} mi → ⊥
          no refl (inj₁ (m , refl))        = proj₁ fa m refl
          no refl (inj₂ (inj₁ (b′ , refl))) = proj₁ (proj₂ fa) b′ refl
          no refl (inj₂ (inj₂ refl))        = proj₂ (proj₂ fa) refl
          suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
          suc-inj refl = refl
          pick : _ → entry-of? x ≡ nothing
          pick (inj₁ ne)            = ne
          pick (inj₂ (m , b , refl)) =
            let (q , sq , g) = guard (suc p) m b ex
            in ⊥-elim (no (subst (λ r → fetch prog r ≡ just i) (suc-inj sq) e) g)

      fall-at : ∀ p {i} → fetch prog p ≡ just i → Falls i
              → ∀ mx → fetch prog (suc p) ≡ mx → leafAt (suc p) ≡ leafAt p
      fall-at p e fa nothing  en = cong (λ o → free (nameO (VFun.name mainF) o)) (o-end o-start prog p en)
      fall-at p e fa (just x) ex =
        cong (λ o → free (nameO (VFun.name mainF) o))
          (trans (o-suc o-start prog p ex)
                 (keep x (guard-ne p e fa ex)
                       (λ m lm → let (t , q′) = Ins.i-lab (progIns (suc p) ex) m (ol-names x (lab-ol x lm))
                                 in subst (λ l → (l ≡ᵇᴵ skip-label) ≡ false) (sym q′) (labOf-not-skip (nmAt (suc p)) t))
                       (owner-from o-start prog p)))

    lf-fall : ∀ p i → fetch prog p ≡ just i → Falls i → leafAt (suc p) ≡ leafAt p
    lf-fall p i e fa = fall-at p e fa (fetch prog (suc p)) refl

    -- ★★★ the image's leaf points
    leaves : Leaves A prog
    leaves = record
      { leaf = leafAt ; lf-entry = lf-entry ; lf-start = lf-start ; lf-clos = lf-clos ; lf-fn = lf-fn ; lf-words = lf-words
      ; lf-sigop = lf-sigop ; lf-fall = lf-fall ; lf-jump = lf-jump }
