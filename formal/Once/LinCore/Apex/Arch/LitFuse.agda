-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.LitFuse — plan 0.159 P1: ★ THE ROUTE'S RECORD OF AN IMAGE, AT THE IMAGE'S `fuse`
-- (`VCode.Compile.LitFuse`, the file's first pass: `Compile.ImageAndFile.joinV`).
--
-- Everything the route reads of an image (`Apex.ImageInterface.ImageCore`) holds of its rewrite, at the machine's
-- memop flag and the backend's register ops (`ArchSim.rsig-eq`, `rkill-eq`):
--   * the flat theorem: its run is the original's, chain for chain, with its events and control steps
--     (`LitFuseLaws.Run`, over the original's run invariant: `Emitted.em-image`, `em-guard`);
--   * `Emitted`: an instruction of the result that is no register op is the original's, and back (`kfetch-back`,
--     `kfetch-fwd`); labels and entries are kept; past a pair nothing is known of the flags (`fz-zf`);
--   * its op calls, record words, symbols and compares' operands the original's (a register op for a register op,
--     `LitFuseLaws.Kin`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; ExtMiss)
open import Once.Target.Backend using (Backend)

module Once.LinCore.Apex.Arch.LitFuse {o : CanonicalName} {B : Backend} (A : ArchSim o B) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; e-thunk)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Apex.ImageInterface using (ImageCore; module ImageCore; shaped)
import Once.LinCore.VCode.Compile.LitFuse
import Once.CCC.Machine.LeafPoints
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Codegen.AllocExpandEmitted
import Once.LinCore.VCode.Compile.LitFuseLaws
import Once.LinCore.ImageSyms
import Once.LinCore.LabelsC
import Once.LinCore.Jumps
import Once.LinCore.Bridge.Program.Build
import Once.SigOp.Info
import Once.CCC.Codegen.ImageExterns
import Data.List.Base
import Once.Arith.Machine.IR
import Once.LinCore.Compile.ImageAndFile
open import Once.LinCore.Apex.Arch.Image o A using (fetch-∈; ∈-fetch)
import Once.IR
import Once.IRTy

private
  FS = ArchSim.FS A
  M  = FrameSemantics.fs-memop FS
  RO = Backend.reg-ops B
  SZ = Backend.code-size B

-- the pass at the machine's flag
fuse : AbstractTrace → AbstractTrace
fuse = Once.LinCore.VCode.Compile.LitFuse.Pass.fuse M RO SZ

open FlatMachine {FS} using (fetch; find-entry; find-fn; find-thunk; find-label; label-of?; entry-of?)
open import Once.CCC.Machine.ZeroFlag using (ZfGuard)
open Once.LinCore.VCode.Compile.LitFuseLaws {FS} M RO SZ refl (ArchSim.rsig-eq A) (ArchSim.rkill-eq A)
  using (Fz; fz-∷; fuse-fz; fz-pw; fz-zf; Kin; kin-≡; kin-rs; kfetch-back; kfetch-fwd; kfetch-pair; all-kin; ksig-back; fl-go-fz; ft-go-fz; module Run)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted; module Emitted; GuardAt; reach-start)
open Once.CCC.Machine.LeafPoints {FS} using (Leaves; module Leaves; Falls; Words; wd-push; wd-pop)
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)
open Once.LinCore.LabelsC (fs-numerics FS) (fs-ffi FS) bw using (module LabsC)
open LabsC {FS} using (Labs; lab; Ents; ent)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open Once.LinCore.Jumps (fs-numerics FS) (fs-ffi FS) bw using (jmp; Jmps)

------------------------------------------------------------------------
-- `Emitted`
------------------------------------------------------------------------

private
  falls-kin : ∀ {i i′} → Kin i i′ → Falls i′ → Falls i
  falls-kin kin-≡  f = f
  falls-kin kin-rs f = (λ l ()) , (λ b ()) , (λ ())

  label-kin : ∀ {i i′} → Kin i i′ → once-label-of i ≡ once-label-of i′
  label-kin kin-≡  = refl
  label-kin kin-rs = refl

  fl : ∀ {t t′} → Fz t t′ → ∀ tg → find-label t tg ≡ find-label t′ tg
  fl f tg = fl-go-fz f tg 0

  fe : ∀ {t t′} → Fz t t′ → ∀ tg → find-entry t tg ≡ find-entry t′ tg
  fe f tg = ft-go-fz f tg 0

  fall-kin : ∀ {t t′} → Pointwise Kin t t′ → ∀ {A} (L : Leaves A t) → ∀ k i′ → fetch t′ k ≡ just i′ → Falls i′
           → Leaves.leaf L (suc k) ≡ Leaves.leaf L k
  fall-kin pw L k i′ e f = let (i , fi , s) = kfetch-pair pw k e in Leaves.lf-fall L k i fi (falls-kin s f)

  jump-kin : ∀ {t t′} (f : Fz t t′) → ∀ {A} (L : Leaves A t) → ∀ k i′ l j → fetch t′ k ≡ just i′ → once-label-of i′ ≡ just l
           → find-label t′ l ≡ just j → Leaves.leaf L j ≡ Leaves.leaf L k
  jump-kin f L k i′ l j e ol fj =
    let (i , fi , s) = kfetch-pair (fz-pw f) k e in Leaves.lf-jump L k i l j fi (trans (label-kin s) ol) (trans (fl f l) fj)

leaves-fz : ∀ {t t′} → Fz t t′ → ∀ {A} → Leaves A t → Leaves A t′
leaves-fz f L = record
  { leaf     = Leaves.leaf L
  ; lf-entry = λ k m b e → Leaves.lf-entry L k m b (kfetch-back pw k e tt)
  ; lf-start = λ k b r e → Leaves.lf-start L k b r (kfetch-back pw k e tt)
  ; lf-clos  = λ k e → Leaves.lf-clos L k (kfetch-back pw k e tt)
  ; lf-fn    = λ { k i g j e fc-fn  l fj → Leaves.lf-fn L k i g j (kfetch-back pw k e tt) fc-fn l (trans (fe f (e-fn g)) fj)
                 ; k i g j e fc-top l fj → Leaves.lf-fn L k i g j (kfetch-back pw k e tt) fc-top l (trans (fe f (e-fn g)) fj) }
  ; lf-sigop = λ k si x e → Leaves.lf-sigop L k si x (kfetch-back pw k e tt)
  ; lf-fall  = fall-kin pw L
  ; lf-words = λ { k i e w@(wd-push p-push) → Leaves.lf-words L k i (kfetch-back pw k e tt) w
                 ; k i e w@(wd-push p-keep) → Leaves.lf-words L k i (kfetch-back pw k e tt) w
                 ; k i e w@(wd-push p-at)   → Leaves.lf-words L k i (kfetch-back pw k e tt) w
                 ; k i e w@(wd-pop r refl)  → Leaves.lf-words L k i (kfetch-back pw k e tt) w }
  ; lf-jump  = jump-kin f L
  }
  where pw = fz-pw f

private
  guard-fwd : ∀ {t t′} → Pointwise Kin t t′ → ∀ p
            → Σ ℕ (λ q → (p ≡ suc q) × ((Σ LabelId (λ m → fetch t q ≡ just (instr-ctrl (c-jmp m))))
                                        ⊎ (Σ ℕ (λ b → fetch t q ≡ just (instr-ctrl (c-ret b))))
                                        ⊎ (fetch t q ≡ just (instr-ctrl c-leave))))
            → Σ ℕ (λ q → (p ≡ suc q) × ((Σ LabelId (λ m → fetch t′ q ≡ just (instr-ctrl (c-jmp m))))
                                        ⊎ (Σ ℕ (λ b → fetch t′ q ≡ just (instr-ctrl (c-ret b))))
                                        ⊎ (fetch t′ q ≡ just (instr-ctrl c-leave))))
  guard-fwd pw p (q , e , inj₁ (m , f))          = q , e , inj₁ (m , kfetch-fwd pw q f tt)
  guard-fwd pw p (q , e , inj₂ (inj₁ (b , f))) = q , e , inj₂ (inj₁ (b , kfetch-fwd pw q f tt))
  guard-fwd pw p (q , e , inj₂ (inj₂ f))        = q , e , inj₂ (inj₂ (kfetch-fwd pw q f tt))

emitted-fz : ∀ {t t′} → Fz t t′ → Emitted t → Emitted t′
emitted-fz f E = record
  { em-budget = Emitted.em-budget E
  ; em-zero   = kfetch-fwd pw 0 (Emitted.em-zero E) tt
  ; em-start  = λ k b r e → Emitted.em-start E k b r (kfetch-back pw k e tt)
  ; em-image  = all-kin (λ _ _ _ → tt) pw (Emitted.em-image E)
  ; em-covered = all-kin (λ _ _ _ → tt) pw (Emitted.em-covered E)
  ; em-alloc  = all-kin (λ _ _ _ → tt) pw (Emitted.em-alloc E)
  ; em-tags   = all-kin (λ _ _ _ → tt) pw (Emitted.em-tags E)
  ; em-calls  = λ { k i g e fc-fn  → let (j , fj) = Emitted.em-calls E k i g (kfetch-back pw k e tt) fc-fn in j , trans (sym (fe f (e-fn g))) fj
                  ; k i g e fc-top → let (j , fj) = Emitted.em-calls E k i g (kfetch-back pw k e tt) fc-top in j , trans (sym (fe f (e-fn g))) fj }
  ; em-code   = λ p ℓ r e → let (j , fj) = Emitted.em-code E p ℓ r (kfetch-back pw p e tt) in j , trans (sym (fe f (e-thunk ℓ))) fj
  ; em-guard  = λ p ℓ bb e → guard-fwd pw p (Emitted.em-guard E p ℓ bb (kfetch-back pw p e tt))
  ; em-leaves = leaves-fz f (Emitted.em-leaves E)
  ; em-zf     = fz-zf f (Emitted.em-zf E)
  }
  where pw = fz-pw f

------------------------------------------------------------------------
-- the symbol invariants
------------------------------------------------------------------------

private
  lab-kin : ∀ {i i′} → Kin i i′ → label-of? i ≡ label-of? i′
  lab-kin kin-≡  = refl
  lab-kin kin-rs = refl

  ent-kin : ∀ {i i′} → Kin i i′ → entry-of? i ≡ entry-of? i′
  ent-kin kin-≡  = refl
  ent-kin kin-rs = refl

  jmp-kin : ∀ {i i′} → Kin i i′ → jump-of i ≡ jump-of i′
  jmp-kin kin-≡  = refl
  jmp-kin kin-rs = refl

labs-kin : ∀ {t t′} → Pointwise Kin t t′ → Labs t ≡ Labs t′
labs-kin []                 = refl
labs-kin (_∷_ {y = y} s pw) = trans (cong (λ ml → lab ml _) (lab-kin s)) (cong (lab (label-of? y)) (labs-kin pw))

ents-kin : ∀ {t t′} → Pointwise Kin t t′ → Ents t ≡ Ents t′
ents-kin []                 = refl
ents-kin (_∷_ {y = y} s pw) = trans (cong (λ me → ent me _) (ent-kin s)) (cong (ent (entry-of? y)) (ents-kin pw))

jmps-kin : ∀ {t t′} → Pointwise Kin t t′ → Jmps t ≡ Jmps t′
jmps-kin []                 = refl
jmps-kin (_∷_ {y = y} s pw) = trans (cong (λ mj → jmp mj _) (jmp-kin s)) (cong (jmp (jump-of y)) (jmps-kin pw))

module Syms (bs : List Once.Arith.Machine.IR.ArithBlock) (b : ℕ) {T T′ : AbstractTrace} (f : Fz T T′) where
  private
    module I  = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS} bs b T using (RefI; SymInv; image; module SymInv)
    module I′ = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS} bs b T′ using (RefI; SymInv; image)

    ifz : Fz I.image I′.image
    ifz = fz-∷ f

    ipw : Pointwise Kin I.image I′.image
    ipw = fz-pw ifz

  -- an instruction's references, in the original, are the result's (by the instruction's form, as `RefI`)
  refI : ∀ i → I.RefI i → I′.RefI i
  refI (instr-ctrl (c-call-fn g))          (n , (k , e)) = n , (k , trans (sym (fe ifz (e-fn g))) e)
  refI (instr-ctrl (c-call-top g))         (n , (k , e)) = n , (k , trans (sym (fe ifz (e-fn g))) e)
  refI (instr-ctrl (c-push _))             x = x
  refI (instr-ctrl (c-pop _))              x = x
  refI (instr-ctrl (c-push-at _ _))        x = x
  refI (instr-ctrl (c-keep _))             x = x
  refI (instr-list _)                      x = x
  refI (instr-ctrl (c-label _))            x = x
  refI (instr-ctrl (c-jmp _))              x = x
  refI (instr-ctrl (c-branch-tag-zero _))  x = x
  refI (instr-ctrl (c-branch-reg _ _ _))   x = x
  refI (instr-ctrl (c-entry _ _))          x = x
  refI (instr-ctrl (c-ret _))              x = x
  refI (instr-ctrl (c-start _ _))          x = x
  refI (instr-ctrl c-leave)                x = x
  refI (instr-load (s-code ℓ) _)           (k , e) = k , trans (sym (fe ifz (e-thunk ℓ))) e
  refI (instr-load (s-word (p-rec _)) _)   x = x
  refI (instr-load (s-word (p-slot _)) _)  x = x
  refI (instr-load (s-word (p-at _ _)) _)  x = x
  refI (instr-load (s-reg _) _)            x = x
  refI (instr-load (s-addr-slot _) _)      x = x
  refI (instr-load (s-addr-at _ _) _)      x = x
  refI (instr-load (s-tag _) _)            x = x
  refI (instr-load (s-const _ _) _)        x = x
  refI (instr-store _ (p-rec _))           x = x
  refI (instr-store _ (p-slot _))          x = x
  refI (instr-store _ (p-at _ _))          x = x
  refI (instr-sigop _)                     x = x
  refI instr-call-closure                  x = x
  refI instr-save-closure-reg              x = x
  refI (instr-alloc-heap _ _)              x = x
  refI (instr-reg-op _)                    x = x
  refI (instr-free-heap _)                 x = x
  refI (instr-room _)                      x = x
  refI (instr-free-chain _ _ _)                x = x

  private
    refs-kin : ∀ {t t′} → Pointwise Kin t t′ → All I.RefI t → All I′.RefI t′
    refs-kin []            []       = []
    refs-kin (kin-≡ ∷ p)   (r ∷ rs) = refI _ r ∷ refs-kin p rs
    refs-kin (kin-rs ∷ p)  (r ∷ rs) = tt ∷ refs-kin p rs

  syms-fz : I.SymInv → I′.SymInv
  syms-fz S = record
    { labs-shape = subst (All _) (labs-kin ipw) (I.SymInv.labs-shape S)
    ; ents-shape = subst (All _) (ents-kin ipw) (I.SymInv.ents-shape S)
    ; labs-dst   = subst (AllPairs _) (labs-kin ipw) (I.SymInv.labs-dst S)
    ; ents-dst   = subst (AllPairs _) (ents-kin ipw) (I.SymInv.ents-dst S)
    ; jumps-in   = subst₂ (λ L J → All (λ l → l ∈ L) J) (labs-kin ipw) (jmps-kin ipw) (I.SymInv.jumps-in S)
    ; refs       = refs-kin (fz-pw f) (I.SymInv.refs S)
    }

-- an image's external op calls miss a table when the original's do
extMiss-fuse : ∀ {P : Set} (env : _ → Maybe P) t → ExtMiss (ArchSim.FS A) env (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) t)
             → ExtMiss (ArchSim.FS A) env (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) (fuse t))
extMiss-fuse env t h si k x e =
  let (k′ , f) = ∈-fetch (Rooms.room-checks (FrameSemantics.fs-rooms FS) t)
                   (Once.CCC.Codegen.AllocExpandEmitted.∈-room {FS} (FrameSemantics.fs-rooms FS) t
                     (ksig-back (fz-pw (fuse-fz t)) si
                       (Once.CCC.Codegen.AllocExpandEmitted.room-sig {FS} (FrameSemantics.fs-rooms FS) (fuse t) si
                         (fetch-∈ (Rooms.room-checks (FrameSemantics.fs-rooms FS) (fuse t)) k e)))
                     (λ _ _ ()))
  in h si k′ x f

-- …and its externs are the original's
private
  ext-kin : ∀ {i i′} → Kin i i′ → Once.CCC.Codegen.ImageExterns.ext-sym i ≡ Once.CCC.Codegen.ImageExterns.ext-sym i′
  ext-kin kin-≡  = refl
  ext-kin kin-rs = refl

  ext-syms-kin : ∀ {t t′} → Pointwise Kin t t′ → Once.CCC.Codegen.ImageExterns.ext-syms t ≡ Once.CCC.Codegen.ImageExterns.ext-syms t′
  ext-syms-kin []       = refl
  ext-syms-kin (s ∷ pw) = cong₂ Data.List.Base._++_ (ext-kin s) (ext-syms-kin pw)

externs-fuse : ∀ t → Once.CCC.Codegen.ImageExterns.image-externs (fuse t) ≡ Once.CCC.Codegen.ImageExterns.image-externs t
externs-fuse t = cong (λ xs → _ ∷ _ ∷ xs) (sym (ext-syms-kin (fz-pw (fuse-fz t))))

-- the rewrite of a shaped image is shaped (the start is no pair's)
fuse-shaped : ∀ b t → fuse (shaped b t) ≡ shaped b (fuse t)
fuse-shaped b []      = refl
fuse-shaped b (j ∷ t) = refl

------------------------------------------------------------------------
-- ★★ THE ROUTE'S RECORD AT THE REWRITE
------------------------------------------------------------------------

module _ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) where

  private
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf

    fz-shaped : ∀ b t → Fz (shaped b t) (shaped b (fuse t))
    fz-shaped b t = fz-∷ (fuse-fz t)

    named-fz : ∀ b t → ∀ {X Y} (si : Once.SigOp.Info.SigOpInfo X Y)
             → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped b (fuse t))
             → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped b t)
    named-fz b t si m =
      Once.CCC.Codegen.AllocExpandEmitted.∈-room {FS} (FrameSemantics.fs-rooms FS) (shaped b t)
        (ksig-back (fz-pw (fz-shaped b t)) si (Once.CCC.Codegen.AllocExpandEmitted.room-sig {FS} (FrameSemantics.fs-rooms FS) (shaped b (fuse t)) si m)) (λ _ _ ())

  -- ★★ the record at the rewrite
  fuseCore : ∀ {inl} → ImageCore A tbl ir bf inl → ImageCore A tbl ir bf inl
  fuseCore C = record
    { budget     = b
    ; tail       = fuse t
    ; flat-sound = R.sound-fwd refl rc
    ; flat-ir    = λ k → let (j , kj , N , ev , ct) = ImageCore.flat-ir C k
                         in j , kj , N , trans (R.events-same (suc N) (R.rel-start refl) rc) ev
                          , (λ e → subst (k ≤_) (sym (R.ctrls-same (suc N) (R.rel-start refl) rc)) (ct e))
    ; emitted    = emitted-fz F (ImageCore.emitted C)
    ; named-op   = λ si m → ImageCore.named-op C si (named-fz b t si m)
    ; no-lrec    = λ k w r e → ImageCore.no-lrec C k w r (kfetch-back (fz-pw F) k e tt)
    ; no-srec    = λ k w r e → ImageCore.no-srec C k w r (kfetch-back (fz-pw F) k e tt)
    ; no-list    = λ k l e → ImageCore.no-list C k l (kfetch-back (fz-pw F) k e tt)
    ; sym-inv    = Syms.syms-fz (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) b (fuse-fz t) (ImageCore.sym-inv C)
    ; core-fit   = all-kin (λ _ _ _ → tt) (fz-pw F) (ImageCore.core-fit C)
    ; alloc-to   = all-kin (λ _ _ _ → tt) (fz-pw F) (ImageCore.alloc-to C)
    }
    where
      b = ImageCore.budget C
      t = ImageCore.tail C
      F = fz-shaped b t
      E = ImageCore.emitted C
      module R = Run o (ArchSim.slot-size A) (ArchSim.word-eq A) F (Emitted.em-image E) (Emitted.em-guard E) using (ctrls-same; events-same; rel-start; sound-fwd)
      rc = reach-start (ArchSim.start A) (ArchSim.entry-like A) refl (ImageCore.flat-sound C)

  -- its image is the rewrite of the record's
  fuseCore-image : ∀ {inl} (C : ImageCore A tbl ir bf inl) → ImageCore.image (fuseCore C) ≡ fuse (ImageCore.image C)
  fuseCore-image C = sym (fuse-shaped (ImageCore.budget C) (ImageCore.tail C))
