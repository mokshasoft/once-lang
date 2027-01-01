-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.ZfJoin — plan 0.159, decision B: ★ THE ROUTE'S RECORD OF AN IMAGE, AT THE
-- IMAGE'S `zfJoin` (`VCode.Compile.ZfJoin`, the file's first pass: `Compile.ImageAndFile.joinV`).
--
-- Everything the route reads of an image (`Apex.ImageInterface.ImageCore`) holds of its rewrite, at the
-- machine's memop flag: the rewrite is pointwise (`ZfJoinLaws.Same`), so
--   * the flat theorem: its run is the original's, state for state (`ZfJoinLaws.Run`);
--   * `Emitted`: an instruction of the result that is no compare with 0 is the original's, and back
--     (`fetch-back`, `fetch-fwd`); labels and entries are kept; the compare with 0 is of the register whose zero
--     test the flags hold (`zfJoin-guard`);
--   * its op calls, record words, symbols and compares' operands the original's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; ExtMiss)
open import Once.Target.Backend using (Backend)

module Once.LinCore.Apex.Arch.ZfJoin {o : CanonicalName} {B : Backend} (A : ArchSim o B) where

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
open import Once.LinCore.VCode.Compile.ZfJoin using (zfJoin; zfFrom; NotZfI)
import Once.CCC.Machine.LeafPoints
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Codegen.AllocExpandEmitted
import Once.LinCore.VCode.Compile.ZfJoinLaws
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

open FlatMachine {FS} using (fetch; find-entry; find-fn; find-thunk; find-label; label-of?; entry-of?)
open import Once.CCC.Machine.ZeroFlag using (ZfGuard; after)
open Once.LinCore.VCode.Compile.ZfJoinLaws {FS}
  using (Same; same-≡; same-zf; zfFrom-pw; zfJoin-pw; fetch-back; fetch-fwd; fetch-pair; all-pw; sig-back; zfJoin-guard; module Run)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted; module Emitted; GuardAt)
open Once.CCC.Machine.LeafPoints {FS} using (Leaves; module Leaves; Falls; Words; wd-push; wd-pop)
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)
open Once.LinCore.LabelsC (fs-numerics FS) (fs-ffi FS) bw using (module LabsC)
open LabsC {FS} using (Labs; lab; Ents; ent)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open Once.LinCore.Jumps (fs-numerics FS) (fs-ffi FS) bw using (jmp; Jmps)

------------------------------------------------------------------------
-- the run's facts
------------------------------------------------------------------------

shows-pw : ∀ {t t′} → Pointwise (Same M) t t′ → ∀ {s q} → FlatShows FS t s q → FlatShows FS t′ s q
shows-pw {t} {t′} pw {s} fi k =
  let (j , kj , N , ev , ct) = fi k
  in j , kj , N , trans (Run.events-same pw (suc N) s) ev , (λ e → subst (k ≤_) (sym (Run.ctrls-same pw (suc N) s)) (ct e))

------------------------------------------------------------------------
-- `Emitted`
------------------------------------------------------------------------

private
  falls-same : ∀ {i i′} → Same M i i′ → Falls i′ → Falls i
  falls-same same-≡        f = f
  falls-same (same-zf _ _) f = (λ l ()) , (λ b ()) , (λ ())

  label-same : ∀ {i i′} → Same M i i′ → once-label-of i ≡ once-label-of i′
  label-same same-≡        = refl
  label-same (same-zf _ _) = refl

  fall-pw : ∀ {t t′} → Pointwise (Same M) t t′ → ∀ {A} (L : Leaves A t) → ∀ k i′ → fetch t′ k ≡ just i′ → Falls i′
          → Leaves.leaf L (suc k) ≡ Leaves.leaf L k
  fall-pw pw L k i′ e f =
    let (i , fi , s) = fetch-pair pw k e in Leaves.lf-fall L k i fi (falls-same s f)

  jump-pw : ∀ {t t′} → Pointwise (Same M) t t′ → ∀ {A} (L : Leaves A t) → ∀ k i′ l j → fetch t′ k ≡ just i′ → once-label-of i′ ≡ just l
          → find-label t′ l ≡ just j → Leaves.leaf L j ≡ Leaves.leaf L k
  jump-pw pw L k i′ l j e ol fl =
    let (i , fi , s) = fetch-pair pw k e in Leaves.lf-jump L k i l j fi (trans (label-same s) ol) (trans (Run.fl pw l) fl)

leaves-pw : ∀ {t t′} → Pointwise (Same M) t t′ → ∀ {A} → Leaves A t → Leaves A t′
leaves-pw pw L = record
  { leaf     = Leaves.leaf L
  ; lf-entry = λ k m b e → Leaves.lf-entry L k m b (fetch-back pw k e tt)
  ; lf-start = λ k b r e → Leaves.lf-start L k b r (fetch-back pw k e tt)
  ; lf-clos  = λ k e → Leaves.lf-clos L k (fetch-back pw k e tt)
  ; lf-fn    = λ { k i f j e fc-fn  l fj → Leaves.lf-fn L k i f j (fetch-back pw k e tt) fc-fn l (trans (Run.fe pw (e-fn f)) fj)
                 ; k i f j e fc-top l fj → Leaves.lf-fn L k i f j (fetch-back pw k e tt) fc-top l (trans (Run.fe pw (e-fn f)) fj) }
  ; lf-sigop = λ k si x e → Leaves.lf-sigop L k si x (fetch-back pw k e tt)
  ; lf-fall  = fall-pw pw L
  ; lf-words = λ { k i e w@(wd-push p-push) → Leaves.lf-words L k i (fetch-back pw k e tt) w
                 ; k i e w@(wd-push p-keep) → Leaves.lf-words L k i (fetch-back pw k e tt) w
                 ; k i e w@(wd-push p-at)   → Leaves.lf-words L k i (fetch-back pw k e tt) w
                 ; k i e w@(wd-pop r refl)  → Leaves.lf-words L k i (fetch-back pw k e tt) w }
  ; lf-jump  = jump-pw pw L
  }

private
  guard-fwd : ∀ {t t′} → Pointwise (Same M) t t′ → ∀ p
            → Σ ℕ (λ q → (p ≡ suc q) × ((Σ LabelId (λ m → fetch t q ≡ just (instr-ctrl (c-jmp m))))
                                        ⊎ (Σ ℕ (λ b → fetch t q ≡ just (instr-ctrl (c-ret b))))
                                        ⊎ (fetch t q ≡ just (instr-ctrl c-leave))))
            → Σ ℕ (λ q → (p ≡ suc q) × ((Σ LabelId (λ m → fetch t′ q ≡ just (instr-ctrl (c-jmp m))))
                                        ⊎ (Σ ℕ (λ b → fetch t′ q ≡ just (instr-ctrl (c-ret b))))
                                        ⊎ (fetch t′ q ≡ just (instr-ctrl c-leave))))
  guard-fwd pw p (q , e , inj₁ (m , f))          = q , e , inj₁ (m , fetch-fwd pw q f tt)
  guard-fwd pw p (q , e , inj₂ (inj₁ (b , f))) = q , e , inj₂ (inj₁ (b , fetch-fwd pw q f tt))
  guard-fwd pw p (q , e , inj₂ (inj₂ f))        = q , e , inj₂ (inj₂ (fetch-fwd pw q f tt))

emitted-pw : ∀ {t t′} → Pointwise (Same M) t t′ → Emitted t → ZfGuard t′ → Emitted t′
emitted-pw pw E zg = record
  { em-budget = Emitted.em-budget E
  ; em-zero   = fetch-fwd pw 0 (Emitted.em-zero E) tt
  ; em-start  = λ k b r e → Emitted.em-start E k b r (fetch-back pw k e tt)
  ; em-image  = all-pw (λ _ _ _ → tt) pw (Emitted.em-image E)
  ; em-covered = all-pw (λ _ _ _ → tt) pw (Emitted.em-covered E)
  ; em-alloc  = all-pw (λ _ _ _ → tt) pw (Emitted.em-alloc E)
  ; em-tags   = all-pw (λ _ _ _ → tt) pw (Emitted.em-tags E)
  ; em-calls  = λ { k i f e fc-fn  → let (j , fj) = Emitted.em-calls E k i f (fetch-back pw k e tt) fc-fn in j , trans (sym (Run.fe pw (e-fn f))) fj
                  ; k i f e fc-top → let (j , fj) = Emitted.em-calls E k i f (fetch-back pw k e tt) fc-top in j , trans (sym (Run.fe pw (e-fn f))) fj }
  ; em-code   = λ p ℓ r e → let (j , fj) = Emitted.em-code E p ℓ r (fetch-back pw p e tt) in j , trans (sym (Run.fe pw (e-thunk ℓ))) fj
  ; em-guard  = λ p ℓ bb e → guard-fwd pw p (Emitted.em-guard E p ℓ bb (fetch-back pw p e tt))
  ; em-leaves = leaves-pw pw (Emitted.em-leaves E)
  ; em-zf     = zg
  }

------------------------------------------------------------------------
-- the symbol invariants
------------------------------------------------------------------------

private
  lab-same : ∀ {i i′} → Same M i i′ → label-of? i ≡ label-of? i′
  lab-same same-≡        = refl
  lab-same (same-zf _ _) = refl

  ent-same : ∀ {i i′} → Same M i i′ → entry-of? i ≡ entry-of? i′
  ent-same same-≡        = refl
  ent-same (same-zf _ _) = refl

  jmp-same : ∀ {i i′} → Same M i i′ → jump-of i ≡ jump-of i′
  jmp-same same-≡        = refl
  jmp-same (same-zf _ _) = refl

labs-pw : ∀ {t t′} → Pointwise (Same M) t t′ → Labs t ≡ Labs t′
labs-pw []                    = refl
labs-pw (_∷_ {y = y} s pw)    = trans (cong (λ ml → lab ml _) (lab-same s)) (cong (lab (label-of? y)) (labs-pw pw))

ents-pw : ∀ {t t′} → Pointwise (Same M) t t′ → Ents t ≡ Ents t′
ents-pw []                    = refl
ents-pw (_∷_ {y = y} s pw)    = trans (cong (λ me → ent me _) (ent-same s)) (cong (ent (entry-of? y)) (ents-pw pw))

jmps-pw : ∀ {t t′} → Pointwise (Same M) t t′ → Jmps t ≡ Jmps t′
jmps-pw []                    = refl
jmps-pw (_∷_ {y = y} s pw)    = trans (cong (λ mj → jmp mj _) (jmp-same s)) (cong (jmp (jump-of y)) (jmps-pw pw))

module Syms (bs : List Once.Arith.Machine.IR.ArithBlock) (b : ℕ) {T T′ : AbstractTrace} (pw : Pointwise (Same M) T T′) where
  private
    module I  = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS} bs b T
    module I′ = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS} bs b T′

    ipw : Pointwise (Same M) I.image I′.image
    ipw = same-≡ ∷ pw

    fe : ∀ e → find-entry I.image e ≡ find-entry I′.image e
    fe = Run.fe ipw

  -- an instruction's references, in the original, are the result's (by the instruction's form, as `RefI`)
  refI : ∀ i → I.RefI i → I′.RefI i
  refI (instr-ctrl (c-call-fn f))          (n , (k , e)) = n , (k , trans (sym (fe (e-fn f))) e)
  refI (instr-ctrl (c-call-top f))         (n , (k , e)) = n , (k , trans (sym (fe (e-fn f))) e)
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
  refI (instr-load (s-code ℓ) _)           (k , e) = k , trans (sym (fe (e-thunk ℓ))) e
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
    refs-pw : ∀ {t t′} → Pointwise (Same M) t t′ → All I.RefI t → All I′.RefI t′
    refs-pw []                   []       = []
    refs-pw (same-≡ ∷ p)         (r ∷ rs) = refI _ r ∷ refs-pw p rs
    refs-pw (same-zf _ _ ∷ p)    (r ∷ rs) = tt ∷ refs-pw p rs

  syms-pw : I.SymInv → I′.SymInv
  syms-pw S = record
    { labs-shape = subst (All _) (labs-pw ipw) (I.SymInv.labs-shape S)
    ; ents-shape = subst (All _) (ents-pw ipw) (I.SymInv.ents-shape S)
    ; labs-dst   = subst (AllPairs _) (labs-pw ipw) (I.SymInv.labs-dst S)
    ; ents-dst   = subst (AllPairs _) (ents-pw ipw) (I.SymInv.ents-dst S)
    ; jumps-in   = subst₂ (λ L J → All (λ l → l ∈ L) J) (labs-pw ipw) (jmps-pw ipw) (I.SymInv.jumps-in S)
    ; refs       = refs-pw pw (I.SymInv.refs S)
    }

-- an image's external op calls miss a table when the original's do
-- (spelled without the private names: a user's image may be the compiler's, never unfolded, D700)
extMiss-pw : ∀ {P : Set} (env : _ → Maybe P) t → ExtMiss (ArchSim.FS A) env (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) t)
           → ExtMiss (ArchSim.FS A) env (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) (zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) t))
extMiss-pw env t h si k x e =
  let (k′ , f) = ∈-fetch (Rooms.room-checks (FrameSemantics.fs-rooms FS) t)
                   (Once.CCC.Codegen.AllocExpandEmitted.∈-room {FS} (FrameSemantics.fs-rooms FS) t
                     (sig-back (zfJoin-pw M t) si
                       (Once.CCC.Codegen.AllocExpandEmitted.room-sig {FS} (FrameSemantics.fs-rooms FS) (zfJoin M t) si
                         (fetch-∈ (Rooms.room-checks (FrameSemantics.fs-rooms FS) (zfJoin M t)) k e)))
                     (λ _ _ ()))
  in h si k′ x f

-- …and its externs are the original's
private
  ext-same : ∀ {i i′} → Same M i i′ → Once.CCC.Codegen.ImageExterns.ext-sym i ≡ Once.CCC.Codegen.ImageExterns.ext-sym i′
  ext-same same-≡        = refl
  ext-same (same-zf _ _) = refl

  ext-syms-pw : ∀ {t t′} → Pointwise (Same M) t t′ → Once.CCC.Codegen.ImageExterns.ext-syms t ≡ Once.CCC.Codegen.ImageExterns.ext-syms t′
  ext-syms-pw []       = refl
  ext-syms-pw (s ∷ pw) = cong₂ Data.List.Base._++_ (ext-same s) (ext-syms-pw pw)

externs-join : ∀ t → Once.CCC.Codegen.ImageExterns.image-externs (zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) t) ≡ Once.CCC.Codegen.ImageExterns.image-externs t
externs-join t = cong (λ xs → _ ∷ _ ∷ xs) (sym (ext-syms-pw (zfJoin-pw M t)))

------------------------------------------------------------------------
-- ★★ THE ROUTE'S RECORD AT THE REWRITE
------------------------------------------------------------------------

module _ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) where

  private
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf

  -- the rewrite's tail (the start is no writer: the rewrite of `shaped b t` is `shaped b` of it)
  joinTail : ℕ → AbstractTrace → AbstractTrace
  joinTail b t = zfFrom M (after nothing (instr-ctrl (c-start b start-stack-words))) t

  joinCore-pw : ∀ b t → Pointwise (Same M) (shaped b t) (shaped b (joinTail b t))
  joinCore-pw b t = same-≡ ∷ zfFrom-pw M (after nothing (instr-ctrl (c-start b start-stack-words))) t

  private
    named-pw : ∀ b t t′ → Pointwise (Same M) (shaped b t) (shaped b t′) → ∀ {X Y} (si : Once.SigOp.Info.SigOpInfo X Y)
             → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped b t′)
             → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped b t)
    named-pw b t t′ pw si m =
      Once.CCC.Codegen.AllocExpandEmitted.∈-room {FS} (FrameSemantics.fs-rooms FS) (shaped b t)
        (sig-back pw si (Once.CCC.Codegen.AllocExpandEmitted.room-sig {FS} (FrameSemantics.fs-rooms FS) (shaped b t′) si m)) (λ _ _ ())

  -- ★★ the record at the rewrite
  joinCore : ∀ {inl} → ImageCore A tbl ir bf inl → ImageCore A tbl ir bf inl
  joinCore C = record
    { budget     = ImageCore.budget C
    ; tail       = joinTail (ImageCore.budget C) (ImageCore.tail C)
    ; flat-sound = Run.sound-fwd (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) (ImageCore.flat-sound C)
    ; flat-ir    = shows-pw (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) {ArchSim.start A} {irProgram tbl ir} (ImageCore.flat-ir C)
    ; emitted    = emitted-pw (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) (ImageCore.emitted C)
                     (zfJoin-guard M (ImageCore.image C) (Emitted.em-zf (ImageCore.emitted C)))
    ; named-op   = λ si m → ImageCore.named-op C si
                     (named-pw (ImageCore.budget C) (ImageCore.tail C) _ (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) si m)
    ; no-lrec    = λ k w r e → ImageCore.no-lrec C k w r (fetch-back (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) k e tt)
    ; no-srec    = λ k w r e → ImageCore.no-srec C k w r (fetch-back (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) k e tt)
    ; no-list    = λ k l e → ImageCore.no-list C k l (fetch-back (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) k e tt)
    ; sym-inv    = Syms.syms-pw (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) (ImageCore.budget C)
                     (zfFrom-pw M (after nothing (instr-ctrl (c-start (ImageCore.budget C) start-stack-words))) (ImageCore.tail C)) (ImageCore.sym-inv C)
    ; core-fit   = all-pw (λ _ _ _ → tt) (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) (ImageCore.core-fit C)
    ; alloc-to   = all-pw (λ _ _ _ → tt) (joinCore-pw (ImageCore.budget C) (ImageCore.tail C)) (ImageCore.alloc-to C)
    }

  -- its image is the rewrite of the record's
  joinCore-image : ∀ {inl} (C : ImageCore A tbl ir bf inl) → ImageCore.image (joinCore C) ≡ zfJoin M (ImageCore.image C)
  joinCore-image C = refl
