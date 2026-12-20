{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.TagJump:
-- Plan 0.159 (D802): a branch on the tag just written, in the joint.
--
-- `VCode.Compile.Emit.seqC`'s `vtag d t ⨾ brt d l₀ a₀ l₁ a₁`: the emission
-- reads the tag statically and emits the jump to the arm it picks
-- (`litC`: `pickL t`), the tag's own code dropped when the branch is the
-- name's only use (`once d`). Two VCode steps (the tag, the branch) against
-- one flat stretch: the tag's code or none, then the arm's jump
-- (`VCode.Emit.Jump.jump-tail`). The name, when not written, is no name the
-- arm reads (`memN d (jlive l a) ≡ false`, `VCode.Check.UsedOnce.dead-brt`):
-- the relation at the arm's head asks nothing of it.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.TagJump (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; module VBlock; vtag; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; none; module Walk)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; mem-unionˡ; mem-unionʳ; ≡ᵇ⇒≡′; live-def; ∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; mem-union)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp; module JumpBlock)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.LinCore.VCode.Emit.Into fmt {FS} using (module IntoStep; c-tag)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB; NoPtrStore)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; st-load; st-store)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-tag; module Words)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; tag-test)
open FlatState using (floc; falloc; fpc)

module JointTagJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets; set; run; outOf; stepI; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; step-eq; vm-runs; Ends; FallAt; fall-++; Defined; into-all; set-same; set-other; SlotsOK; slots-keep)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (JumpAt; JumpSt; jump-tail; jump-eq)
  open JointBrK ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit bufit
    using (Arm; module Arm; Kept; module Kept; moves-kept; one-≤)
  open Rel ldConst using (MemRel; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (rel-regs)
  open IntoStep ldConst k ro B owner fb col us using (vtag-step; run-const)
  open Words ldConst using (run-hns)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (jumpTo; movesTo; codeC; litC; insC; pickL; once; consT)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open OnWalk LI Pm col using (def-sep)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)

  private
    ne-B : ∀ c → slot k B c ≡ B → ⊥
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

    t≢f : true ≡ false → ⊥
    t≢f ()

    ∨-f : ∀ b → b ∨ false ≡ true → b ≡ true
    ∨-f true  _ = refl
    ∨-f false ()

  -- ★ the two steps, the tag's code or none, the arm's jump
  module TagAt (d t d′ l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp)
               (fs : FlatState) (Rn : Run (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st) fs)
               (dd : (d ≡ᵇ d′) ≡ true) where
    σ  = vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st
    I  = instr-load (s-tag t) Output
    m′ = run I m
    w  = outOf m′
    e′ = set e d w
    σ₁ = vstate frm bl (brt d′ l₀ a₀ l₁ a₁) e′ m′ st
    l  = pickL t l₀ l₁
    a  = pickL t a₀ a₁
    nx = Run.nx Rn
    mL = Run.lab Rn
    D  = Run.D Rn
    D′ = unionN (d ∷ []) D
    Lb = proj₁ (walk (brt d′ l₀ a₀ l₁ a₁))
    Lσ = proj₁ (walk (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁))
    dq : d ≡ d′
    dq = ≡ᵇ⇒≡′ dd

    -- the VCode machine: the tag named, then the arm the tag picks
    mq : m′ ≡ mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Tag t) }) (Mem.alloc m)
    mq = run-const (c-tag t) m
    wq : w ≡ SV-Tag t
    wq = cong outOf mq
    h₁ : LocState.halted (Mem.loc m′) ≡ false
    h₁ = trans (cong (λ z → LocState.halted (Mem.loc z)) mq) (vm-runs Rn)
    s₁ : stepS VP σ ≡ σ₁
    s₁ = step-eq refl (vm-runs Rn)
    ed₀ : e′ d ≡ just w
    ed₀ = set-same e d w
    ed : e′ d′ ≡ just w
    ed = subst (λ z → e′ z ≡ just w) dq ed₀

    K₁ : Bool → VState
    K₁ z = if z then jumpS σ₁ l₀ a₀ else jumpS σ₁ l₁ a₁
    pick : ∀ t′ → Data.Maybe.maybe′ K₁ (faultS σ₁) (tag-test (just (SV-Tag t′))) ≡ jumpS σ₁ (pickL t′ l₀ l₁) (pickL t′ a₀ a₁)
    pick zero    = refl
    pick (suc _) = refl
    s₂J : stepS VP σ₁ ≡ jumpS σ₁ l a
    s₂J = trans (step-eq refl h₁)
            (trans (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ K₁ (faultS σ₁) (tag-test (just x′))) (record σ₁ { vmem = faultM m′ })) ed)
                   (trans (cong (λ x′ → Data.Maybe.maybe′ K₁ (faultS σ₁) (tag-test (just x′))) wq) (pick t)))

    -- the code: the tag's or none, then the jump
    pre : Bool → List AbstractInstr
    pre b = if b then [] else insC (vtag d t)
    code-eq : proj₁ (codeC ps nx mL (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁)) ≡ pre (once d) ++ jumpTo ps nx l a
    code-eq = cong (λ b → proj₁ (if b then litC ps nx mL d t l a else consT (insC (vtag d t)) (codeC ps nx mL (brt d′ l₀ a₀ l₁ a₁)))) dd
    at₀ : At image (fpc fs) (pre (once d) ++ jumpTo ps nx l a)
    at₀ = subst (At image (fpc fs)) code-eq (Run.at Rn)
    bel₀ : All Bl (pre (once d) ++ jumpTo ps nx l a)
    bel₀ = subst (All Bl) code-eq (Run.bel Rn)
    fall₀ : FallAt (fpc fs) nx (pre (once d) ++ jumpTo ps nx l a)
    fall₀ = subst (FallAt (fpc fs) nx) code-eq (Run.fall Rn)

    -- the branch's live names: its arms', the tag's
    side : ∀ n t′ → memN n (jlive (pickL t′ l₀ l₁) (pickL t′ a₀ a₁)) ≡ true → memN n (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ true
    side n zero    q = mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) q
    side n (suc _) q = mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) q
    lb : ∀ n → memN n (jlive l a) ≡ true → memN n Lb ≡ true
    lb n mn = mem-unionʳ n (d′ ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (side n t mn)
    -- … live before the tag, but the tag's name
    lσ : ∀ n → memN n (jlive l a) ≡ true → n ≢ d → memN n Lσ ≡ true
    lσ n mn ne = live-def [] Lb d n (lb n mn) ne

    -- the definedness past the tag
    defd₁ : codeD D′ (brt d′ l₀ a₀ l₁ a₁) ≡ true
    defd₁ = Run.defd Rn
    jdBy : ∀ t′ → jumpD D′ (pickL t′ l₀ l₁) (pickL t′ a₀ a₁) ≡ true
    jdBy zero    = ∧-l (jumpD D′ l₀ a₀) (∧-r (memN d′ D′) defd₁)
    jdBy (suc _) = ∧-r (jumpD D′ l₀ a₀) (∧-r (memN d′ D′) defd₁)
    dfnIn : ∀ n → n ≢ d → (memN n (d ∷ []) ≡ true) ⊎ (memN n D ≡ true) → Σ _ λ w′ → e′ n ≡ just w′
    dfnIn n ne (inj₁ q) = ⊥-elim (ne (≡ᵇ⇒≡′ (∨-f (n ≡ᵇ d) q)))
    dfnIn n ne (inj₂ q) = proj₁ (Run.dfn Rn n q) , trans (set-other e d w n ne) (proj₂ (Run.dfn Rn n q))
    dfnBy : ∀ n → memN n D′ ≡ true → Dec (n ≡ d) → Σ _ λ w′ → e′ n ≡ just w′
    dfnBy n mn (yes p) = w , subst (λ z → e′ z ≡ just w) (sym p) ed₀
    dfnBy n mn (no ¬p) = dfnIn n ¬p (mem-union n (d ∷ []) D mn)
    dfn : Defined e′ D′
    dfn n mn = dfnBy n mn (n Data.Nat.≟ d)
    nsBy : ∀ n w′ → e′ n ≡ just w′ → Dec (n ≡ d) → NS w′
    nsBy n w′ en (yes p) = subst NS (just-injective (trans (sym (subst (λ z → e′ z ≡ just w) (sym p) ed₀)) en))
                             (subst NS (sym wq) ns-tag)
    nsBy n w′ en (no ¬p) = Run.ns Rn n w′ (trans (sym (set-other e d w n ¬p)) en)

    -- ★ the jump's state, from the flat state past the tag's code
    JS : ∀ fs₁ → MemRel B m′ fs₁ → LocState.halted (floc fs₁) ≡ false → SlotsOK fs₁
       → NamesAt e′ fs₁ (jlive l a) → JumpSt e′ m′ fs₁ l a
    JS fs₁ R h sl nm = record
      { rel = R ; runs = h ; slots = sl ; names = nm ; D = D′ ; jd = jdBy t ; dfn = dfn ; ns = λ n w′ en → nsBy n w′ en (n Data.Nat.≟ d)
      ; hns = run-hns I (Mem.loc m) (Mem.alloc m) (Run.hns Rn) (λ H′ → H′) }

    Goal : (Q : FlatState → Set) → Set
    Goal Q = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Ends (stepS VP σ₁) fs′ × 1 ≤ chain-ctrls ch × Q fs′

    -- the branch's step: the arm's block, its parameters bound
    s₂ : (Ar : Arm bl e′ l a) → stepS VP σ₁ ≡ vstate frm bl (VBlock.body (Arm.blk Ar)) (sets e′ (VBlock.params (Arm.blk Ar)) (Arm.wds Ar)) m′ st
    s₂ Ar = trans s₂J (jump-eq σ₁ l a (Arm.bq Ar) (Arm.g Ar))

    -- ★ the arm, from the flat state past the tag's code
    viaJump : (Ar : Arm bl e′ l a) → ∀ {Q} → Kept Q → 0 < B → ∀ fs₁ {M₁} → FlatSteps image M₁ fs fs₁ → JumpAt e′ m′ fs₁ l a → Q fs₁ → Goal Q
    viaJump Ar {Q} KQ bp fs₁ {M₁} c₁ JA q₁ =
      let T = jump-tail l a frm bl e′ m′ st fs₁ {Arm.blk Ar} {Arm.wds Ar} (Arm.g Ar) (Arm.BA Ar) JA (Arm.lp Ar)
                (Data.Nat.Properties.m≤n⇒m≤1+n (Arm.lb Ar))
          c₂ = proj₁ (proj₂ (proj₂ T))
      in M₁ + proj₁ T , proj₁ (proj₂ T) , FlatSteps-++ c₁ c₂
         , inj₁ (subst (λ σ₀ → Run σ₀ (proj₁ (proj₂ T))) (sym (s₂ Ar))
                       (proj₁ (proj₂ (proj₂ (proj₂ T)))))
         , subst (1 ≤_) (sym (chain-ctrls-++ c₁ c₂)) (one-≤ (chain-ctrls c₁) _ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
         , subst Q (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
             (Kept.k-pc KQ _ _ (moves-kept KQ bp l a fs₁ (Arm.lb Ar) (++⁻ˡ (movesTo ps l a) (++⁻ʳ (pre (once d)) bel₀)) q₁))

    -- ★ the tag not written: the flat state as it was, the name no name the arm reads
    module Skip (od : once d ≡ true) (dead : memN d (jlive l a) ≡ false) where
      R₀ : MemRel B m′ fs
      R₀ = subst (λ z → MemRel B z fs) (sym mq) (rel-regs _ (Run.rel Rn))
      nd : ∀ n → memN n (jlive l a) ≡ true → n ≢ d
      nd n mn p = t≢f (trans (sym (subst (λ z → memN z (jlive l a) ≡ true) p mn)) dead)
      nm : NamesAt e′ fs (jlive l a)
      nm n mn x ex = Run.names Rn n (lσ n mn (nd n mn)) x (trans (sym (set-other e d w n (nd n mn))) ex)
      JA : JumpAt e′ m′ fs l a
      JA = record { js = JS fs R₀ (Run.runs Rn) (Run.slots Rn) nm ; nx = nx
                  ; at = subst (λ b → At image (fpc fs) (pre b ++ jumpTo ps nx l a)) od at₀
                  ; fall = λ _ → subst (λ b → FallAt (fpc fs) nx (pre b ++ jumpTo ps nx l a)) od fall₀
                  ; bel = ++⁻ʳ (pre (once d)) bel₀ }
      go : (Ar : Arm bl e′ l a) → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
      go Ar KQ q₀ bp = viaJump Ar KQ bp fs FlatStepsAPI.[] JA q₀

    -- ★ the tag written: its code, then the jump
    module Write (od : once d ≡ false) where
      T = insC (vtag d t)
      at₁ : At image (fpc fs) (T ++ jumpTo ps nx l a)
      at₁ = subst (λ b → At image (fpc fs) (pre b ++ jumpTo ps nx l a)) od at₀
      fall₁ : FallAt (fpc fs) nx (T ++ jumpTo ps nx l a)
      fall₁ = subst (λ b → FallAt (fpc fs) nx (pre b ++ jumpTo ps nx l a)) od fall₀
      F = straight-flat T fs (λ _ → At-++ˡ image (fpc fs) T (jumpTo ps nx l a) at₁)
            (into-all d (s-tag t) (st-load (s-tag t) _) (st-load (s-tag t) _) (st-store Output _))
            (into-all d (s-tag t) (kp-load (s-tag t) _) (kp-load (s-tag t) _) (kp-store Output _))
      fs₁ = runS T fs
      sep = proj₁ (def-sep (vtag d t) (brt d′ l₀ a₀ l₁ a₁) d refl refl (Run.apartC Rn))
      post = vtag-step d t e m fs {Lσ} {jlive l a} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) (Run.names Rn)
               (λ n mn ne → lσ n mn ne) (λ n mn ne → sep n (lb n mn) ne)
      h₂ = proj₂ (proj₂ post)
      pc₁ : fpc fs₁ ≡ fpc fs + length T
      pc₁ = Flat.e-pc F h₂
      JA : JumpAt e′ m′ fs₁ l a
      JA = record { js = JS fs₁ (proj₁ post) h₂ (slots-keep (Flat.e-slots F) (Flat.e-saved F) (Run.slots Rn)) (proj₁ (proj₂ post)) ; nx = nx
                  ; at = subst (λ p → At image p (jumpTo ps nx l a)) (sym pc₁) (At-++ʳ image (fpc fs) T (jumpTo ps nx l a) at₁)
                  ; fall = λ _ → subst (λ p → FallAt p nx (jumpTo ps nx l a)) (sym pc₁) (fall-++ (fpc fs) nx T (jumpTo ps nx l a) fall₁)
                  ; bel = ++⁻ʳ (pre (once d)) bel₀ }
      go : (Ar : Arm bl e′ l a) → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
      go Ar KQ q₀ bp =
        viaJump Ar KQ bp fs₁ (Flat.e-chain F) JA
          (Kept.k-run KQ T fs
            (into-all d (s-tag t) (kp-load (s-tag t) _) (kp-load (s-tag t) _) (kp-store Output _))
            (into-all {Free} d (s-tag t) (λ _ _ → tt) (λ _ _ → tt) (λ _ _ → tt))
            (into-all {FreeB B} d (s-tag t) (λ _ _ → tt) (λ _ _ → tt) (λ _ _ → ne-B (col d)))
            (into-all {NoPtrStore} d (s-tag t) tt tt tt)
            (subst (λ b → All Bl (pre b)) od (++⁻ˡ (pre (once d)) bel₀)) q₀)

    -- ★ by the emission's choice
    tagBy : ∀ b → once d ≡ b → (once d ≡ true → memN d (jlive l a) ≡ false) → (Ar : Arm bl e′ l a) → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
    tagBy true  od dead Ar KQ q₀ bp = Skip.go od (dead od) Ar KQ q₀ bp
    tagBy false od dead Ar KQ q₀ bp = Write.go od Ar KQ q₀ bp

    tagJ : (once d ≡ true → memN d (jlive l a) ≡ false) → (Ar : Arm bl e′ l a) → ∀ {Q} → Kept Q → Q fs → 0 < B → Goal Q
    tagJ = tagBy (once d) refl
