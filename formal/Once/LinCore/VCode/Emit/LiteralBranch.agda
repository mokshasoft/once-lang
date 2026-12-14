{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.LiteralBranch — plan 0.159 L1: ★ A BRANCH ON THE TAG
-- JUST WRITTEN, against its code.
--
-- The emission (`VCode.Compile.Emit.litC`) codes `vtag t v ⨾ brt t l₀ a₀ l₁ a₁`
-- as the jump to the arm the tag picks (`pickL v`: the flat machine's
-- `tag-test`, 0 the first), the tag's own code first unless the branch is the
-- tag's one use (`once t`). Two VCode steps against that code:
--   * the tag's code `pre` (or none) brings the flat machine to the jump's
--     state at the tag's environment (`litAt`: a `JumpAt`): written, by the
--     tag's step (`vtag-step`); not written, the flat state as it was, the
--     names live at the jump not `t` (the program check, `FuseCheck.armsDead`,
--     which holds of every function: `Check.FusedLoad`);
--   * the VCode tag step, then the branch, which reads the tag and takes the
--     arm (`lit-steps`).
-- The jump's own proof (`JointJmp.jump-tail`) does the rest (`Assemble`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.LiteralBranch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Compile.Emit fmt using (pickL)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; mem-minus; mem-unionˡ; mem-unionʳ; not-one; refl-ᵇ; ≡ᵇ⇒≡′; ∧-l; ∧-r)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; module Walk)
open FlatMachine {FS} using (FlatState; module FlatState; tag-test)
open FlatState using (floc; falloc; fpc)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vcall; vcallc)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd; subN)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; mem-union; Keeps; brtOn)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; Straight)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp)
open import Once.LinCore.VCode.Emit.Into fmt {FS} using (module IntoStep; c-tag)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-tag; HeapNS)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Properties using (just-injective)

-- a name live into the picked arm is live into one of the two
pick-mem : ∀ (J : ℕ → List ℕ → List ℕ) v n {l₀ l₁ a₀ a₁} → memN n (J (pickL v l₀ l₁) (pickL v a₀ a₁)) ≡ true → memN n (unionN (J l₀ a₀) (J l₁ a₁)) ≡ true
pick-mem J zero    n {l₀} {l₁} {a₀} {a₁} m = mem-unionˡ n (J l₀ a₀) (J l₁ a₁) m
pick-mem J (suc _) n {l₀} {l₁} {a₀} {a₁} m = mem-unionʳ n (J l₀ a₀) (J l₁ a₁) m

-- a check of both arms, of the picked one
pick-∧ : ∀ (D : ℕ → List ℕ → Bool) v {l₀ l₁ a₀ a₁} → (D l₀ a₀ Data.Bool.∧ D l₁ a₁) ≡ true → D (pickL v l₀ l₁) (pickL v a₀ a₁) ≡ true
pick-∧ D zero    {l₀} {l₁} {a₀} {a₁} q = ∧-l (D l₀ a₀) q
pick-∧ D (suc _) {l₀} {l₁} {a₀} {a₁} q = ∧-r (D l₀ a₀) q

-- a property of every instruction, of a list kept or dropped
iteAll : ∀ {A : Set} {Q : A → Set} {xs : List A} b → All Q xs → All Q (if b then [] else xs)
iteAll true  q = []
iteAll false q = q

-- ★ the code after a tag `t` that the emission folds (`brtOn`): a branch on `t`
data BrtOn (t : ℕ) : VCode ℕ → Set where
  on : ∀ l₀ a₀ l₁ a₁ → BrtOn t (brt t l₀ a₀ l₁ a₁)

private
  onEq : ∀ {t t′} l₀ a₀ l₁ a₁ → t ≡ t′ → BrtOn t (brt t′ l₀ a₀ l₁ a₁)
  onEq l₀ a₀ l₁ a₁ refl = on l₀ a₀ l₁ a₁

brt-view : ∀ t c → brtOn t c ≡ true → BrtOn t c
brt-view t (brt t′ l₀ a₀ l₁ a₁)    q = onEq l₀ a₀ l₁ a₁ (≡ᵇ⇒≡′ q)
brt-view t (vmov d s ⨾ c)          ()
brt-view t (vld d p j ⨾ c)         ()
brt-view t (vst p j s ⨾ c)         ()
brt-view t (vaddr d p j ⨾ c)       ()
brt-view t (valloc d j ⨾ c)        ()
brt-view t (vfree p j ⨾ c)         ()
brt-view t (vfreec f l j ⨾ c)      ()
brt-view t (vlit d w ⨾ c)          ()
brt-view t (vtag d w ⨾ c)          ()
brt-view t (vcode d ℓ ⨾ c)         ()
brt-view t (vop s as rs ⨾ c)       ()
brt-view t (vnz d s ⨾ c)           ()
brt-view t (vcall g as rs ⨾ c)     ()
brt-view t (vcallc x w as rs ⨾ c)  ()
brt-view t (jmp l as)              ()
brt-view t (ret xs)                ()
brt-view t leave                   ()

module JointLit (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets; set; stepI; run; outOf; use; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; blockAt; jumpS; faultS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; FallAt; fall-++; step-eq; vm-runs; Defined; set-same; set-other; vtag-str; vtag-keep)
  open JointJmp ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit bufit using (JumpSt; JumpAt; jump-eq)
  open Rel ldConst using (MemRel; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; codeC; litC; consT; jumpTo; once)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Walk LI Pm using (walk; jlive)
  open OnWalk LI Pm col using (def-sep)
  open Defd LI Pm using (codeD; jumpD)
  open IntoStep ldConst k ro B owner fb col us using (vtag-step; run-const)
  open P ldConst k ro B col using (rel-regs)

  private
    true≢false : true ≡ false → ⊥
    true≢false ()

  -- ★ the tag's code: none when the branch is its one use
  pre : ℕ → ℕ → AbstractTrace
  pre t v = if once t then [] else insC (vtag t v)

  pre-all : ∀ {Q : AbstractInstr → Set} t v → All Q (insC (vtag t v)) → All Q (pre t v)
  pre-all t v q = iteAll (once t) q

  module At (t v : ℕ) (l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp) (fs : FlatState)
            (Rn : Run (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs) where
    l  = pickL v l₀ l₁
    a  = pickL v a₀ a₁
    I  = instr-load (s-tag v) Output
    m₁ = run I m
    w₀ = outOf m₁
    e₁ = set e t w₀
    fs₁ = runS (pre t v) fs
    nx = Run.nx Rn
    lb = Run.lab Rn

    -- the VCode machine's tag: `Output` holds it, nothing else changes
    m₁-eq : m₁ ≡ Step.mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Tag v) }) (Mem.alloc m)
    m₁-eq = run-const (c-tag v) m

    w₀-eq : w₀ ≡ SV-Tag v
    w₀-eq = cong outOf m₁-eq

    h₁ : LocState.halted (Mem.loc m₁) ≡ false
    h₁ = trans (cong (λ z → LocState.halted (Mem.loc z)) m₁-eq) (vm-runs Rn)

    -- the code at the pc: the tag's (or none), then the jump to the arm
    code-eq : proj₁ (codeC ps nx lb (vtag t v ⨾ brt t l₀ a₀ l₁ a₁)) ≡ pre t v ++ jumpTo ps nx l a
    code-eq = cong (λ b → proj₁ (if b then litC ps nx lb t v l a else consT (insC (vtag t v)) (codeC ps nx lb (brt t l₀ a₀ l₁ a₁)))) (refl-ᵇ t)

    at₀ : At image (fpc fs) (pre t v ++ jumpTo ps nx l a)
    at₀ = subst (At image (fpc fs)) code-eq (Run.at Rn)

    -- ★ the flat run of the tag's code
    flat₁ : Flat fs fs₁ (length (pre t v))
    flat₁ = straight-flat (pre t v) fs (λ _ → At-++ˡ image (fpc fs) (pre t v) (jumpTo ps nx l a) at₀)
              (pre-all t v (vtag-str t v)) (pre-all t v (vtag-keep t v))

    -- the names: live at the jump, live before the tag (but `t`), of another colour than `t`
    live-in : ∀ n → memN n (jlive l a) ≡ true → memN n (unionN (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁))) ≡ true
    live-in n mn = mem-unionʳ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (pick-mem jlive v n mn)

    live : ∀ n → memN n (jlive l a) ≡ true → n ≢ t → memN n (proj₁ (walk (vtag t v ⨾ brt t l₀ a₀ l₁ a₁))) ≡ true
    live n mn ne = mem-minus n (unionN (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁))) (t ∷ []) (live-in n mn) (not-one ne)

    sep : ∀ n → memN n (jlive l a) ≡ true → n ≢ t → col n ≢ col t
    sep n mn ne = proj₁ (def-sep (vtag t v) (brt t l₀ a₀ l₁ a₁) t refl refl (Run.apartC Rn)) n (live-in n mn) ne

    -- ★ the flat state after the tag's code, at the jump: related, the jump's names read
    Pre : AbstractTrace → Set
    Pre T = MemRel B m₁ (runS T fs) × NamesAt e₁ (runS T fs) (jlive l a) × LocState.halted (floc (runS T fs)) ≡ false

    -- the program check's deadness: when the tag is not written, it is live at neither arm
    Dead : Set
    Dead = once t ≡ true → memN t (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ false

    -- not written: the names live at the jump are not `t`, and read as before
    not-t : memN t (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ false → ∀ n → memN n (jlive l a) ≡ true → n ≢ t
    not-t d n mn refl = true≢false (trans (sym (pick-mem jlive v n mn)) d)

    kept : memN t (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ false → NamesAt e₁ fs (jlive l a)
    kept d n mn w en = Run.names Rn n (live n mn (not-t d n mn)) w (trans (sym (set-other e t w₀ n (not-t d n mn))) en)

    preBy : Dead → ∀ b → once t ≡ b → Pre (if b then [] else insC (vtag t v))
    preBy dead false _ = vtag-step t v e m fs {proj₁ (walk (vtag t v ⨾ brt t l₀ a₀ l₁ a₁))} {jlive l a}
                           (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) t) (Run.names Rn) live sep
    preBy dead true  o = subst (λ z → MemRel B z fs) (sym m₁-eq) (rel-regs _ (Run.rel Rn)) , kept (dead o) , Run.runs Rn

    pre-rel : Dead → Pre (pre t v)
    pre-rel dead = preBy dead (once t) refl

    -- the names defined: `t`, and those before
    dfnOther : ∀ n → n ≢ t → (memN n (t ∷ []) ≡ true) ⊎ (memN n (Run.D Rn) ≡ true) → Σ _ λ w → e₁ n ≡ just w
    dfnOther n ne (inj₁ q) = ⊥-elim (true≢false (trans (sym q) (not-one ne)))
    dfnOther n ne (inj₂ q) = proj₁ (Run.dfn Rn n q) , trans (set-other e t w₀ n ne) (proj₂ (Run.dfn Rn n q))

    dfnBy : ∀ n → memN n (unionN (t ∷ []) (Run.D Rn)) ≡ true → Dec (n ≡ t) → Σ _ λ w → e₁ n ≡ just w
    dfnBy n mn (yes refl) = w₀ , set-same e t w₀
    dfnBy n mn (no ne)    = dfnOther n ne (mem-union n (t ∷ []) (Run.D Rn) mn)

    dfn₁ : Defined e₁ (unionN (t ∷ []) (Run.D Rn))
    dfn₁ n mn = dfnBy n mn (n Data.Nat.≟ t)

    nsBy : ∀ n w → e₁ n ≡ just w → Dec (n ≡ t) → NS w
    nsBy n w en (yes refl) = subst NS (trans (sym w₀-eq) (just-injective (trans (sym (set-same e t w₀)) en))) ns-tag
    nsBy n w en (no ne)    = Run.ns Rn n w (trans (sym (set-other e t w₀ n ne)) en)

    ns₁ : ∀ n w → e₁ n ≡ just w → NS w
    ns₁ n w en = nsBy n w en (n Data.Nat.≟ t)

    -- the tag's definedness, the branch's arm's
    jd₁ : jumpD (unionN (t ∷ []) (Run.D Rn)) l a ≡ true
    jd₁ = pick-∧ (jumpD (unionN (t ∷ []) (Run.D Rn))) v
            (∧-r (memN t (unionN (t ∷ []) (Run.D Rn))) (∧-r (subN [] (Run.D Rn)) (Run.defd Rn)))

    -- ★★ the jump's state after the tag's code
    jumpAt : Pre (pre t v) → JumpAt e₁ m₁ fs₁ l a
    jumpAt R = record
      { js   = record { rel = proj₁ R ; runs = proj₂ (proj₂ R) ; slots = trans (Flat.e-slots flat₁) (Run.slots Rn) ; names = proj₁ (proj₂ R)
                      ; D = unionN (t ∷ []) (Run.D Rn) ; jd = jd₁ ; dfn = dfn₁ ; ns = ns₁
                      ; hns = subst (λ z → HeapNS (Mem.loc z)) (sym m₁-eq) (Run.hns Rn) }
      ; nx   = nx
      ; at   = subst (λ p → At image p (jumpTo ps nx l a)) (sym (Flat.e-pc flat₁ (proj₂ (proj₂ R))))
                     (At-++ʳ image (fpc fs) (pre t v) (jumpTo ps nx l a) at₀)
      ; fall = λ _ → subst (λ p → FallAt p nx (jumpTo ps nx l a)) (sym (Flat.e-pc flat₁ (proj₂ (proj₂ R))))
                       (fall-++ (fpc fs) nx (pre t v) (jumpTo ps nx l a) (subst (FallAt (fpc fs) nx) code-eq (Run.fall Rn))) }

    litAt : Dead → JumpAt e₁ m₁ fs₁ l a
    litAt dead = jumpAt (pre-rel dead)

    -- ★★ the VCode side: the tag, then the branch takes the arm the tag picks
    σ₀ = vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st
    σ₁ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e₁ m₁ st

    step₁ : stepS VP σ₀ ≡ σ₁
    step₁ = step-eq {σ₀} {σ₁} refl (vm-runs Rn)

    private
      K : Bool → VState
      K z = if z then jumpS σ₁ l₀ a₀ else jumpS σ₁ l₁ a₁

      pick : ∀ v′ → maybe′ K (faultS σ₁) (tag-test (just (SV-Tag v′))) ≡ jumpS σ₁ (pickL v′ l₀ l₁) (pickL v′ a₀ a₁)
      pick zero    = refl
      pick (suc _) = refl

    step₂ : stepS VP σ₁ ≡ jumpS σ₁ l a
    step₂ = trans (step-eq {σ₁} refl h₁)
              (trans (cong (maybe′ (λ x → maybe′ K (faultS σ₁) (tag-test (just x))) (record σ₁ { vmem = faultM m₁ })) (set-same e t w₀))
                     (trans (cong (λ x → maybe′ K (faultS σ₁) (tag-test (just x))) w₀-eq) (pick v)))
