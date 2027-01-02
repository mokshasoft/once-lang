-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.Program — plan 0.159 P1: ★ WHAT THE EMISSION READS OF THE PROGRAM IT IS GIVEN (`ProgOK`),
-- and that it is decided (`progOK?`).
--
-- The compiler emits the program its passes leave (`Compile.ImageAndFile.passB`), not the one the lowering wrote. So
-- everything proved of the emission (its simulation, `VCode.Emit`; the image's facts, `VCode.Image.OfProgram`) is of ANY
-- main and functions with `ProgOK`:
--   * of each function: its colours valid (`Check.Soundness.Valid.validF`), its instructions the ones the proofs cover
--     (`Emit.Vop.VopShape.vopI`), its calls and jumps found, its cells of a word at least, its tags an injection's;
--   * names the image's (a block's, below `N`, or its trampoline's), pairwise apart;
--   * main has no parameters, never returns and is called by none; every other function is;
--   * the free set valid, the register bounds held.
-- All decided, so a theorem splits on it once; the programs it refuses are owed whole (`VCode.Top.Uncovered`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Check.Program (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (zero; suc; _<_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬?)
open import Relation.Nullary.Decidable using (map′; _×-dec_; _⊎-dec_)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Machine.TagBound using (TagW)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Lower fmt bw using (nameOf; tl; Fam; fam-b; fam-r; fam-a; nameF)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Check.Soundness fmt using (lookupF; callsF; targetsF; retF; allIF; module Valid; allIF-mono; ∧-r)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (Made; made)
import Data.Bool.Properties
import Data.List.Relation.Unary.All
import Data.Nat
import Data.Nat.Properties
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FramedForms
import Once.LinCore.VCode.Compile.FreeFunctions
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Emit.FramedTwin
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Emit.NoPush
import Once.LinCore.VCode.Emit.Vop

module P (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool)
         (N : ℕ) (mainF : VFun ℕ) (VP : List (VFun ℕ)) where
  open Valid ldConst k ro H using (validF)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI; vopP; pushOK)
  open Once.LinCore.VCode.Emit.Vop.PushCover fmt {FS} ldConst k ro H free using (CovF; FramedF)
  open Once.LinCore.VCode.Compile.FramedForms fmt {FS} ldConst using (framedB)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; usesF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; regFramed; bareAt)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (frOf; bare)

  -- ★ which functions' instructions the proofs cover: today's (no word pushed), and the push mode's (plan 0.159 arm 2:
  -- also a function the emission gives no frame, `Compile.Emit.EmitAt.Prog.bare`: free (it reaches no external call,
  -- so its pushes are at leaf points) and every name in a register, that keeps, pops, asks room; D834: allocating no
  -- cell, its pushes below the limit)
  -- (plan 0.159 step 4a (5)) …or a function with a frame register (`regFramed`): its code of the framed proof's forms, and as
  -- emitted one instruction for one through the register (`FramedTwin.bodyB`); a register besides the frame's
  framedOK cv₀ cvPush cvP : VFun ℕ → Bool
  framedOK g = regFramed g ∧ framedB g ∧ (1 Data.Nat.<ᵇ k)
               ∧ Once.LinCore.VCode.Emit.FramedTwin.bodyB fmt {FS} ldConst k ro H (frOf g) (InFun.bodyC (VFun.name g) (bufOf g) (frOf g) (colOf g) (usesF g) g)
  cv₀ g    = allIF vopI g
  cvPush g = free (VFun.name g) ∧ (bareAt g ∨ framedOK g) ∧ allIF vopP g ∧ allIF (pushOK (VFun.name g)) g
  cvP g    = cv₀ g ∨ cvPush g

  -- ★ of one function, its instructions covered as `cv` says
  record FunIs (cv : VFun ℕ → Bool) (g : VFun ℕ) : Set where
    constructor fun-is
    field
      valid   : validF g ≡ true
      covered : cv g ≡ true
      calls   : callsF VP g ≡ true
      targets : targetsF g ≡ true
      mades   : AllF (Made VP) g

  -- named below `N`: a function of either family (a block, or a loop form's second function, `Lower.nameF`), or a
  -- block's trampoline
  Named : VFun ℕ → Set
  Named g = Σ ℕ λ i → i < N × ((Σ Fam λ φ → VFun.name g ≡ e-fn (nameF φ i)) ⊎ VFun.name g ≡ e-thunk (tl i))

  -- ★★ of the program
  record ProgOK (cv : VFun ℕ → Bool) : Set where
    constructor prog-ok
    field
      main-is     : FunIs cv mainF
      funs-are    : All (FunIs cv) VP
      main-named  : Σ ℕ λ n → n < N × VFun.name mainF ≡ e-fn (nameOf n)
      funs-named  : All Named VP
      apart       : Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP)
      main-params : VFun.params mainF ≡ []
      main-stays  : retF nothing mainF ≡ true
      main-retw   : VFun.retw mainF ≡ 0
      -- (main's code is emitted with no frame register)
      main-plain  : regFramed mainF ≡ false
      funs-retw   : All (λ g → VFun.retw g ≡ 1) VP
      free-ok     : Once.LinCore.VCode.Compile.FreeFunctions.valid fmt free mainF VP ≡ true
      held        : Once.LinCore.VCode.Compile.High.Search.heldP fmt ldConst k ro H mainF VP
                      (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro H free mainF VP) ≡ true

  -- ★ today's cover is in the push mode's: one image proof serves both (`Image.OfProgram` at `cvP`)
  widenF : ∀ {g} → FunIs cv₀ g → FunIs cvP g
  widenF {g} i = record { valid = FunIs.valid i ; covered = cong (_∨ cvPush g) (FunIs.covered i) ; calls = FunIs.calls i
                    ; targets = FunIs.targets i ; mades = FunIs.mades i }

  -- ★ a function of the push mode's cover that today's does not take: in the push mode
  in-push : ∀ {g} → FunIs cvP g → allIF vopI g ≡ false → cvPush g ≡ true
  in-push {g} i e = subst (λ x → (x ∨ cvPush g) ≡ true) e (FunIs.covered i)

  private
    ∧₁ : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
    ∧₁ {true} _ = refl

    ∧₂ : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
    ∧₂ true q = q

    ∨⁻ : ∀ a {b} → (a ∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
    ∨⁻ true  _ = inj₁ refl
    ∨⁻ false q = inj₂ q

    by-vop : ∀ {X : Set} g → (allIF vopI g ≡ true → X) → (allIF vopI g ≡ false → X) → X
    by-vop g f h = go (allIF vopI g) f h
      where
        go : ∀ {X : Set} b → (b ≡ true → X) → (b ≡ false → X) → X
        go true  f h = f refl
        go false f h = h refl

  -- … free, bare or with a frame register, its instructions the simulation's, its top calls its own
  push-free : ∀ g → cvPush g ≡ true → free (VFun.name g) ≡ true
  push-free g = ∧₁

  push-vop : ∀ g → cvPush g ≡ true → allIF vopP g ≡ true
  push-vop g c = ∧₁ (∧₂ (bareAt g ∨ framedOK g) (∧₂ (free (VFun.name g)) c))

  push-own : ∀ g → cvPush g ≡ true → allIF (pushOK (VFun.name g)) g ≡ true
  push-own g c = ∧₂ (allIF vopP g) (∧₂ (bareAt g ∨ framedOK g) (∧₂ (free (VFun.name g)) c))

  push-form : ∀ g → cvPush g ≡ true → (bareAt g ≡ true) ⊎ (framedOK g ≡ true)
  push-form g c = ∨⁻ (bareAt g) (∧₁ (∧₂ (free (VFun.name g)) c))

  framed-is : ∀ g → framedOK g ≡ true → FramedF g
  framed-is g q = ∧₁ q , ∧₁ (∧₂ (regFramed g) q) , Data.Nat.Properties.<ᵇ⇒< 1 k (subst T (sym (∧₁ (∧₂ (framedB g) (∧₂ (regFramed g) q)))) tt)

  -- ★★ what the simulation reads of its instructions
  covF : ∀ {g} → FunIs cvP g → CovF g
  covF {g} i =
    by-vop g (allIF-mono (Once.LinCore.VCode.Emit.Vop.VopShape.vopI⇒vopP fmt {FS} ldConst) g) (λ e → push-vop g (in-push i e))
    , (λ e → let c = in-push i e in form (∧₁ c) (push-form g c))
    , λ e → push-own g (in-push i e)
    where
      form : free (VFun.name g) ≡ true → (bareAt g ≡ true) ⊎ (framedOK g ≡ true) → (bare g ≡ true) ⊎ FramedF g
      form f (inj₁ b) = inj₁ (both f b)
        where
          both : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
          both refl refl = refl
      form f (inj₂ q) = inj₂ (framed-is g q)

  -- ★★ … and the map of the two programs, of its code as emitted (`Image.FramedProgram.FramedProgram.Checked`)
  checkedF : ∀ {g} → FunIs cvP g → regFramed g ≡ true
           → Once.LinCore.VCode.Emit.FramedTwin.bodyB fmt {FS} ldConst k ro H (frOf g) (InFun.bodyC (VFun.name g) (bufOf g) (frOf g) (colOf g) (usesF g) g) ≡ true
  checkedF {g} i q = by-vop g (λ e → ⊥-elim (unframed (Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-no fmt {FS} ldConst k ro H g e))) (λ e → form (push-form g (in-push i e)))
    where
      unframed : regFramed g ≡ false → ⊥
      unframed n = t≢f (trans (sym q) n)
        where
          t≢f : true ≡ false → ⊥
          t≢f ()
      form : (bareAt g ≡ true) ⊎ (framedOK g ≡ true) → _
      form (inj₁ b) = ⊥-elim (unframed (Once.LinCore.VCode.Emit.NoPush.Covered.not-bare fmt {FS} ldConst k ro {Once.LinCore.VCode.Compile.Emit.Emit.pushesF fmt ldConst k ro g} {bareAt g} {true} (trans (Data.Bool.Properties.∧-identityʳ (bareAt g)) b)))
      form (inj₂ c) = ∧₂ (1 Data.Nat.<ᵇ k) (∧₂ (framedB g) (∧₂ (regFramed g) c))

  widen : ProgOK cv₀ → ProgOK cvP
  widen ok = record { main-is = widenF (ProgOK.main-is ok) ; funs-are = Data.List.Relation.Unary.All.map widenF (ProgOK.funs-are ok)
                    ; main-named = ProgOK.main-named ok ; funs-named = ProgOK.funs-named ok ; apart = ProgOK.apart ok
                    ; main-params = ProgOK.main-params ok ; main-stays = ProgOK.main-stays ok ; main-retw = ProgOK.main-retw ok ; main-plain = ProgOK.main-plain ok
                    ; funs-retw = ProgOK.funs-retw ok ; free-ok = ProgOK.free-ok ok ; held = ProgOK.held ok }

  ----------------------------------------------------------------------
  -- decided
  ----------------------------------------------------------------------

  private
    is-true? : ∀ b → Dec (b ≡ true)
    is-true? b = b Data.Bool.Properties.≟ true

    tag? : ∀ t → Dec (TagW t)
    tag? zero          = yes tt
    tag? (suc zero)    = yes tt
    tag? (suc (suc _)) = no (λ ())

    found? : (m : Maybe (VFun ℕ)) → Dec (Σ (VFun ℕ) λ F → m ≡ just F)
    found? (just F) = yes (F , refl)
    found? nothing  = no (λ ())

    made? : ∀ i → Dec (Made VP i)
    made? (valloc d j)      = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vfree p j)       = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vfreec f l j)    = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vtake d j)       = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vgive s j)       = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vbump d j)       = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vbumpt d j)      = map′ (λ s → made s tt tt) Made.size (1 Data.Nat.Properties.≤? j)
    made? (vtag d t)        = map′ (λ t → made tt t tt) Made.tag (tag? t)
    made? (vcode d ℓ)       = map′ (λ c → made tt tt c) Made.code (found? (lookupF VP (e-thunk ℓ)))
    made? (vmov _ _)        = yes (made tt tt tt)
    made? (vld _ _ _)       = yes (made tt tt tt)
    made? (vst _ _ _)       = yes (made tt tt tt)
    made? (vaddr _ _ _)     = yes (made tt tt tt)
    made? (vlit _ _)        = yes (made tt tt tt)
    made? (vop _ _ _)       = yes (made tt tt tt)
    made? (vnz _ _)         = yes (made tt tt tt)
    made? (vz _ _)          = yes (made tt tt tt)
    made? (vcall _ _ _)     = yes (made tt tt tt)
    made? (vcallc _ _ _ _)  = yes (made tt tt tt)
    made? (vcallt _ _ _)    = yes (made tt tt tt)
    made? (vpush _)         = yes (made tt tt tt)
    made? (vpop _)          = yes (made tt tt tt)
    made? (vpushz _ _)      = yes (made tt tt tt)
    made? (vkeep _)         = yes (made tt tt tt)
    made? vfits             = yes (made tt tt tt)
    made? (vroom _)         = yes (made tt tt tt)

    allC? : ∀ {Q : VIns ℕ → Set} → (∀ i → Dec (Q i)) → ∀ c → Dec (AllC Q c)
    allC? q (i ⨾ c)             = q i ×-dec allC? q c
    allC? q (jmp l as)          = yes tt
    allC? q (brt t l₀ a₀ l₁ a₁) = yes tt
    allC? q (ret xs)            = yes tt
    allC? q leave               = yes tt

    allF? : ∀ {Q : VIns ℕ → Set} → (∀ i → Dec (Q i)) → ∀ g → Dec (AllF Q g)
    allF? q g = allC? q (VFun.entry g) ×-dec Data.List.Relation.Unary.All.all? (λ b → allC? q (VBlock.body b)) (VFun.blocks g)

    fun? : ∀ cv g → Dec (FunIs cv g)
    fun? cv g = map′ (λ { (a , b , c , d , e) → fun-is a b c d e }) (λ { (fun-is a b c d e) → a , b , c , d , e })
                  (is-true? (validF g) ×-dec is-true? (cv g) ×-dec is-true? (callsF VP g) ×-dec is-true? (targetsF g) ×-dec allF? made? g)

    fam? : ∀ e i → Dec (Σ Fam λ φ → e ≡ e-fn (nameF φ i))
    fam? e i = map′ (λ { (inj₁ q) → fam-b , q ; (inj₂ (inj₁ q)) → fam-r , q ; (inj₂ (inj₂ q)) → fam-a , q })
                    (λ { (fam-b , q) → inj₁ q ; (fam-r , q) → inj₂ (inj₁ q) ; (fam-a , q) → inj₂ (inj₂ q) })
                    ((e ≟ᴱ e-fn (nameF fam-b i)) ⊎-dec ((e ≟ᴱ e-fn (nameF fam-r i)) ⊎-dec (e ≟ᴱ e-fn (nameF fam-a i))))

    named? : ∀ g → Dec (Named g)
    named? g = Data.Nat.Properties.anyUpTo? (λ i → fam? (VFun.name g) i ⊎-dec (VFun.name g ≟ᴱ e-thunk (tl i))) N

    no-params? : (ps : List ℕ) → Dec (ps ≡ [])
    no-params? []      = yes refl
    no-params? (_ ∷ _) = no (λ ())

    apart? : ∀ fs → Dec (Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} fs)
    apart? []       = yes tt
    apart? (f ∷ fs) = Data.List.Relation.Unary.All.all? (λ g → ¬? (VFun.name f ≟ᴱ VFun.name g)) fs ×-dec apart? fs

  -- ★★ decided
  progOK? : ∀ cv → Dec (ProgOK cv)
  progOK? cv =
    map′ (λ { (a , b , c , d , e , f , g , h , z , i , j , l) → prog-ok a b c d e f g h z i j l })
         (λ { (prog-ok a b c d e f g h z i j l) → a , b , c , d , e , f , g , h , z , i , j , l })
         (fun? cv mainF ×-dec Data.List.Relation.Unary.All.all? (fun? cv) VP
          ×-dec Data.Nat.Properties.anyUpTo? (λ n → VFun.name mainF ≟ᴱ e-fn (nameOf n)) N
          ×-dec Data.List.Relation.Unary.All.all? named? VP
          ×-dec apart? (mainF ∷ VP) ×-dec no-params? (VFun.params mainF) ×-dec is-true? (retF nothing mainF)
          ×-dec (VFun.retw mainF Data.Nat.Properties.≟ 0) ×-dec (regFramed mainF Data.Bool.Properties.≟ false)
          ×-dec Data.List.Relation.Unary.All.all? (λ g → VFun.retw g Data.Nat.Properties.≟ 1) VP
          ×-dec is-true? _ ×-dec is-true? _)
