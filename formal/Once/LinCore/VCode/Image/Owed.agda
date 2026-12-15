-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Owed (was `VImgOwed`, T4b) — plan 0.159 (D743 item 7, D748): ★ THE VCODE
-- IMAGE'S OWED FACTS AND ITS OP CALLS, at the program over a variable block
-- evidence `es` (D700, as `VCode.Image.AtProgram`).
--
--   * `owed` (`VCode.Image.AtProgram.P.Owed`): every instruction of main and of every
--     function the lowering writes has `VCode.Image.Refers.R.RI` (`all-RI`, `main-RI`),
--     so each cell is a word at least, and each code word's label is a key's
--     trampoline, found in the program under its thunk name (`lookup-tr`:
--     block functions are named `e-fn`, another index's trampolines miss).
--   * `named-op`: every op call of the room-checked image is what an op of
--     the universe lowers to (`RI`'s `OpK`, through the emission's forms,
--     `VCode.Image.EveryInstruction.Forms.progQ`, and the room checks, `Once.CCC.Codegen.RoomChecksFacts.All-room (FrameSemantics.fs-rooms FS)`), so, the
--     universe's ops among a program's `Uo` whose ops are canonical (for the
--     compiler: CoreOpt's input, by `CoreOpt.LentOpsKept.ops-core` over `CoreOpt.Pipeline`'s
--     `optDefs` then `lentDefs`, and the bridge's `canon`), it names one of `Uo`'s blocks (`ImageOwned.named-call`), the
--     file's table (`Compile.ImageAndFile.blocksAt`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module Once.LinCore.VCode.Image.Owed (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                             (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.Nat using (suc; _+_)
import Data.Nat
open import Data.Nat.Properties using (+-identityʳ; +-suc; <-irrefl; m<m+n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps; instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
import Once.CCC.Codegen.RoomChecksFacts
import Once.CCC.Codegen.RoomChecks
import Once.CCC.Codegen.RoomReserve
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Once.Adequacy.RewriteOwned using (Named)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (One; Defs; LTm; Sig; sig; module Sig)
open import Once.LinCore.Image.Machine (fs-numerics FS) bw using (Key; compᴵ; end; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (Univ; module Univ; univ; allK; module In; module ProgramW)
open import Once.LinCore.Lower (fs-numerics FS) bw using (nameOf; idx; tl; cmpOf; opSig)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (module ProgramV; module Lowering)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; module VFun; VBlock; module VBlock; VIns; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (lookupF)
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS} using (AllC; AllF; module Forms)
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (LdC; SzI; TgI; CodeP; module E)
open import Once.LinCore.LabelsI (fs-numerics FS) (fs-ffi FS) bw using (nameOf-inj)
import Once.LinCore.VCode.Image.Refers
import Once.LinCore.VCode.Image.AtProgram
import Once.LinCore.VCode.Shape.Program
import Once.LinCore.VCode.Lowering.FindFunction
import Once.LinCore.ImageOwned
import Once.LinCore.Image.ArithBlocks

private
  e-thunk-inj : ∀ {a b} → e-thunk a ≡ e-thunk b → a ≡ b
  e-thunk-inj refl = refl

  tl-inj : ∀ {a b} → tl a ≡ tl b → a ≡ b
  tl-inj {a} {b} e = nameOf-inj {a} {b} (cong Once.CCC.Label.LabelId.owner e)

  fn≢thunk : ∀ {n l} → ¬ e-fn n ≡ e-thunk l
  fn≢thunk ()

  head1 : ∀ {A : Set} {P : A → Set} {x : A} → All P (x ∷ []) → P x
  head1 (px ∷ []) = px

------------------------------------------------------------------------
-- ★ properties of every instruction, and of every function
------------------------------------------------------------------------

allC-map : ∀ {P Q : VIns ℕ → Set} → (∀ i → P i → Q i) → ∀ c → AllC P c → AllC Q c
allC-map h (i ⨾ c)             (p , a) = h i p , allC-map h c a
allC-map h (jmp l as)          a = tt
allC-map h (brt t l₀ a₀ l₁ a₁) a = tt
allC-map h (ret xs)            a = tt
allC-map h leave               a = tt

allF-map : ∀ {P Q : VIns ℕ → Set} → (∀ i → P i → Q i) → ∀ f → AllF P f → AllF Q f
allF-map h f (ae , ab) = allC-map h (VFun.entry f) ae , Data.List.Relation.Unary.All.map (λ {b} → allC-map h (VBlock.body b)) ab

module P {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; start-in; blocks-in)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Lowering U ncty using (blockFun; tramp)
  open In U using (BIn)
  module IP = Once.LinCore.VCode.Image.AtProgram.P o FS slot-size word-eq bw ds f ldConst ld k ro es
  module SG = Once.LinCore.VCode.Shape.Program.G (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst k ro es
  module RR = Once.LinCore.VCode.Image.Refers.R (fs-numerics FS) (fs-ffi FS) bw {FS} U ncty blocks-in
  module FB = Once.LinCore.VCode.Lowering.FindFunction.FB (fs-numerics FS) (fs-ffi FS) bw ds f {FS} ldConst VFun.frame
  open RR using (RI; OpK; CodeK; TrK)
  open IP using (VP; mainV; image; free)

  ----------------------------------------------------------------------
  -- ★ every instruction the lowering wrote: main's, every function's
  ----------------------------------------------------------------------

  private
    funs-RI : ∀ ks (es′ : All BIn ks) j → (∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ j + idx q)
            → All (AllF RI) (funsOf ks es′ j)
    funs-RI []             []       j at = []
    funs-RI ((σ , κ) ∷ ks) (e ∷ es′) j at =
      RR.blockFun-ok j κ e
      ∷ ++⁺ (subst (λ i → All (AllF RI) (tramp i κ)) ep (RR.tramp-ok p)) (funs-RI ks es′ (suc j) at′)
      where
        p = proj₁ (at (here refl))
        ep : idx p ≡ j
        ep = trans (proj₂ (at (here refl))) (+-identityʳ j)
        at′ : ∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ suc j + idx q
        at′ q = proj₁ (at (there q)) , trans (proj₂ (at (there q))) (+-suc j (idx q))

  all-RI : All (AllF RI) VP
  all-RI = funs-RI (allK U) es 0 (λ q → q , refl)

  main-RI : AllF RI mainV
  main-RI = RR.main-ok (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end)
                       (start-in {[]} {[]} tt)

  ----------------------------------------------------------------------
  -- ★ a key's trampoline is found under its thunk name
  ----------------------------------------------------------------------

  Nmd : ℕ → VFun ℕ → Set
  Nmd j g = VFun.name g ≡ e-thunk (tl j)

  private
    allIf : ∀ j (b : Bool) (xs : List (VFun ℕ)) → All (Nmd j) xs → All (Nmd j) (if b then xs else [])
    allIf j true  xs a = a
    allIf j false xs a = []

  tramp-named : ∀ {σ} j (κ : Key σ) → All (Nmd j) (tramp j κ)
  tramp-named j (kbody1 _ _ _)   = refl ∷ []
  tramp-named j (kbodyω _ _ _)   = refl ∷ []
  tramp-named j (kobs _ _ _)     = refl ∷ []
  tramp-named j (kcopy _)        = allIf j _ _ (refl ∷ [])
  tramp-named j (kfree _)        = allIf j _ _ (refl ∷ [])
  tramp-named j (kfold _ _ _)    = []
  tramp-named j (kbfold _ _ _ _) = []
  tramp-named j (ktr1 _ _ _)     = []
  tramp-named j (ktrω _ _ _)     = []
  tramp-named j (ktro _ _ _)     = []
  tramp-named j (ktrc _ _)       = []
  tramp-named j (ktrf _ _)       = []

  name-tr : ∀ {σ} j (κ : Key σ) {g} → tramp j κ ≡ g ∷ [] → Nmd j g
  name-tr j κ q = head1 (subst (All (Nmd j)) q (tramp-named j κ))

  Miss : EntryId → VFun ℕ → Set
  Miss x g = does (VFun.name g ≟ᴱ x) ≡ false

  skip1 : ∀ g fs x → Miss x g → lookupF (g ∷ fs) x ≡ lookupF fs x
  skip1 g fs x m = cong (λ b → if b then just g else lookupF fs x) m

  hit1 : ∀ g fs x → does (VFun.name g ≟ᴱ x) ≡ true → lookupF (g ∷ fs) x ≡ just g
  hit1 g fs x m = cong (λ b → if b then just g else lookupF fs x) m

  skipL : ∀ xs ys x → All (Miss x) xs → lookupF (xs ++ ys) x ≡ lookupF ys x
  skipL []       ys x []       = refl
  skipL (g ∷ xs) ys x (m ∷ ms) = trans (skip1 g (xs ++ ys) x m) (skipL xs ys x ms)

  miss-other : ∀ {j i} → ¬ j ≡ i → ∀ {g} → Nmd j g → Miss (e-thunk (tl i)) g
  miss-other {j} {i} ne {g} n =
    dec-false (VFun.name g ≟ᴱ e-thunk (tl i)) (λ q → ne (tl-inj {j} {i} (e-thunk-inj {tl j} {tl i} (trans (sym n) q))))

  miss-all : ∀ {j i} → ¬ j ≡ i → ∀ xs → All (Nmd j) xs → All (Miss (e-thunk (tl i))) xs
  miss-all ne []       []       = []
  miss-all ne (g ∷ xs) (n ∷ ns) = miss-other ne {g} n ∷ miss-all ne xs ns

  miss-block : ∀ {σ} j (κ : Key σ) e l → Miss (e-thunk l) (blockFun j κ e)
  miss-block j κ e l =
    dec-false (VFun.name (blockFun j κ e) ≟ᴱ e-thunk l) (λ q → fn≢thunk (trans (sym (FB.name-block j κ e)) q))

  find-here : ∀ {σ} (κ : Key σ) ks (e : BIn (σ , κ)) (es′ : All BIn ks) j {g}
            → tramp j κ ≡ g ∷ [] → lookupF (funsOf ((σ , κ) ∷ ks) (e ∷ es′) j) (e-thunk (tl j)) ≡ just g
  find-here κ ks e es′ j {g} q =
    trans (skip1 (blockFun j κ e) (tramp j κ ++ funsOf ks es′ (suc j)) (e-thunk (tl j)) (miss-block j κ e (tl j)))
      (trans (cong (λ l → lookupF (l ++ funsOf ks es′ (suc j)) (e-thunk (tl j))) q)
        (hit1 g (funsOf ks es′ (suc j)) (e-thunk (tl j)) (dec-true (VFun.name g ≟ᴱ e-thunk (tl j)) (name-tr j κ q))))

  private
    ne-suc : ∀ j i → ¬ j ≡ j + suc i
    ne-suc j i q = <-irrefl q (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  find-tr : ∀ ks (es′ : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks) {g}
          → tramp (j + idx p) κ ≡ g ∷ [] → lookupF (funsOf ks es′ j) (e-thunk (tl (j + idx p))) ≡ just g
  find-tr ((σ , κ) ∷ ks) (e ∷ es′) j (here refl) {g} =
    subst (λ i → tramp i κ ≡ g ∷ [] → lookupF (funsOf ((σ , κ) ∷ ks) (e ∷ es′) j) (e-thunk (tl i)) ≡ just g)
          (sym (+-identityʳ j)) (find-here κ ks e es′ j)
  find-tr ((σ′ , κ′) ∷ ks) (e ∷ es′) j {κ = κ} (there p) {g} q =
    trans (skip1 (blockFun j κ′ e) (tramp j κ′ ++ funsOf ks es′ (suc j)) (e-thunk (tl (j + suc (idx p))))
            (miss-block j κ′ e (tl (j + suc (idx p)))))
      (trans (skipL (tramp j κ′) (funsOf ks es′ (suc j)) (e-thunk (tl (j + suc (idx p))))
               (miss-all (ne-suc j (idx p)) (tramp j κ′) (tramp-named j κ′)))
        (subst (λ i → tramp i κ ≡ g ∷ [] → lookupF (funsOf ks es′ (suc j)) (e-thunk (tl i)) ≡ just g)
               (sym (+-suc j (idx p))) (find-tr ks es′ (suc j) p) q))

  ----------------------------------------------------------------------
  -- ★★ `Owed`
  ----------------------------------------------------------------------

  sz-of : ∀ i → RI i → SzI i
  sz-of (valloc d j)       r = r
  sz-of (vfree p j)        r = r
  sz-of (vfreec f l j)     r = r
  sz-of (vmov d s)         r = tt
  sz-of (vld d p j)        r = tt
  sz-of (vst p j s)        r = tt
  sz-of (vaddr d p j)      r = tt
  sz-of (vlit d v)         r = tt
  sz-of (vtag d t)         r = tt
  sz-of (vcode d ℓ)        r = tt
  sz-of (vop s as rs)      r = tt
  sz-of (vnz d s)          r = tt
  sz-of (vz d s)           r = tt
  sz-of (vcall g as rs)    r = tt
  sz-of (vcallc c w as rs) r = tt

  -- D765 continued: `RI`'s tag is a coproduct injection's
  tg-of : ∀ i → RI i → TgI i
  tg-of (vtag d t)         r = r
  tg-of (valloc d j)       r = tt
  tg-of (vfree p j)        r = tt
  tg-of (vfreec f l j)     r = tt
  tg-of (vmov d s)         r = tt
  tg-of (vld d p j)        r = tt
  tg-of (vst p j s)        r = tt
  tg-of (vaddr d p j)      r = tt
  tg-of (vlit d v)         r = tt
  tg-of (vcode d ℓ)        r = tt
  tg-of (vop s as rs)      r = tt
  tg-of (vnz d s)          r = tt
  tg-of (vz d s)           r = tt
  tg-of (vcall g as rs)    r = tt
  tg-of (vcallc c w as rs) r = tt

  code-of : ∀ i → RI i → CodeP VP i
  code-of (vcode d ℓ) (a , p , e , (g , q)) = g , subst (λ l → lookupF VP (e-thunk l) ≡ just g) (sym e) (find-tr (allK U) es 0 p q)
  code-of (valloc d j)       r = tt
  code-of (vfree p j)        r = tt
  code-of (vfreec f l j)     r = tt
  code-of (vmov d s)         r = tt
  code-of (vld d p j)        r = tt
  code-of (vst p j s)        r = tt
  code-of (vaddr d p j)      r = tt
  code-of (vlit d v)         r = tt
  code-of (vtag d t)         r = tt
  code-of (vop s as rs)      r = tt
  code-of (vnz d s)          r = tt
  code-of (vz d s)           r = tt
  code-of (vcall g as rs)    r = tt
  code-of (vcallc c w as rs) r = tt

  -- ★★ what the lowering owed of its VCode (`VCode.Image.AtProgram.P.Owed`)
  owed : IP.Owed
  owed = record
    { sizes-main = allF-map sz-of mainV main-RI
    ; sizes      = Data.List.Relation.Unary.All.map (λ {g} → allF-map sz-of g) all-RI
    ; tags-main  = allF-map tg-of mainV main-RI
    ; tags       = Data.List.Relation.Unary.All.map (λ {g} → allF-map tg-of g) all-RI
    ; codes-main = allF-map code-of mainV main-RI
    ; codes      = Data.List.Relation.Unary.All.map (λ {g} → allF-map code-of g) all-RI }

  ----------------------------------------------------------------------
  -- ★★ the op calls
  ----------------------------------------------------------------------

  -- an op call is what an op of the universe lowers to
  SigIn : AbstractInstr → Set
  SigIn i = ∀ {A B} (si : SigOpInfo A B) → i ≡ instr-sigop si → Σ Sig λ s → s ∈ Univ.ops U × sig si ≡ opSig s (cmpOf s)

  open Forms ldConst k ro free using (QR; tailOf; progQ)
  open E ldConst ld k ro free using (litQ)

  private
    sig-at : ∀ s → OpK s → SigIn (instr-sigop (Sig.info s))
    sig-at s (s′ , m , e) si refl = s′ , m , e

  QSig : QR SigIn RI
  QSig = record
    { q-lreg = λ _ _ si () ; q-lconst = λ _ _ si () ; q-lslot = λ _ _ si () ; q-lat = λ _ _ _ si () ; q-lads = λ _ _ si ()
    ; q-lada = λ _ _ _ si () ; q-ltag = λ _ _ _ _ si () ; q-lcode = λ _ _ _ _ si ()
    ; q-sslot = λ _ _ si () ; q-sat = λ _ _ _ si ()
    ; q-alloc = λ _ _ _ _ si () ; q-free = λ _ _ _ si () ; q-chain = λ _ _ _ _ si ()
    ; q-op = λ _ si () ; q-sig = λ s _ _ r → sig-at s r ; q-lit = λ d v _ → litQ {SigIn} (λ p x si ()) v
    ; q-call = λ _ _ _ _ si () ; q-cc = λ _ _ _ _ _ si () ; q-sv = λ si ()
    ; q-jmp = λ _ si () ; q-br = λ _ _ _ si () ; q-lab = λ _ si () ; q-ret = λ _ si ()
    ; q-lv = λ si () ; q-ent = λ _ _ si () }

  private
    sig-re : ∀ n i → SigIn i → SigIn (Once.CCC.Codegen.RoomChecks.re n i)
    sig-re n i s {A} {B} si e = s si (Once.CCC.Codegen.RoomReserve.re-keep n i (instr-sigop si) e (λ _ _ ()))

    image-sig : All SigIn image
    image-sig = (λ si ()) ∷ progQ QSig mainV VP main-RI all-RI

  -- ★ every op call of the room-checked image: an op of the universe, lowered
  sigops : ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) image → Σ Sig λ s → s ∈ Univ.ops U × sig si ≡ opSig s (cmpOf s)
  sigops {A} {B} si m =
    Data.List.Relation.Unary.All.lookup {P = SigIn} (Once.CCC.Codegen.RoomChecksFacts.All-room (FrameSemantics.fs-rooms FS) {P = SigIn} image (λ _ si ()) sig-re image-sig) m {A} {B} si refl

  -- ★★ `named-op`: the universe's ops among `Uo`'s, `Uo`'s canonical, so each call names one of `Uo`'s blocks
  named-op : (Uo : Univ) → (∀ {s} → s ∈ Univ.ops U → s ∈ Univ.ops Uo) → (∀ {s} → s ∈ Univ.ops Uo → Canonical (Sig.info s))
           → ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) image
           → Named (Once.LinCore.Image.ArithBlocks.imageBlocks (fs-numerics FS) bw Uo) si
  named-op Uo incl canon si m =
    Once.LinCore.ImageOwned.named-call (fs-numerics FS) bw Uo canon si
      (proj₁ (sigops si m) , incl (proj₁ (proj₂ (sigops si m))) , proj₂ (proj₂ (sigops si m)))
