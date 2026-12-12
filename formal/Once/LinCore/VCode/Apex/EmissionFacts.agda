-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.EmissionFacts (was `VApexFacts`, T4b) — plan 0.159 (D743 item 3): ★ THE EMISSION'S
-- SMALL FACTS AT THE APEX INSTANCE (`VCode.Emit.Step.Steps.ImageFacts`' `lc`,
-- `nu`, `frq`; `kg` and the instantiation `Inst` are the arch's:
-- `Target.<arch>.VInst`; applied in `VApexE`).
--
--   * the image is a DEFINITION: what the emission makes of the lowered
--     program, `progC mainV Pv` (main the start body, the instance's `Pv`,
--     `vprog`'s term, the functions, D743). `img` is `refl` at
--     `ImageFacts`' own spelling (`VApexE`: the image left to unification);
--     the instance's own `image` parameter is `At.image₀`, the compiler's
--     term (`Compile.ImageAndFile.imageU`'s);
--   * `lc`: the core's literal load (`Machine.Literals.ldConst`) is the machine's
--     `instr-load-const`;
--   * `frq`: the instance's sizing (`VCode.Apex.Instance.I.fr`, opaque) is the emission's;
--   * `nu`: main's and the program's names are pairwise apart: block `j`'s
--     function is `e-fn (nameOf j)`, its trampoline (one at most)
--     `e-thunk (tl j)`, main `e-fn (nameOf (length (allK U)))`, and
--     `nameOf` is injective (`LabelsI.nameOf-inj`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; <-irrefl; m<m+n; +-suc; ≤-trans; n≤1+n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int; float)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId; e-fn; e-thunk)

module Once.LinCore.VCode.Apex.EmissionFacts (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Key; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ; module ProgramW; module In)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; tl)
open import Once.LinCore.LabelsI (fs-numerics Mach) (fs-ffi Mach) bw using (nameOf-inj)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module Lowering; module ProgramV)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Lowering.FindFunction

------------------------------------------------------------------------
-- ★ `lc`: the core's literal load is the machine's: `VCode.Emit.Assemble.Assemble.LitC` (which reads `ldConst`
-- alone) spelled out, so it is passed for `LitC` at any emission parameters without naming them
------------------------------------------------------------------------

lc : ∀ {b} (v : Lit b) → Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x
lc {int}   z = _ , fits-int , z , refl
lc {float} d = _ , fits-float , d , refl

-- (at named parameters: `LitC` itself)
lcAt : ∀ (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace)
     → Once.LinCore.VCode.Emit.Assemble.Assemble.LitC (fs-numerics Mach) {Mach} ldConst fr VP k ro image
lcAt fr VP k ro image = lc

------------------------------------------------------------------------
-- ★ names: an entry's index (a block's function or its trampoline)
------------------------------------------------------------------------

private
  e-fn-inj : ∀ {a b} → e-fn a ≡ e-fn b → a ≡ b
  e-fn-inj refl = refl

  e-thunk-inj : ∀ {a b} → e-thunk a ≡ e-thunk b → a ≡ b
  e-thunk-inj refl = refl

  tl-inj : ∀ {a b} → tl a ≡ tl b → a ≡ b
  tl-inj {a} {b} e = nameOf-inj {a} {b} (cong LabelId.owner e)

-- `g` is index `i`'s entry
Nm : ℕ → VFun ℕ → Set
Nm i g = VFun.name g ≡ e-fn (nameOf i) ⊎ VFun.name g ≡ e-thunk (tl i)

-- `g` is the entry of an index in `[j, n)`
Idx : ℕ → ℕ → VFun ℕ → Set
Idx j n g = Σ ℕ λ i → j ≤ i × i < n × Nm i g


private
  fn≢thunk : ∀ {n l} → ¬ e-fn n ≡ e-thunk l
  fn≢thunk ()

-- two different indices' entries are named apart
apart : ∀ {i i′} (h g : VFun ℕ) → Nm i h → Nm i′ g → ¬ i ≡ i′ → VFun.name h ≢ VFun.name g
apart {i} {i′} h g (inj₁ a) (inj₁ b) ne q = ne (nameOf-inj {i} {i′} (e-fn-inj {nameOf i} {nameOf i′} (trans (sym a) (trans q b))))
apart          h g (inj₁ a) (inj₂ b) ne q = fn≢thunk (trans (sym a) (trans q b))
apart          h g (inj₂ a) (inj₁ b) ne q = fn≢thunk (trans (sym b) (trans (sym q) a))
apart {i} {i′} h g (inj₂ a) (inj₂ b) ne q = ne (tl-inj {i} {i′} (e-thunk-inj {tl i} {tl i′} (trans (sym a) (trans q b))))

-- a block's trampolines: none, or one, named by the block's index
TrOK : ℕ → List (VFun ℕ) → Set
TrOK j xs = xs ≡ [] ⊎ Σ (VFun ℕ) λ g → VFun.name g ≡ e-thunk (tl j) × xs ≡ g ∷ []

private
  trIf : ∀ j (b : Bool) (g : VFun ℕ) → VFun.name g ≡ e-thunk (tl j) → TrOK j (if b then g ∷ [] else [])
  trIf j true  g n = inj₂ (g , n , refl)
  trIf j false g n = inj₁ refl

  -- an index past `j` is not `j`
  past : ∀ {j i} → suc j ≤ i → ¬ j ≡ i
  past le q = <-irrefl q le

------------------------------------------------------------------------
-- ★ the lowering's program: its names pairwise apart, and apart from main's
------------------------------------------------------------------------

module Names {Γ} (ds : Defs Γ) (f : LTm Γ One One) (fr : VFun ℕ → ℕ) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (blockFun; tramp)
  open In U using (BIn)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Once.LinCore.VCode.Lowering.FindFunction.FB (fs-numerics Mach) (fs-ffi Mach) bw ds f {Mach} ldConst fr using (name-block)

  NamesU : List (VFun ℕ) → Set
  NamesU = Once.LinCore.VCode.Emit.ImageFacts.NamesU (fs-numerics Mach) {Mach}

  -- block `j`'s trampolines: none, or one named `e-thunk (tl j)`
  tr-ok : ∀ {σ} j (κ : Key σ) → TrOK j (tramp j κ)
  tr-ok j (kbody1 _ _ _)   = inj₂ (_ , refl , refl)
  tr-ok j (kbodyω _ _ _)   = inj₂ (_ , refl , refl)
  tr-ok j (kobs _ _ _)     = inj₂ (_ , refl , refl)
  tr-ok j (kcopy _)        = trIf j _ _ refl
  tr-ok j (kfree _)        = trIf j _ _ refl
  tr-ok j (kfold _ _ _)    = inj₁ refl
  tr-ok j (kbfold _ _ _ _) = inj₁ refl
  tr-ok j (ktr1 _ _ _)     = inj₁ refl
  tr-ok j (ktrω _ _ _)     = inj₁ refl
  tr-ok j (ktro _ _ _)     = inj₁ refl
  tr-ok j (ktrc _ _)       = inj₁ refl
  tr-ok j (ktrf _ _)       = inj₁ refl

  private
    up : ∀ j n {g} → Idx (suc j) (suc j + n) g → Idx j (j + suc n) g
    up j n (i , le , lt , nm) = i , ≤-trans (n≤1+n j) le , subst (i <_) (sym (+-suc j n)) lt , nm

    trs : ∀ j n xs → TrOK j xs → All (Idx j (j + suc n)) xs
    trs j n xs (inj₁ q)           = subst (All (Idx j (j + suc n))) (sym q) []
    trs j n xs (inj₂ (g , m , q)) = subst (All (Idx j (j + suc n))) (sym q) ((j , ≤-refl , m<m+n j (s≤s z≤n) , inj₂ m) ∷ [])

  -- every entry of `funsOf ks es j` is an index's in `[j, j + length ks)`
  names-in : ∀ ks (es : All BIn ks) j → All (Idx j (j + length ks)) (funsOf ks es j)
  names-in []             []       j = []
  names-in ((σ , κ) ∷ ks) (e ∷ es) j =
    (j , ≤-refl , m<m+n j (s≤s z≤n) , inj₁ (name-block j κ e))
    ∷ ++⁺ (trs j (length ks) (tramp j κ) (tr-ok j κ)) (Data.List.Relation.Unary.All.map (λ {g} → up j (length ks) {g}) (names-in ks es (suc j)))

  private
    -- the entries past `j` miss a name of index `j`
    missR : ∀ j n (h : VFun ℕ) → Nm j h → ∀ {g} → Idx (suc j) n g → VFun.name h ≢ VFun.name g
    missR j n h nh {g} (i , le , lt , nm) = apart h g nh nm (past le)

    -- the block's function misses its trampolines
    missT : ∀ j (h : VFun ℕ) → VFun.name h ≡ e-fn (nameOf j) → ∀ xs → TrOK j xs → All (λ g → VFun.name h ≢ VFun.name g) xs
    missT j h nh xs (inj₁ q)           = subst (All (λ g → VFun.name h ≢ VFun.name g)) (sym q) []
    missT j h nh xs (inj₂ (g , m , q)) =
      subst (All (λ g′ → VFun.name h ≢ VFun.name g′)) (sym q) ((λ z → fn≢thunk (trans (sym nh) (trans z m))) ∷ [])

    -- the trampolines and what follows: names apart
    tailU : ∀ j ks (es : All BIn ks) → NamesU (funsOf ks es (suc j)) → All (Idx (suc j) (suc j + length ks)) (funsOf ks es (suc j))
          → ∀ xs → TrOK j xs → NamesU (xs ++ funsOf ks es (suc j))
    tailU j ks es nR iR xs (inj₁ q)           = subst (λ ys → NamesU (ys ++ funsOf ks es (suc j))) (sym q) nR
    tailU j ks es nR iR xs (inj₂ (g , m , q)) =
      subst (λ ys → NamesU (ys ++ funsOf ks es (suc j))) (sym q)
        (Data.List.Relation.Unary.All.map (λ {h} → missR j (suc j + length ks) g (inj₂ m) {h}) iR , nR)

  -- ★ the lowering's functions: names pairwise apart
  namesU : ∀ ks (es : All BIn ks) j → NamesU (funsOf ks es j)
  namesU []             []       j = tt
  namesU ((σ , κ) ∷ ks) (e ∷ es) j =
    ++⁺ (missT j (blockFun j κ e) (name-block j κ e) (tramp j κ) (tr-ok j κ))
        (Data.List.Relation.Unary.All.map (λ {g} → missR j (suc j + length ks) (blockFun j κ e) (inj₁ (name-block j κ e)) {g}) (names-in ks es (suc j)))
    , tailU j ks es (namesU ks es (suc j)) (names-in ks es (suc j)) (tramp j κ) (tr-ok j κ)

  -- ★★ and main, named past every block, apart from them all
  nu-at : ∀ (m : VFun ℕ) ks (es : All BIn ks) → VFun.name m ≡ e-fn (nameOf (length ks)) → NamesU (m ∷ funsOf ks es 0)
  nu-at m ks es q = Data.List.Relation.Unary.All.map (λ {g} → main-miss {g}) (names-in ks es 0) , namesU ks es 0
    where
      main-miss : ∀ {g} → Idx 0 (length ks) g → VFun.name m ≢ VFun.name g
      main-miss {g} (i , le , lt , nm) = apart m g (inj₁ q) nm (λ e → <-irrefl (sym e) lt)

------------------------------------------------------------------------
-- ★★ at the apex instance (`VCode.Apex.Instance.I`): its image parameter, and `frq`, `nu`
------------------------------------------------------------------------

module At {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
          (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) where

  -- the compiler's image (`Compile.ImageAndFile.imageU`'s term): main's start body, then `vprog`. The instance's
  -- `image` parameter (`VCode.Apex.Instance.I`, `VCode.Apex.BaseSimulation.Apex`): it is read by main's start memory alone (`Start.fs₁`,
  -- the `c-start` step, which reads no image: `Flat.flat-exec-instr-prog-irrelevant`)
  image₀ : AbstractTrace
  image₀ = Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC (fs-numerics Mach) ldConst k ro (ProgramV.freeFns ds f (univ ds f) refl) (ProgramV.mainV ds f (univ ds f) refl) (ProgramV.vprog ds f (univ ds f) refl)

  opaque
    unfolding Once.LinCore.VCode.Apex.Instance.I.fr Once.LinCore.VCode.Apex.Instance.I.Pv

    -- the instance's sizing is the emission's
    frq : ∀ g → Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image₀ g ≡ Once.LinCore.VCode.Compile.Emit.Emit.Prog.frOf (fs-numerics Mach) ldConst k ro (ProgramV.freeFns ds f (univ ds f) refl) g
    frq g = refl

    -- main's and the program's names pairwise apart
    nu : Once.LinCore.VCode.Emit.ImageFacts.NamesU (fs-numerics Mach) {Mach} (ProgramV.mainV ds f (univ ds f) refl ∷ Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image₀)
    nu = Names.nu-at ds f (Once.LinCore.VCode.Compile.Emit.Emit.Prog.frOf (fs-numerics Mach) ldConst k ro (ProgramV.freeFns ds f (univ ds f) refl)) (ProgramV.mainV ds f (univ ds f) refl) _ _ refl
