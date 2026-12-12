-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.OwedInstance (was `VOwedApex`, T4b) — plan 0.159 R2b: ★ THE INSTANCE'S FACTS that
-- `VCode.Sim.Base.Assembly.BB.Owed` asks at the apex, for the concrete instance: the program
-- `VCode.Lowering.FindFunction.FB.Prog` (main, then `ProgramV.funsOf`'s functions), the emission's
-- sizing `VCode.Compile.Emit.Emit.frOf`, and main's start memory after the emission's
-- first instruction (`c-start`, over master's start state).
--
--   * `o-made` (D736): every function of the program is `mkFun`'s
--     (`made-prog`), by refl per builder.
--   * `o-fr` (D541/D736): the emission's sizing covers a made function's
--     reservation (`made-frOf`): the buffer `bufOf` bounds every sigop's
--     need (`needC-le`, `needB-le`). As stated in `Owed` (∀ g, made or
--     not) it is false at `frOf` (`frOf-not-all`): the field must take
--     `Made g` (see the result's wiring).
--   * `o-run₀`, `o-start-log`, `o-fs₀` (D721/D722/D728/D729): at the start
--     memory `Start.m₀`, by refl.
--   * `arch`'s register add (`MonoidArch.rx`) at a frame of two slots or more
--     (`Rx.rx2`); every `frOf` frame has two (`frOf-2`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_; _⊔_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Bool
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; ⊔-lub; m≤m⊔n; m≤n⊔m; m≤m+n; n≤1+n; <⇒<ᵇ; 1+n≰n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.SigOp.Info using (SigOpSem; mk-info')
open import Once.Type using (fits-int)
open import Data.List.Membership.Propositional using (_∈_)
import Once.Spec.Type as ST
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.IR using (numtype-as-type)

module Once.LinCore.VCode.Apex.OwedInstance
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sig; LF∙; μt)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vcall; vcallc; vfreec; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needC; needB; needOp; module Lowering; module ProgramV; cellW; muLay; flatK?)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; module In; Univ; module Univ; cty)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; bsig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp; isOp-inv)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.MainEnd
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Arm.Monoid.Op
import Once.LinCore.VCode.Arm.Monoid.Loop

------------------------------------------------------------------------
-- ★ o-fr: the emission's sizing covers a made function's reservation
------------------------------------------------------------------------

module Fr (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; sizeBs; sizeF; bufOf; frOf; bufI; maxN)

  private
    if-le : ∀ (b : Bool) a r → (if b then suc a else 0) ≤ suc (a + r)
    if-le true  a r = s≤s (m≤m+n a r)
    if-le false a r = z≤n

    op-le : ∀ s a r → needOp s a r ≤ suc (a + r)
    op-le s a r = ⊔-lub (⊔-lub (s≤s z≤n) (n≤1+n (a + r))) (if-le _ a r)

    rest : ∀ c b → needC c ≤ suc (proj₂ (sizeC c)) → needC c ≤ suc (b ⊔ proj₂ (sizeC c))
    rest c b ih = ≤-trans ih (s≤s (m≤n⊔m b (proj₂ (sizeC c))))

  -- a code's sigop need: at most one past its buffer
  needC-le : ∀ c → needC c ≤ suc (proj₂ (sizeC c))
  needC-le (vop s as rs ⨾ c) =
    ⊔-lub (≤-trans (op-le s (length as) (length rs)) (s≤s (m≤m⊔n (length as + length rs) (proj₂ (sizeC c))))) (rest c (length as + length rs) (needC-le c))
  needC-le (i@(vmov _ _) ⨾ c)         = rest c (bufI i) (needC-le c)
  needC-le (i@(vld _ _ _) ⨾ c)        = rest c (bufI i) (needC-le c)
  needC-le (i@(vst _ _ _) ⨾ c)        = rest c (bufI i) (needC-le c)
  needC-le (i@(vaddr _ _ _) ⨾ c)      = rest c (bufI i) (needC-le c)
  needC-le (i@(valloc _ _) ⨾ c)       = rest c (bufI i) (needC-le c)
  needC-le (i@(vfree _ _) ⨾ c)        = rest c (bufI i) (needC-le c)
  needC-le (i@(vfreec _ _ _) ⨾ c)     = rest c (bufI i) (needC-le c)
  needC-le (i@(vlit _ _) ⨾ c)         = rest c (bufI i) (needC-le c)
  needC-le (i@(vtag _ _) ⨾ c)         = rest c (bufI i) (needC-le c)
  needC-le (i@(vcode _ _) ⨾ c)        = rest c (bufI i) (needC-le c)
  needC-le (i@(vnz _ _) ⨾ c)          = rest c (bufI i) (needC-le c)
  needC-le (i@(vcall _ _ _) ⨾ c)      = rest c (bufI i) (needC-le c)
  needC-le (i@(vcallc _ _ _ _) ⨾ c)   = rest c (bufI i) (needC-le c)
  needC-le (jmp l as)                 = z≤n
  needC-le (brt t l₀ a₀ l₁ a₁)        = z≤n
  needC-le (ret xs)                   = z≤n
  needC-le leave                      = z≤n

  -- the blocks' accumulator, one block on
  nxt : VBlock ℕ → ℕ × ℕ → ℕ × ℕ
  nxt b acc = ( maxN (VBlock.params b) ⊔ proj₁ (sizeC (VBlock.body b)) ⊔ proj₁ acc
              , length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b)) ⊔ proj₂ acc )

  acc-le : ∀ bs acc → proj₂ acc ≤ proj₂ (sizeBs bs acc)
  acc-le []       acc = ≤-refl
  acc-le (b ∷ bs) acc =
    ≤-trans (m≤n⊔m (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc)) (acc-le bs (nxt b acc))

  private
    body-le : ∀ b bs acc → needC (VBlock.body b) ≤ suc (proj₂ (sizeBs bs (nxt b acc)))
    body-le b bs acc =
      ≤-trans (needC-le (VBlock.body b))
        (s≤s (≤-trans (m≤n⊔m (length (VBlock.params b)) (proj₂ (sizeC (VBlock.body b))))
               (≤-trans (m≤m⊔n (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc)) (acc-le bs (nxt b acc)))))

  needB-le : ∀ bs acc → needB bs ≤ suc (proj₂ (sizeBs bs acc))
  needB-le []       acc = z≤n
  needB-le (b ∷ bs) acc = ⊔-lub (body-le b bs acc) (needB-le bs (nxt b acc))

  -- the entry's accumulator
  acc₀ : VFun ℕ → ℕ × ℕ
  acc₀ g = (maxN (VFun.params g) ⊔ proj₁ (sizeC (VFun.entry g)) , length (VFun.params g) ⊔ proj₂ (sizeC (VFun.entry g)))

  private
    entry-le : ∀ g → needC (VFun.entry g) ≤ suc (proj₂ (sizeF g))
    entry-le g =
      ≤-trans (needC-le (VFun.entry g))
        (s≤s (≤-trans (m≤n⊔m (length (VFun.params g)) (proj₂ (sizeC (VFun.entry g)))) (acc-le (VFun.blocks g) (acc₀ g))))

    top-le : ∀ g → suc (proj₂ (sizeF g)) ≤ frOf g
    top-le g = ≤-trans (s≤s (m≤n⊔m 1 (proj₂ (sizeF g)))) (m≤m+n (suc (bufOf g)) _)

  -- ★ (D541/D736) a function made as VLower makes it (`VCode.Machine.FrameCoversCode.Made`, unfolded): the emission's frame covers its reservation
  made-frOf : ∀ g → VFun.frame g ≡ 1 ⊔ (needC (VFun.entry g) ⊔ needB (VFun.blocks g)) → VFun.frame g ≤ frOf g
  made-frOf g mg =
    ≤-trans (≤-reflexive mg)
      (≤-trans (⊔-lub (s≤s z≤n) (⊔-lub (entry-le g) (needB-le (VFun.blocks g) (acc₀ g)))) (top-le g))

  -- every emitted frame has the buffer's slot and the save slot: two at least
  frOf-2 : ∀ g → 2 ≤ frOf g
  frOf-2 g = ≤-trans (s≤s (m≤m⊔n 1 (proj₂ (sizeF g)))) (m≤m+n (suc (bufOf g)) _)

  -- ★ `Owed.o-fr` as stated (every function, made or not) is FALSE at `frOf`: the emission's sizing
  -- reads the code, not the field `VFun.frame`; a function whose field exceeds it is a counterexample
  private
    g-at : ℕ → VFun ℕ
    g-at N = vfun (e-fn (nameOf 0)) N [] leave []

    fr-same : ∀ N → frOf (g-at N) ≡ frOf (g-at 0)
    fr-same N = refl

  frOf-not-all : ¬ (∀ g → VFun.frame g ≤ frOf g)
  frOf-not-all h = 1+n≰n (subst (suc (frOf (g-at 0)) ≤_) (fr-same (suc (frOf (g-at 0)))) (h (g-at (suc (frOf (g-at 0))))))

------------------------------------------------------------------------
-- ★ o-made: the program's functions are `mkFun`'s
------------------------------------------------------------------------

module Made {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV)
  open Lowering U ncty using (mkFun; lowBlock; monoidFoldFun; monoidFoldOr; lentFoldFun; lentFoldOr; blockFun; tramp; tfun; trampCm; trampFm)
  open In U using (BIn)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (Made)

  made-mk : ∀ x ps r → Made (mkFun x ps r)
  made-mk x ps r = refl

  made-low : ∀ {σ} j (κ : Key σ) ev → Made (lowBlock j κ ev)
  made-low {bsig nothing A B}  j κ ev = refl
  made-low {bsig (just E) A B} j κ ev = refl

  made-sum : ∀ j wE wC r → Made (monoidFoldFun j wE wC r)
  made-sum j wE wC (mfold c g s h) = refl
  made-sum j wE wC (mcase c z)     = refl

  made-or : ∀ {Γ′} (ds′ : Defs Γ′) j F {E A} {pa : SrcPath} alg ev (m : Maybe _) → Made (monoidFoldOr ds′ j F {E} {A} {pa} alg ev m)
  made-or ds′ j F {E} alg ev (just r) = made-sum j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  made-or ds′ j F {pa = pa} alg ev nothing  = made-low j (kfold {at = pa} ds′ F alg) ev

  -- (T3b S6b) the lent arms
  made-lent : ∀ j wE r → Made (lentFoldFun j wE r)
  made-lent j wE (mfold c g s h) = refl
  made-lent j wE (mcase c z)     = refl

  made-lor : ∀ {Γ′} (ds′ : Defs Γ′) j F {E A} {pa : SrcPath} p alg ev (m : Maybe _) → Made (lentFoldOr ds′ j F {E} {A} {pa} p alg ev m)
  made-lor ds′ j F {E} p alg ev (just r) = made-lent j (wsz E) r
  made-lor ds′ j F {pa = pa} p alg ev nothing  = made-low j (kbfold {at = pa} ds′ F p alg) ev

  made-block : ∀ {σ} j (κ : Key σ) ev → Made (blockFun j κ ev)
  made-block j (kfold ds′ F alg) ev       = made-or ds′ j F alg ev (monoidFold? ds′ F alg)
  made-block j κ@(kbody1 _ _ _) ev        = made-low j κ ev
  made-block j κ@(kbodyω _ _ _) ev        = made-low j κ ev
  made-block j (kbfold ds′ F p alg) ev    = made-lor ds′ j F p alg ev (lentRead ds′ F alg)
  made-block j κ@(kobs _ _ _) ev          = made-low j κ ev
  made-block j κ@(kcopy _) ev             = made-low j κ ev
  made-block j κ@(kfree _) ev             = made-low j κ ev
  made-block j κ@(ktr1 _ _ _) ev          = made-low j κ ev
  made-block j κ@(ktrω _ _ _) ev          = made-low j κ ev
  made-block j κ@(ktro _ _ _) ev          = made-low j κ ev
  made-block j κ@(ktrc _ _) ev            = made-low j κ ev
  made-block j κ@(ktrf _ _) ev            = made-low j κ ev

  private
    all-if : ∀ (b : Bool) {xs : List (VFun ℕ)} → All Made xs → All Made (if b then xs else [])
    all-if true  a = a
    all-if false a = []

  -- (G1) a cell's copy or free trampoline, its type flat or not
  made-trC : ∀ j T₀ m → Made (trampCm j T₀ m)
  made-trC j T₀ nothing  = refl
  made-trC j T₀ (just _) = refl

  made-trF : ∀ j T₀ m → Made (trampFm j T₀ m)
  made-trF j T₀ nothing  = refl
  made-trF j T₀ (just _) = refl

  made-tramp : ∀ {σ} j (κ : Key σ) → All Made (tramp j κ)
  made-tramp j (kbody1 _ _ _)   = refl ∷ []
  made-tramp j (kbodyω _ _ _)   = refl ∷ []
  made-tramp j (kobs _ _ _)     = refl ∷ []
  made-tramp j (kcopy T₀)       = all-if _ (made-trC j T₀ (flatK? (kcopy T₀)) ∷ [])
  made-tramp j (kfree T₀)       = all-if _ (made-trF j T₀ (flatK? (kfree T₀)) ∷ [])
  made-tramp j (kfold _ _ _)    = []
  made-tramp j (kbfold _ _ _ _) = []
  made-tramp j (ktr1 _ _ _)     = []
  made-tramp j (ktrω _ _ _)     = []
  made-tramp j (ktro _ _ _)     = []
  made-tramp j (ktrc _ _)       = []
  made-tramp j (ktrf _ _)       = []

  made-funs : ∀ ks (es : All BIn ks) j → All Made (funsOf ks es j)
  made-funs []             []       j = []
  made-funs ((σ , κ) ∷ ks) (e ∷ es) j = made-block j κ e ∷ ++⁺ (made-tramp j κ) (made-funs ks es (suc j))

  -- ★★ o-made, at `Pv = VCode.Lowering.FindFunction.FB.Prog` (= `mainV ∷ funsOf (allK U) blocks-all 0`)
  made-prog : All Made (mainV ∷ funsOf (allK U) blocks-all 0)
  made-prog = refl ∷ made-funs (allK U) blocks-all 0

------------------------------------------------------------------------
-- ★ o-run₀, o-start-log, o-fs₀: main's start memory
------------------------------------------------------------------------

module Start {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
             (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
             (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ))
             (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS) (image : AbstractTrace) where
  open ProgramV ds f (univ ds f) refl using (mainV)
  open FlatMachine {FS} using (FlatState; module FlatState; mkFlat; flat-exec-instr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Once.LinCore.VCode.Sim.Base.MainEnd.EB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (vstart)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (FrameOK; Ctr)

  -- master's start (`Start.StartR.start-fs`): outside every frame, nothing in the heap or the log,
  -- the heap counter past the one ref master reserves
  start-fs : FlatState
  start-fs = mkFlat (mkLocState entry-regs (λ _ _ → nothing) (λ _ → nothing) false [] false false)
                    (mkAllocState entry-frame [] 0 0 1 (λ _ → 0) (λ _ → false)) 0

  -- the emission's first instruction (`VCode.Compile.Emit.Emit.progC`: `c-start (frOf mainF) start-stack-words`), at the sizing
  fs₁ : FlatState
  fs₁ = flat-exec-instr (instr-ctrl (c-start (fr mainV) start-stack-words)) image start-fs

  -- ★ the VCode machine's start memory: the flat machine's after its first step
  m₀ : Mem
  m₀ = mem (FlatState.floc fs₁) (FlatState.falloc fs₁)

  o-run₀ : LocState.halted (locOf {FS} ldConst fr (vstart m₀)) ≡ false
  o-run₀ = refl

  o-start-log : LocState.ev-log (locOf {FS} ldConst fr (vstart m₀)) ≡ []
  o-start-log = refl

  o-fs₀ : FrameOK (vstart m₀)
  o-fs₀ = (s≤s z≤n , λ x _ → refl) , refl , tt

  -- the same of any start memory with these facts
  fs₀-of : ∀ (m : Mem) → Ctr (Mem.alloc m) → AllocState.frame-slots (Mem.alloc m) ≡ fr mainV
         → AllocState.saved-frames (Mem.alloc m) ≡ [] → FrameOK (vstart m)
  fs₀-of m c e s = c , e , tt

------------------------------------------------------------------------
-- ★ arch's register add (`VCode.Sim.Step.FoldCall.MonoidArch.rx`) at a frame of two slots or more
------------------------------------------------------------------------

module Rx {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; kind; k-reg)
  open Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf)
  open RegExOf ldConst k ro 1 (e-fn (nameOf 0)) 0 (λ _ → 0) [] using (regEx)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx)

  IntW : StoredValue FS → Set
  IntW = Once.LinCore.VCode.Arm.Monoid.Op.IntW fmt {FS} ldConst

  private
    T-true : ∀ b → Data.Bool.T b → b ≡ true
    T-true true _ = refl

    kind-int : (cB : ST.Base ST.∅ₖ (numtype-as-type NInt)) → kind cB ≡ k-reg
    kind-int ST.b-Int = refl

    win : ∀ (m : Mem) fsF → 2 ≤ fsF → AllocState.frame-slots (Mem.alloc m) ≡ fsF
        → ∀ j′ → j′ < 2 → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
    win m fsF le refl j′ lt = T-true (j′ <ᵇ fsF) (<⇒<ᵇ (≤-trans lt le))

    -- the add, by its two forms, either operand order
    rx-add : ∀ {A B} n (e : SigOpSem A B) bA cB → IsAdd e
           → FrameSemantics.fs-rsig FS (mk-info' n e bA cB) ≡ true
           → ∀ (hf : Bool) x y (m : Mem) → LocState.halted (Mem.loc m) ≡ false
           → (∀ j′ → j′ < 2 → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true)
           → RegEx (sig (mk-info' n e bA cB)) (argsOf hf (SV-Lit fits-int x) (SV-Lit fits-int y)) m
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-01 rs true  x y m hm bf = regEx _ _ m refl (kind-int cB) refl rs hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-01 rs false x y m hm bf = regEx _ _ m refl (kind-int cB) refl rs hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-10 rs true  x y m hm bf = regEx _ _ m refl (kind-int cB) refl rs hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-10 rs false x y m hm bf = regEx _ _ m refl (kind-int cB) refl rs hm bf ≤-refl

  -- ★ `MonoidArch.rx` with the frame's two slots assumed (the arch's fact: it computes the add inline)
  rx2 : (rsig : ∀ e (s : Sig) → isOp e s ≡ true → FrameSemantics.fs-rsig FS (Sig.info s) ≡ true)
      → ∀ e (s : Sig) (hf : Bool) (fsF : ℕ) (h a : StoredValue FS) (m : Mem) → 2 ≤ fsF → isOp e s ≡ true → IntW h → IntW a
      → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF → RegEx s (argsOf hf h a) m
  rx2 rsig plus (sig (mk-info' n e bA cB)) hf fsF h a m le iso (x , refl) (y , refl) hm fs =
    rx-add n e bA cB (isOp-inv plus (sig (mk-info' n e bA cB)) iso) (rsig plus (sig (mk-info' n e bA cB)) iso) hf x y m hm (win m fsF le fs)
