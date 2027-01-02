-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Program.TableNow — plan 0.159 imf-cl: A REFERENCE INTO THE TABLE RETURNS AT ONCE.
--
-- `Bridge.Expr.MeaningProof.RefOK`'s now-part at the program's table: a reference at its definition's type
-- (`Build.TypeIn`) is, at master's table (`tableEnv`), a morphism that returns at once, related
-- (`Bridge.Expr.Now.NowT`). By induction on the table in source order (no recursion, D241):
--
--   * the head entry (`hit`): its call is its body's (`TableCall.tableEnv-hit`), and its body returns at
--     once by the fundamental lemma (`Now.Expr.Fundamental.now-elab`) over the entries below it and the
--     FFI declarations the world answers (`SigNow`, the premise `pv`);
--   * an entry of another name (`skip-call`) keeps a call's (`TableCall.tableEnv-skip`; names distinct,
--     `Build.apart-ref`).
--
-- What a reference needs of its call (`CallNow`): at a pure arrow, or a value, the call at once; at an
-- effectful arrow nothing (a closure returns at once whatever its body does, `Now.now-curryᵖ`).
------------------------------------------------------------------------
{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Program.TableNow (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.AllPairs as AP
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (sym; subst; cong)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.String using (String)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type; _⇒[_]_)
import Once.Spec.Type as ST
import Once.Spec.Context as SC
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.IRTy using (IRTy; ⌊_⌋)
import Once.IRTy as I
import Once.IR as M
open import Once.IR.Ref using (refIR)
open import Once.Contract using (ISig)
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Denotation.Program using (IRFun; irFun; tableEnv)
open Once.Denotation.Program.IRFun using (fname)
import Once.Adequacy.TableCall
open import Once.Adequacy.ElaborateLinked using (DeclIn)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Compile.Source using (CompiledSrc; mkCompiledSrc; Src; src; srcIR)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; NowR; NowT; nowT; PureOnly; now-id; now-∘; now-snd; now-terminal; now-app; now-curryᵖ; now-dom)
open NowT using (at)
import Once.LinCore.Bridge.Expr.Now.Expr
open import Once.LinCore.Bridge.Expr.Now.SigOp fmt ans using (SigNow; now-sigOp)
open import Once.LinCore.Bridge.Program.Build fmt using (TypeIn; NamesOK; TypedBodies; apart-ref; dcDom; dcCod; dcIR; irE; tblOf)

private
  module TC = Once.Adequacy.TableCall fmt ans using (tableEnv-hit; tableEnv-skip)
  module NE = Once.LinCore.Bridge.Expr.Now.Expr fmt ans using (module Fundamental)

------------------------------------------------------------------------
-- 1. What a reference needs of its call.
------------------------------------------------------------------------

-- a definition's purity: its arrow's, a value's pure (it is returned on `tt`)
purT : Type → G.Purity
purT (A ⇒[ G.mk-kind q π ] B) = π
purT ST.Unit     = G.pure
purT ST.Void     = G.pure
purT (X ST.* Y)  = G.pure
purT (X ST.+ Y)  = G.pure
purT (ST.μ F)    = G.pure
purT (ST.ν F φ)  = G.pure
purT ST.Int      = G.pure
purT ST.Float    = G.pure
purT (ST.var ())

poMap : ∀ π {X Y : Set} → (X → Y) → PureOnly π X → PureOnly π Y
poMap G.pure f x = f x
poMap G.act  f x = tt
poMap G.eff  f x = tt

-- ★ the call at a definition's key (`Build.irE`'s), at once where the definition is pure
CallNow : CallEnv → CanonicalName → Type → Set
CallNow ρ f T = PureOnly (purT T) (NowT ρ (gr (dcDom T)) (gr (dcCod T)) (M.Call {⌊ dcDom T ⌋} {⌊ dcCod T ⌋} f))

-- ★ a reference, case for case `refIR`, from its call
ref-now : ∀ {ρ : CallEnv} (T : Type) (x : String) → CallNow ρ (bare x) T → NowT ρ tt (gr T) (refIR T (bare x))
ref-now {ρ} (A ⇒[ G.mk-kind G.Zero π ] B) x cn = now-curryᵖ ρ {π = π} (poMap π (λ nc → now-∘ ρ nc (now-snd ρ)) cn)
ref-now {ρ} (A ⇒[ G.mk-kind G.One π ] B)  x cn = now-curryᵖ ρ {π = π} (poMap π (λ nc → now-∘ ρ nc (now-snd ρ)) cn)
ref-now {ρ} (A ⇒[ G.mk-kind G.Many π ] B) x cn = now-curryᵖ ρ {π = π} (poMap π (λ nc → now-∘ ρ nc (now-snd ρ)) cn)
ref-now {ρ} ST.Unit    x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} ST.Void    x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} (X ST.* Y) x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} (X ST.+ Y) x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} (ST.μ F)   x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} (ST.ν F φ) x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} ST.Int     x cn = now-∘ ρ cn (now-terminal ρ)
ref-now {ρ} ST.Float   x cn = now-∘ ρ cn (now-terminal ρ)
ref-now (ST.var ()) x cn

------------------------------------------------------------------------
-- 2. The head entry, and an entry of another name.
------------------------------------------------------------------------

-- a call of the head entry is its body's
hit-call : ∀ {D E : IRTy} {gd : Gr D} {ge : Gr E} (f : CanonicalName) (es : List IRFun) (b : M.IR D E)
         → NowT (tableEnv fmt ans es) gd ge b → NowT (tableEnv fmt ans (irFun f D E b ∷ es)) gd ge (M.Call {D} {E} f)
hit-call {D} {E} {gd} {ge} f es b nb = nowT λ a n → subst (NowR E ge) (sym (TC.tableEnv-hit f D E b es a)) (at nb a n)

-- an entry of another name keeps a call
skip-call : ∀ {D E : IRTy} {gd : Gr D} {ge : Gr E} (e : IRFun) (es : List IRFun) {f : CanonicalName} → ¬ (fname e ≡ f)
          → NowT (tableEnv fmt ans es) gd ge (M.Call {D} {E} f) → NowT (tableEnv fmt ans (e ∷ es)) gd ge (M.Call {D} {E} f)
skip-call {D} {E} {gd} {ge} e es ne n = nowT λ a na → subst (NowR E ge) (sym (TC.tableEnv-skip e es ne a)) (at n a na)

-- an arrow's entry, `Build.dcIR`'s: the closure applied, at once at a pure arrow
dcArr : ∀ {ρ : CallEnv} π {A B : IRTy} {ga : Gr A} {gb : Gr B} (ir : M.IR I.Unit (A I.⇛[ π ] B))
      → NowT ρ tt (ga , gb) ir → PureOnly π (NowT ρ ga gb (M.apply M.∘ M.⟨ ir M.∘ M.terminal , M.id ⟩))
dcArr {ρ} G.pure ir n = now-app ρ (now-∘ ρ n (now-terminal ρ)) (now-id ρ)
dcArr     G.act  ir n = tt
dcArr     G.eff  ir n = tt

-- a definition's entry, from its value
dc-now : ∀ {ρ : CallEnv} (T : Type) (ir : M.IR I.Unit ⌊ T ⌋) → NowT ρ tt (gr T) ir
       → PureOnly (purT T) (NowT ρ (gr (dcDom T)) (gr (dcCod T)) (dcIR T ir))
dc-now (A ⇒[ G.mk-kind G.Zero π ] B) ir n = dcArr π ir n
dc-now (A ⇒[ G.mk-kind G.One π ] B)  ir n = dcArr π ir n
dc-now (A ⇒[ G.mk-kind G.Many π ] B) ir n = dcArr π ir n
dc-now ST.Unit    ir n = n
dc-now ST.Void    ir n = n
dc-now (X ST.* Y) ir n = n
dc-now (X ST.+ Y) ir n = n
dc-now (ST.μ F)   ir n = n
dc-now (ST.ν F φ) ir n = n
dc-now ST.Int     ir n = n
dc-now ST.Float   ir n = n
dc-now (ST.var ()) ir n

-- ★ the head entry's call, from its body's value
hit : ∀ (T : Type) (f : CanonicalName) (es : List IRFun) (ir : M.IR I.Unit ⌊ T ⌋) → NowT (tableEnv fmt ans es) tt (gr T) ir
    → CallNow (tableEnv fmt ans (irFun f ⌊ dcDom T ⌋ ⌊ dcCod T ⌋ (dcIR T ir) ∷ es)) f T
hit T f es ir n = poMap (purT T) (hit-call f es (dcIR T ir)) (dc-now T ir n)

------------------------------------------------------------------------
-- 3. ★★ THE TABLE: by induction, under the world's answers to the declared FFI values.
------------------------------------------------------------------------

-- the call environment of the table of these sources (master's, `Build.tblOf`)
Env : List CompiledSrc → CallEnv
Env cs = tableEnv fmt ans (tblOf cs)

module _ (σ : ISig) (pv : ∀ {name A} → DeclIn σ name A → SigNow ans name A) where

  -- a definition's body, unoptimized at the empty context, returns at once where its references do
  body-now : ∀ (cs : List CompiledSrc) {T : Type} (s : Src T) → Src.opt s ≡ false
           → (∀ (U : Type) x → TypeIn cs x U → NowT (Env cs) tt (gr U) (refIR U (bare x)))
           → Refs (DeclIn σ) (TypeIn cs) (TypeIn cs) (Src.expr s)
           → NowT (Env cs) tt (gr T) (srcIR s)
  body-now cs (src {Γ = SC.∅} {Ψ = SC.[]} δ m o e) refl rn r =
    now-dom (Env cs) (cong ⌊_⌋ δ) (λ _ _ → tt)
      (now-∘ (Env cs) (NE.Fundamental.now-elab (Env cs) m (λ name c d → now-sigOp (Env cs) name c (pv d)) rn rn e r) (now-id (Env cs)))
  body-now cs (src {Γ = Γ SC.▸ A} () m o e) o≡ rn r

  -- ★ every reference's call, by induction on the table
  now-table : ∀ (cs : List CompiledSrc) → NamesOK cs → TypedBodies σ cs → ∀ {x} {T : Type} → TypeIn cs x T → CallNow (Env cs) (bare x) T
  now-table (mkCompiledSrc _ _ s ∷ cs) (_ AP.∷ nd) (tb , o , r) (here (refl , refl)) =
    hit _ _ (tblOf cs) (srcIR s) (body-now cs s o (λ U y t → ref-now U y (now-table cs nd tb t)) r)
  now-table (c ∷ cs) (ne AP.∷ nd) (tb , o , r) {x} {T} (there t) =
    poMap (purT T) (skip-call (irE c) (tblOf cs) (apart-ref cs ne t)) (now-table cs nd tb t)

  -- ★★ a reference into the table, at its definition's type, returns at once (`MeaningProof.RefOK`'s now-part)
  table-now : ∀ (cs : List CompiledSrc) → NamesOK cs → TypedBodies σ cs → ∀ {x} {T : Type} → TypeIn cs x T
            → NowT (Env cs) tt (gr T) (refIR T (bare x))
  table-now cs nd tb {x} {T} t = ref-now T x (now-table cs nd tb t)
