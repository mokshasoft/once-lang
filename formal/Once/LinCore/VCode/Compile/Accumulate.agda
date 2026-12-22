-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Accumulate — plan 0.159 C7 (the user, 2026-12-16), unproved: A FOLD INTO A FUNCTION,
-- CALLED WITH ITS ACCUMULATOR.
--
-- A tree's fold whose carrier is a function (`CoreOpt.Recognise.Accumulate`) answers a closure, which is then called:
-- `CoreOpt.AccLoop` puts the two calls side by side. Here
--
--   * such a fold's key `j` gets a second function, `accName j`: the fold's parameters, then the accumulator. Its code
--     is the two calls (`twoCalls`); its loop form is the walk (`AccWalk`, bench/cata/hand/tree-flatten.s at CHAIN);
--   * the two calls side by side, anywhere in the program, are one call of it (`siteF`).
--
-- The image and its keys are not touched, nor is a program without such a fold.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Compile.Accumulate (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List using (List; []; _∷_; _++_; length; map; upTo)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold)
open import Once.LinCore.Image.Universe fmt bw using (Univ; AKey; allK; univ; cty; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqName)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; module ProgramV; cellW; muLay; st)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; fieldsOf)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (Step; word; build; Accum; accum; accum?)

------------------------------------------------------------------------
-- 1. The call sites
------------------------------------------------------------------------

-- a fold's name with its accumulator entry's
Entries : Set
Entries = List (CanonicalName × CanonicalName)

entryAt : Entries → CanonicalName → Maybe CanonicalName
entryAt []             g = nothing
entryAt ((f , a) ∷ es) g = if eqName (e-fn f) (e-fn g) then just a else entryAt es g

-- ★ `r := call f as ; rs := callc r (r, bs)` is `rs := call (accName f) (as, bs)` (`r`, an owned closure, is used there alone)
siteK : Entries → VCode ℕ → VCode ℕ
joinC : CanonicalName → List ℕ → List ℕ → ℕ → List ℕ → List ℕ → VCode ℕ → Maybe CanonicalName → VCode ℕ
joinC f as (r ∷ []) c (b ∷ bs) rs k (just a) =
  if (r ≡ᵇ c) ∧ (r ≡ᵇ b) then vcall a (as ++ bs) rs ⨾ k else vcall f as (r ∷ []) ⨾ vcallc c 4 (b ∷ bs) rs ⨾ k
{-# CATCHALL #-}
joinC f as xs c bs rs k m = vcall f as xs ⨾ vcallc c 4 bs rs ⨾ k
siteK es (vcall f as xs ⨾ vcallc c 4 bs rs ⨾ k) = joinC f as xs c bs rs (siteK es k) (entryAt es f)
-- (plan 0.159 arm 3, foldl) a literal between the two calls (the accumulator's start, made after the fold's call)
-- moved before them: it reads nothing, and its name is neither the call's argument nor its answer
siteK es (vcall f as xs ⨾ vlit d l ⨾ vcallc c w bs rs ⨾ k) =
  if (w ≡ᵇ 4) ∧ Data.Bool.not (inN d (as ++ xs)) then vlit d l ⨾ joinC f as xs c bs rs (siteK es k) (entryAt es f)
  else vcall f as xs ⨾ vlit d l ⨾ vcallc c w bs rs ⨾ siteK es k
  where
    inN : ℕ → List ℕ → Bool
    inN d []       = false
    inN d (y ∷ ys) = if d ≡ᵇ y then true else inN d ys
{-# CATCHALL #-}
siteK es (i ⨾ k)             = i ⨾ siteK es k
siteK es (jmp l as)          = jmp l as
siteK es (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
siteK es (ret xs)            = ret xs
siteK es leave               = leave

siteF : Entries → VFun ℕ → VFun ℕ
siteF []       g = g
siteF (e ∷ es) g =
  vfun (VFun.name g) (VFun.frame g) (VFun.params g) (siteK (e ∷ es) (VFun.entry g))
       (map (λ b → vblock (VBlock.params b) (siteK (e ∷ es) (VBlock.body b))) (VFun.blocks g)) (VFun.retw g)

------------------------------------------------------------------------
-- 2. The entries of one program
------------------------------------------------------------------------

module Entry (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (svCE; envF; readsF; cellOff; mkFun; seqI)

  -- the two calls: the closure `c`, the answer `s`
  twoCalls : CanonicalName → CanonicalName → List ℕ → ℕ → VFun ℕ
  twoCalls a f ps acc =
    let c = suc acc ; s = suc c
    in mkFun (e-fn a) (ps ++ acc ∷ []) (vcall f ps (c ∷ []) ⨾ vcallc c 4 (c ∷ acc ∷ []) (s ∷ []) ⨾ ret (s ∷ []) , st (suc s) [])

  -- ★ the walk. `x` the node, `n` its fields; a word, a built cell; the fields' words from `flds`, the accumulator
  -- after them (the recogniser's `v n`)
  module AccWalk (own : Bool) (x wC n : ℕ) (A : LTy) (ac : Accum) where
    t m flds acc : ℕ
    t = suc x ; m = 2 + x ; flds = 3 + x ; acc = flds + n

    startL nodeL popL takeL endL : ℕ
    startL = 0 ; nodeL = 1 ; popL = 2 ; takeL = 3 ; endL = 4

    -- the accumulator's cell
    wA : ℕ
    wA = at A
      where
        at : LTy → ℕ
        at (μt F) = cellW (muLay F) (wsz (LF∙ F (μt F)))
        {-# CATCHALL #-}
        at B      = 0

    -- the node's words an expression reads, loaded (`have`: those already)
    has : List ℕ → ℕ → Bool
    has []       i = false
    has (h ∷ hs) i = if h ≡ᵇ i then true else has hs i

    loads : List ℕ → List ℕ → List (VIns ℕ)
    loads have []       = []
    loads have (i ∷ is) = if has (n ∷ have) i then loads have is else vld (flds + i) x (cellOff wC i) ∷ loads have is

    -- (plan 0.159 arm 3, foldl) a field's load placed just before the first instruction that reads it, so a load
    -- whose one use is a register SigOp is next to it and becomes its operand in memory (D635); an instruction not
    -- listed reads it, so the load stays before it
    readsN : ℕ → VIns ℕ → Bool
    readsN d (vmov _ s)    = s ≡ᵇ d
    readsN d (vld _ p _)   = p ≡ᵇ d
    readsN d (vst p _ s)   = (p ≡ᵇ d) Data.Bool.∨ (s ≡ᵇ d)
    readsN d (vop _ as _)  = has as d
    {-# CATCHALL #-}
    readsN d i             = true

    placeLd : VIns ℕ → List (VIns ℕ) → List (VIns ℕ)
    placeLd l@(vld d p k) []       = l ∷ []
    placeLd l@(vld d p k) (i ∷ is) = if readsN d i then l ∷ i ∷ is else i ∷ placeLd l is
    {-# CATCHALL #-}
    placeLd l is                   = l ∷ is

    placeAll : List (VIns ℕ) → List (VIns ℕ) → List (VIns ℕ)
    placeAll []       is = is
    placeAll (l ∷ ls) is = placeLd l (placeAll ls is)

    Code : Set
    Code = Maybe (List (VIns ℕ) × ℕ)

    -- each field of the built cell, as it is come to
    fields : List ℕ → ℕ → List SV → ℕ → Code
    fields have i []       fr = just (vmov acc m ∷ [] , fr)
    fields have i (e ∷ es) fr = svCE e (envF flds) fr >>= put
      where
        put : List (VIns ℕ) × List ℕ × ℕ → Code
        put (is , (v ∷ []) , fr′) =
          fields (have ++ readsF e []) (suc i) es fr′ >>= λ q →
          just (loads have (readsF e []) ++ is ++ vst m (cellOff wA i) v ∷ proj₁ q , proj₂ q)
        {-# CATCHALL #-}
        put r = nothing

    step : Step → ℕ → Code
    step (word e)   fr = svCE e (envF flds) fr >>= take
      where
        take : List (VIns ℕ) × List ℕ × ℕ → Code
        take (is , (v ∷ []) , fr′) = just (placeAll (loads [] (readsF e [])) is ++ vmov acc v ∷ [] , fr′)
        {-# CATCHALL #-}
        take r = nothing
    step (build es) fr = fields [] 0 es fr >>= λ q → just (valloc m wA ∷ proj₁ q , proj₂ q)

    stepM : Maybe Step → ℕ → Code
    stepM nothing  fr = just ([] , fr)
    stepM (just s) fr = step s fr

    freeN : VCode ℕ → VCode ℕ
    freeN k = if own then vfree x wC ⨾ k else k

    fn : CanonicalName → List ℕ → Maybe (VFun ℕ)
    fn a ps = by (Accum.first ac)
     where
     -- a list: nothing waits (bench/cata/hand/list-foldl.s, list-rev.s)
     by : Maybe (ℕ × Maybe Step) → Maybe (VFun ℕ)
     by nothing = step (Accum.between ac) (suc acc) >>= λ q → just (if own then listOwn q else listLent q)
       where
       -- (plan 0.159 arm 3, foldl) owned: the first cell `f` and the last so far `l` kept, the list spliced onto the
       -- free list whole at the end (`vfreec`, the hand's `SPLICE2`), as `forward-monoid`'s loop
       listOwn listLent : List (VIns ℕ) × ℕ → VFun ℕ
       listOwn q =
         let f = proj₂ q ; l = suc f
         in mkFun (e-fn a) (ps ++ acc ∷ [])
              (brt x 3 [] 0 []
              , st (suc l) (map (vblock [])
                  ( (vmov f x ⨾ jmp 1 [])
                  ∷ seqI (proj₁ q) (vmov l x ⨾ vld x x (cellOff wC (Accum.second ac)) ⨾ brt x 2 [] 1 [])
                  ∷ (vfreec f l wC ⨾ jmp 3 [])
                  ∷ ret (acc ∷ []) ∷ [])))
       listLent q =
         mkFun (e-fn a) (ps ++ acc ∷ [])
           (brt x 1 [] 0 []
           , st (proj₂ q) (map (vblock [])
               ( seqI (proj₁ q) (vld t x (cellOff wC (Accum.second ac)) ⨾ freeN (vmov x t ⨾ brt x 1 [] 0 []))
               ∷ ret (acc ∷ []) ∷ [])))
     by (just (first , before)) =
      stepM before (suc acc) >>= λ b →
      step (Accum.between ac) (proj₂ b) >>= λ q →
      just (mkFun (e-fn a) (ps ++ acc ∷ [])
        (brt x endL [] startL []
        , st (proj₂ q) (map (vblock [])
            ( (vtag t 0 ⨾ vpush t ⨾ jmp nodeL [])
            ∷ seqI (proj₁ b) (vpush x ⨾ vld x x (cellOff wC first) ⨾ brt x popL [] nodeL [])
            ∷ (vpop x ⨾ brt x endL [] takeL [])
            ∷ seqI (proj₁ q) (vld t x (cellOff wC (Accum.second ac)) ⨾ freeN (vmov x t ⨾ brt x popL [] nodeL []))
            ∷ ret (acc ∷ []) ∷ []))))

  -- (every field one word: the recogniser's field `i` is then the cell's payload word `i`)
  fieldsN : LF → ℕ
  fieldsN (Kone ⊕f G) = proj₂ (layIn G 0)
  {-# CATCHALL #-}
  fieldsN F           = 0

  -- an entry: its two names, its function, its loop form
  One′ : Set
  One′ = (CanonicalName × CanonicalName) × VFun ℕ × Maybe (VFun ℕ)

  accArg : LTy → LTy
  accArg (Fn k g A B) = A
  {-# CATCHALL #-}
  accArg A            = A

  entryOf : ℕ → CanonicalName → CanonicalName → (own : Bool) → (x : ℕ) → List ℕ → LF → LTy → Maybe Accum → Maybe One′
  entryOf k f a own x ps F C (just ac) =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F))) ; n = fieldsN F
    in if n ≡ᵇ wC then just ((f , a) , twoCalls a f ps (3 + x + n) , AccWalk.fn own x wC n (accArg C) ac a ps) else nothing
  entryOf k f a own x ps F C nothing   = nothing

  -- key `j`'s, its second name's number `k`
  entryK : ∀ {σ} → ℕ → ℕ → Key σ → Maybe One′
  entryK j k (kfold ds F {E} {A} alg)    =
    entryOf k (nameOf j) (nameOf k) true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) F A (accum? ds F alg)
  entryK j k (kbfold ds F {E} {A} p alg) =
    entryOf k (nameOf j) (nameOf k) false (wsz E) (wsz E ∷ upTo (wsz E)) F A (accum? ds F alg)
  {-# CATCHALL #-}
  entryK j k κ                           = nothing

  entriesOf : List AKey → ℕ → ℕ → List One′
  entriesOf []             j k = []
  entriesOf ((σ , κ) ∷ ks) j k = add (entryK j k κ)
    where
      add : Maybe One′ → List One′
      add (just e) = e ∷ entriesOf ks (suc j) (suc k)
      add nothing  = entriesOf ks (suc j) k

------------------------------------------------------------------------
-- 3. ★ The program with its entries (the names past main's, which is past the keys')
------------------------------------------------------------------------

module ProgramA {Γ} (ds : Defs Γ) (f : LTm Γ One One) (V : Univ) (eV : univ ds f ≡ V) where
  open ProgramW ds f V eV using (ncty)
  open ProgramV ds f V eV using (mainV; vprog; vloops)

  opaque
    entries : List (Entry.One′ V ncty)
    entries = Entry.entriesOf V ncty (allK V) 0 (suc (length (allK V)))

  names : Entries
  names = map proj₁ entries

  mainA : VFun ℕ
  mainA = siteF names mainV

  aprog : List (VFun ℕ)
  aprog = map (siteF names) vprog ++ map (λ e → proj₁ (proj₂ e)) entries

  aloops : List (List (VFun ℕ))
  aloops = vloops ++ map (λ e → Data.Maybe.maybe′ (_∷ []) [] (proj₂ (proj₂ e))) entries

  -- (plan 0.159 route 1, `VCode.Passes.Narrow`) their spellings, at a variable universe (D700: instantiated, never
  -- compared by evaluating the concrete program)
  aprog-eq : aprog ≡ map (siteF (map proj₁ entries)) vprog ++ map (λ e → proj₁ (proj₂ e)) entries
  aprog-eq = refl

  aloops-eq : aloops ≡ vloops ++ map (λ e → Data.Maybe.maybe′ (_∷ []) [] (proj₂ (proj₂ e))) entries
  aloops-eq = refl

  mainA-eq : mainA ≡ siteF (map proj₁ entries) mainV
  mainA-eq = refl
