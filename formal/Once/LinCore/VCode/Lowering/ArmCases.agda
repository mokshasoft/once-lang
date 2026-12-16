-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.ArmCases — plan 0.159 (prototype store arms): ★ AN OWNED FOLD'S ARM IS ITS
-- FALLBACK OR A FUNCTION NAMED BY ITS BLOCK. `Compile.Lower.armOr` picks, by the fold's verdict, the monoid
-- arm, one of the store arms (`storeCode`, `scCode`, `rfCodeW`, `rfCode`, `expCode`, `filtCode`: each its
-- schema where the cons's expression lowers, else the fallback) or the image's code (`lowBlock`). Every schema is
-- `mkFun (e-fn (nameOf j)) …`, so any property of such a function (`Named`) and of the fallback holds of the arm:
-- proved here once, for every property (its name, `FindFunction`; its return word, `FunctionsWalk`). So for a lent
-- fold's arm (`lentArmOr`) and a tree's free (`treeFreeOr`), and for any block's function: `blockFun-p`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _⊔_)
open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_,_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Lowering.ArmCases
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw using (Key; blockᴵ; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; module Univ; module In)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; needC; needB; cellW; muLay; verdictOf; treeOf)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (forward-monoid; general; store-map)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (smap; sfilter; sexpand; srfold; srscan; srfoldW)
open import Once.SourcePath using (SrcPath)

module Arms (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open In U using (CIn)
  open Lowering U ncty using (lowBlock; armOr; storeCode; filtCode; filtH2; expCode; scCode; scCode2; scCode3;
                              rfCode; rfCode2; rfCodeW; rfCodeW2; lentArmOr; lentStoreOr; lentBackCode; lentBack2; treeFreeOr; blockFun; svC; svCA; svCE; svAll; envW; isHd)

  -- a property of every function block `j`'s schemas make (`mkFun (e-fn (nameOf j))`, unfolded)
  Named : ℕ → (VFun ℕ → Set) → Set
  Named j P = ∀ ps c bs → P (vfun (e-fn (nameOf j)) (1 ⊔ (needC c ⊔ needB bs)) ps c bs 1)

  -- each store arm: its schema where the expressions lowered to one word, else the fallback `d`
  storeCode-p : ∀ {P} j wE m d → Named j P → P d → P (storeCode j wE m d)
  storeCode-p j wE nothing                       d n h = h
  storeCode-p j wE (just (is , [] , fr))          d n h = h
  storeCode-p j wE (just (is , r ∷ [] , fr))      d n h = n _ _ _
  storeCode-p j wE (just (is , r ∷ r′ ∷ rs , fr)) d n h = h

  filtH2-p : ∀ {P} j wE wC k ti tr b m fr d → Named j P → P d → P (filtH2 j wE wC k ti tr b m fr d)
  filtH2-p j wE wC k ti tr true  m                              fr d n h = n _ _ _
  filtH2-p j wE wC k ti tr false nothing                        fr d n h = h
  filtH2-p j wE wC k ti tr false (just (hi , [] , f))           fr d n h = h
  filtH2-p j wE wC k ti tr false (just (hi , hr ∷ [] , f))      fr d n h = n _ _ _
  filtH2-p j wE wC k ti tr false (just (hi , hr ∷ h′ ∷ hs , f)) fr d n h = h

  filtCode-p : ∀ {P} j wE wC k m c d → Named j P → P d → P (filtCode j wE wC k m c d)
  filtCode-p j wE wC k nothing                         c d n h = h
  filtCode-p j wE wC k (just (ti , [] , fr))           c d n h = h
  filtCode-p {P} j wE wC k (just (ti , tr ∷ [] , fr))      c d n h = filtH2-p {P} j wE wC k ti tr (isHd c) (svC c (wE + 30) fr) fr d n h
  filtCode-p j wE wC k (just (ti , tr ∷ t′ ∷ ts , fr)) c d n h = h

  expCode-p : ∀ {P} j wE wC m d → Named j P → P d → P (expCode j wE wC m d)
  expCode-p j wE wC (just (is , [] , fr))     d n h = n _ _ _
  expCode-p j wE wC (just (is , r ∷ rs , fr)) d n h = n _ _ _
  expCode-p j wE wC nothing                   d n h = h

  scCode3-p : ∀ {P} j wE ni na ci cr m d → Named j P → P d → P (scCode3 j wE ni na ci cr m d)
  scCode3-p j wE ni na ci cr nothing                         d n h = h
  scCode3-p j wE ni na ci cr (just (hi , [] , fr))           d n h = h
  scCode3-p j wE ni na ci cr (just (hi , hr ∷ [] , fr))      d n h = n _ _ _
  scCode3-p j wE ni na ci cr (just (hi , hr ∷ h′ ∷ hs , fr)) d n h = h

  scCode2-p : ∀ {P} j wE ni na c m d → Named j P → P d → P (scCode2 j wE ni na c m d)
  scCode2-p j wE ni na c nothing                         d n h = h
  scCode2-p j wE ni na c (just (ci , [] , fr))           d n h = h
  scCode2-p {P} j wE ni na c (just (ci , cr ∷ [] , fr))      d n h = scCode3-p {P} j wE ni na ci cr (svCA c (wE + 20) (just (wE + 21)) fr) d n h
  scCode2-p j wE ni na c (just (ci , cr ∷ c′ ∷ cs , fr)) d n h = h

  scCode-p : ∀ {P} j wE m e c d → Named j P → P d → P (scCode j wE m e c d)
  scCode-p j wE nothing                         e c d n h = h
  scCode-p j wE (just (ni , [] , fr))           e c d n h = h
  scCode-p {P} j wE (just (ni , na ∷ [] , fr))      e c d n h = scCode2-p {P} j wE ni na c (svCA e (wE + 20) (just (wE + 21)) fr) d n h
  scCode-p j wE (just (ni , na ∷ n′ ∷ ns , fr)) e c d n h = h

  rfCode2-p : ∀ {P} j wE wC ni na m d → Named j P → P d → P (rfCode2 j wE wC ni na m d)
  rfCode2-p j wE wC ni na nothing                         d n h = h
  rfCode2-p j wE wC ni na (just (ci , [] , fr))           d n h = h
  rfCode2-p j wE wC ni na (just (ci , cr ∷ [] , fr))      d n h = n _ _ _
  rfCode2-p j wE wC ni na (just (ci , cr ∷ c′ ∷ cs , fr)) d n h = h

  rfCode-p : ∀ {P} j wE wC m c d → Named j P → P d → P (rfCode j wE wC m c d)
  rfCode-p j wE wC nothing                         c d n h = h
  rfCode-p j wE wC (just (ni , [] , fr))           c d n h = h
  rfCode-p {P} j wE wC (just (ni , na ∷ [] , fr))      c d n h = rfCode2-p {P} j wE wC ni na (svCA c (wE + 20) (just (wE + 21)) fr) d n h
  rfCode-p j wE wC (just (ni , na ∷ n′ ∷ ns , fr)) c d n h = h

  rfCodeW2-p : ∀ {P} j wE wC k ni na m d → Named j P → P d → P (rfCodeW2 j wE wC k ni na m d)
  rfCodeW2-p j wE wC k ni na nothing                         d n h = h
  rfCodeW2-p j wE wC k ni na (just (ci , [] , fr))           d n h = h
  rfCodeW2-p j wE wC k ni na (just (ci , cr ∷ [] , fr))      d n h = n _ _ _
  rfCodeW2-p j wE wC k ni na (just (ci , cr ∷ c′ ∷ cs , fr)) d n h = h

  rfCodeW-p : ∀ {P} j wE wC k m c d → Named j P → P d → P (rfCodeW j wE wC k m c d)
  rfCodeW-p j wE wC k nothing                         c d n h = h
  rfCodeW-p j wE wC k (just (ni , [] , fr))           c d n h = h
  rfCodeW-p {P} j wE wC k (just (ni , na ∷ [] , fr))      c d n h = rfCodeW2-p {P} j wE wC k ni na (svCE c (envW wE) fr) d n h
  rfCodeW-p j wE wC k (just (ni , na ∷ n′ ∷ ns , fr)) c d n h = h

  -- ★ an owned fold's block function, whatever its verdict: a property of block `j`'s schemas and of the image's
  -- code holds of it
  armOr-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e v
          → Named j P → P (lowBlock j (kfold {at = pa} ds′ F alg) e) → P (armOr ds′ j F {pa = pa} alg e v)
  armOr-p {P} j ds′ F alg e (just (forward-monoid (mfold c g s hf))) n h = n _ _ _
  armOr-p {P} j ds′ F alg e (just (forward-monoid (mcase c z)))      n h = n _ _ _
  armOr-p {P} j ds′ F alg e (just (general _))                       n h = h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (smap c))) n h =
    storeCode-p {P} j (wsz E) (svC c (wsz E + 3) (wsz E + 10)) (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (srscan m x c))) n h =
    scCode-p {P} j (wsz E) (svC m (wsz E + 20) (wsz E + 30)) x c (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (srfoldW k m c))) n h =
    rfCodeW-p {P} j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) k (svC m (wsz E + 20) (wsz E + 40)) c (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (srfold m c))) n h =
    rfCode-p {P} j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (svC m (wsz E + 20) (wsz E + 30)) c (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (sexpand hs))) n h =
    expCode-p {P} j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (svAll hs (wsz E + 3) (wsz E + 10)) (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map (sfilter c k t))) n h =
    filtCode-p {P} j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) k (svC c (wsz E + 30) (wsz E + 40)) t (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F alg e nothing n h = h

  -- a lent fold's: the same
  lentBack2-p : ∀ {P} j wE ni na m d → Named j P → P d → P (lentBack2 j wE ni na m d)
  lentBack2-p j wE ni na nothing                         d n h = h
  lentBack2-p j wE ni na (just (ci , [] , fr))           d n h = h
  lentBack2-p j wE ni na (just (ci , cr ∷ [] , fr))      d n h = n _ _ _
  lentBack2-p j wE ni na (just (ci , cr ∷ c′ ∷ cs , fr)) d n h = h

  lentBackCode-p : ∀ {P} j wE m c d → Named j P → P d → P (lentBackCode j wE m c d)
  lentBackCode-p j wE nothing                         c d n h = h
  lentBackCode-p j wE (just (ni , [] , fr))           c d n h = h
  lentBackCode-p {P} j wE (just (ni , na ∷ [] , fr))  c d n h = lentBack2-p {P} j wE ni na (svCA c (wE + 20) (just (wE + 21)) fr) d n h
  lentBackCode-p j wE (just (ni , na ∷ n′ ∷ ns , fr)) c d n h = h

  lentStoreOr-p : ∀ {P} j wE m d → Named j P → P d → P (lentStoreOr j wE m d)
  lentStoreOr-p {P} j wE (srfold m c) d n h = lentBackCode-p {P} j wE (svC m (wE + 20) (wE + 30)) c d n h
  lentStoreOr-p j wE (smap c)        d n h = h
  lentStoreOr-p j wE (srscan m x c)  d n h = h
  lentStoreOr-p j wE (srfoldW k m c) d n h = h
  lentStoreOr-p j wE (sexpand hs)    d n h = h
  lentStoreOr-p j wE (sfilter c k t) d n h = h

  lentArmOr-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} p alg e v
              → Named j P → P (lowBlock j (kbfold {at = pa} ds′ F {E} {A} p alg) e) → P (lentArmOr ds′ j F {E} {A} {pa = pa} p alg e v)
  lentArmOr-p j ds′ F p alg e (just (forward-monoid (mfold c g s hf))) n h = n _ _ _
  lentArmOr-p j ds′ F p alg e (just (forward-monoid (mcase c z)))      n h = n _ _ _
  lentArmOr-p j ds′ F p alg e (just (general _))                       n h = h
  lentArmOr-p {P} j ds′ F {E} {pa = pa} p alg e (just (store-map m))   n h =
    lentStoreOr-p {P} j (wsz E) m (lowBlock j (kbfold {at = pa} ds′ F p alg) e) n h
  lentArmOr-p j ds′ F p alg e nothing                                  n h = h

  -- a tree's free
  treeFreeOr-p : ∀ {P} j F m d → Named j P → P d → P (treeFreeOr j F m d)
  treeFreeOr-p j F (just (p , qs)) d n h = n _ _ _
  treeFreeOr-p j F nothing         d n h = h

  -- the types whose free may be a loop's
  kfree-p : ∀ {P} j T (e : CIn (blockᴵ (kfree T))) → Named j P → P (lowBlock j (kfree T) e) → P (blockFun j (kfree T) e)
  kfree-p {P} j (μt F)   e n h = treeFreeOr-p {P} j F (treeOf F) (lowBlock j (kfree (μt F)) e) n h
  kfree-p j One        e n h = h
  kfree-p j Zero       e n h = h
  kfree-p j (A ⊗t B)   e n h = h
  kfree-p j (A ⊕t B)   e n h = h
  kfree-p j (Ct l X)   e n h = h
  kfree-p j (Fn m g A B) e n h = h
  kfree-p j (Nu F)     e n h = h
  kfree-p j (Bt b)     e n h = h

  -- ★★ any block's function: a property of block `j`'s schemas and of the image's code holds of it
  blockFun-p : ∀ {P σ} j (κ : Key σ) e → Named j P → P (lowBlock j κ e) → P (blockFun j κ e)
  blockFun-p {P} j κ@(kfold ds′ F alg)    e n h = armOr-p {P} j ds′ F alg e (verdictOf κ) n h
  blockFun-p {P} j κ@(kbfold ds′ F p alg) e n h = lentArmOr-p {P} j ds′ F p alg e (verdictOf κ) n h
  blockFun-p {P} j (kfree T)              e n h = kfree-p {P} j T e n h
  blockFun-p j (kbody1 _ _ _) e n h = h
  blockFun-p j (kbodyω _ _ _) e n h = h
  blockFun-p j (kobs _ _ _)   e n h = h
  blockFun-p j (kcopy _)      e n h = h
  blockFun-p j (ktr1 _ _ _)   e n h = h
  blockFun-p j (ktrω _ _ _)   e n h = h
  blockFun-p j (ktro _ _ _)   e n h = h
  blockFun-p j (ktrc _ _)     e n h = h
  blockFun-p j (ktrf _ _)     e n h = h
