-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FramedPlaces — plan 0.159 step 4a (3g): WHERE A CALL LANDS IN THE PROGRAM'S PIECES (`Image.FramedProgram`).
-- The functions found by name stand one after the other (`placed`), so the call's scan finds each at its piece; past its
-- entry's code is its body, of a framed function's (`finds`), and a framed piece is such a function's (`FN`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.FramedPlaces (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

import Data.Nat
open import Data.Nat.Base using (suc; _+_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; +-identityʳ; m≤m+n; ≤-reflexive; ≤-trans)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; drop)
open import Data.List.Properties using (++-assoc; length-++; map-++; ∷-injective)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (EntryId; _≟ᴱ_; ≡ᵇᴱ-true)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF)
open import Once.LinCore.VCode.Emit.ImageFacts fmt {FS} using (NamesU; module Entries; ne-go)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
import Once.LinCore.VCode.Image.FramedProgram
import Once.LinCore.VCode.Image.SymbolsAny
import Once.LinCore.VCode.Emit.FramedChain
import Once.LinCore.VCode.Emit.FramedMap
import Once.LinCore.VCode.Emit.FramedTwin
import Once.LinCore.VCode.Emit.FramedLock
open FlatMachine {FS} using (find-entry; ft-go; ft-match; ft-go-++-miss)

module Places (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
              (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Image.FramedProgram.FramedProgram fmt ans bw {FS} ldConst ld k ro H free using (pieceOf; pieces; funs-code; code≡; Checked; oks; inF)
  open import Once.LinCore.VCode.Compile.EntryCode fmt ldConst k ro H using (entryR)
  open EmitAt ldConst k ro H using (regFramed; rF; setF)
  open EmitAt.Prog ldConst k ro H free using (funC; funsC; progC; frOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Entries ldConst ld k ro H free fr using (bodyNE; restNE)
  open Once.LinCore.VCode.Image.SymbolsAny.F fmt ans bw {FS} ldConst ld k ro H free using (bodyF; saveF)
  private
    module FM = Once.LinCore.VCode.Emit.FramedMap fmt {FS} ldConst k ro H using (Bd; En; Framed; Hd; Ok; Piece; Pl; Spot; base; code; emit; fr; framed; map; pl; spot; module Framed)
    module FT (n : ℕ) = Once.LinCore.VCode.Emit.FramedTwin fmt {FS} ldConst k ro H n using (bodyB)
    module L (C R : AbstractTrace) = Once.LinCore.VCode.Emit.FramedLock fmt {FS} ldConst k ro H C R using (Go; Map; module Map)

    gP : VFun ℕ → FM.Piece
    gP f = pieceOf f (regFramed f)

  -- ★ a function found stands among the functions, the scan from `pc` on finds it there
  placed : ∀ q fs pc {F} → findFn fs q ≡ just F
         → Σ (List (VFun ℕ)) λ pre → Σ (List (VFun ℕ)) λ post → (fs ≡ pre ++ F ∷ post) × (VFun.name F ≡ q) × (ft-go (funsC fs) q pc ≡ just (length (funsC pre) + pc))
  placed q (f ∷ fs) pc {F} e = go (does (VFun.name f ≟ᴱ q)) refl e
    where
      rest = drop 1 (funC f)
      go : ∀ b → does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F
         → Σ (List (VFun ℕ)) λ pre → Σ (List (VFun ℕ)) λ post → (f ∷ fs ≡ pre ++ F ∷ post) × (VFun.name F ≡ q) × (ft-go (funsC (f ∷ fs)) q pc ≡ just (length (funsC pre) + pc))
      go true  d refl = [] , fs , refl , ≡ᵇᴱ-true (VFun.name f) q d , cong (λ b → ft-match b (rest ++ funsC fs) q pc) d
      go false d e′   =
        let (pre , post , eq , nm , fd) = placed q fs (length (funC f) + pc) e′
        in f ∷ pre , post , cong (f ∷_) eq , nm
           , trans (cong (λ b → ft-match b (rest ++ funsC fs) q pc) d)
               (trans (ft-go-++-miss rest (funsC fs) q (suc pc) (ne-go rest (suc pc) (restNE f)))
                 (trans (cong (ft-go (funsC fs) q) (+-suc (length rest) pc))
                   (trans fd (cong just (past (length (funsC pre)) (length (funC f)) (length-++ (funC f) {funsC pre}))))))
        where
          past : ∀ a b {n} → n ≡ b + a → a + (b + pc) ≡ n + pc
          past a b refl = trans (sym (+-assoc a b pc)) (cong (_+ pc) (+-comm a b))

  private
    -- a function's entry's code but the entry, by whether it has a frame register
    ent : VFun ℕ → Bool → AbstractTrace
    ent f b = saveF f ++ (inF f ++ setF b)

    -- … within a plain function's piece
    ent-≤ : ∀ f → length (ent f false) ≤ length (saveF f ++ (inF f ++ []) ++ bodyF f)
    ent-≤ f = subst (length (ent f false) ≤_) (sym (trans (cong length (sym (++-assoc (saveF f) (inF f ++ []) (bodyF f)))) (length-++ (ent f false)))) (m≤m+n _ _)

    -- … up to a framed one's body
    past-ent : ∀ f b → suc b + length (ent f true) ≡ suc (suc b + length (saveF f ++ inF f)) + 0
    past-ent f b =
      trans (cong (λ t → suc b + length t) (sym (++-assoc (saveF f) (inF f) (setF true))))
        (trans (cong (suc b +_) (trans (length-++ (saveF f ++ inF f)) (+-comm _ 1)))
          (trans (+-suc (suc b) _) (sym (+-identityʳ _))))

    -- a body checked is none empty
    some : ∀ {n t} → FT.bodyB n t ≡ true → 0 < length t
    some {t = _ ∷ _} _ = s≤s z≤n

  module At (mainF : VFun ℕ) (VP : List (VFun ℕ)) (reg : All (λ f → regFramed f ≡ true → regIn FS rF ≡ true) VP) (nu : NamesU (mainF ∷ VP)) (tm : targetsF mainF ≡ true)
           (ts : All (λ f → targetsF f ≡ true) VP) (cs : All Checked VP) where

    ps : List FM.Piece
    ps = pieces mainF VP

    private
      in-map : ∀ fs pre {post n w hd t} → map gP fs ≡ pre ++ FM.fr n w hd t ∷ post → Σ (VFun ℕ) λ F → (F ∈ fs) × (regFramed F ≡ true) × (VFun.name F ≡ n) × (w ≡ frOf F)
      in-map []       []        ()
      in-map []       (_ ∷ _)   ()
      in-map (f ∷ fs) []        e = by (regFramed f) refl (proj₁ (∷-injective e))
        where
          by : ∀ b → regFramed f ≡ b → ∀ {n w hd t} → pieceOf f b ≡ FM.fr n w hd t → Σ (VFun ℕ) λ F → (F ∈ (f ∷ fs)) × (regFramed F ≡ true) × (VFun.name F ≡ n) × (w ≡ frOf F)
          by true  q refl = f , here refl , q , refl , refl
          by false q ()
      in-map (f ∷ fs) (_ ∷ pre) e = let (F , m , q) = in-map fs pre (proj₂ (∷-injective e)) in F , there m , q

      at-eq : ∀ pre {n w hd t post} → ps ≡ pre ++ FM.fr n w hd t ∷ post → Σ (VFun ℕ) λ F → (F ∈ VP) × (regFramed F ≡ true) × (VFun.name F ≡ n) × (w ≡ frOf F)
      at-eq []        ()
      at-eq (_ ∷ pre) e = in-map VP pre (proj₂ (∷-injective e))

    -- a framed function's register is the target's
    rg : ∀ pre {n w hd t post} → ps ≡ pre ++ FM.fr n w hd t ∷ post → regIn FS rF ≡ true
    rg pre e = let (F , m , q , _) = at-eq pre e in lookup reg m q

    os : All (FM.Ok (FM.code ps)) ps
    os = oks mainF VP nu tm ts cs

    C R : AbstractTrace
    C = FM.code ps
    R = FM.emit ps

    -- the framed functions, by where they stand
    I : Set
    I = FM.Framed ps rg os

    Pl : ℕ → Set
    Pl = FM.Pl ps rg os

    En Hd Bd : I → ℕ → Set
    En = FM.En ps rg os
    Hd = FM.Hd ps rg os
    Bd = FM.Bd ps rg os

    private
      at-piece : (f : I) → Σ (VFun ℕ) λ F → (F ∈ VP) × (regFramed F ≡ true) × (VFun.name F ≡ FM.Framed.name f) × (FM.Framed.words f ≡ frOf F)
      at-piece (FM.framed (FM.spot pre _ e)) = at-eq pre e

    -- ★ the function a framed piece is
    FN : I → VFun ℕ
    FN f = proj₁ (at-piece f)

    FRs : I → ℕ
    FRs f = frOf (FN f)

    M : L.Map C R FRs Pl En Hd Bd
    M = record
      { labels = L.Map.labels m ; entries = L.Map.entries m ; plain = L.Map.plain m ; on = L.Map.on m ; lands = L.Map.lands m ; calls = L.Map.calls m ; head = λ {f} → L.Map.head m {f}
      ; entry  = λ {f} {pc} {i} a b → let ((e , q) , r) = L.Map.entry m {f} {pc} {i} a b in (e , trans q (cong (λ n → instr-ctrl (c-entry e n)) (words≡ f))) , r
      ; body   = λ f A → subst (λ n → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H n A C R (Bd f)) (words≡ f) (L.Map.body m f A)
      ; reg    = L.Map.reg m }
      where
        m : L.Map C R FM.Framed.words Pl En Hd Bd
        m = FM.map ps rg os
        words≡ : ∀ f → FM.Framed.words f ≡ FRs f
        words≡ f = proj₂ (proj₂ (proj₂ (proj₂ (at-piece f))))

    -- … what is checked of each holds of it
    of-framed : ∀ {P : VFun ℕ → Set} → All (λ F → regFramed F ≡ true → P F) VP → ∀ f → P (FN f)
    of-framed ps f = let (F , m , q , _) = at-piece f in lookup ps m q

    private
      -- a name is one function's
      one-name : ∀ {fs F G} → NamesU fs → F ∈ fs → G ∈ fs → VFun.name F ≡ VFun.name G → F ≡ G
      one-name (ap , nu) (here refl) (here refl) q = refl
      one-name (ap , nu) (here refl) (there m)   q = ⊥-elim (lookup ap m q)
      one-name (ap , nu) (there m)   (here refl) q = ⊥-elim (lookup ap m (sym q))
      one-name (ap , nu) (there m)   (there m′) q = one-name nu m m′ q

      just-eq : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
      just-eq refl = refl

    -- ★★ A CALL'S LANDING: past the entry's code of a function, outside the framed ones or in its body
    finds : ∀ {q F j} → findFn VP q ≡ just F → find-entry C q ≡ just j
          → ((regFramed F ≡ false) × L.Go C R FRs Pl En Hd Bd (suc j + length (entryR (frOf F) F)))
          ⊎ Σ I λ f → (FN f ≡ F) × Bd f (suc j + length (entryR (frOf F) F))
    finds {q} {F} {j} e g = by (regFramed F) refl (proj₁ (start _ refl)) (proj₂ (start _ refl))
      where
        P    = placed q VP (length (bodyF mainF) + 1) e
        pre  = proj₁ P
        post = proj₁ (proj₂ P)
        eq   = proj₁ (proj₂ (proj₂ P))
        main : FM.Piece
        main = FM.pl (instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyF mainF)
        at : FM.Spot ps rg os (gP F)
        at = FM.spot (main ∷ map gP pre) (map gP post) (cong (main ∷_) (trans (cong (map gP) eq) (map-++ gP pre (F ∷ post))))
        base : FM.base ps rg os at ≡ length (funsC pre) + (length (bodyF mainF) + 1)
        base = trans (cong suc (trans (length-++ (bodyF mainF)) (cong (λ t → length (bodyF mainF) + length t) (funs-code pre))))
                     (trans (+-comm 1 _) (trans (cong (_+ 1) (+-comm (length (bodyF mainF)) _)) (+-assoc (length (funsC pre)) (length (bodyF mainF)) 1)))
        found : find-entry C q ≡ just (FM.base ps rg os at)
        found = trans (cong (λ t → find-entry t q) (code≡ mainF VP))
                  (trans (ft-go-++-miss (bodyF mainF) (funsC VP) q 1 (ne-go (bodyF mainF) 1 (bodyNE mainF)))
                    (trans (proj₂ (proj₂ (proj₂ (proj₂ P)))) (cong just (sym base))))
        j≡ : j ≡ FM.base ps rg os at
        j≡ = just-eq (trans (sym g) found)
        mem : F ∈ VP
        mem = subst (F ∈_) (sym eq) (∈-++⁺ʳ pre (here refl))
        out : ℕ
        out = suc j + length (entryR (frOf F) F)
        out≡ : ∀ b → regFramed F ≡ b → out ≡ suc (FM.base ps rg os at) + length (ent F b)
        out≡ b r = cong₂ (λ x y → suc x + length (ent F y)) j≡ r
        by : ∀ b → regFramed F ≡ b → (s : FM.Spot ps rg os (pieceOf F b)) → FM.base ps rg os s ≡ FM.base ps rg os at
           → ((regFramed F ≡ false) × L.Go C R FRs Pl En Hd Bd out) ⊎ Σ I λ f → (FN f ≡ F) × Bd f out
        by false r s q =
          inj₁ (r , subst (L.Go C R FRs Pl En Hd Bd) (sym (trans (out≡ false r) (cong (λ x → suc x + length (ent F false)) (sym q))))
                      (L.Map.on M (inj₁ (_ , s , length (ent F false) , s≤s (ent-≤ F) , refl))))
        by true  r s q =
          inj₂ (FM.framed s , one-name (proj₂ nu) (proj₁ (proj₂ (at-piece (FM.framed s)))) mem (proj₁ (proj₂ (proj₂ (proj₂ (at-piece (FM.framed s))))))
               , 0 , some {frOf F} {bodyF F} (lookup cs mem r) , trans (out≡ true r) (trans (cong (λ x → suc x + length (ent F true)) (sym q)) (past-ent F (FM.base ps rg os s))))
        start : ∀ b → regFramed F ≡ b → Σ (FM.Spot ps rg os (pieceOf F b)) λ s → FM.base ps rg os s ≡ FM.base ps rg os at
        start _ refl = at , refl
