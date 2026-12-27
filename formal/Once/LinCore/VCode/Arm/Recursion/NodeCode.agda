-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeCode — plan 0.159 arm 2 B (R4c): THE NODE FUNCTION'S CODE AT TWO CHILDREN
-- (`VCode.Compile.Lower.TreeRecCode.nodeFun`, children at fields `i` and `l`). Two joins: child 0's (`J₀`, where the
-- held words are computed, `preJ`) and the last child's (`J₁`, `lastKid`); the function is the room check, child 0's
-- test, and six blocks (child 0's call, its nil path, its join with the last child's test, the last child's call, its
-- nil path, the answer's code and return).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Recursion.NodeCode (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; _⨾_; vcallt; vroom; ret; jmp)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; St; st)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer; rets; pick)

-- ★★ (plan 0.159 height B, H1) THE NODE FUNCTION'S CODE AT TWO CHILDREN, AT EITHER ANSWER FORM (`tl`): the last
-- child's join with its end `T` — block 5's last instruction (`rets`: the `ret` of the answer's names; `pick`: the
-- branch on the test, `brtOn`), the blocks after it (`pick`: the two sides) and the next fresh name
module NCG (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (own : Bool) (x wC w i l : ℕ) (g : CanonicalName) (nils nodes : List SV) (tl : Answer) where
  open Lowering U ncty using (module TreeRecCode; module TreeRecFun; seqI; mkFun)
  module TR = TreeRecCode own x wC w (i ∷ l ∷ []) g nils nodes
  module TRF = TreeRecFun own x wC w (i ∷ l ∷ []) g nils nodes tl

  J : Set
  J = List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ

  T : Set
  T = VCode ℕ × List (VCode ℕ) × ℕ

  J₀ : Maybe J
  J₀ = TR.joinK false 0 [] [] (proj₂ TR.split) (TR.sym + TR.b₀)

  -- (a pick's sides: block 5 branches to them)
  sidesT : TR.Sides → Maybe (J × T)
  sidesT (just ((cc , nc , rc , rn , fr) , A , B , fr′)) = just ((cc , nc , rc , rn , fr) , TR.brtOn 1 rn , A ∷ B ∷ [] , fr′)
  sidesT nothing = nothing

  retT : J → J × T
  retT (cc , nc , rc , rn , fr) = (cc , nc , rc , rn , fr) , ret rn , [] , suc fr

  -- (`rets`: block 5's end, the `ret` of the answer's names)
  retTail : J → T
  retTail j = proj₂ (retT j)

  -- the last child's join over its cuts `cut1` (`rets`: `cutR`, joinK's; a pick: its test's alone, joinP's first part)
  J₁ : List SV × List SV → J → Maybe J
  J₁ cut1 (_ , _ , _ , rn₀ , fr₁) = TR.joinC 1 (TR.freshL fr₁ (length rn₀)) rn₀ cut1 (fr₁ + length rn₀)

  cutR : J → List SV × List SV
  cutR (_ , _ , _ , rn₀ , fr₁) = TR.cutsK true 1 (TR.b₀ + length rn₀) (proj₁ TR.split) []

  -- (`rets`: the last join's answer back from `lastOf`'s, `map retT (J₁ (cutR j₀) j₀)`)
  ret-inv : ∀ m {jt} → Data.Maybe.Base.map retT m ≡ just jt → Σ J λ j₁ → m ≡ just j₁ × jt ≡ retT j₁
  ret-inv (just j) refl = j , refl , refl
  ret-inv nothing ()

  -- the last child's join and its end
  lastOf : Answer → J → Maybe (J × T)
  lastOf rets (_ , _ , _ , rn₀ , fr₁) =
    Data.Maybe.Base.map retT (TR.joinK true 1 (TR.freshL fr₁ (length rn₀)) rn₀ (proj₁ TR.split) (fr₁ + length rn₀))
  lastOf pick (_ , _ , _ , rn₀ , fr₁) =
    sidesT (TR.joinP 1 (TR.freshL fr₁ (length rn₀)) rn₀ (TR.cutsX 1 (TR.b₀ + length rn₀) (proj₁ TR.split) []) (fr₁ + length rn₀))

  -- the blocks
  blocks : J → J × T → List (VCode ℕ)
  blocks (cc₀ , nc₀ , rc₀ , rn₀ , fr₁) ((cc₁ , nc₁ , rc₁ , rn₁ , fr₂) , e , after , fr′) =
    TR.keeps (x ∷ []) (TR.ldK i (vcallt g (TR.sym + i ∷ []) (TR.ans 0)
      ⨾ TR.popsTo (x ∷ []) (TR.freshL (suc fr′) 1) (seqI cc₀ (jmp (TR.joinL 0 nc₀) []))))
    ∷ seqI nc₀ (jmp (TR.nextL 0) [])
    ∷ seqI rc₀ (TR.lastT 1 l fr₂)
    ∷ TR.keeps rn₀ (TR.lastL l (vcallt g (TR.sym + l ∷ []) (TR.ans 1) ⨾ TR.pops (TR.freshL fr₁ (length rn₀)) (seqI cc₁ (jmp (TR.joinL 1 nc₁) []))))
    ∷ seqI nc₁ (jmp (TR.nextL 1) [])
    ∷ seqI rc₁ e
    ∷ after

  -- the function
  fun : J → J × T → VFun ℕ
  fun j₀ jt =
    mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ TR.testM 0 i (proj₂ (proj₂ (proj₂ jt)))
                            , st (suc (proj₂ (proj₂ (proj₂ jt))) + suc 0) (map (vblock []) (blocks j₀ jt)))

  private
    Fn : VCode ℕ × List (VCode ℕ) × ℕ → VFun ℕ
    Fn r = mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (map (vblock []) (proj₁ (proj₂ r))))

    -- the last child's kids from its join and end
    K : List ℕ → ℕ → J × T → VCode ℕ × List (VCode ℕ) × ℕ
    K rn₀ fr₁ ((cc , nc , rc , rn , fr) , e , after , fr′) =
      TR.lastT 1 l fr
      , TR.keeps rn₀ (TR.lastL l (vcallt g (TR.sym + l ∷ []) (TR.ans 1) ⨾ TR.pops (TR.freshL fr₁ (length rn₀)) (seqI cc (jmp (TR.joinL 1 nc) []))))
        ∷ seqI nc (jmp (TR.nextL 1) []) ∷ seqI rc e ∷ after
      , fr′

    last-ret : ∀ rn₀ fr₁ m → TR.lastJ 1 l rn₀ (TR.freshL fr₁ (length rn₀)) m ≡ Data.Maybe.Base.map (K rn₀ fr₁) (Data.Maybe.Base.map retT m)
    last-ret rn₀ fr₁ nothing = refl
    last-ret rn₀ fr₁ (just (cc , nc , rc , rn , fr)) = refl

    last-pick : ∀ rn₀ fr₁ S → TR.lastP 1 l rn₀ (TR.freshL fr₁ (length rn₀)) S ≡ Data.Maybe.Base.map (K rn₀ fr₁) (sidesT S)
    last-pick rn₀ fr₁ nothing = refl
    last-pick rn₀ fr₁ (just ((cc , nc , rc , rn , fr) , A , B , fr′)) = refl

    last-eq : ∀ a j₀ → TR.lastBy a 1 l (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀))))
                     ≡ Data.Maybe.Base.map (K (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀))))) (lastOf a j₀)
    last-eq rets (_ , _ , _ , rn₀ , fr₁) = last-ret rn₀ fr₁ _
    last-eq pick (_ , _ , _ , rn₀ , fr₁) = last-pick rn₀ fr₁ _

  -- ★ the function from child 0's join and the last child's
  two-code : ∀ j₀ jt → J₀ ≡ just j₀ → lastOf tl j₀ ≡ just jt → TRF.nodeFun ≡ just (fun j₀ jt)
  two-code j₀ jt e₀ e₁ =
    trans (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e₀)
          (cong (λ m → Data.Maybe.Base.map Fn (TR.preL 0 i [] j₀ m)) (trans (last-eq tl j₀) (cong (Data.Maybe.Base.map (K (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀)))))) e₁)))

  -- ★★ the node function's code at two children: its two joins and the function they give
  record Two (g′ : VFun ℕ) : Set where
    field
      j₀ : J
      jt : J × T
      e₀ : J₀ ≡ just j₀
      e₁ : lastOf tl j₀ ≡ just jt
      eF : g′ ≡ fun j₀ jt

  private
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    no-fun : ∀ {g′ : VFun ℕ} → just g′ ≡ nothing → Two g′
    no-fun ()

    by₁ : ∀ {g′} j₀ → TRF.nodeFun ≡ just g′ → J₀ ≡ just j₀ → ∀ m → lastOf tl j₀ ≡ m → Two g′
    by₁ j₀ q e nothing e′ =
      no-fun (trans (sym q) (trans (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e)
                                   (cong (λ m → Data.Maybe.Base.map Fn (TR.preL 0 i [] j₀ m)) (trans (last-eq tl j₀) (cong (Data.Maybe.Base.map (K (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀)))))) e′)))))
    by₁ j₀ q e (just jt) e′ = record { j₀ = j₀ ; jt = jt ; e₀ = e ; e₁ = e′ ; eF = just-inj (trans (sym q) (two-code j₀ jt e e′)) }

    by₀ : ∀ {g′} → TRF.nodeFun ≡ just g′ → ∀ m → J₀ ≡ m → Two g′
    by₀ q nothing e = no-fun (trans (sym q) (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e))
    by₀ q (just j₀) e = by₁ j₀ q e (lastOf tl j₀) refl

  two : ∀ {g′} → TRF.nodeFun ≡ just g′ → Two g′
  two q = by₀ q J₀ refl

module NC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (x wC w i l : ℕ) (g : CanonicalName) (nils nodes : List SV) where
  open Lowering U ncty using (module TreeRecCode; module TreeRecFun; seqI; mkFun)
  module TR = TreeRecCode own x wC w (i ∷ l ∷ []) g nils nodes
  module TRF = TreeRecFun own x wC w (i ∷ l ∷ []) g nils nodes rets

  J : Set
  J = List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ

  -- child 0's join (the held words computed), the last child's (the answer)
  J₀ : Maybe J
  J₀ = TR.joinK false 0 [] [] (proj₂ TR.split) (TR.sym + TR.b₀)

  J₁ : J → Maybe J
  J₁ (_ , _ , _ , rn₀ , fr₁) = TR.joinK true 1 (TR.freshL fr₁ (length rn₀)) rn₀ (proj₁ TR.split) (fr₁ + length rn₀)

  -- the blocks
  blocks : J → J → List (VCode ℕ)
  blocks (cc₀ , nc₀ , rc₀ , rn₀ , fr₁) (cc₁ , nc₁ , rc₁ , rn₁ , fr₂) =
    TR.keeps (x ∷ []) (TR.ldK i (vcallt g (TR.sym + i ∷ []) (TR.ans 0)
      ⨾ TR.popsTo (x ∷ []) (TR.freshL (suc (suc fr₂)) 1) (seqI cc₀ (jmp (TR.joinL 0 nc₀) []))))
    ∷ seqI nc₀ (jmp (TR.nextL 0) [])
    ∷ seqI rc₀ (TR.lastT 1 l fr₂)
    ∷ TR.keeps rn₀ (TR.lastL l (vcallt g (TR.sym + l ∷ []) (TR.ans 1) ⨾ TR.pops (TR.freshL fr₁ (length rn₀)) (seqI cc₁ (jmp (TR.joinL 1 nc₁) []))))
    ∷ seqI nc₁ (jmp (TR.nextL 1) [])
    ∷ seqI rc₁ (ret rn₁)
    ∷ []

  -- the function
  fun : J → J → VFun ℕ
  fun j₀ (cc₁ , nc₁ , rc₁ , rn₁ , fr₂) =
    mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ TR.testM 0 i (suc fr₂)
                            , st (suc (suc fr₂) + suc 0) (map (vblock []) (blocks j₀ (cc₁ , nc₁ , rc₁ , rn₁ , fr₂))))

  -- ★ the function from the two joins
  two-code : ∀ j₀ j₁ → J₀ ≡ just j₀ → J₁ j₀ ≡ just j₁ → TRF.nodeFun ≡ just (fun j₀ j₁)
  two-code (cc₀ , nc₀ , rc₀ , rn₀ , fr₁) j₁ e₀ e₁ =
    trans (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e₀)
          (cong (λ m → Data.Maybe.Base.map Fn (TR.preL 0 i [] (cc₀ , nc₀ , rc₀ , rn₀ , fr₁) (TR.lastJ 1 l rn₀ (TR.freshL fr₁ (length rn₀)) m))) e₁)
    where
      Fn : VCode ℕ × List (VCode ℕ) × ℕ → VFun ℕ
      Fn r = mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (map (vblock []) (proj₁ (proj₂ r))))

  -- ★★ the node function's code at two children: its two joins and the function they give
  record Two (g′ : VFun ℕ) : Set where
    field
      j₀ j₁ : J
      e₀    : J₀ ≡ just j₀
      e₁    : J₁ j₀ ≡ just j₁
      eF    : g′ ≡ fun j₀ j₁

  private
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

  two : ∀ {g′} → TRF.nodeFun ≡ just g′ → Two g′
  two {g′} q = by₀ J₀ refl
    where
      by₀ : ∀ m → J₀ ≡ m → Two g′
      by₀ nothing e = absurd (trans (sym q) (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e))
        where
          Fn : VCode ℕ × List (VCode ℕ) × ℕ → VFun ℕ
          Fn r = mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (map (vblock []) (proj₁ (proj₂ r))))
          absurd : just g′ ≡ nothing → Two g′
          absurd ()
      by₀ (just j₀@(cc₀ , nc₀ , rc₀ , rn₀ , fr₁)) e = by₁ (J₁ j₀) refl
        where
          Fn : VCode ℕ × List (VCode ℕ) × ℕ → VFun ℕ
          Fn r = mkFun (e-fn g) (x ∷ []) (vroom (TR.room (length (proj₂ TR.split))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (map (vblock []) (proj₁ (proj₂ r))))
          by₁ : ∀ m → J₁ j₀ ≡ m → Two g′
          by₁ nothing e′ = absurd (trans (sym q) (trans (cong (λ m → Data.Maybe.Base.map Fn (TRF.preJ 0 i l [] m)) e)
                                    (cong (λ m → Data.Maybe.Base.map Fn (TR.preL 0 i [] j₀ (TR.lastJ 1 l rn₀ (TR.freshL fr₁ (length rn₀)) m))) e′)))
            where
              absurd : just g′ ≡ nothing → Two g′
              absurd ()
          by₁ (just j₁) e′ = record { j₀ = j₀ ; j₁ = j₁ ; e₀ = e ; e₁ = e′ ; eF = just-inj (trans (sym q) (two-code j₀ j₁ e e′)) }
