-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LeafInvariant — plan 0.159 M-Acc: ★ WHAT HOLDS OF EVERY CLOSURE A LEAF FINDER TAKES
-- HOLDS OF THE ONE THE SEARCH FINDS. The call rule's search (`KnownClosure.fdW?`, `evW`) is over a finder
-- (`Leaf`): the closures built just now (`kcAt`), or those and a fold into an exponential
-- (`AccLoop.accLeaf`). For any property `KOk` of a found closure, a finder whose results have it (`LeafOk`)
-- finds only such closures (`fdW?-ok`, `evW-ok`). Used at the ops a closure keeps (`CoreOpt.OpsKept`) and at
-- the function it computes (`CoreOpt.KnownClosureLaws`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.LeafInvariant (fmt : TargetNum) where

open import Data.Bool.Base using (true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.KnownClosure fmt
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)

-- the first found has what both have
orM-ok : ∀ {A : Set} {Q : A → Set} (m n : Maybe A) → OkM Q m → OkM Q n → OkM Q (orM m n)
orM-ok (just a) n hm hn = hm
orM-ok nothing  n hm hn = hn

-- `KOk`: the property, at the closures built just now (`kc-c`, `kc-l`) always
module Leaves {Γ : Cx} (KOk : ∀ {E X Y} {c : Tm Γ E X Y} → Kc c → Set)
              (ok-c : ∀ {E X g A B} (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → KOk (kc-c {E = E} b₀ γ))
              (ok-l : ∀ {E X g A B} (t : Tm Γ X A B) (γ : Gd g t) → KOk (kc-l {E = E} t γ)) where

  FOk : ∀ {E S T Y} {q : Tm Γ E S T} {π : Pos T Y} → Fd q π → Set
  FOk (fd-k k)   = KOk k
  FOk (fd-f d g) = FOk d
  FOk (fd-g p d) = FOk d
  FOk (fd-l d g) = FOk d
  FOk (fd-r f d) = FOk d
  FOk (fd-b d)   = FOk d

  EOk : ∀ {E E′ S B C} {lv : Lv E′ E} {f : Tm Γ E′ B C} {q : Tm Γ E S B} → Ev lv f q → Set
  EOk (ev-0 d) = FOk d
  EOk (ev-∘ v) = EOk v
  EOk (ev-b v) = EOk v

  -- a finder whose results have the property
  LeafOk : Leaf Γ → Set
  LeafOk lf = ∀ {E X Y} (c : Tm Γ E X Y) → OkM KOk (lf c)

  private
    fdK-ok : ∀ {E X Y} {c : Tm Γ E X Y} (m : Maybe (Kc c)) → OkM KOk m → OkM FOk (fdK m)
    fdK-ok (just k) h = h
    fdK-ok nothing  h = tt

    fdF-ok : ∀ {E S U T Y} {f : Tm Γ E U T} {π : Pos T Y} (m : Maybe (Fd f π)) (g : Tm Γ E S U) → OkM FOk m → OkM FOk (fdF m g)
    fdF-ok (just d) g h = h
    fdF-ok nothing  g h = tt

    fdG-ok : ∀ {E S U T Y} {f : Tm Γ E U T} {g : Tm Γ E S U} {π : Pos T Y} {π₀ : Pos U Y} (p : Pl f π π₀) (m : Maybe (Fd g π₀))
           → OkM FOk m → OkM FOk (fdG p m)
    fdG-ok p (just d) h = h
    fdG-ok p nothing  h = tt

    fdL-ok : ∀ {E A B C D Y} {f : Tm Γ E A B} {π : Pos B Y} (m : Maybe (Fd f π)) (g : Tm Γ E C D) → OkM FOk m → OkM FOk (fdL m g)
    fdL-ok (just d) g h = h
    fdL-ok nothing  g h = tt

    fdR-ok : ∀ {E A B C D Y} {g : Tm Γ E C D} {π : Pos D Y} (f : Tm Γ E A B) (m : Maybe (Fd g π)) → OkM FOk m → OkM FOk (fdR f m)
    fdR-ok f (just d) h = h
    fdR-ok f nothing  h = tt

    fdB-ok : ∀ {E S T Y} {q : Tm Γ One S T} {π : Pos T Y} (m : Maybe (Fd {Γ} {One} q π)) → OkM FOk m → OkM FOk (fdB {E = E} m)
    fdB-ok (just d) h = h
    fdB-ok nothing  h = tt

  fdW?-ok : ∀ (lf : Leaf Γ) → LeafOk lf → ∀ {E S T Y} (q : Tm Γ E S T) (π : Pos T Y) → OkM FOk (fdW? lf q π)
  fdS-ok : ∀ (lf : Leaf Γ) → LeafOk lf → ∀ {E S T Y} (q : Tm Γ E S T) (π : Pos T Y) → OkM FOk (fdS lf q π)
  fdM-ok : ∀ (lf : Leaf Γ) → LeafOk lf → ∀ {E S U T Y} {f : Tm Γ E U T} (g : Tm Γ E S U) {π : Pos T Y} (m : Maybe (PlAt f π))
         → OkM FOk (fdM lf g m)
  fdM-ok lf hl g (just (π₀ , p)) = fdG-ok p (fdW? lf g π₀) (fdW?-ok lf hl g π₀)
  fdM-ok lf hl g nothing         = tt
  fdW?-ok lf hl q here   = orM-ok (fdK (lf q)) (fdS lf q here) (fdK-ok (lf q) (hl q)) (fdS-ok lf hl q here)
  fdW?-ok lf hl q (pl π) = fdS-ok lf hl q (pl π)
  fdW?-ok lf hl q (pr π) = fdS-ok lf hl q (pr π)
  fdS-ok lf hl (f ∘l g) π      = orM-ok (fdF (fdW? lf f π) g) (fdM lf g (pl? f π)) (fdF-ok (fdW? lf f π) g (fdW?-ok lf hl f π)) (fdM-ok lf hl g (pl? f π))
  fdS-ok lf hl (f ⊗l g) (pl π) = fdL-ok (fdW? lf f π) g (fdW?-ok lf hl f π)
  fdS-ok lf hl (f ⊗l g) (pr π) = fdR-ok f (fdW? lf g π) (fdW?-ok lf hl g π)
  fdS-ok lf hl (f ⊗l g) here   = tt
  fdS-ok lf hl (blift q) π     = fdB-ok (fdW? lf q π) (fdW?-ok lf hl q π)
  fdS-ok lf hl lid π = tt
  fdS-ok lf hl ρl π = tt
  fdS-ok lf hl ρl⁻ π = tt
  fdS-ok lf hl lul π = tt
  fdS-ok lf hl lul⁻ π = tt
  fdS-ok lf hl lassoc π = tt
  fdS-ok lf hl lassoc⁻ π = tt
  fdS-ok lf hl lswap π = tt
  fdS-ok lf hl dup π = tt
  fdS-ok lf hl drop π = tt
  fdS-ok lf hl linl π = tt
  fdS-ok lf hl linr π = tt
  fdS-ok lf hl (lcase _ _) π = tt
  fdS-ok lf hl lzero π = tt
  fdS-ok lf hl ldist π = tt
  fdS-ok lf hl lIn π = tt
  fdS-ok lf hl lOutμ π = tt
  fdS-ok lf hl (lcata _ _ _) π = tt
  fdS-ok lf hl (lclo _ _) π = tt
  fdS-ok lf hl (lapp _) π = tt
  fdS-ok lf hl (lend _) π = tt
  fdS-ok lf hl (bfst _) π = tt
  fdS-ok lf hl (bsnd _) π = tt
  fdS-ok lf hl (bcaseE _ _) π = tt
  fdS-ok lf hl (bout _) π = tt
  fdS-ok lf hl bcopy π = tt
  fdS-ok lf hl (bapp _) π = tt
  fdS-ok lf hl (llam _ _) π = tt
  fdS-ok lf hl (llamω _ _) π = tt
  fdS-ok lf hl lev π = tt
  fdS-ok lf hl bev π = tt
  fdS-ok lf hl (llamωᶜ _ _) π = tt
  fdS-ok lf hl levω π = tt
  fdS-ok lf hl lunf π = tt
  fdS-ok lf hl lout π = tt
  fdS-ok lf hl (lconst _) π = tt
  fdS-ok lf hl (lop _) π = tt
  fdS-ok lf hl (liter _ _) π = tt

  private
    ev0-ok : ∀ {E E′ S g A B} (lv : Lv E′ E) {q : Tm Γ E S (Fn many g A B ⊗t A)} (m : Maybe (Fd q (pl here)))
           → OkM FOk m → OkM EOk (ev0 {lv = lv} m)
    ev0-ok lv (just d) h = h
    ev0-ok lv nothing  h = tt

    ev∘-ok : ∀ {E E′ S U B C} {lv : Lv E′ E} {f : Tm Γ E′ U C} {w : Tm Γ E′ B U} {q : Tm Γ E S B} (m : Maybe (Ev lv f (atLv lv w ∘l q)))
           → OkM EOk m → OkM EOk (ev∘ m)
    ev∘-ok (just v) h = h
    ev∘-ok nothing  h = tt

    evB-ok : ∀ {E E′ S B C} (lv : Lv E′ E) {f : Tm Γ One B C} {q : Tm Γ E S B} (m : Maybe (Ev lv-one f q))
           → OkM EOk m → OkM EOk (evB {lv = lv} m)
    evB-ok lv (just v) h = h
    evB-ok lv nothing  h = tt

  evW-ok : ∀ (lf : Leaf Γ) → LeafOk lf → ∀ {E E′ S B C} (lv : Lv E′ E) (f : Tm Γ E′ B C) (q : Tm Γ E S B) → OkM EOk (evW lf lv f q)
  evW-ok lf hl lv levω qq     = ev0-ok lv (fdW? lf qq (pl here)) (fdW?-ok lf hl qq (pl here))
  evW-ok lf hl lv (f ∘l w) qq = ev∘-ok (evW lf lv f (atLv lv w ∘l qq)) (evW-ok lf hl lv f (atLv lv w ∘l qq))
  evW-ok lf hl lv (blift f) qq = evB-ok lv (evW lf lv-one f qq) (evW-ok lf hl lv-one f qq)
  evW-ok lf hl lv lid qq = tt
  evW-ok lf hl lv (_ ⊗l _) qq = tt
  evW-ok lf hl lv ρl qq = tt
  evW-ok lf hl lv ρl⁻ qq = tt
  evW-ok lf hl lv lul qq = tt
  evW-ok lf hl lv lul⁻ qq = tt
  evW-ok lf hl lv lassoc qq = tt
  evW-ok lf hl lv lassoc⁻ qq = tt
  evW-ok lf hl lv lswap qq = tt
  evW-ok lf hl lv dup qq = tt
  evW-ok lf hl lv drop qq = tt
  evW-ok lf hl lv linl qq = tt
  evW-ok lf hl lv linr qq = tt
  evW-ok lf hl lv (lcase _ _) qq = tt
  evW-ok lf hl lv lzero qq = tt
  evW-ok lf hl lv ldist qq = tt
  evW-ok lf hl lv lIn qq = tt
  evW-ok lf hl lv lOutμ qq = tt
  evW-ok lf hl lv (lcata _ _ _) qq = tt
  evW-ok lf hl lv (lclo _ _) qq = tt
  evW-ok lf hl lv (lapp _) qq = tt
  evW-ok lf hl lv (lend _) qq = tt
  evW-ok lf hl lv (bfst _) qq = tt
  evW-ok lf hl lv (bsnd _) qq = tt
  evW-ok lf hl lv (bcaseE _ _) qq = tt
  evW-ok lf hl lv (bout _) qq = tt
  evW-ok lf hl lv bcopy qq = tt
  evW-ok lf hl lv (bapp _) qq = tt
  evW-ok lf hl lv (llam _ _) qq = tt
  evW-ok lf hl lv (llamω _ _) qq = tt
  evW-ok lf hl lv lev qq = tt
  evW-ok lf hl lv bev qq = tt
  evW-ok lf hl lv (llamωᶜ _ _) qq = tt
  evW-ok lf hl lv lunf qq = tt
  evW-ok lf hl lv lout qq = tt
  evW-ok lf hl lv (lconst _) qq = tt
  evW-ok lf hl lv (lop _) qq = tt
  evW-ok lf hl lv (liter _ _) qq = tt

  private
    kcC-ok : ∀ {E X g A B} b (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → OkM KOk (kcC {E = E} b b₀ γ)
    kcC-ok true  b₀ γ = ok-c b₀ γ
    kcC-ok false b₀ γ = tt

    kcL-ok : ∀ {E X g A B} b (t : Tm Γ X A B) (γ : Gd g t) → OkM KOk (kcL {E = E} b t γ)
    kcL-ok true  t γ = ok-l t γ
    kcL-ok false t γ = tt

  -- the closures built just now
  kcAt-ok : ∀ tl {E X Y} (c : Tm Γ E X Y) → OkM KOk (kcAt tl c)
  kcAt-ok tl (llamωᶜ b₀ γ)       = kcC-ok (branchOk tl b₀) b₀ γ
  kcAt-ok tl (llamω {X = X} t γ) = kcL-ok (flatOk tl X ∧ branchOk tl t) t γ
  kcAt-ok tl lid = tt
  kcAt-ok tl (_ ∘l _) = tt
  kcAt-ok tl (_ ⊗l _) = tt
  kcAt-ok tl ρl = tt
  kcAt-ok tl ρl⁻ = tt
  kcAt-ok tl lul = tt
  kcAt-ok tl lul⁻ = tt
  kcAt-ok tl lassoc = tt
  kcAt-ok tl lassoc⁻ = tt
  kcAt-ok tl lswap = tt
  kcAt-ok tl dup = tt
  kcAt-ok tl drop = tt
  kcAt-ok tl linl = tt
  kcAt-ok tl linr = tt
  kcAt-ok tl (lcase _ _) = tt
  kcAt-ok tl lzero = tt
  kcAt-ok tl ldist = tt
  kcAt-ok tl lIn = tt
  kcAt-ok tl lOutμ = tt
  kcAt-ok tl (lcata _ _ _) = tt
  kcAt-ok tl (lclo _ _) = tt
  kcAt-ok tl (lapp _) = tt
  kcAt-ok tl (lend _) = tt
  kcAt-ok tl (blift _) = tt
  kcAt-ok tl (bfst _) = tt
  kcAt-ok tl (bsnd _) = tt
  kcAt-ok tl (bcaseE _ _) = tt
  kcAt-ok tl (bout _) = tt
  kcAt-ok tl bcopy = tt
  kcAt-ok tl (bapp _) = tt
  kcAt-ok tl (llam _ _) = tt
  kcAt-ok tl lev = tt
  kcAt-ok tl bev = tt
  kcAt-ok tl levω = tt
  kcAt-ok tl lunf = tt
  kcAt-ok tl lout = tt
  kcAt-ok tl (lconst _) = tt
  kcAt-ok tl (lop _) = tt
  kcAt-ok tl (liter _ _) = tt

  kcLeaf-ok : ∀ tl → LeafOk (λ c → kcAt tl c)
  kcLeaf-ok tl c = kcAt-ok tl c
