-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.RunOps (was `RunOps`, T4b) — plan 0.146 B1.5 (D450): A RUN'S OPS ARE ITS
-- PROGRAM'S. A run of a term whose ops (and whose table's) all satisfy `D`,
-- on values whose closures' bodies are such terms, cuts only at a `D` op
-- (`Events.Spends.CutsIn D`), and gives such values. By recursion on the run: the
-- terms it runs are subterms, a label's body (the table's), or a closure's
-- body (a value's, built from a subterm); a ν's observation runs `obsT`,
-- which names no op.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality.Core using (refl; subst; sym)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Events.RunOps (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (unplaced)
open import Once.LinCore.Core.FlatTypes using (funit; fvoid; fw; _f*_; _f+_; Base)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Got; _⊹_; ∅; k!; ps; tmGot; dls; reachD; reachAt; bodyGot; memL; mem-in; reach-mono; dls-own; ownT-got; ∈-++[])
open import Once.LinCore.Image.Machine fmt bw using (kbody1)
open import Once.LinCore.Events.Spends fmt ans bw using (CutsIn; CutsInM; CutsInMB)
open import Once.LinCore.Events.Total fmt ans bw using (_~_; ~one; ~pair; ~inl; ~inr; ~base; ~mu; ~ct; ~fn; ~nu; copy-~)

module _ (D : Sig → Set) where
  -- a collection's ops are D's
  Ok : Got → Set
  Ok G = ∀ {s} → s ∈ ps G → D s

  okˡ : ∀ {G H} → Ok (G ⊹ H) → Ok G
  okˡ k m = k (∈-++⁺ˡ m)

  okʳ : ∀ {G H} → Ok (G ⊹ H) → Ok H
  okʳ {G} k m = k (∈-++⁺ʳ (ps G) m)

  -- (D480: a kept owned body's lent form runs its ops and no others)
  ok-cin : ∀ {Γ} (ds : Defs Γ) {X A B} (b₀ : Tm Γ One (X ⊗t A) B) → Ok (tmGot ds b₀) → Ok (tmGot ds (cin b₀))
  ok-cin ds b₀ k m = go (∈-++⁻ (ps (tmGot ds b₀)) m)
    where
      go : ∀ {s} → (s ∈ ps (tmGot ds b₀)) ⊎ (s ∈ []) → D s
      go (inj₁ p) = k p
      go (inj₂ ())

  -- (sealed: evidence in types, performance-patterns A3, A8)
  opaque
   ok-⊹ : ∀ G H → Ok G → Ok H → Ok (G ⊹ H)
   ok-⊹ G H a b m = go (∈-++⁻ (ps G) m)
     where
       go : ∀ {s} → (s ∈ ps G) ⊎ (s ∈ ps H) → D s
       go (inj₁ p) = a p
       go (inj₂ p) = b p

   -- (D493: a body's owned form runs its ops and no others)
   ok-own : ∀ {Γ} (ds : Defs Γ) {X A B} {b : Tm Γ X A B} (o : Own b) → Ok (tmGot ds b) → Ok (tmGot ds (ownT o))
   ok-own ds {X} {A} {B} {b} o-bg k =
     ok-⊹ (tmGot ds (lul {A = B} {E = One} ∘l (drop {A = X} ⊗l lid {A = B}))) (tmGot ds b) (λ ()) k
   ok-own ds o-ev k = λ ()
   ok-own ds {X₁ ⊗t X₂} {A} (o-fst {f = f} o) k =
     ok-⊹ (tmGot ds (ownT o)) (tmGot ds ((ρl ∘l (lid {A = X₁} ⊗l drop {A = X₂})) ⊗l lid {A = A} {E = One})) (ok-own ds o k) (λ ())
   ok-own ds {X₁ ⊗t X₂} {A} (o-snd {f = f} o) k =
     ok-⊹ (tmGot ds (ownT o)) (tmGot ds ((lul ∘l (drop {A = X₁} ⊗l lid {A = X₂})) ⊗l lid {A = A} {E = One})) (ok-own ds o k) (λ ())
   ok-own ds (o-split {f = f} {g = g} p q) k =
     ok-⊹ (tmGot ds (ownT p)) (tmGot ds (ownT q) ⊹ ∅) (ok-own ds p (okˡ {tmGot ds f} {tmGot ds g} k))
       (ok-⊹ (tmGot ds (ownT q)) ∅ (ok-own ds q (okʳ {tmGot ds f} {tmGot ds g} k)) (λ ()))
   ok-own ds (o-case {f = f} {g = g} p q) k =
     ok-⊹ (tmGot ds (ownT p) ⊹ tmGot ds (ownT q)) ∅
       (ok-⊹ (tmGot ds (ownT p)) (tmGot ds (ownT q)) (ok-own ds p (okˡ {tmGot ds f} {tmGot ds g} k)) (ok-own ds q (okʳ {tmGot ds f} {tmGot ds g} k)))
       (λ ())
   ok-own ds (o-fork {X₁ = X₁} {X₂ = X₂} {A₁ = A₁} {A₂ = A₂} {f = f} {g = g} {s = s} p q) k =
     ok-⊹ (tmGot ds (ownT p) ⊹ tmGot ds (ownT q)) (tmGot ds (mixO ∘l lend (bsnd s)))
       (ok-⊹ (tmGot ds (ownT p)) (tmGot ds (ownT q))
         (ok-own ds p (okˡ {tmGot ds f} {tmGot ds g} (okˡ {tmGot ds f ⊹ tmGot ds g} {tmGot ds s} k)))
         (ok-own ds q (okʳ {tmGot ds f} {tmGot ds g} (okˡ {tmGot ds f ⊹ tmGot ds g} {tmGot ds s} k))))
       (ok-⊹ (tmGot ds (mixO {X₁ = X₁} {X₂} {A₁} {A₂})) (tmGot ds s) (λ ()) (okʳ {tmGot ds f ⊹ tmGot ds g} {tmGot ds s} k))
   ok-own ds (o-lift {g = g} {t = t} p) k =
     ok-⊹ (tmGot ds g) (tmGot ds (ownT p)) (okˡ {tmGot ds g} {tmGot ds t} k) (ok-own ds p (okʳ {tmGot ds g} {tmGot ds t} k))
   ok-own ds (o-pre {t = t} {f = f} p) k =
     ok-⊹ (tmGot ds (ownT p)) (∅ ⊹ tmGot ds f) (ok-own ds p (okˡ {tmGot ds t} {tmGot ds f} k))
       (ok-⊹ ∅ (tmGot ds f) (λ ()) (okʳ {tmGot ds t} {tmGot ds f} k))

  -- a term with the bodies it calls (D808: the table's bodies a run can reach, `Image.Universe.reachD`)
  TmOK : ∀ {Γ} → Defs Γ → ∀ {E A B} → Tm Γ E A B → Set
  TmOK ds t = Ok (tmGot ds t) × Ok (reachD ds (dls (tmGot ds t)))

  -- (fewer labels: fewer bodies)
  sub-d : ∀ {Γ} (ds : Defs Γ) {L L′} → L′ ⊆ L → Ok (reachD ds L) → Ok (reachD ds L′)
  sub-d ds s k m = k (reach-mono ds s m)

  LamOk : ∀ {k g X A B} → Lam k g X A B → Set
  LamOk (c1 ds b γ) = TmOK ds b
  LamOk (cω ds b γ) = TmOK ds b
  LamOk (cωᶜ ds b₀ γ) = TmOK ds b₀

  vokAt : PwAt
  vokAt = record { atμ = λ F i P → P ; atfn = λ i c P → LamOk c × P ; atν = λ F S i P → P
                 ; unμ = λ p → p ; unfn = λ (_ , p) → p ; unν = λ p → p 
                 ; atb = λ _ → ⊤ ; atlit = λ _ → tt }

  VOk : ∀ {A} → MV A → Set
  VOk = Pw vokAt

  OutOK : ∀ {B} → Outcome B → Set
  OutOK (gives w _) = VOk w
  OutOK (stop _)    = ⊤

  -- a copy has its original's closures
  vok-~ : ∀ {A} {a a′ : MV A} → a ~ a′ → VOk a′ → VOk a
  vok-~ ~one          v        = tt
  vok-~ (~pair p q)   (a , b)  = vok-~ p a , vok-~ q b
  vok-~ (~inl p)      a        = vok-~ p a
  vok-~ (~inr p)      b        = vok-~ p b
  vok-~ ~base         v        = tt
  vok-~ (~mu p)       v        = vok-~ p v
  vok-~ (~ct p)       v        = vok-~ p v
  vok-~ (~fn p)       (l , x)  = l , vok-~ p x
  vok-~ (~nu p)       v        = vok-~ p v

  tag-ok : ∀ {l X} F (x : MV (LF∙ F X)) → VOk x → VOk (tag {l = l} F x)
  tag-ok = pw-tag vokAt

  mvF-ok : ∀ a (y : ⟦ a ⟧f) → VOk (mvF a y)
  mvF-ok funit    y        = tt
  mvF-ok fvoid    ()
  mvF-ok (fw b)   y        = tt
  mvF-ok (a f* b) (x , y)  = mvF-ok a x , mvF-ok b y
  mvF-ok (a f+ b) (inj₁ x) = mvF-ok a x
  mvF-ok (a f+ b) (inj₂ y) = mvF-ok b y

  either : ∀ {s} xs {ys} → s ∈ xs ++ ys → (s ∈ xs → D s) → (s ∈ ys → D s) → D s
  either xs m l r = sel (∈-++⁻ xs m)
    where
      sel : _ → _
      sel (inj₁ a) = l a
      sel (inj₂ b) = r b

  -- a label's body, from its table
  BodyOK : ∀ {Γ σ} → Defs Γ → Body Γ σ → Set
  BodyOK ds (b1 b γ) = Ok (tmGot ds b)
  BodyOK ds (bω b γ) = Ok (tmGot ds b)

  private
    body-ok : ∀ {Γ σ} (ds : Defs Γ) (b : Body Γ σ) → Ok (bodyGot ds b) → BodyOK ds b
    body-ok ds (b1 b γ) k = k
    body-ok ds (bω b γ) k = k

    here-ok : ∀ {Γ σ} (ds : Defs Γ) (b : Body Γ σ) {L} → Ok (reachD ds (dls (bodyGot ds b) ++ L) ⊹ bodyGot ds b)
            → Ok (reachD ds (dls (bodyGot ds b))) × BodyOK ds b
    here-ok ds b {L} k = sub-d ds ∈-++⁺ˡ (okˡ {reachD ds (dls (bodyGot ds b) ++ L)} {bodyGot ds b} k)
                       , body-ok ds b (okʳ {reachD ds (dls (bodyGot ds b) ++ L)} {bodyGot ds b} k)

    -- (past a label the walk goes on with more labels, or the same)
    ok-there : ∀ {Γ σ} (x : Bool) (ds : Defs Γ) (c : Body Γ σ) {L} → Ok (reachAt x ds c L)
             → Σ (List ℕ) λ L′ → Ok (reachD ds L′) × L ⊆ L′
    ok-there true  ds c {L} k = _ , okˡ {reachD ds (dls (bodyGot ds c) ++ L)} {bodyGot ds c} k , ∈-++⁺ʳ (dls (bodyGot ds c))
    ok-there false ds c k = _ , k , λ m → m

  -- ★ a label called: its body, and the bodies it calls
  look-ok : ∀ {Γ Δ l σ} {ds : Defs Γ} {p : Γ ∋[ l ] σ} {ds′ : Defs Δ} {b : Body Δ σ} {L}
          → Look ds p ds′ b → l ∈ L → Ok (reachD ds L) → Ok (reachD ds′ (dls (bodyGot ds′ b))) × BodyOK ds′ b
  look-ok {L = L} (lk-here {ds = ds} {b = b}) m k = here-ok ds b (subst (λ x → Ok (reachAt x ds b L)) (mem-in m) k)
  look-ok {L = L} (lk-there {Γ} {ds = ds} {c = c} q) m k =
    let (L′ , k′ , s) = ok-there (memL (len Γ) L) ds c k in look-ok q (s m) k′

  -- the observation's code names no op
  strL-ok : ∀ {Γ} (ds : Defs Γ) F G S → Ok (tmGot ds (strL F G S))
  strL-ok ds F Idf      S ()
  strL-ok ds F Kone     S ()
  strL-ok ds F Kzero    S ()
  strL-ok ds F (Kb b)   S ()
  strL-ok ds F (Kμ G)   S ()
  strL-ok ds F (G ⊕f H) S m = either (ps (tmGot ds (strL F G S))) m (strL-ok ds F G S) (strL-ok ds F H S)
  strL-ok ds F (G ⊗f H) S m = either (ps (tmGot ds (strL F G S))) m (strL-ok ds F G S) (strL-ok ds F H S)

  mapNu-ok : ∀ {Γ} (ds : Defs Γ) F G S → Ok (tmGot ds (mapNu F G S))
  mapNu-ok ds F Idf      S ()
  mapNu-ok ds F Kone     S ()
  mapNu-ok ds F Kzero    S ()
  mapNu-ok ds F (Kb b)   S ()
  mapNu-ok ds F (Kμ G)   S ()
  mapNu-ok ds F (G ⊕f H) S m = either (ps (tmGot ds (mapNu F G S))) m (mapNu-ok ds F G S) (mapNu-ok ds F H S)
  mapNu-ok ds F (G ⊗f H) S m = either (ps (tmGot ds (mapNu F G S))) m (mapNu-ok ds F G S) (mapNu-ok ds F H S)

  -- ★ D496: the owned form names no op either
  strO-ok : ∀ {Γ} (ds : Defs Γ) F G S → Ok (tmGot ds (strO F G S))
  strP-ok : ∀ {Γ} (ds : Defs Γ) F G H S b → Ok (tmGot ds (strP F G H S b))
  strO-ok ds F Idf      S ()
  strO-ok ds F Kone     S ()
  strO-ok ds F Kzero    S ()
  strO-ok ds F (Kb b)   S ()
  strO-ok ds F (Kμ G)   S ()
  strO-ok ds F (G ⊕f H) S =
    ok-⊹ ((∅ ⊹ tmGot ds (strO F G S)) ⊹ (∅ ⊹ tmGot ds (strO F H S))) ∅
      (ok-⊹ (∅ ⊹ tmGot ds (strO F G S)) (∅ ⊹ tmGot ds (strO F H S))
        (ok-⊹ ∅ (tmGot ds (strO F G S)) (λ ()) (strO-ok ds F G S)) (ok-⊹ ∅ (tmGot ds (strO F H S)) (λ ()) (strO-ok ds F H S)))
      (λ ())
  strO-ok ds F (G ⊗f H) S = strP-ok ds F G H S (hasId H)
  strP-ok ds F G H S true =
    ok-⊹ (∅ ⊹ tmGot ds (strO F H S)) (∅ ⊹ ((∅ ⊹ ∅) ⊹ (∅ ⊹ (tmGot ds (strL F G S) ⊹ ∅))))
      (ok-⊹ ∅ (tmGot ds (strO F H S)) (λ ()) (strO-ok ds F H S))
      (ok-⊹ ∅ ((∅ ⊹ ∅) ⊹ (∅ ⊹ (tmGot ds (strL F G S) ⊹ ∅))) (λ ()) (ok-⊹ (∅ ⊹ ∅) (∅ ⊹ (tmGot ds (strL F G S) ⊹ ∅)) (λ ()) (ok-⊹ ∅ (tmGot ds (strL F G S) ⊹ ∅) (λ ()) (ok-⊹ (tmGot ds (strL F G S)) ∅ (strL-ok ds F G S) (λ ())))))
  strP-ok ds F G H S false =
    ok-⊹ (tmGot ds (strO F G S) ⊹ ∅) (∅ ⊹ (∅ ⊹ tmGot ds (strL F H S)))
      (ok-⊹ (tmGot ds (strO F G S)) ∅ (strO-ok ds F G S) (λ ()))
      (ok-⊹ ∅ (∅ ⊹ tmGot ds (strL F H S)) (λ ()) (ok-⊹ ∅ (tmGot ds (strL F H S)) (λ ()) (strL-ok ds F H S)))

  obsT-ok : ∀ {Γ} (ds : Defs Γ) F S → Ok (tmGot ds (obsT F S))
  obsT-ok ds F S m =
    either (ps (tmGot ds (mapNu F F S))) m (mapNu-ok ds F F S)
      (λ m′ → either (ps (tmGot ds (strO F F S))) m′ (strO-ok ds F F S) (λ ()))

  -- ★★ a run of D's ops on D's values cuts only at D's ops, and gives D's values
  -- ★ D508: a leaf's value has its closures' terms; a view's sub-term is in
  -- the term, a call's body in the table or the closure
  leaf-ok : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v w n n′ t}
          → Leaf ds f e v n w n′ t → TmOK ds f → VOk e → VOk v → VOk w
  leaf-ok (lf-dup {v = v} {n}) _ ek vk = vk , vok-~ (copy-~ v n) vk
  leaf-ok lf-drop _ ek vk = tt
  leaf-ok lf-In _ ek vk = vk
  leaf-ok lf-Outμ _ ek vk = vk
  leaf-ok (lf-copy {e = e} {n}) _ ek vk = vok-~ (copy-~ e n) ek
  leaf-ok lf-lam (tf , td) ek vk = (tf , td) , vk
  leaf-ok {ds = ds} (lf-lamω {b = b} {γ = γ}) (tf , td) ek vk =
    (okˡ {tmGot ds b} {k! (_ , kbody1 ds (ownω b) (own-gdb b γ))} tf , sub-d ds ∈-++⁺ˡ td) , vk
  leaf-ok {ds = ds} (lf-lamωᶜ {b₀ = b₀} {γ = γ}) (tf , td) ek vk = (okˡ {tmGot ds b₀} {k! (_ , kbody1 ds b₀ γ)} tf , sub-d ds ∈-++⁺ˡ td) , vk
  leaf-ok lf-unf _ ek vk = vk

  view-tm : ∀ {Γ} {ds : Defs Γ} {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀}
          → View f e v g e′ v′ t₀ → TmOK ds f → TmOK ds g
  view-tm {ds = ds} (vw-case₁ {f = f} {g = g}) (tf , td) = okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td
  view-tm {ds = ds} (vw-case₂ {f = f} {g = g}) (tf , td) = okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td
  view-tm vw-lift tm = tm
  view-tm vw-fst tm = tm
  view-tm vw-snd tm = tm
  view-tm {ds = ds} (vw-caseE₁ {f = f} {g = g}) (tf , td) = okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td
  view-tm {ds = ds} (vw-caseE₂ {f = f} {g = g}) (tf , td) = okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td
  view-tm vw-out tm = tm

  call-tm : ∀ {Γ} {ds : Defs Γ} {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
          → Call ds f e v ds′ g e′ v′ t₀ → TmOK ds f → VOk e → VOk v → TmOK ds′ g
  call-tm (cl-app q) (_ , td) ek vk = let (td′ , tb) = look-ok q (here refl) td in tb , td′
  call-tm (cl-bapp q) (_ , td) ek vk = let (td′ , tb) = look-ok q (here refl) td in tb , td′
  call-tm cl-ev _ ek ((lk , _) , _) = lk
  call-tm cl-bev _ (lk , _) va = lk
  call-tm (cl-bevᶜ {ds′ = ds′} {b₀ = b₀}) _ ((ok₀ , td) , _) va = ok-cin ds′ b₀ ok₀ , sub-d ds′ (∈-++[] (dls (tmGot ds′ b₀))) td
  call-tm cl-evωᶜ _ ek ((lk , _) , _) = lk
  call-tm (cl-evω {ds′ = ds′} {b = b}) _ ek (((ok₀ , td) , _) , _) =
    subst (λ t → Ok (tmGot ds′ t)) (sym (ownω-≡ b)) (ok-own ds′ (ownOf b) ok₀)
    , sub-d ds′ (λ m → dls-own ds′ (ownOf b) (subst (λ G → _ ∈ dls G) (ownT-got ds′ (ownOf b))
                                                (subst (λ t → _ ∈ dls (tmGot ds′ t)) (ownω-≡ b) m))) td
  call-tm (cl-nout {F = F} {S = S}) (_ , td) ek vk = obsT-ok ε F S , (λ ())

  mutual
    run-ok : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} (r : Run ds f e v n o t)
           → TmOK ds f → VOk e → VOk v → CutsIn D r × OutOK o
    run-ok (r-move π) _ ek vk = tt , pw-mv vokAt π vk
    run-ok {ds = ds} (r-∘ {f = f} {g = g} rg (go-on rf)) (tf , td) ek vk =
      let (c₁ , ou) = run-ok rg (okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td) ek vk
          (c₂ , ow) = run-ok rf (okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td) ek ou
      in (c₁ , c₂) , ow
    run-ok {ds = ds} (r-∘ {f = f} {g = g} rg stopped) (tf , td) ek vk =
      proj₁ (run-ok rg (okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td) ek vk) , tt
    run-ok {ds = ds} (r-⊗ {f = f} {g = g} rf (go-on (fm-gives rg))) (tf , td) ek (va , vc) =
      let (c₁ , oa) = run-ok rf (okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td) ek va
          (c₂ , oc) = run-ok rg (okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td) ek vc
      in (c₁ , c₂) , (oa , oc)
    run-ok {ds = ds} (r-⊗ {f = f} {g = g} rf (go-on (fm-stop rg))) (tf , td) ek (va , vc) =
      (proj₁ (run-ok rf (okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td) ek va) , proj₁ (run-ok rg (okʳ {tmGot ds f} {tmGot ds g} tf , sub-d ds (∈-++⁺ʳ (dls (tmGot ds f))) td) ek vc)) , tt
    run-ok {ds = ds} (r-⊗ {f = f} {g = g} rf stopped) (tf , td) ek (va , vc) =
      proj₁ (run-ok rf (okˡ {tmGot ds f} {tmGot ds g} tf , sub-d ds ∈-++⁺ˡ td) ek va) , tt
    run-ok (r-leaf l) tm ek vk = tt , leaf-ok l tm ek vk
    run-ok (r-view vw r) tm ek vk = let (ek′ , vk′) = pw-view vokAt vw ek vk in run-ok r (view-tm vw tm) ek′ vk′
    run-ok (r-call c r) tm ek vk = let (ek′ , vk′) = pw-call vokAt c ek vk in run-ok r (call-tm c tm ek vk) ek′ vk′
    run-ok {ds = ds} (r-cata {F = F} {alg = alg} _ rm (go-on ra)) (tf , td) ek vk =
      let (c₁ , ou) = map-ok rm (tf , td) ek vk
          (c₂ , ow) = run-ok ra (tf , td) ek ou
      in (c₁ , c₂) , ow
    run-ok (r-cata _ rm stopped) tm ek vk = proj₁ (map-ok rm tm ek vk) , tt
    run-ok {ds = ds} (r-cata-reuse {F = F} {g = g} rm (go-on (fm-gives rg))) (tf , td) ek vk =
      tt , proj₂ (run-ok rg (tf , td) ek (proj₂ (map-ok rm (tf , td) ek vk)))
    run-ok (r-cata-reuse rm (go-on (fm-stop rg))) tm ek vk = tt , tt
    run-ok (r-cata-reuse rm stopped) tm ek vk = tt , tt
    run-ok (r-bcata rm (go-on ra)) tm (ev , ek) vk =
      let (c₁ , ou) = map-okB rm tm ek ev
          (c₂ , ow) = run-ok ra tm (ev , ek) ou
      in (c₁ , c₂) , ow
    run-ok (r-bcata rm stopped) tm (ev , ek) vk = proj₁ (map-okB rm tm ek ev) , tt
    run-ok (r-lend (fm-gives r)) tm ek (vx , va) = let (c , ow) = run-ok r tm (ek , vx) va in c , (vx , ow)
    run-ok (r-lend (fm-stop r)) tm ek (vx , va) = proj₁ (run-ok r tm (ek , vx) va) , tt
    run-ok (r-op {s = s} {y = y} p) _ ek vk = tt , mvF-ok (scod s) y
    run-ok (r-opend {w = halted} p) _ ek vk = tt , tt
    run-ok (r-opend {w = exhausted} p) (tf , _) ek vk = tf (here refl) , tt
    run-ok (r-iter r (go-on done)) tm ek vk = run-ok r tm ek vk
    run-ok (r-iter r (go-on (again rn))) tm ek vk =
      let (c₁ , oa) = run-ok r tm ek vk
          (c₂ , ow) = run-ok rn tm ek oa
      in (c₁ , c₂) , ow
    run-ok (r-iter r stopped) tm ek vk = proj₁ (run-ok r tm ek vk) , tt
    run-ok r-exh _ ek vk = tt , tt
    run-ok (r-cut r q) tm ek vk = proj₁ (run-ok r tm ek vk) , tt
    run-ok (r-tmp r w p) tm ek vk = run-ok r tm ek vk

    -- (T3b: `TmOK` does not read a fold's source path, so `unplaced` stands for every one)
    map-ok : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
             (rm : RunMap ds F alg e G x n o t) → TmOK ds (lcata F {at = unplaced} owns alg) → VOk e → VOk x → CutsInM D rm × OutOK o
    map-ok (m-id r) tm ek vx = run-ok r tm ek vx
    map-ok m-one tm ek vx = tt , vx
    map-ok m-b tm ek vx = tt , vx
    map-ok m-μ tm ek vx = tt , vx
    map-ok (m-inl (fm-gives r)) tm ek vx = map-ok r tm ek vx
    map-ok (m-inl (fm-stop r)) tm ek vx = proj₁ (map-ok r tm ek vx) , tt
    map-ok (m-inr (fm-gives r)) tm ek vx = map-ok r tm ek vx
    map-ok (m-inr (fm-stop r)) tm ek vx = proj₁ (map-ok r tm ek vx) , tt
    map-ok (m-pair r (go-on (fm-gives r′))) tm ek (va , vb) =
      let (c₁ , oy) = map-ok r tm ek va
          (c₂ , oy′) = map-ok r′ tm ek vb
      in (c₁ , c₂) , (oy , oy′)
    map-ok (m-pair r (go-on (fm-stop r′))) tm ek (va , vb) = (proj₁ (map-ok r tm ek va) , proj₁ (map-ok r′ tm ek vb)) , tt
    map-ok (m-pair r stopped) tm ek (va , vb) = proj₁ (map-ok r tm ek va) , tt

    -- ★ D520: a lent layer's walk: each child's run on `e` and the child, a unit given
    map-okB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
              (rm : RunMapB ds F p alg e G x n o t) → TmOK ds (lcata F {at = unplaced} (borrows p) alg) → VOk e → VOk x → CutsInMB D rm × OutOK o
    map-okB (b-id r) tm ek vx = run-ok r tm (vx , ek) tt
    map-okB b-one tm ek vx = tt , tt
    map-okB b-b tm ek vx = tt , vx
    map-okB b-μ tm ek vx = tt , tt
    map-okB (b-inl (fm-gives r)) tm ek vx = map-okB r tm ek vx
    map-okB (b-inl (fm-stop r)) tm ek vx = proj₁ (map-okB r tm ek vx) , tt
    map-okB (b-inr (fm-gives r)) tm ek vx = map-okB r tm ek vx
    map-okB (b-inr (fm-stop r)) tm ek vx = proj₁ (map-okB r tm ek vx) , tt
    map-okB (b-pair r (go-on (fm-gives r′))) tm ek (va , vb) =
      let (c₁ , oy) = map-okB r tm ek va
          (c₂ , oy′) = map-okB r′ tm ek vb
      in (c₁ , c₂) , (oy , oy′)
    map-okB (b-pair r (go-on (fm-stop r′))) tm ek (va , vb) = (proj₁ (map-okB r tm ek va) , proj₁ (map-okB r′ tm ek vb)) , tt
    map-okB (b-pair r stopped) tm ek (va , vb) = proj₁ (map-okB r tm ek va) , tt
