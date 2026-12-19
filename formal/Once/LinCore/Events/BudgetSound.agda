-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.BudgetSound (was `BudgetSound`, T4b) — plan 0.146 B1.5 (D448, D449): ★ A RUN IN THE
-- INTERPRETATION'S WORLD SHOWS WHAT THE MEANING SHOWS AT ITS BUDGET.
--
-- `Events.Semantics.sound` (a run is a path through the term's meaning, cut anywhere)
-- at a budget of loop rounds: a run that spends its budget as `Spends` says
-- (a continuing round a unit; the cut only where none is left), whose calls
-- the world `Wι` answered (`Events.Total.WTr`: the interpretation's answers, its
-- state the history), and which met no unanswered call (`UnCut`), has exactly
-- the events and end of master's budgeted run of the meaning
-- (`Trace.run ι h (approx k …)`, as the apex observes it). Clause for clause
-- as `sound`, master's budget lemmas (`Approx.run-approx-bind/iter/embed`) in
-- place of the path lemmas.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ; ++-assoc; map-++)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Event using (SigOpEvent)
import Once.IR.Semantics.Trace as TM
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp; callAnswer; callEvent; consE; appE)
open import Once.Denotation.Approx using (Ap; done; cut; approx; approxBlock; tagRun)
import Once.Res
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.LinCore.Events.FreeMonoid using (Weave; w-[]; w-run; w-tmp)

module Once.LinCore.Events.BudgetSound
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T; ret; call; halt; CallOp)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞; iterRun; iter∞)
open import Once.LinCore.CoreOpt.Rewrite fmt using (WalkV; wv-L; wv-N; wv-no; walkV)
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; travC; travS; Lg)
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-trans; Bl; ≈ret; ≈step; ≈call; ≈halt; module _≈_; ownω-≈)
open _≈_ using (block≈)
open import Once.LinCore.Events.Total fmt ans bw using (World; WTr)
open import Once.LinCore.Events.Spends fmt ans bw using (UnCut; UnCutM; UnCutMB; TailL; TailN)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; ioEvent)

module W (ι : Interp) where

  -- ★ the world the interpretation is: its state the history, its answer the interpretation's at it
  Wι : World
  Wι = record { WSt = List SigOpEvent
              ; answer = λ h o a → Data.Maybe.map (λ b → b , (h ++ callEvent o a ∷ [])) (callAnswer ι h o a) }

  -- the events a trace shows the log, over two traces
  evsOf-++ : ∀ t₁ t₂ → evsOf (t₁ ++ t₂) ≡ evsOf t₁ ++ evsOf t₂
  evsOf-++ t₁ t₂ = trans (cong (map ioEvent) (ios-++ t₁ t₂)) (map-++ ioEvent (ios t₁) (ios t₂))

  -- the world answered a call as the interpretation does at that history
  answered : ∀ {h h₁ : List SigOpEvent} {o : CallOp} {a y}
           → World.answer Wι h o a ≡ just (y , h₁) → (callAnswer ι h o a ≡ just y) × (h₁ ≡ h ++ callEvent o a ∷ [])
  answered {h} {h₁} {o} {a} {y} e = at (callAnswer ι h o a) e
    where
      at : ∀ mb → Data.Maybe.map (λ b → b , (h ++ callEvent o a ∷ [])) mb ≡ just (y , h₁)
         → (mb ≡ just y) × (h₁ ≡ h ++ callEvent o a ∷ [])
      at (just b) refl = refl , refl

  -- a trace with no call: the world as it was
  wtr-quiet-eq : ∀ {h h′} t → ios t ≡ [] → WTr Wι h t h′ → h′ ≡ h
  wtr-quiet-eq []             q refl = refl
  wtr-quiet-eq (alloc _ ∷ t)  q w    = wtr-quiet-eq t q w
  wtr-quiet-eq (free _ ∷ t)   q w    = wtr-quiet-eq t q w
  wtr-quiet-eq (peek _ ∷ t)   q w    = wtr-quiet-eq t q w
  wtr-quiet-eq (io _ _ _ ∷ t) () w
  wtr-quiet-eq (stp _ _ ∷ t)  () w
  wtr-quiet-eq (tmp _ ∷ t)    q w    = wtr-quiet-eq t q w

  -- two traces, one after the other: the world between them
  wtr-split : ∀ {h h″} t₁ {t₂} → WTr Wι h (t₁ ++ t₂) h″ → Σ (List SigOpEvent) λ h′ → WTr Wι h t₁ h′ × WTr Wι h′ t₂ h″
  wtr-split {h} []              w = h , refl , w
  wtr-split (alloc _ ∷ t₁)      w = wtr-split t₁ w
  wtr-split (free _ ∷ t₁)       w = wtr-split t₁ w
  wtr-split (peek _ ∷ t₁)       w = wtr-split t₁ w
  wtr-split (io o a y ∷ t₁)     (h₁ , e , w) = case-of (wtr-split t₁ w)
    where
      case-of : _ → _
      case-of (h′ , w₁ , w₂) = h′ , (h₁ , e , w₁) , w₂
  wtr-split (stp _ _ ∷ t₁)      w = wtr-split t₁ w
  wtr-split (tmp _ ∷ t₁)        w = wtr-split t₁ w

  -- temporaries leave the world as it is
  wtr-weave : ∀ {h h′ t ts t′} → Weave tmp t ts t′ → WTr Wι h t′ h′ → WTr Wι h t h′
  wtr-weave w-[]                       w = w
  wtr-weave (w-run {x = alloc _} wv)   w = wtr-weave wv w
  wtr-weave (w-run {x = free _} wv)    w = wtr-weave wv w
  wtr-weave (w-run {x = peek _} wv)    w = wtr-weave wv w
  wtr-weave (w-run {x = io o a y} wv)  (h₁ , e , w) = h₁ , e , wtr-weave wv w
  wtr-weave (w-run {x = stp _ _} wv)   w = wtr-weave wv w
  wtr-weave (w-run {x = tmp _} wv)     w = wtr-weave wv w
  wtr-weave (w-tmp wv)                 w = wtr-weave wv w

  -- how an outcome is observed at a budget: its value and the budget left, a halt, or the cut
  stopAp : ∀ {X : Set} → Why → Once.Res.Res (Ap X)
  stopAp halted    = Once.Res.stopped
  stopAp exhausted = Once.Res.returns cut

  outAp : ∀ {B} → Outcome B → ℕ → Once.Res.Res (Ap ⟦ B ⟧)
  outAp (gives w _) l = Once.Res.returns (done (er w) l)
  outAp (stop y)    l = stopAp y

  -- a run that gave a value: the world after it is the history and its events
  GivesHist : ∀ {B} → Outcome B → List SigOpEvent → Trace → List SigOpEvent → Set
  GivesHist (gives _ _) h t h′ = h′ ≡ h ++ evsOf t
  GivesHist (stop _)    h t h′ = ⊤

  -- ★ bisimilar computations, at every budget, run alike
  mutual
    blk-run : ∀ {X : Set} r {b b′ : TM.T (X ⊎ T∞ X)} → Bl b b′ → ∀ h → TM.run ι h (approxBlock r b) ≡ TM.run ι h (approxBlock r b′)
    blk-run r       ≈ret        h = refl
    blk-run zero    (≈step q)   h = refl
    blk-run (suc r) (≈step q)   h = run-≈ r q h
    blk-run r       (≈call {s = o} {x = a} f) h = call-cong h o a (callAnswer ι h o a) (λ b → blk-run r (f b) (h ++ callEvent o a ∷ []))
    blk-run r       ≈halt       h = refl

    run-≈ : ∀ {X : Set} r {m m′ : T∞ X} → m ≈ m′ → ∀ h → TM.run ι h (approx r m) ≡ TM.run ι h (approx r m′)
    run-≈ r q h = blk-run r (block≈ q) h

    call-cong : ∀ {X : Set} h (o : CallOp) a {K K′ : _ → TM.T X} (mb : Maybe _)
              → (∀ b → TM.run ι (h ++ callEvent o a ∷ []) (K b) ≡ TM.run ι (h ++ callEvent o a ∷ []) (K′ b))
              → TM.run-call ι h o a K mb ≡ TM.run-call ι h o a K′ mb
    call-cong h o a (just b) e = cong (consE (callEvent o a)) (e b)
    call-cong h o a nothing  e = refl

  -- the core's finite blocks, embedded, run as master's (`Approx.run-approx-embed`, at `emb`)
  mutual
    run-embB : ∀ {X : Set} r (b : TM.T X) h → TM.run ι h (approxBlock r (embB b)) ≡ tagRun r (TM.run ι h b)
    run-embB r (TM.ret x)      h = refl
    run-embB r (TM.halt o a)   h = refl
    run-embB r (TM.call o a k) h = run-emb-call r o a k h (callAnswer ι h o a)

    run-emb-call : ∀ {X : Set} r (o : CallOp) a (k : _ → TM.T X) h (mb : Maybe _)
                 → TM.run-call ι h o a (λ b → approxBlock r (embB (k b))) mb ≡ tagRun r (TM.run-call ι h o a k mb)
    run-emb-call r o a k h (just b) = cong (consE (callEvent o a)) (run-embB r (k b) (h ++ callEvent o a ∷ []))
    run-emb-call r o a k h nothing  = refl

  -- a mapped block runs as the block, its result mapped
  mutual
    run-fmapT : ∀ {X Y : Set} (g : X → Y) (t : TM.T X) h
              → TM.run ι h (fmapT g t) ≡ (proj₁ (TM.run ι h t) , Once.Res.mapRes g (proj₂ (TM.run ι h t)))
    run-fmapT g (TM.ret x)      h = refl
    run-fmapT g (TM.halt o a)   h = refl
    run-fmapT g (TM.call o a k) h = run-fmap-call g o a k h (callAnswer ι h o a)

    run-fmap-call : ∀ {X Y : Set} (g : X → Y) (o : CallOp) a (k : _ → TM.T X) h (mb : Maybe _)
                  → TM.run-call ι h o a (λ b → fmapT g (k b)) mb
                    ≡ (proj₁ (TM.run-call ι h o a k mb) , Once.Res.mapRes g (proj₂ (TM.run-call ι h o a k mb)))
    run-fmap-call g o a k h (just b) = cong (consE (callEvent o a)) (run-fmapT g (k b) (h ++ callEvent o a ∷ []))
    run-fmap-call g o a k h nothing  = refl

  -- ★ an op's contract path, answered by the world: master's run of the block
  op-ret-run : ∀ {X : Set} {t : TM.T X} {tr x h h′} → OpPath t tr (inj₁ x) → WTr Wι h tr h′
             → (TM.run ι h t ≡ (evsOf tr , Once.Res.returns x)) × (h′ ≡ h ++ evsOf tr)
  op-ret-run {h = h} p-ret w = refl , trans w (sym (++-identityʳ h))
  op-ret-run {h = h} (p-call {o = o} {a = a} {k = k} {y = y} {t = tr′} p) (h₁ , e , w) = at (answered e) (op-ret-run p w)
    where
      at : _ → _ → _
      at (ca , refl) (e₁ , e₂) =
        trans (cong (TM.run-call ι h o a k) ca) (cong (consE (callEvent o a)) e₁) ,
        trans e₂ (++-assoc h (callEvent o a ∷ []) (evsOf tr′))

  op-halt-run : ∀ {X : Set} {t : TM.T X} {tr h h′} → OpPath t tr (inj₂ halted) → WTr Wι h tr h′
              → TM.run ι h t ≡ (evsOf tr , Once.Res.stopped)
  op-halt-run {h = h} (p-call {o = o} {a = a} {k = k} p) (h₁ , e , w) = at (answered e) (op-halt-run p w)
    where
      at : _ → _ → _
      at (ca , refl) e₁ = trans (cong (TM.run-call ι h o a k) ca) (cong (consE (callEvent o a)) e₁)
  op-halt-run p-halt w = refl

  -- the world's answers depend only on the calls
  WTrIo : List SigOpEvent → List Io → List SigOpEvent → Set
  WTrIo h []                  h′ = h′ ≡ h
  WTrIo h (io-call o a y ∷ p) h′ = Σ (List SigOpEvent) λ h₁ → (World.answer Wι h o a ≡ just (y , h₁)) × WTrIo h₁ p h′
  WTrIo h (io-halt _ _ ∷ p)   h′ = WTrIo h p h′

  to-io : ∀ {h h′} t → WTr Wι h t h′ → WTrIo h (ios t) h′
  to-io []              w = w
  to-io (alloc _ ∷ t)   w = to-io t w
  to-io (free _ ∷ t)    w = to-io t w
  to-io (peek _ ∷ t)    w = to-io t w
  to-io (tmp _ ∷ t)     w = to-io t w
  to-io (io o a y ∷ t)  (h₁ , e , w) = h₁ , e , to-io t w
  to-io (stp _ _ ∷ t)   w = to-io t w

  from-io : ∀ {h h′} t → WTrIo h (ios t) h′ → WTr Wι h t h′
  from-io []              w = w
  from-io (alloc _ ∷ t)   w = from-io t w
  from-io (free _ ∷ t)    w = from-io t w
  from-io (peek _ ∷ t)    w = from-io t w
  from-io (tmp _ ∷ t)     w = from-io t w
  from-io (io o a y ∷ t)  (h₁ , e , w) = h₁ , e , from-io t w
  from-io (stp _ _ ∷ t)   w = from-io t w

  wtr-ios : ∀ {h h′} t t′ → ios t ≡ ios t′ → WTr Wι h t h′ → WTr Wι h t′ h′
  wtr-ios t t′ e w = from-io t′ (subst (λ p → WTrIo _ p _) e (to-io t w))

------------------------------------------------------------------------
-- ★★ THE BUDGETED SOUNDNESS
------------------------------------------------------------------------

module S (ι : Interp) where
  open W ι
  open import Once.Denotation.Approx using (thenAp; thenIter; run-approx-bind; run-approx-iter)
  open import Once.LinCore.Events.Spends fmt ans bw using (module Budget)
  open import Once.LinCore.Events.Total fmt ans bw using (CutOp)
  open Budget (λ {s} {x} {t} p → CutOp Wι {s} {x} {t} p) using (Spends; SpendsM; SpendsMB; Again; AgainV)

  -- ★ D507: a fold's free, first or late, shows the world nothing
  private
    late-quiet : ∀ {B} i (o : Outcome B) → ios (lateFree i o) ≡ []
    late-quiet i (gives _ _) = refl
    late-quiet i (stop _)    = refl

  evs-cata : ∀ {B} w i (o : Outcome B) t₁ t₂ → evsOf (cataTrace w i o t₁ t₂) ≡ evsOf (t₁ ++ t₂)
  evs-cata w i o t₁ t₂ = cong (map ioEvent) (ios-cata w i o t₁ t₂)

  cata-wtr : ∀ {B} w i (o : Outcome B) t₁ t₂ {h h′} → WTr Wι h (cataTrace w i o t₁ t₂) h′ → WTr Wι h (t₁ ++ t₂) h′
  cata-wtr now  i o t₁ t₂ wt = wt
  cata-wtr late i o t₁ t₂ {h} wt =
    let (h₁ , w₁ , w₂) = wtr-split (t₁ ++ t₂) wt in subst (WTr Wι h (t₁ ++ t₂)) (sym (wtr-quiet-eq (lateFree i o) (late-quiet i o) w₂)) w₁
  open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh; obs-coh)
  open import Once.LinCore.Image.TableFree fmt ans using (obs-den)

  private
    evs-q : ∀ t → ios t ≡ [] → evsOf t ≡ []
    evs-q t q = cong (map ioEvent) q

    evs-[] : ∀ t → evsOf (t ++ []) ≡ evsOf t
    evs-[] t = cong evsOf (++-identityʳ t)

    -- a value, at the budget, as a step that shows nothing
    leaf : ∀ {X : Set} {x y : X} {l k h h′} (t : Trace) → x ≡ y → l ≡ k → ios t ≡ [] → WTr Wι h t h′
         → (TM.run ι h (approx k (return∞ x)) ≡ (evsOf t , Once.Res.returns (done y l))) × (h′ ≡ h ++ evsOf t)
    leaf {h = h} t refl refl q w =
      cong (λ z → (z , Once.Res.returns (done _ _))) (sym (evs-q t q)) ,
      trans (wtr-quiet-eq t q w) (sym (trans (cong (h ++_) (evs-q t q)) (++-identityʳ h)))

    then-stop : ∀ {X Y : Set} h (y : Why) es (g : X → T∞ Y) → thenAp ι h es (stopAp y) g ≡ (es , stopAp y)
    then-stop h halted    es g = refl
    then-stop h exhausted es g = refl

    -- (AccLoop) a walk's meaning, one round unfolded: by the list's head, the walk on its tail after the round
    KL : ∀ {b S} {X : Set} → MV (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S) → (⟦ μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S ⟧ → T∞ (X ⊎ ⟦ μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S ⟧)) → ⟦ μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S ⟧ → T∞ X
    KL (mpair (mmu i (minl _)) _)           R = iter∞ R
    KL (mpair (mmu i (minr (mpair h t))) _) R = walkIterL (er t) R

    KN : ∀ {S} {X : Set} → MV (μt (Kone ⊕f Idf) ⊗t S) → (⟦ μt (Kone ⊕f Idf) ⊗t S ⟧ → T∞ (X ⊎ ⟦ μt (Kone ⊕f Idf) ⊗t S ⟧)) → ⟦ μt (Kone ⊕f Idf) ⊗t S ⟧ → T∞ X
    KN (mpair (mmu i (minl _)) _) R = iter∞ R
    KN (mpair (mmu i (minr t)) _) R = walkIterN (er t) R

    unfoldL : ∀ {Γ E b A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st)
              (a : MV (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A)) (R : ⟦ μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A ⟧ → T∞ ⟦ B ⊕t (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) ⟧)
            → loopM (wv-L βn βs) R (er a) ≡ (R (er a) >>=∞ next (KL a R))
    unfoldL βn βs (mpair (mmu i (minl _)) _)           R = refl
    unfoldL βn βs (mpair (mmu i (minr (mpair h t))) _) R = refl

    unfoldN : ∀ {Γ E A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st)
              (a : MV (μt (Kone ⊕f Idf) ⊗t A)) (R : ⟦ μt (Kone ⊕f Idf) ⊗t A ⟧ → T∞ ⟦ B ⊕t (μt (Kone ⊕f Idf) ⊗t A) ⟧)
            → loopM (wv-N βn βs) R (er a) ≡ (R (er a) >>=∞ next (KN a R))
    unfoldN βn βs (mpair (mmu i (minl _)) _) R = refl
    unfoldN βn βs (mpair (mmu i (minr t)) _) R = refl

    againL : ∀ {Γ E b A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st)
             (a a′ : MV (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A)) {R : ⟦ μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A ⟧ → T∞ ⟦ B ⊕t (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) ⟧}
           → TailL a a′ → KL a R (er a′) ≡ loopM (wv-L βn βs) R (er a′)
    againL βn βs (mpair (mmu i (minl _)) _)           _            ()
    againL βn βs (mpair (mmu i (minr (mpair h t))) _) (mpair _ _) refl = refl

    againN : ∀ {Γ E A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st)
             (a a′ : MV (μt (Kone ⊕f Idf) ⊗t A)) {R : ⟦ μt (Kone ⊕f Idf) ⊗t A ⟧ → T∞ ⟦ B ⊕t (μt (Kone ⊕f Idf) ⊗t A) ⟧}
           → TailN a a′ → KN a R (er a′) ≡ loopM (wv-N βn βs) R (er a′)
    againN βn βs (mpair (mmu i (minl _)) _) _            ()
    againN βn βs (mpair (mmu i (minr t)) _) (mpair _ _) refl = refl

    -- (AccLoop) a walk's step: its round, then by its result (`Meaning.next`) — master's bind at the budget
    seqRet : ∀ {X B : Set} (m₀ : T∞ (B ⊎ X)) (K : X → T∞ B) {h k es b l}
           → TM.run ι h (approx k m₀) ≡ (es , Once.Res.returns (done (inj₁ b) l))
           → TM.run ι h (approx k (m₀ >>=∞ next K)) ≡ (es ++ [] , Once.Res.returns (done b l))
    seqRet m₀ K {h} {k} p = trans (run-approx-bind ι h k m₀ (next K)) (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (next K)) p)

    seqStop : ∀ {X B : Set} (m₀ : T∞ (B ⊎ X)) (K : X → T∞ B) {h k es} (y : Why)
            → TM.run ι h (approx k m₀) ≡ (es , stopAp y) → TM.run ι h (approx k (m₀ >>=∞ next K)) ≡ (es , stopAp y)
    seqStop m₀ K {h} {k} {es} y p =
      trans (run-approx-bind ι h k m₀ (next K)) (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (next K)) p) (then-stop h y es (next K)))

    seqAgain : ∀ {X B : Set} (m₀ : T∞ (B ⊎ X)) (K : X → T∞ B) {h k es x m Y}
             → TM.run ι h (approx k m₀) ≡ (es , Once.Res.returns (done (inj₂ x) m))
             → TM.run ι (h ++ es) (approx m (K x)) ≡ Y → TM.run ι h (approx k (m₀ >>=∞ next K)) ≡ appE es Y
    seqAgain m₀ K {h} {k} {es} p q =
      trans (run-approx-bind ι h k m₀ (next K)) (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (next K)) p) (cong (appE es) q))

    iter-stop : ∀ {A B : Set} h (y : Why) es (g : A → T∞ (B ⊎ A)) → thenIter ι h es (stopAp y) g ≡ (es , stopAp y)
    iter-stop h halted    es g = refl
    iter-stop h exhausted es g = refl

    hist-cong : ∀ {B} (o : Outcome B) {h h′ t t′} → evsOf t ≡ evsOf t′ → GivesHist o h t h′ → GivesHist o h t′ h′
    hist-cong (gives _ _) {h} e hi = trans hi (cong (h ++_) e)
    hist-cong (stop _)    e hi = tt

    hist-seq : ∀ {B} (o : Outcome B) {h h₁ h′} t₁ t₂ → h₁ ≡ h ++ evsOf t₁ → GivesHist o h₁ t₂ h′ → GivesHist o h (t₁ ++ t₂) h′
    hist-seq (gives _ _) {h} t₁ t₂ e₁ e₂ =
      trans e₂ (trans (cong (_++ evsOf t₂) e₁) (trans (++-assoc h (evsOf t₁) (evsOf t₂)) (cong (h ++_) (sym (evsOf-++ t₁ t₂)))))
    hist-seq (stop _) t₁ t₂ e₁ e₂ = tt

    -- a mapped computation at a budget: the run, its value mapped
    mapAp : ∀ {X Y : Set} → (X → Y) → TM.Run (Ap X) → TM.Run (Ap Y)
    mapAp g (es , Once.Res.stopped)              = es , Once.Res.stopped
    mapAp g (es , Once.Res.returns cut)          = es , Once.Res.returns cut
    mapAp g (es , Once.Res.returns (done x r))   = es , Once.Res.returns (done (g x) r)

    then-fmap : ∀ {X Y : Set} h es (ρ : Once.Res.Res (Ap X)) (g : X → Y)
              → thenAp ι h es ρ (λ x → return∞ (g x)) ≡ mapAp g (es , ρ)
    then-fmap h es Once.Res.stopped            g = refl
    then-fmap h es (Once.Res.returns cut)      g = refl
    then-fmap h es (Once.Res.returns (done x r)) g = cong (λ z → (z , Once.Res.returns (done (g x) r))) (++-identityʳ es)

    run-fmap : ∀ {X Y : Set} h r (m : T∞ X) (g : X → Y) → TM.run ι h (approx r (fmap∞ g m)) ≡ mapAp g (TM.run ι h (approx r m))
    run-fmap h r m g = trans (run-approx-bind ι h r m (λ x → return∞ (g x)))
                             (then-fmap h (proj₁ (TM.run ι h (approx r m))) (proj₂ (TM.run ι h (approx r m))) g)

    -- a body at its grade runs as its term (at `act`, the embedded block: `Core.GradeMeaning.blk-coh`)
    up-run : ∀ g {Δ} (ρ : Env Δ) {E A B} (b : Tm Δ E A B) (γ : Gd g b) e x r h
           → TM.run ι h (approx r (up g (Lg ρ g b γ e x))) ≡ TM.run ι h (approx r (Lᶜ ρ b e x))
    up-run act ρ b γ e x r h = sym (run-≈ r (blk-coh ρ γ e x) h)
    up-run eff ρ b γ e x r h = refl

    -- ★ D480: a kept owned body's lent run means the owned body on the lent value
    up-run-cin : ∀ g {Δ} (ρ : Env Δ) {X A B} (b₀ : Tm Δ One (X ⊗t A) B) (γ : Gd g b₀) x a r h
               → TM.run ι h (approx r (up g (Lg ρ g b₀ γ tt (x , a)))) ≡ TM.run ι h (approx r (Lᶜ ρ (cin b₀) x a))
    up-run-cin act ρ b₀ γ x a r h = up-run act ρ (cin b₀) (cin-gd b₀ γ) x a r h
    up-run-cin eff ρ b₀ γ x a r h = up-run eff ρ (cin b₀) (cin-gd b₀ γ) x a r h

  -- how a layer's fold is observed: the positions' values, read as the functor's
  outApM : ∀ G {A} → Outcome (LF∙ G A) → ℕ → Once.Res.Res (Ap (FS G ⟦ A ⟧))
  outApM G {A} (gives y _) l = Once.Res.returns (done (coh G A (er y)) l)
  outApM G     (stop y′)   l = stopAp y′

  outApM-Idf : ∀ {A} (o : Outcome A) l → outAp o l ≡ outApM Idf o l
  outApM-Idf (gives _ _) l = refl
  outApM-Idf (stop _)    l = refl

  -- ★ D508: each kind at the budget, from its meaning (`Events.Semantics.move-den`,
  -- `leaf-den`, `view-den`) or, for a call, from how its body runs (`call-run`)
  private
    -- a quiet prefix leaves the world's log as it was, and shows it nothing
    wtr-pre : ∀ {h h′} t₀ {t} → ios t₀ ≡ [] → WTr Wι h (t₀ ++ t) h′ → WTr Wι h t h′
    wtr-pre {h′ = h′} t₀ {t} q w = let (h₁ , w₀ , w₁) = wtr-split t₀ w in subst (λ z → WTr Wι z t h′) (wtr-quiet-eq t₀ q w₀) w₁

    evs-pre : ∀ t₀ t → ios t₀ ≡ [] → evsOf (t₀ ++ t) ≡ evsOf t
    evs-pre t₀ t q = cong (map ioEvent) (quiet-pre t₀ t q)

    -- a run that is a value, at the budget
    den-run : ∀ {B} (M : T∞ ⟦ B ⟧) (w : MV B) {n} t {k l h h′}
            → M ≡ return∞ (er w) → l ≡ k → ios t ≡ [] → WTr Wι h t h′
            → (TM.run ι h (approx k M) ≡ (evsOf t , outAp (gives w n) l)) × GivesHist (gives w n) h t h′
    den-run M v t {k} {h = h} q sp qt w =
      let (e₁ , hi) = leaf t refl sp qt w in subst (λ m → TM.run ι h (approx k m) ≡ _) (sym q) e₁ , hi

    -- a run handing on to a sub-run of the same result, after a quiet prefix
    pre-run : ∀ {B} {M : T∞ ⟦ B ⟧} {M′ : T∞ ⟦ B ⟧} {o : Outcome B} t₀ t {k l h h′} → ios t₀ ≡ []
            → (∀ k h → TM.run ι h (approx k M) ≡ TM.run ι h (approx k M′))
            → (WTr Wι h t h′ → (TM.run ι h (approx k M′) ≡ (evsOf t , outAp o l)) × GivesHist o h t h′)
            → WTr Wι h (t₀ ++ t) h′ → (TM.run ι h (approx k M) ≡ (evsOf (t₀ ++ t) , outAp o l)) × GivesHist o h (t₀ ++ t) h′
    pre-run {o = o} t₀ t {k} {l} {h} q eq ih w =
      let (e₁ , hi) = ih (wtr-pre t₀ q w) in
      trans (eq k h) (trans e₁ (cong (λ z → (z , outAp o l)) (sym (evs-pre t₀ t q)))) , hist-cong o (sym (evs-pre t₀ t q)) hi

    -- a call runs as its body: a label's (looked up; at its grade), a closure's, a ν's observation
    call-run : ∀ {Γ} {ds : Defs Γ} {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
             → Call ds f e v ds′ g e′ v′ t₀
             → ∀ k h → TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D f (er e) (er v))) ≡ TM.run ι h (approx k (Lᶜ ⟦ ds′ ⟧D g (er e′) (er v′)))
    call-run (cl-app {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a} q) k h =
      trans (cong (λ m → TM.run ι h (approx k (up g m))) (lookup-look q (er x) (er a))) (up-run g ⟦ ds′ ⟧D b γ tt (er x , er a) k h)
    call-run (cl-bapp {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a} q) k h =
      trans (cong (λ m → TM.run ι h (approx k (up g m))) (lookup-look q (er x) (er a))) (up-run g ⟦ ds′ ⟧D b γ (er x) (er a) k h)
    call-run (cl-ev {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) k h = up-run g ⟦ ds′ ⟧D b γ tt (er x , er a) k h
    call-run (cl-bev {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) k h = up-run g ⟦ ds′ ⟧D b γ (er x) (er a) k h
    call-run (cl-bevᶜ {g = g} {ds′ = ds′} {b₀ = b} {γ = γ} {x = x} {a = a}) k h = up-run-cin g ⟦ ds′ ⟧D b γ (er x) (er a) k h
    call-run (cl-evωᶜ {g = g} {ds′ = ds′} {b₀ = b} {γ = γ} {x = x} {a = a}) k h = up-run g ⟦ ds′ ⟧D b γ tt (er x , er a) k h
    call-run (cl-evω {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) k h =
      trans (up-run g ⟦ ds′ ⟧D b γ (er x) (er a) k h) (sym (run-≈ k (ownω-≈ ⟦ ds′ ⟧D b (er x) (er a)) h))
    call-run {ds = ds} (cl-nout {E = E} {F} {S} {e = e} {p = p}) k h =
      sym (run-≈ k (≈-trans (obs-den ⟦ ε ⟧D ⟦ ds ⟧D F S (er p)) (obs-coh ⟦ ds ⟧D F S (proj₁ (er p)) (proj₂ (er p)) {E} (er e))) h)

  mutual
    soundₖ : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v o n t} (r : Run ds f e v n o t) {k l}
           → Spends r k l → UnCut r → ∀ {h h′} → WTr Wι h t h′
           → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D f (er e) (er v))) ≡ (evsOf t , outAp o l)) × GivesHist o h t h′
    soundₖ {ds = ds} {f = f} {e = e} {v = v} (r-move {w = w′} {n = n} π) sp u w =
      den-run (Lᶜ ⟦ ds ⟧D f (er e) (er v)) w′ {n} [] (move-den {e = e} π) sp refl w
    soundₖ {ds = ds} {f = f} {e = e} {v = v} (r-leaf {w = w′} {n′ = n′} {t = t} l) sp u w =
      den-run (Lᶜ ⟦ ds ⟧D f (er e) (er v)) w′ {n′} t (leaf-den l) sp (leaf-ios l) w
    soundₖ {ds = ds} {f = f} {e = e} {v = v} (r-view {g = g} {e′ = e′} {v′ = v′} {t = t} {t₀ = t₀} vw r) sp u w =
      pre-run {M = Lᶜ ⟦ ds ⟧D f (er e) (er v)} {M′ = Lᶜ ⟦ ds ⟧D g (er e′) (er v′)} t₀ t (view-quiet vw)
              (λ k h → cong (λ m → TM.run ι h (approx k m)) (view-den vw)) (soundₖ r sp u) w
    soundₖ {ds = ds} {f = f} {e = e} {v = v} (r-call {ds′ = ds′} {g = g} {e′ = e′} {v′ = v′} {t = t} {t₀ = t₀} c r) sp u w =
      pre-run {M = Lᶜ ⟦ ds ⟧D f (er e) (er v)} {M′ = Lᶜ ⟦ ds′ ⟧D g (er e′) (er v′)} t₀ t (call-quiet c) (call-run c) (soundₖ r sp u) w
    -- ★ D508/D507: a fold by either schedule: its free shows the world nothing
    soundₖ (r-cata {i = i} {o = o} {t₁ = t₁} {t₂} w rm th) {l = l} sp u wt =
      let (e₁ , hi) = soundCata {w = w} rm th sp u (cata-wtr w i o t₁ t₂ wt) in
      trans e₁ (cong (λ z → (z , outAp o l)) (sym (evs-cata w i o t₁ t₂))) , hist-cong o (sym (evs-cata w i o t₁ t₂)) hi
    soundₖ (r-cata-reuse rm th) () u w
    soundₖ (r-bcata rm th) sp u w = soundBCata rm th sp u w
    soundₖ {ds = ds} (r-lend {b = b} {e = e} {x = x} {a = a} (fm-gives {t = t} r)) {k} sp u {h} w = let (e₁ , hi) = soundₖ r sp u w in
         trans (run-fmap h k (Lᶜ ⟦ ds ⟧D b (er e , er x) (er a)) (er x ,_)) (cong (mapAp (er x ,_)) e₁) , hi
    soundₖ {ds = ds} (r-lend {b = b} {e = e} {x = x} {a = a} (fm-stop {y = y} {t = t} r)) {k} sp u {h} w = let (e₁ , hi) = soundₖ r sp u w in
         trans (run-fmap h k (Lᶜ ⟦ ds ⟧D b (er e , er x) (er a)) (er x ,_)) (trans (cong (mapAp (er x ,_)) e₁) (map-stop (er x ,_) (evsOf t) y)) , tt
    soundₖ (r-op {s = s} {x = x} {y = y} {t = t} p) {k} refl u {h} w = let (e₁ , hi) = op-ret-run p w in
         trans (run-embB k (opB s (er x)) h)
                        (trans (cong (tagRun k) (run-fmapT (fromF (scod s)) (opF s (toF (sdom s) (er x))) h))
                               (trans (cong (λ R → tagRun k (proj₁ R , Once.Res.mapRes (fromF (scod s)) (proj₂ R))) e₁)
                                      (cong (λ z → (evsOf t , Once.Res.returns (done z k))) (sym (er-mvF (scod s) y)))))
                  , hi
    soundₖ (r-opend {s = s} {x = x} {w = halted} p) {k} refl u {h} w =
      trans (run-embB k (opB s (er x)) h)
            (trans (cong (tagRun k) (run-fmapT (fromF (scod s)) (opF s (toF (sdom s) (er x))) h))
                   (cong (λ R → tagRun k (proj₁ R , Once.Res.mapRes (fromF (scod s)) (proj₂ R))) (op-halt-run p w))) , tt
    soundₖ (r-opend {w = exhausted} p) sp () w
    soundₖ (r-iter r th) sp u w = soundIter r th sp u w
    soundₖ r-exh () u w
    soundₖ (r-cut r q) () u w
    soundₖ (r-tmp {t = t} r wv p) sp u w = let (e₁ , hi) = soundₖ r sp u (wtr-weave wv w) in
         trans e₁ (cong (λ z → (z , _)) (sym (cong (map ioEvent) (ios-weave wv))))
                  , hist-cong _ (sym (cong (map ioEvent) (ios-weave wv))) hi
    soundₖ (r-∘ rg th) sp u w = soundSeq rg th sp u w
    soundₖ (r-⊗ rf th) sp u w = soundPar rf th sp u w

    -- one after the other: master's bind at the budget (`run-approx-bind`)
    soundSeq : ∀ {Γ} {ds : Defs Γ} {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} {e v o₁ o n t₁ t₂}
               (rg : Run ds g e v n o₁ t₁) (th : Then (Run ds f e) o₁ o t₂) {k l}
             → Spends (r-∘ rg th) k l → UnCut (r-∘ rg th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
             → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (f ∘l g) (er e) (er v))) ≡ (evsOf (t₁ ++ t₂) , outAp o l)) × GivesHist o h (t₁ ++ t₂) h′
    soundSeq {ds = ds} {f = f} {g = g} {e = e} {v = v} {o = o} {t₁ = t₁} {t₂} rg (go-on {u = u} rf) {k} {l} (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundₖ rg s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundₖ rf s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (Lᶜ ⟦ ds ⟧D g (er e) (er v)) (Lᶜ ⟦ ds ⟧D f (er e)))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (Lᶜ ⟦ ds ⟧D f (er e) (er u))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) e₂)
                      (cong (λ z → (z , outAp o l)) (sym (evsOf-++ t₁ t₂))))))
              , hist-seq o t₁ t₂ hi₁ hi₂
    soundSeq {ds = ds} {f = f} {g = g} {e = e} {v = v} {t₁ = t₁} rg (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundₖ rg s₁ u₁ w₁ in
            
            trans (run-approx-bind ι h k (Lᶜ ⟦ ds ⟧D g (er e) (er v)) (Lᶜ ⟦ ds ⟧D f (er e)))
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                (trans (then-stop h y (evsOf t₁) (Lᶜ ⟦ ds ⟧D f (er e)))
                  (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁)))))
            , tt


    map-stop : ∀ {X Y : Set} (g : X → Y) es (y : Why) → mapAp g (es , stopAp y) ≡ (es , stopAp y)
    map-stop g es halted    = refl
    map-stop g es exhausted = refl

    -- side by side: the left, then the right mapped into the pair
    soundPar : ∀ {Γ} {ds : Defs Γ} {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} {e a c o₁ o n t₁ t₂}
               (rf : Run ds f e a n o₁ t₁) (th : Then (λ a′ n₁ → Fmap (mpair a′) (Run ds g e c n₁)) o₁ o t₂) {k l}
             → Spends (r-⊗ rf th) k l → UnCut (r-⊗ rf th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
             → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (f ⊗l g) (er e) (er (mpair a c)))) ≡ (evsOf (t₁ ++ t₂) , outAp o l))
               × GivesHist o h (t₁ ++ t₂) h′
    soundPar {ds = ds} {f = f} {g = g} {e = e} {a = a} {c = c} {t₁ = t₁} {t₂} rf (go-on {u = a′} (fm-gives {u = c′} {n = n₂} rg)) {k} {l}
             (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundₖ rf s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundₖ rg s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c)))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (er a′ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c)))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (Lᶜ ⟦ ds ⟧D g (er e) (er c)) (er a′ ,_)) (cong (mapAp (er a′ ,_)) e₂)))
                      (cong (λ z → (z , outAp (gives (mpair a′ c′) n₂) l)) (sym (evsOf-++ t₁ t₂))))))
              , hist-seq (gives (mpair a′ c′) n₂) t₁ t₂ hi₁ hi₂
    soundPar {ds = ds} {f = f} {g = g} {e = e} {a = a} {c = c} {t₁ = t₁} {t₂} rf (go-on {u = a′} (fm-stop {y = y} rg)) {k} {l}
             (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundₖ rf s₁ u₁ w₁ in
             let (e₂ , _) = soundₖ rg s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c)))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (er a′ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c)))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (Lᶜ ⟦ ds ⟧D g (er e) (er c)) (er a′ ,_))
                                                          (trans (cong (mapAp (er a′ ,_)) e₂) (map-stop (er a′ ,_) (evsOf t₂) y))))
                      (cong (λ z → (z , stopAp y)) (sym (evsOf-++ t₁ t₂))))))
              , tt
    soundPar {ds = ds} {f = f} {g = g} {e = e} {a = a} {c = c} {t₁ = t₁} rf (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundₖ rf s₁ u₁ w₁ in
            
            trans (run-approx-bind ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c))))
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c)))) e₁)
                (trans (then-stop h y (evsOf t₁) (λ a″ → fmap∞ (a″ ,_) (Lᶜ ⟦ ds ⟧D g (er e) (er c))))
                  (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁)))))
            , tt

    -- the loop: master's loop at the budget (`run-approx-iter`): a continuing round spends a unit
    soundIter : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e a o₁ o n t₁ t₂}
                (r : Run ds f e a n o₁ t₁) (th : Then (Next ds f φ e) o₁ o t₂) {k l}
              → Spends (r-iter r th) k l → UnCut (r-iter r th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
              → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (liter f φ) (er e) (er a))) ≡ (evsOf (t₁ ++ t₂) , outAp o l))
                × GivesHist o h (t₁ ++ t₂) h′
    soundIter {φ = φ} r th sp u w = soundIterV (walkV φ) refl r th sp u w

    -- at a loop of no walk evidence, its meaning is master's loop of its round
    viaNo : ∀ {Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} → walkV φ ≡ wv-no
          → (R : ⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧) (v : ⟦ A ⟧) {h : List SigOpEvent} {k : ℕ} {Y : List SigOpEvent × Once.Res.Res (Ap ⟦ B ⟧)} {X : Set}
          → (TM.run ι h (approx k (iter∞ R v)) ≡ Y) × X → (TM.run ι h (approx k (loopM (walkV φ) R v)) ≡ Y) × X
    viaNo eq R v {h} {k} {Y} {X} p = subst (λ wv → (TM.run ι h (approx k (loopM wv R v)) ≡ Y) × X) (sym eq) p

    noEq : ∀ {Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} → walkV φ ≡ wv-no
         → (R : ⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧) (v : ⟦ A ⟧) {h : List SigOpEvent} {k : ℕ} {Y : List SigOpEvent × Once.Res.Res (Ap ⟦ B ⟧)}
         → TM.run ι h (approx k (loopM (walkV φ) R v)) ≡ Y → TM.run ι h (approx k (iter∞ R v)) ≡ Y
    noEq eq R v {h} {k} {Y} p = subst (λ wv → TM.run ι h (approx k (loopM wv R v)) ≡ Y) eq p

    -- the loop, by its round's evidence: a walk by its list (`walkSound`), any other loop by master's loop at
    -- the budget (`run-approx-iter`): a continuing round spends a unit
    soundIterV : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e a o₁ o n t₁ t₂} (wv : WalkV φ) (eq : walkV φ ≡ wv)
                (r : Run ds f e a n o₁ t₁) (th : Then (Next ds f φ e) o₁ o t₂) {k l}
              → Spends (r-iter r th) k l → UnCut (r-iter r th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
              → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (liter f φ) (er e) (er a))) ≡ (evsOf (t₁ ++ t₂) , outAp o l))
                × GivesHist o h (t₁ ++ t₂) h′
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} wv-no eq r (go-on (done {b = b} {n = n₁})) {k} {l} s₁ u₁ {h} w =
      viaNo eq (Lᶜ ⟦ ds ⟧D f (er e)) (er a) (
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
            
            trans (run-approx-iter ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (Lᶜ ⟦ ds ⟧D f (er e)))
              (trans (cong (λ R → thenIter ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                (cong (λ z → (z , outAp (gives b n₁) l)) (sym (evs-[] t₁))))
            , hist-seq (gives b n₁) t₁ [] hi₁ (trans w₂ (sym (++-identityʳ h₁))))
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} {t₂} wv-no eq r (go-on (again {a = a′} rn)) {k} {l} (suc m , s₁ , s₂) (u₁ , u₂) {h} w =
      viaNo eq (Lᶜ ⟦ ds ⟧D f (er e)) (er a) (
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundₖ rn (subst (λ wv → AgainV wv _ _ rn (suc m) l) eq s₂) u₂ w₂ in
              
              trans (run-approx-iter ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (Lᶜ ⟦ ds ⟧D f (er e)))
                (trans (cong (λ R → thenIter ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (iterRun (Lᶜ ⟦ ds ⟧D f (er e)) (Lᶜ ⟦ ds ⟧D f (er e) (er a′)))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (noEq eq (Lᶜ ⟦ ds ⟧D f (er e)) (er a′) e₂))
                      (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂))))))
              , hist-seq _ t₁ t₂ hi₁ hi₂)
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} wv-no eq r (go-on (again rn)) {k} {l} (zero , s₁ , a₀) (u₁ , u₂) {h} w =
      viaNo eq (Lᶜ ⟦ ds ⟧D f (er e)) (er a) (
      again-zero rn (subst (λ wv → AgainV wv _ _ rn zero l) eq a₀) λ { refl refl → let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundₖ r s₁ u₁ w₁ in
            
            trans (run-approx-iter ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (Lᶜ ⟦ ds ⟧D f (er e)))
              (trans (cong (λ R → thenIter ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                (cong (λ z → (z , Once.Res.returns cut)) (sym (evs-[] t₁))))
            , tt })
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} wv-no eq r (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      viaNo eq (Lᶜ ⟦ ds ⟧D f (er e)) (er a) (
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundₖ r s₁ u₁ w₁ in
            
            trans (run-approx-iter ι h k (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (Lᶜ ⟦ ds ⟧D f (er e)))
              (trans (cong (λ R → thenIter ι h (proj₁ R) (proj₂ R) (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
                (trans (iter-stop h y (evsOf t₁) (Lᶜ ⟦ ds ⟧D f (er e)))
                  (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁)))))
            , tt)

    -- ★ (AccLoop, decision (a)) a walk: its meaning is its round, then the walk on the node's tail (`Meaning.walkIterL`:
    -- no silent step between rounds), so master's bind at the budget (`run-approx-bind`); the round's next
    -- state's list is the tail (`Spends.TailL`), so the rest is the loop's meaning there
    -- ★ (AccLoop, decision (a)) a walk: its meaning is its round, then by the round's result the walk on the
    -- node's tail (`unfoldL`; no silent step between rounds), so master's bind at the budget; the next state's
    -- list is the tail (`Spends.TailL`), so the rest is the loop's meaning there (`againL`)
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} (wv-L βn βs) _ r (go-on (done {b = b} {n = n₁})) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
        trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldL βn βs a (Lᶜ ⟦ ds ⟧D f (er e)))) (trans (seqRet (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KL a (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
          (cong (λ z → (z , outAp (gives b n₁) l)) (trans (++-identityʳ (evsOf t₁)) (sym (evs-[] t₁)))))
        , hist-seq (gives b n₁) t₁ [] hi₁ (trans w₂ (sym (++-identityʳ h₁)))
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} (wv-L βn βs) _ r (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , _) = soundₖ r s₁ u₁ w₁ in
        trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldL βn βs a (Lᶜ ⟦ ds ⟧D f (er e)))) (trans (seqStop (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KL a (Lᶜ ⟦ ds ⟧D f (er e))) y e₁) (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁))))
        , tt
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} {t₂} (wv-L βn βs) _ r (go-on (again {a = a′} rn)) {k} {l} (m , s₁ , tf , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
        let (e₂ , hi₂) = soundₖ rn s₂ u₂ w₂ in
         trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldL βn βs a (Lᶜ ⟦ ds ⟧D f (er e))))
           (trans (seqAgain (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KL a (Lᶜ ⟦ ds ⟧D f (er e))) e₁
                    (trans (cong (λ z → TM.run ι z (approx m (KL a (Lᶜ ⟦ ds ⟧D f (er e)) (er a′)))) (sym hi₁))
                      (trans (cong (λ m₀ → TM.run ι h₁ (approx m m₀)) (againL βn βs a a′ tf)) e₂)))
             (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂))))
         , hist-seq _ t₁ t₂ hi₁ hi₂
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} (wv-N βn βs) _ r (go-on (done {b = b} {n = n₁})) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
        trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldN βn βs a (Lᶜ ⟦ ds ⟧D f (er e)))) (trans (seqRet (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KN a (Lᶜ ⟦ ds ⟧D f (er e))) e₁)
          (cong (λ z → (z , outAp (gives b n₁) l)) (trans (++-identityʳ (evsOf t₁)) (sym (evs-[] t₁)))))
        , hist-seq (gives b n₁) t₁ [] hi₁ (trans w₂ (sym (++-identityʳ h₁)))
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} (wv-N βn βs) _ r (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , _) = soundₖ r s₁ u₁ w₁ in
        trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldN βn βs a (Lᶜ ⟦ ds ⟧D f (er e)))) (trans (seqStop (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KN a (Lᶜ ⟦ ds ⟧D f (er e))) y e₁) (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁))))
        , tt
    soundIterV {ds = ds} {f = f} {e = e} {a = a} {t₁ = t₁} {t₂} (wv-N βn βs) _ r (go-on (again {a = a′} rn)) {k} {l} (m , s₁ , tf , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
       let (e₁ , hi₁) = soundₖ r s₁ u₁ w₁ in
        let (e₂ , hi₂) = soundₖ rn s₂ u₂ w₂ in
         trans (cong (λ m₀ → TM.run ι h (approx k m₀)) (unfoldN βn βs a (Lᶜ ⟦ ds ⟧D f (er e))))
           (trans (seqAgain (Lᶜ ⟦ ds ⟧D f (er e) (er a)) (KN a (Lᶜ ⟦ ds ⟧D f (er e))) e₁
                    (trans (cong (λ z → TM.run ι z (approx m (KN a (Lᶜ ⟦ ds ⟧D f (er e)) (er a′)))) (sym hi₁))
                      (trans (cong (λ m₀ → TM.run ι h₁ (approx m m₀)) (againN βn βs a a′ tf)) e₂)))
             (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂))))
         , hist-seq _ t₁ t₂ hi₁ hi₂

    -- a continuing round with no budget left: the continuation is the cut
    again-zero : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e a o n t l} {P : Set}
                 {a₀ : MV A} (rn : Run ds (liter f φ) e a n o t) → AgainV wv-no a₀ a rn zero l
               → (o ≡ stop exhausted → t ≡ [] → P) → P
    again-zero r-exh refl k = k refl refl
    again-zero (r-iter _ _) () k
    again-zero (r-cut _ _)  () k
    again-zero (r-tmp _ _ _) () k

    -- the fold: its positions folded (`soundMₖ`), then the algebra
    soundCata : ∀ {Γ} {ds : Defs Γ} {E F A} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {w i v o₁ o n t₁ t₂} {at}
                (rm : RunMap ds F alg e F v n o₁ t₁) (th : Then (Run ds alg e) o₁ o t₂) {k l}
              → Spends (r-cata {i = i} {at = at} w rm th) k l → UnCut (r-cata {i = i} {at = at} w rm th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
              → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (lcata F {at = at} owns alg) (er e) (er (mmu i v)))) ≡ (evsOf (t₁ ++ t₂) , outAp o l))
                × GivesHist o h (t₁ ++ t₂) h′
    soundCata {ds = ds} {F = F} {A} {alg} {e} {v = v} {t₁ = t₁} {t₂} rm (go-on {u = u} ra) {k} {l} (_ , m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMₖ rm s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundₖ ra s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (travC ⟦ ds ⟧D F F alg′ (coh F (μt F) (er v))) alg′)
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) alg′) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (alg′ (coh F A (er u)))))) (sym hi₁))
                    (trans (cong (λ z → appE (evsOf t₁) (TM.run ι h₁ (approx m (Lᶜ ⟦ ds ⟧D alg (er e) z)))) (coh⁻¹∘coh F A (er u)))
                      (trans (cong (appE (evsOf t₁)) e₂)
                        (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂)))))))
              , hist-cong _ refl (hist-seq _ t₁ t₂ hi₁ hi₂)
      where
        alg′ = λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)
    soundCata {ds = ds} {F = F} {A} {alg} {e} {v = v} {t₁ = t₁} rm (stopped {y = y}) {k} {l} (_ , s₁) u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundMₖ rm s₁ u₁ w₁ in
            
            trans (run-approx-bind ι h k (travC ⟦ ds ⟧D F F alg′ (coh F (μt F) (er v))) alg′)
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) alg′) e₁)
                (trans (then-stop h y (evsOf t₁) alg′)
                  (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁)))))
            , tt
      where
        alg′ = λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)

    soundMₖ : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
              (rm : RunMap ds F alg e G x n o t) {k l} → SpendsM rm k l → UnCutM rm → ∀ {h h′} → WTr Wι h t h′
            → (TM.run ι h (approx k (travC ⟦ ds ⟧D F G (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh G (μt F) (er x))))
                ≡ (evsOf t , outApM G o l))
              × GivesHist o h t h′
    soundMₖ (m-id {o = o} {t = t} r) {k} {l} sp u w = let (e₁ , hi) = soundₖ r sp u w in
         trans e₁ (cong (evsOf t ,_) (outApM-Idf o l)) , hi
    soundMₖ (m-one {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMₖ (m-b {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMₖ (m-μ {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minl x} {t = t} (m-inl (fm-gives {u = y} r)) {k} {l} sp u {h} w =
      let (e₁ , hi) = soundMₖ r sp u w in
           trans (run-fmap h k (travC ⟦ ds ⟧D F G (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh G (μt F) (er x))) inj₁)
                          (cong (mapAp inj₁) e₁) , hi
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minl x} {t = t} (m-inl (fm-stop {y = y′} r)) {k} {l} sp u {h} w =
      let (e₁ , _) = soundMₖ r sp u w in
           trans (run-fmap h k (travC ⟦ ds ⟧D F G (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh G (μt F) (er x))) inj₁)
                         (trans (cong (mapAp inj₁) e₁) (map-stop inj₁ (evsOf t) y′)) , tt
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minr x} {t = t} (m-inr (fm-gives {u = y} r)) {k} {l} sp u {h} w =
      let (e₁ , hi) = soundMₖ r sp u w in
           trans (run-fmap h k (travC ⟦ ds ⟧D F H (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh H (μt F) (er x))) inj₂)
                          (cong (mapAp inj₂) e₁) , hi
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minr x} {t = t} (m-inr (fm-stop {y = y′} r)) {k} {l} sp u {h} w =
      let (e₁ , _) = soundMₖ r sp u w in
           trans (run-fmap h k (travC ⟦ ds ⟧D F H (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh H (μt F) (er x))) inj₂)
                         (trans (cong (mapAp inj₂) e₁) (map-stop inj₂ (evsOf t) y′)) , tt
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} {t = _} (m-pair {t₁ = t₁} {t₂} r (go-on {u = y} (fm-gives {u = y′} {n = n₂} r′))) {k} {l}
            (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMₖ r s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundMₖ r′ s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (travC ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (coh G A (er y) ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))) (coh G A (er y) ,_))
                                                          (cong (mapAp (coh G A (er y) ,_)) e₂)))
                      (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂))))))
              , hist-seq (gives (mpair y y′) n₂) t₁ t₂ hi₁ hi₂
      where
        alg′ = λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} (m-pair {t₁ = t₁} {t₂} r (go-on {u = y} (fm-stop {y = y′} r′))) {k} {l}
            (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMₖ r s₁ u₁ w₁ in
             let (e₂ , _) = soundMₖ r′ s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (travC ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (coh G A (er y) ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))) (coh G A (er y) ,_))
                                                          (trans (cong (mapAp (coh G A (er y) ,_)) e₂) (map-stop (coh G A (er y) ,_) (evsOf t₂) y′))))
                      (cong (λ z → (z , stopAp y′)) (sym (evsOf-++ t₁ t₂))))))
              , tt
      where
        alg′ = λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)
    soundMₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} (m-pair {t₁ = t₁} r (stopped {y = y′})) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundMₖ r s₁ u₁ w₁ in
            
            trans (run-approx-bind ι h k (travC ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                (trans (then-stop h y′ (evsOf t₁) (λ u′ → fmap∞ (u′ ,_) (travC ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                  (cong (λ z → (z , stopAp y′)) (sym (evs-[] t₁)))))
            , tt
      where
        alg′ = λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)

    -- ★ D520: the lent fold: its layer walked (`soundMBₖ`), then the algebra on `e` and the layer
    soundBCata : ∀ {Γ} {ds : Defs Γ} {E F A p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {i v o₁ o n t₁ t₂} {at}
                 (rm : RunMapB ds F p alg e F v n o₁ t₁) (th : Then (Run ds alg (mpair v e)) o₁ o t₂) {k l}
               → Spends (r-bcata {i = i} {at = at} rm th) k l → UnCut (r-bcata {i = i} {at = at} rm th) → ∀ {h h′} → WTr Wι h (t₁ ++ t₂) h′
               → (TM.run ι h (approx k (Lᶜ ⟦ ds ⟧D (lcata F {at = at} (borrows p) alg) (er (mmu i v) , er e) tt)) ≡ (evsOf (t₁ ++ t₂) , outAp o l))
                 × GivesHist o h (t₁ ++ t₂) h′
    soundBCata {ds = ds} {F = F} {A} {alg = alg} {e} {v = v} {t₁ = t₁} {t₂} rm (go-on {u = u} ra) {k} {l} (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMBₖ rm s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundₖ ra s₂ u₂ w₂ in
              trans (run-approx-bind ι h k (travS ⟦ ds ⟧D F F alg′ (coh F (μt F) (er v))) (alg′ (coh F (μt F) (er v))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (alg′ (coh F (μt F) (er v)))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (alg′ (coh F (μt F) (er v)) (coh (shapeF F) A (er u)))))) (sym hi₁))
                    (trans (cong₂ (λ z z′ → appE (evsOf t₁) (TM.run ι h₁ (approx m (Lᶜ ⟦ ds ⟧D alg (z′ , er e) z))))
                                  (coh⁻¹∘coh (shapeF F) A (er u)) (coh⁻¹∘coh F (μt F) (er v)))
                      (trans (cong (appE (evsOf t₁)) e₂)
                        (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂)))))))
              , hist-cong _ refl (hist-seq _ t₁ t₂ hi₁ hi₂)
      where
        alg′ = λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)
    soundBCata {ds = ds} {F = F} {A} {alg = alg} {e} {v = v} {t₁ = t₁} rm (stopped {y = y}) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundMBₖ rm s₁ u₁ w₁ in
            trans (run-approx-bind ι h k (travS ⟦ ds ⟧D F F alg′ (coh F (μt F) (er v))) (alg′ (coh F (μt F) (er v))))
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (alg′ (coh F (μt F) (er v)))) e₁)
                (trans (then-stop h y (evsOf t₁) (alg′ (coh F (μt F) (er v))))
                  (cong (λ z → (z , stopAp y)) (sym (evs-[] t₁)))))
            , tt
      where
        alg′ = λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)

    soundMBₖ : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
              (rm : RunMapB ds F p alg e G x n o t) {k l} → SpendsMB rm k l → UnCutMB rm → ∀ {h h′} → WTr Wι h t h′
            → (TM.run ι h (approx k (travS ⟦ ds ⟧D F G (λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)) (coh G (μt F) (er x))))
                ≡ (evsOf t , outApM (shapeF G) o l))
              × GivesHist o h t h′
    soundMBₖ (b-id {o = o} {t = t} r) {k} {l} sp u w = let (e₁ , hi) = soundₖ r sp u w in
         trans e₁ (cong (evsOf t ,_) (outApM-Idf o l)) , hi
    soundMBₖ (b-one {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMBₖ (b-b {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMBₖ (b-μ {x = x}) refl u {h} refl = refl , sym (++-identityʳ h)
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minl x} {t = t} (b-inl (fm-gives {u = y} r)) {k} {l} sp u {h} w =
      let (e₁ , hi) = soundMBₖ r sp u w in
           trans (run-fmap h k (travS ⟦ ds ⟧D F G (λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)) (coh G (μt F) (er x))) inj₁)
                          (cong (mapAp inj₁) e₁) , hi
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minl x} {t = t} (b-inl (fm-stop {y = y′} r)) {k} {l} sp u {h} w =
      let (e₁ , _) = soundMBₖ r sp u w in
           trans (run-fmap h k (travS ⟦ ds ⟧D F G (λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)) (coh G (μt F) (er x))) inj₁)
                         (trans (cong (mapAp inj₁) e₁) (map-stop inj₁ (evsOf t) y′)) , tt
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minr x} {t = t} (b-inr (fm-gives {u = y} r)) {k} {l} sp u {h} w =
      let (e₁ , hi) = soundMBₖ r sp u w in
           trans (run-fmap h k (travS ⟦ ds ⟧D F H (λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)) (coh H (μt F) (er x))) inj₂)
                          (cong (mapAp inj₂) e₁) , hi
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊕f H} {x = minr x} {t = t} (b-inr (fm-stop {y = y′} r)) {k} {l} sp u {h} w =
      let (e₁ , _) = soundMBₖ r sp u w in
           trans (run-fmap h k (travS ⟦ ds ⟧D F H (λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)) (coh H (μt F) (er x))) inj₂)
                         (trans (cong (mapAp inj₂) e₁) (map-stop inj₂ (evsOf t) y′)) , tt
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} {t = _} (b-pair {t₁ = t₁} {t₂} r (go-on {u = y} (fm-gives {u = y′} {n = n₂} r′))) {k} {l}
            (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMBₖ r s₁ u₁ w₁ in
             let (e₂ , hi₂) = soundMBₖ r′ s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (travS ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (coh (shapeF G) A (er y) ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))) (coh (shapeF G) A (er y) ,_))
                                                          (cong (mapAp (coh (shapeF G) A (er y) ,_)) e₂)))
                      (cong (λ z → (z , _)) (sym (evsOf-++ t₁ t₂))))))
              , hist-seq (gives (mpair y y′) n₂) t₁ t₂ hi₁ hi₂
      where
        alg′ = λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} (b-pair {t₁ = t₁} {t₂} r (go-on {u = y} (fm-stop {y = y′} r′))) {k} {l}
            (m , s₁ , s₂) (u₁ , u₂) {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , hi₁) = soundMBₖ r s₁ u₁ w₁ in
             let (e₂ , _) = soundMBₖ r′ s₂ u₂ w₂ in
              
              trans (run-approx-bind ι h k (travS ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                  (trans (cong (λ z → appE (evsOf t₁) (TM.run ι z (approx m (fmap∞ (coh (shapeF G) A (er y) ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))))) (sym hi₁))
                    (trans (cong (appE (evsOf t₁)) (trans (run-fmap h₁ m (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))) (coh (shapeF G) A (er y) ,_))
                                                          (trans (cong (mapAp (coh (shapeF G) A (er y) ,_)) e₂) (map-stop (coh (shapeF G) A (er y) ,_) (evsOf t₂) y′))))
                      (cong (λ z → (z , stopAp y′)) (sym (evsOf-++ t₁ t₂))))))
              , tt
      where
        alg′ = λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)
    soundMBₖ {ds = ds} {A = A} {F = F} {alg = alg} {e = e} {G = G ⊗f H} {x = mpair x x′} (b-pair {t₁ = t₁} r (stopped {y = y′})) {k} {l} s₁ u₁ {h} w =
      let (h₁ , w₁ , w₂) = wtr-split t₁ w in
           let (e₁ , _) = soundMBₖ r s₁ u₁ w₁ in
            
            trans (run-approx-bind ι h k (travS ⟦ ds ⟧D F G alg′ (coh G (μt F) (er x))) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
              (trans (cong (λ R → thenAp ι h (proj₁ R) (proj₂ R) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′))))) e₁)
                (trans (then-stop h y′ (evsOf t₁) (λ u′ → fmap∞ (u′ ,_) (travS ⟦ ds ⟧D F H alg′ (coh H (μt F) (er x′)))))
                  (cong (λ z → (z , stopAp y′)) (sym (evs-[] t₁)))))
            , tt
      where
        alg′ = λ w′ z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w′ , er e) (coh⁻¹ (shapeF F) A z)
