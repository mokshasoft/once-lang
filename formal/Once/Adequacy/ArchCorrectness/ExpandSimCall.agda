-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.ExpandSimCall — the arch's theorem for the
-- allocator as a call (D482, plan 0.146 §5 item 8 c).
--
-- The call mode is the expansion of the OUTLINED image (`AllocExpand.outline`):
-- its allocations and frees called in place, their primitive routines after the
-- start, jumped over. The outlined image is emitted (`OutlineEmitted`), its run
-- never faults and shows what the image's shows (`AllocOutline.Out.Run`), so the
-- expansion's theorem (`ExpandSim`) applies to it unchanged: the arch runs the
-- call mode's code, room-checked, with the program's trace.
------------------------------------------------------------------------

import Once.CCC.Machine.FrameFree
open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)

module Once.Adequacy.ArchCorrectness.ExpandSimCall (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Bool.Base using (false; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.String.Base using (String)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (LabelId; module LabelId; e-fn)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.Denotation.Program using (IRProgram)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)

open ArchSim A
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (Sound; _∷_; [])
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
  using (Emitted; module Emitted; RunAt; mkRunAt; module RunAt; reach-start; reach-step; run-sound)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
  using (run-step-pc-pos; start-at-zero; run-link-at-thunk)
open import Once.CCC.Machine.Footprint using (HeapOpView; heapOpView; ho-alloc; ho-free; ho-chain; ho-none)
open import Once.CCC.Codegen.AllocOutline {FS} using (module Out; NotR; JumpsTo; RouI; ri-a; ri-f; rou; site-same)
open import Once.Adequacy.ArchCorrectness.OutlineEmitted o FS slot-size word-eq using (emitted)
import Once.Adequacy.ArchCorrectness.ExpandSim
open import Once.CCC.Codegen.LabelSeg using (once-label-of)

module _ (C : Classes) (small : 3 + count C ≤ rec-size)
         (in-range : ∀ k → cls C k < count C) (fits : ∀ k → k ≤ bsz C k)
         (q : IRProgram) (b rsv : ℕ) (T : AbstractTrace) (env : String → Maybe (Backend.Payload B))
         (ks : List ℕ) (Sz : ℕ → Set)
         (uniform  : ∀ k k′ → Sz k → Sz k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′)
         where
  open Out ks b rsv T

  module _ -- the image's
           (em     : Emitted P) (snd : Sound P start)
           (ks-pos : ∀ k → k ∈ ks → 1 ≤ k)
           (ks-sz  : ∀ k → k ∈ ks → Sz k)
           (sz     : ∀ q′ k → (Σ AbstractReg λ ar → fetch T q′ ≡ just (instr-alloc-heap ar k)) ⊎ (fetch T q′ ≡ just (instr-free-heap k)) → k ∈ ks)
           (szc    : ∀ q′ k {cf cl} → fetch T q′ ≡ just (instr-free-chain k cf cl) → k ∈ ks)
           -- (D833 option a) a push function's bump, inline: its size's class
           (szb    : ∀ q′ r k → fetch T q′ ≡ just (instr-list (l-bumpt r k)) → k ∈ ks)
           (nj     : ∀ q′ i m → fetch T q′ ≡ just i → JumpsTo i m → ¬ skip-label ≡ m)
           (nc     : ∀ q′ i f → fetch T q′ ≡ just i → FnCall i f → NotR (e-fn f))
           -- (plan 0.159) by call, an allocation writes Output, the routine's (Emit's `alloc-any` false)
           (out    : ∀ q′ r k → fetch T q′ ≡ just (instr-alloc-heap r k) → r ≡ Output)
           (nl     : ∀ q′ i m → fetch T q′ ≡ just i → once-label-of i ≡ just m → ¬ skip-label ≡ m)
           (img    : ∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → ImgL m)
           (jmp-lbl : ∀ n m → fetch P n ≡ just (instr-ctrl (c-jmp m)) → ImgL m)
           (br-lbl : ∀ n m → fetch P n ≡ just (instr-ctrl (c-branch-tag-zero m)) → ImgL m)
           (brr-lbl  : ∀ n r z m → fetch P n ≡ just (instr-ctrl (c-branch-reg r z m)) → ImgL m)
           (no-lrec : ∀ n k r → fetch P n ≡ just (instr-load (s-word (p-rec k)) r) → ⊥)
           (no-srec : ∀ n k r → fetch P n ≡ just (instr-store r (p-rec k)) → ⊥)
           (no-list : ∀ n l → fetch P n ≡ just (instr-list l) → Once.CCC.Machine.FrameFree.RoomL l)
           where
    private
      just-inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
      just-inj refl = refl

      skip-img : ImgL skip-label
      skip-img ()

      -- the image's run: reached, past its start
      Good : FlatState → Set
      Good fs = RunAt P fs × (fpc fs ≡ 0 → ⊥)

      g-step : ∀ {fs i} → Good fs → LocState.halted (floc fs) ≡ false → fetch P (fpc fs) ≡ just i → Good (flat-exec-instr i P fs)
      g-step {fs} {i} (r , _) h f = mkRunAt (RunAt.run-em r) (reach-step i fs (RunAt.run-reach r) f h) , run-step-pc-pos P fs i r f

      g-ns : ∀ {fs} → Good fs → ¬ fetch P (fpc fs) ≡ just (instr-ctrl (c-start b rsv))
      g-ns {fs} (r , ns) f = ns (start-at-zero P (fpc fs) b _ (RunAt.run-em r) f)

      g-link : ∀ {fs i} → Good fs → fetch P (fpc fs) ≡ just i → (∀ e bb → ¬ i ≡ instr-ctrl (c-entry e bb)) → flink fs ≡ nothing
      g-link {fs} {i} (r , _) f ne = lk (flink fs) refl
        where lk : ∀ m → flink fs ≡ m → flink fs ≡ nothing
              lk nothing  e = e
              lk (just x) e = let (ℓ , bb , f′) = run-link-at-thunk P fs r e in ⊥-elim (ne ℓ bb (just-inj (trans (sym f) f′)))

      g-nf : ∀ {fs i} → Good fs → LocState.halted (floc fs) ≡ false → fetch P (fpc fs) ≡ just i
           → LocState.faulted (floc (flat-exec-instr i P fs)) ≡ false
      g-nf (r , _) h f = run-sound r ((h , f) ∷ [])

      module R = Run Good g-step g-ns g-link g-nf sz nj nc out

      r₀ : RunAt P start
      r₀ = mkRunAt em (reach-start start entry-like refl snd)

      G₁ : Good (flat-exec-instr (instr-ctrl (c-start b rsv)) P start)
      G₁ = mkRunAt em (reach-step (instr-ctrl (c-start b rsv)) start (RunAt.run-reach r₀) refl refl) , (λ ())

      -- the outlined image: emitted, its run sound
      em′ : Emitted P′
      em′ = emitted ks b rsv T em ks-pos sz nc nl

      snd′ : Sound P′ start
      snd′ = R.sound-start start refl refl refl refl G₁ (run-sound r₀ ((refl , refl) ∷ []))

      -- its instructions, by where
      lab′ : ∀ (pred : LabelId → Set) → pred skip-label
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → pred m)
           → ∀ n m → fetch P′ n ≡ just (instr-ctrl (c-label m)) → pred m
      lab′ pred ps pP n m f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-ctrl (c-label m)) → pred m
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = ⊥-elim (no (rou ks j _ r))
                where no : RouI ks (instr-ctrl (c-label m)) → ⊥
                      no ()
              go (w-lab _ refl) = ps
              go (w-own q′ i′ _ ft ei) = pP (suc q′) m (trans ft (cong just (site-same ei (λ f ()))))

      jmp′ : ∀ (pred : LabelId → Set) → pred skip-label
           → (∀ n m → fetch P n ≡ just (instr-ctrl (c-jmp m)) → pred m)
           → ∀ n m → fetch P′ n ≡ just (instr-ctrl (c-jmp m)) → pred m
      jmp′ pred ps pP n m f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-ctrl (c-jmp m)) → pred m
              go (w-start _ ())
              go (w-jmp _ refl) = ps
              go (w-rou j _ r) = ⊥-elim (no (rou ks j _ r))
                where no : RouI ks (instr-ctrl (c-jmp m)) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = pP (suc q′) m (trans ft (cong just (site-same ei (λ f ()))))

      br′ : ∀ n m → fetch P′ n ≡ just (instr-ctrl (c-branch-tag-zero m)) → ImgL m
      br′ n m f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-ctrl (c-branch-tag-zero m)) → ImgL m
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = ⊥-elim (no (rou ks j _ r))
                where no : RouI ks (instr-ctrl (c-branch-tag-zero m)) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = br-lbl (suc q′) m (trans ft (cong just (site-same ei (λ f ()))))

      brr′ : ∀ n r z m → fetch P′ n ≡ just (instr-ctrl (c-branch-reg r z m)) → ImgL m
      brr′ n r z m f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-ctrl (c-branch-reg r z m)) → ImgL m
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ rf) = ⊥-elim (no (rou ks j _ rf))
                where no : RouI ks (instr-ctrl (c-branch-reg r z m)) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = brr-lbl (suc q′) r z m (trans ft (cong just (site-same ei (λ f ()))))

      no-lrec′ : ∀ n k r → fetch P′ n ≡ just (instr-load (s-word (p-rec k)) r) → ⊥
      no-lrec′ n k r f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-load (s-word (p-rec k)) r) → ⊥
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ rf) = no (rou ks j _ rf)
                where no : RouI ks (instr-load (s-word (p-rec k)) r) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = no-lrec (suc q′) k r (trans ft (cong just (site-same ei (λ f ()))))

      no-srec′ : ∀ n k r → fetch P′ n ≡ just (instr-store r (p-rec k)) → ⊥
      no-srec′ n k r f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-store r (p-rec k)) → ⊥
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ rf) = no (rou ks j _ rf)
                where no : RouI ks (instr-store r (p-rec k)) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = no-srec (suc q′) k r (trans ft (cong just (site-same ei (λ f ()))))

      no-list′ : ∀ n l → fetch P′ n ≡ just (instr-list l) → Once.CCC.Machine.FrameFree.RoomL l
      no-list′ n l f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-list l) → Once.CCC.Machine.FrameFree.RoomL l
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ rf) = ⊥-elim (no (rou ks j _ rf))
                where no : RouI ks (instr-list l) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = no-list (suc q′) l (trans ft (cong just (site-same ei (λ f ()))))

      -- a called site is no allocation and no free (those are calls)
      no-alloc : ∀ ar k x → ¬ instr-alloc-heap ar k ≡ site-call x
      no-alloc ar k x e = nope (heapOpView x) e
        where nope : ∀ {y} → HeapOpView y → ¬ instr-alloc-heap ar k ≡ site-call y
              nope (ho-alloc r′ k′) ()
              nope (ho-free k′)  ()
              nope (ho-chain k′ _ _) ()
              nope {y} (ho-none h) e′ = clash (subst (λ z → site-call z ≡ z) (sym (trans e′ (site-none h))) (site-none h))
                where clash : ¬ site-call (instr-alloc-heap ar k) ≡ instr-alloc-heap ar k
                      clash ()

      no-free : ∀ k x → ¬ instr-free-heap k ≡ site-call x
      no-free k x e = nope (heapOpView x) e
        where nope : ∀ {y} → HeapOpView y → ¬ instr-free-heap k ≡ site-call y
              nope (ho-alloc r′ k′) ()
              nope (ho-free k′)  ()
              nope (ho-chain k′ _ _) ()
              nope {y} (ho-none h) e′ = clash (subst (λ z → site-call z ≡ z) (sym (trans e′ (site-none h))) (site-none h))
                where clash : ¬ site-call (instr-free-heap k) ≡ instr-free-heap k
                      clash ()

      -- its allocations and frees: the routines', at the sizes of `ks`
      sz-alloc′ : ∀ n t ar k → fetch P′ n ≡ just (allocI t ar k) → Sz k
      sz-alloc′ n true ar k f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-list (l-bumpt ar k)) → Sz k
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = ⊥-elim (no (rou ks j _ r))
                where no : RouI ks (instr-list (l-bumpt ar k)) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = ks-sz k (szb q′ ar k (trans ft (cong just (site-same ei (λ f ())))))
      sz-alloc′ n false ar k f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-alloc-heap ar k) → Sz k
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = of (rou ks j _ r)
                where of : RouI ks (instr-alloc-heap ar k) → Sz k
                      of (ri-a .k m) = ks-sz k m
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = ⊥-elim (no-alloc ar k i′ ei)

      sz-free′ : ∀ n k → fetch P′ n ≡ just (instr-free-heap k) → Sz k
      sz-free′ n k f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-free-heap k) → Sz k
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = of (rou ks j _ r)
                where of : RouI ks (instr-free-heap k) → Sz k
                      of (ri-f .k m) = ks-sz k m
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = ⊥-elim (no-free k i′ ei)

      -- its chain frees: the program's own, at the sizes of `ks` (D640)
      sz-chain′ : ∀ n k {cf cl} → fetch P′ n ≡ just (instr-free-chain k cf cl) → Sz k
      sz-chain′ n k {cf} {cl} f = go (where-P′ n _ f)
        where go : WhereP′ n (instr-free-chain k cf cl) → Sz k
              go (w-start _ ())
              go (w-jmp _ ())
              go (w-rou j _ r) = ⊥-elim (no (rou ks j _ r))
                where no : RouI ks (instr-free-chain k cf cl) → ⊥
                      no ()
              go (w-lab _ ())
              go (w-own q′ i′ _ ft ei) = ks-sz k (szc q′ k (trans ft (cong just (site-same ei (λ f ())))))

    private
      module ES = Once.Adequacy.ArchCorrectness.ExpandSim o A

    -- ★★ THE ARCH RUNS THE CALL MODE, room-checked, with the program's trace: the
    -- outlined image's expansion, by the expansion's own theorem, from the outlined
    -- run that shows what the image's shows
    sim-call : ArithTable (Rooms.room-checks (FrameSemantics.fs-rooms FS) (expand C P′)) env → FlatShows FS P start q
             → Machine.trace (δ env (compile (Rooms.room-checks (FrameSemantics.fs-rooms FS) (expand C P′)))) init ⊑ᵗ⟨ _≡_ ⟩ ⟦ just q ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    sim-call tb fl =
      ES.sim-exp C small in-range fits q b rsv (skip ks ++ map site-call T) env Sz uniform
        sz-alloc′ sz-free′ sz-chain′ (lab′ ImgL skip-img img) (jmp′ ImgL skip-img jmp-lbl) br′ brr′ no-lrec′ no-srec′ no-list′ em′ snd′ tb shows′
      where
        shows′ : FlatShows FS P′ start q
        shows′ k = let (j , kj , N , e , c) = fl k ; (m , ee , ec) = R.start-ev start refl refl refl G₁ N
                   in j , kj , m , trans ee e , λ z → Data.Nat.Properties.≤-trans (c z) ec
