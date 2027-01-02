-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.PushRegion — plan 0.159 arm 2 (tree-general) B, step 3c-C3: THE BUDGET IN A
-- PUSH REGION.
--
-- From the `l-room` of a push function entered from outside to the return that leaves it, the stack may run below the
-- limit `L` (D837): no room check of the main budget holds there. What keeps the words off the heap is the room the
-- `l-room`s asked, spent down by the pushes (`CCC.Codegen.PushZones`: `cred`). The invariant:
--
--   * frontier + slots (credit) ≤ frame base — the credit `cred pc` past a prologue, 0 in one;
--   * THE CHAIN, from the frame in force down: a pushed word's frame (its mark false) sits one slot below the frame it
--     saved; an in-region call's frame (mark true, its return in `z-in`) leaves frontier + slots (cred r) below the
--     frame it returns to; and the base, the frame in force when the region was entered (a call's, from outside), is
--     the main budget's saved rows (`Budget.SavedOK`).
--
-- The steps keep it (`pb-*`); the region is entered by `pb-enter` and left by its base's return (`Budget.bg-ret-from`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _+_; _*_; _∸_; _≤_; NonZero; s≤s; z≤n)
open import Data.Nat.Properties using (n≤0⇒n≡0; ≤-trans; +-identityʳ; +-assoc; +-comm; *-monoˡ-≤; +-monoʳ-≤; +-monoˡ-≤; m≤m+n; m+n≤o⇒m≤o∸n; m∸n+n≡m; m∸n≤m; ≤-refl; ≤-reflexive; m≤n+m)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.PushRegion
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  (heap-base : ℕ)
  where

open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; AllocState; module AllocState; instr-list; l-room; l-bumpt; l-fits; instr-ctrl; c-call-top)
open AllocState using (current-frame; frame-slots; saved-frames; marks)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; by-call; by-push; leave-frame; leave-frame-aux; under; fetch; find-label; find-fn; flat-step-straight; straight-keeps; straight-go)
open FlatState using (falloc; floc; fpc; fret)
open FrameSemantics FS using (Frame; frame-base)
open import Once.CCC.Codegen.PushZones {FS} using (PushCert; module PushCert; module ZoneRules; Zone; BumpI; z-out; z-pro; z-in; inZ; OwedI; clears; ProI; pro-entry; pro-room; pro-lroom; pro-open; proShape?; notPro; CredKeep; CredTo; InI)
open import Once.CCC.Codegen.StackDepth using (Cert; kind; falls-k; jumps-k)
import Once.CCC.Machine.ListOpKeeps
open import Once.CCC.Machine.SMCore using (module AbstractExec; instr-load; instr-store; instr-call-closure; instr-sigop;
  instr-save-closure-reg; instr-alloc-heap; instr-reg-op; instr-free-heap; instr-room; instr-free-chain; readReg; LocState; module LocState)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open Rooms (FrameSemantics.fs-rooms FS) using (tbl)
open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module NoFall)
open NoFall {FS} using (FF; leaves?)
import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (HeapView; slots; module HeapView)
open CFC using (HeapView; slots)
open CFC.HeapView using (hfront; hlim; hstarted)
open import Once.Adequacy.ArchCorrectness.FlatCore.Budget o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
  using (fbase; SavedOK; saved-lower; Budget; module Budget; front-lim′; lim-fbase; oz-out; oz-pro; spend-at; go-frame; bg-str; bg-plain; bg-label)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq using (RunLow)
open import Once.CCC.Codegen.RoomChecks using (room?; r0)
open import Once.CCC.Label using (LabelId)

-- in the region: past a prologue, or in one (a callee's, entered by a top call: the frame in force its call's, the
-- credit at its entry the frame to come, `ProI`'s `cred`)
data InR {prog : AbstractTrace} (C : PushCert prog) (p : ℕ) (ms : List Bool) : Set where
  ir-in  : PushCert.zone C p ≡ z-in  → InR C p ms
  ir-pro : PushCert.zone C p ≡ z-pro → by-call ms ≡ true → InR C p ms

------------------------------------------------------------------------
-- THE CHAIN, from the frame in force (its base `b`, the marks from its own) down; `q` whether a cell may be bumped
-- before the function in force is left (`PushZones.BumpI`)
------------------------------------------------------------------------
data Chain (hv : HeapView) {prog : AbstractTrace} (C : PushCert prog) : Bool → ℕ → List Bool → List ℕ → List (Frame × ℕ) → Set where
  -- the frame in force when the region was entered: a call's, the main budget's rows below
  ch-base : ∀ {q b ms rs frs} → by-call ms ≡ true → SavedOK hv prog (PushCert.zone C) rs frs → Chain hv C q b ms rs frs
  -- a pushed word: its frame one slot below the frame it saved
  ch-push : ∀ {q b ms rs f x frs} → by-call ms ≡ false → frame-base f ≡ b + slots 1
          → Chain hv C q (frame-base f) (under ms) rs frs → Chain hv C q b ms rs ((f , x) ∷ frs)
  -- an in-region call: its return past the call, the credit there left above the frontier
  ch-call : ∀ {q b ms r rs f x frs} → by-call ms ≡ true → PushCert.zone C r ≡ z-in
          → hfront hv + slots (PushCert.cred C r) ≤ frame-base f
          -- (D834 option a) for a bump under the stack pointer: the caller's frame above this one, and no credit at
          -- the return of a callee that bumps, its caller one that bumps too (`PushZones.BumpI`'s top call)
          → b ≤ frame-base f → (q ≡ true → PushCert.cred C r ≡ 0 × PushCert.bmp C r ≡ true)
          → Chain hv C (PushCert.bmp C r) (frame-base f) (under ms) rs frs → Chain hv C q b ms (r ∷ rs) ((f , x) ∷ frs)

-- (the chain at a view of the same frontier and limit: a descended stack mark)
chain-view : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q b ms rs frs}
           → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → Chain hv C q b ms rs frs → Chain hv′ C q b ms rs frs
chain-view {hv} {hv′} {C = C} {rs = rs} {frs = frs} e l (ch-base bc sv) =
  ch-base bc (saved-lower {hv} {hv′} rs frs (≤-reflexive l) sv)
chain-view e l (ch-push bc fb ch) = ch-push bc fb (chain-view e l ch)
chain-view {hv} {hv′} {C = C} e l (ch-call {r = r} {f = f} bc z cr bf c0 ch) =
  ch-call bc z (subst (λ h → h + slots (PushCert.cred C r) ≤ frame-base f) (sym e) cr) bf c0 (chain-view e l ch)

-- (…further on in the function: what may still be bumped there could be before)
chain-on : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q q′ b ms rs frs}
         → (q′ ≡ true → q ≡ true) → Chain hv C q b ms rs frs → Chain hv C q′ b ms rs frs
chain-on g (ch-base bc sv)          = ch-base bc sv
chain-on g (ch-push bc fb ch)       = ch-push bc fb (chain-on g ch)
chain-on g (ch-call bc z cr bf c0 ch) = ch-call bc z cr bf (λ e → c0 (g e)) ch

-- (…a call's frame extended by its entry's: lower, the frames under it as they were)
chain-lower : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q b b′ ms rs frs}
            → by-call ms ≡ true → b′ ≤ b → Chain hv C q b ms rs frs → Chain hv C q b′ ms rs frs
chain-lower bt le (ch-base bc sv)            = ch-base bc sv
chain-lower bt le (ch-push bc fb ch)         = ⊥-elim (t≢f (trans (sym bt) bc))
  where t≢f : true ≡ false → ⊥
        t≢f ()
chain-lower bt le (ch-call bc z cr bf c0 ch) = ch-call bc z cr (≤-trans le bf) c0 ch

-- (D834 option a) THE CHAIN PAST A BUMP UNDER THE STACK POINTER: the frontier risen, still below the frame in force,
-- the limit as it was; every frame below above it, no credit at the return of an in-region call that bumps
chain-bump : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q b ms rs frs}
           → q ≡ true → hfront hv′ ≤ b → hlim hv′ ≡ hlim hv → Chain hv C q b ms rs frs → Chain hv′ C q b ms rs frs
chain-bump {hv} {hv′} {rs = rs} {frs = frs} ab le l (ch-base bc sv) =
  ch-base bc (saved-lower {hv} {hv′} rs frs (≤-reflexive l) sv)
chain-bump {b = b} ab le l (ch-push bc fb ch) =
  ch-push bc fb (chain-bump ab (≤-trans le (subst (b ≤_) (sym fb) (m≤m+n b (slots 1)))) l ch)
chain-bump {hv′ = hv′} {C = C} ab le l (ch-call {r = r} {f = f} bc z cr bf c0 ch) =
  ch-call bc z
    (subst (λ c → hfront hv′ + slots c ≤ frame-base f) (sym (proj₁ (c0 ab)))
       (subst (_≤ frame-base f) (sym (+-identityʳ (hfront hv′))) (≤-trans le bf)))
    bf c0 (chain-bump (proj₂ (c0 ab)) (≤-trans le bf) l ch)

-- WHAT A POP FINDS: a pushed word (its frame's mark is false), the frame it saved one slot up
pop-view : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q b ms rs frs}
         → Chain hv C q b ms rs frs → by-call ms ≡ false
         → Σ Frame (λ f → Σ ℕ (λ x → Σ (List (Frame × ℕ)) (λ frs′ →
             frs ≡ (f , x) ∷ frs′ × frame-base f ≡ b + slots 1 × Chain hv C q (frame-base f) (under ms) rs frs′)))
pop-view (ch-base bc _)                 nb = ⊥-elim (t≢f (trans (sym bc) nb))
  where t≢f : true ≡ false → ⊥
        t≢f ()
pop-view (ch-push {f = f} {x = x} {frs = frs′} bc fb ch) nb = f , x , frs′ , refl , fb , ch
pop-view (ch-call bc _ _ _ _ _)         nb = ⊥-elim (t≢f (trans (sym bc) nb))
  where t≢f : true ≡ false → ⊥
        t≢f ()

-- WHAT A RETURN FINDS (its frame's mark is true): the region's base (the return leaves it), or an in-region call
data RetView (hv : HeapView) {prog : AbstractTrace} (C : PushCert prog) (ms : List Bool) (rs : List ℕ) (frs : List (Frame × ℕ)) : Set where
  rv-base : SavedOK hv prog (PushCert.zone C) rs frs → RetView hv C ms rs frs
  rv-call : ∀ {r rs′ f x frs′} → rs ≡ r ∷ rs′ → frs ≡ (f , x) ∷ frs′ → PushCert.zone C r ≡ z-in
          → hfront hv + slots (PushCert.cred C r) ≤ frame-base f
          → Chain hv C (PushCert.bmp C r) (frame-base f) (under ms) rs′ frs′ → RetView hv C ms rs frs

ret-view : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {q b ms rs frs}
         → Chain hv C q b ms rs frs → by-call ms ≡ true → RetView hv C ms rs frs
ret-view (ch-base _ sv)       _  = rv-base sv
ret-view (ch-push bc _ _)     bt = ⊥-elim (t≢f (trans (sym bt) bc))
  where t≢f : true ≡ false → ⊥
        t≢f ()
ret-view (ch-call _ z cr _ _ ch)  _  = rv-call refl refl z cr ch

------------------------------------------------------------------------
-- THE INVARIANT
------------------------------------------------------------------------
record PBudget (hv : HeapView) (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkPB
  field
    pb-started : hstarted hv ≡ true
    pb-pc      : PushCert prog
    -- (D834 option a) the frontier below the limit where it is not owed (the view no longer says it: past a bump,
    -- up to its function's l-fits, it may be above it)
    pb-lim     : PushCert.owed pb-pc (fpc fs) ≡ false → hfront hv ≤ hlim hv
    pb-in      : InR pb-pc (fpc fs) (marks (falloc fs))
    pb-credit  : hfront hv + slots (PushCert.cred pb-pc (fpc fs)) ≤ fbase fs
    pb-chain   : Chain hv pb-pc (PushCert.bmp pb-pc (fpc fs)) (fbase fs) (marks (falloc fs)) (fret fs) (saved-frames (falloc fs))
    pb-cert    : Cert (tbl prog) prog
    pb-ff      : FF prog
open PBudget

------------------------------------------------------------------------
-- THE STEPS
------------------------------------------------------------------------
private
  -- (the parts of a sum of units)
  sl-mono : ∀ {a b} → a ≤ b → slots a ≤ slots b
  sl-mono = *-monoˡ-≤ slot-size
  -- `a + slots c + slots 1` is `a + slots (suc c)`
  sl-suc : ∀ a c → a + slots c + slots 1 ≡ a + slots (suc c)
  sl-suc a c = trans (+-assoc a (slots c) (slot-size + 0))
                 (cong (a +_) (trans (+-comm (slots c) (slot-size + 0)) (cong (_+ slots c) (+-identityʳ slot-size))))
    where open import Data.Nat.Properties using (+-identityʳ)
  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

-- moving to a pc: the invariant there, from its parts there
pb-move : ∀ {hv : HeapView} {prog : AbstractTrace} {fs′ : FlatState} {x y : ℕ} {ms rs frs}
        → hstarted hv ≡ true → (C : PushCert prog) → (PushCert.owed C x ≡ false → hfront hv ≤ hlim hv)
        → InR C x ms → hfront hv + slots (PushCert.cred C x) ≤ y
        → Chain hv C (PushCert.bmp C x) y ms rs frs → Cert (tbl prog) prog → FF prog
        → fpc fs′ ≡ x → fbase fs′ ≡ y → marks (falloc fs′) ≡ ms → fret fs′ ≡ rs → saved-frames (falloc fs′) ≡ frs
        → PBudget hv prog fs′
pb-move st C lm ir cr ch ce ff refl refl refl refl refl = mkPB st C lm ir cr ch ce ff

-- (the frontier and the limit as they were: below it still)
lim-mv : ∀ {hv hv′ : HeapView} → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hfront hv ≤ hlim hv → hfront hv′ ≤ hlim hv′
lim-mv hf hl le = subst₂ _≤_ (sym hf) (sym hl) le

-- (…carried by the owed table: where the next pc owes nothing, neither did this one)
lim-ow : ∀ {hv hv′ : HeapView} {a b : Bool} → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv
       → (a ≡ true → b ≡ true) → (a ≡ false → hfront hv ≤ hlim hv) → b ≡ false → hfront hv′ ≤ hlim hv′
lim-ow {hv} {hv′} {a = false} hf hl _  lm _ = lim-mv {hv} {hv′} hf hl (lm refl)
lim-ow {a = true}  hf hl ok _  e = t≢f (trans (sym (ok refl)) e)

-- (in a region: the owed table's rule there)
in-out : ∀ {z : Zone} → z ≡ z-in → z ≡ z-out → ⊥
in-out refl ()
pro-out : ∀ {z : Zone} → z ≡ z-pro → z ≡ z-out → ⊥
pro-out refl ()

ow-in : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} {i : AbstractInstr} → fetch prog p ≡ just i
      → PushCert.zone C p ≡ z-in → OwedI prog (PushCert.zone C) (PushCert.cred C) (PushCert.owed C) p i
ow-in C {p} {i} f z = PushCert.o-rules C p i f (in-out z)

ow-pro : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} {i : AbstractInstr} → fetch prog p ≡ just i
       → PushCert.zone C p ≡ z-pro → OwedI prog (PushCert.zone C) (PushCert.cred C) (PushCert.owed C) p i
ow-pro C {p} {i} f z = PushCert.o-rules C p i f (pro-out z)

-- (…the bump table's)
bu-in : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} {i : AbstractInstr} → fetch prog p ≡ just i
      → PushCert.zone C p ≡ z-in → BumpI prog (PushCert.cred C) (PushCert.bmp C) p i
bu-in C {p} {i} f z = PushCert.b-rules C p i f (in-out z)

bu-pro : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} {i : AbstractInstr} → fetch prog p ≡ just i
       → PushCert.zone C p ≡ z-pro → BumpI prog (PushCert.cred C) (PushCert.bmp C) p i
bu-pro C {p} {i} f z = PushCert.b-rules C p i f (pro-out z)

-- ★ ENTERING THE REGION: the `l-room` of a push function entered from outside (its prologue's frame its call's), its
-- check passed — the credit armed, the chain's base the main budget's rows
pb-enter : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {n : ℕ}
         → Budget hv prog fs → fetch prog (fpc fs) ≡ just (instr-list (l-room n))
         → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
         → hfront hv′ + slots n ≤ fbase fs
         → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
         → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
         → PBudget hv′ prog fs′
pb-enter {hv} {hv′} {prog} {fs} {fs′} {n} bg f hf hl hs chk pc′ fb′ mq rq sq = go (Budget.bg-out bg)
  where
    C = Budget.bg-pc bg
    arm : ∀ {p} → ProI prog (PushCert.zone C) (PushCert.cred C) p (instr-list (l-room n))
        → PushCert.zone C (suc p) ≡ z-in × PushCert.cred C (suc p) ≤ n
    arm (pro-lroom _ z c) = z , c
    go : _ → PBudget hv′ prog fs′
    go (oz-out e)    = ⊥-elim (proj₁ (ZoneRules.z-out-i (PushCert.rules C) (fpc fs) _ f e) n refl)
    go (oz-pro e bc) =
      pb-move (trans hs (Budget.bg-started bg)) C (λ _ → lim-mv {hv} {hv′} hf hl (front-lim′ bg)) (ir-in (proj₁ a))
        ((≤-trans (+-monoʳ-≤ (hfront hv′) (sl-mono (proj₂ a))) chk))
        (ch-base bc (saved-lower {hv} {hv′} (fret fs) (saved-frames (falloc fs)) (≤-reflexive hl) (Budget.saved-le bg)))
        (Budget.bg-cert bg) (Budget.bg-ff bg) pc′ fb′ mq rq sq
      where a = arm (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f e)

-- ★ (the other tree walks W1) …or A WALK'S, opened at its prologue's last zero check (`PushZones.pro-open`): no credit,
-- the frontier below the frame (the main budget's), the chain's base its rows
pb-open : ∀ {hv : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState}
        → (bg : Budget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-room r0)
        → PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ z-in
        → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
        → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
        → PBudget hv prog fs′
pb-open {hv} {prog} {fs} {fs′} bg f zi pc′ fb′ mq rq sq = go (Budget.bg-out bg)
  where
    C = Budget.bg-pc bg
    opened : ProI prog (PushCert.zone C) (PushCert.cred C) (fpc fs) (instr-room r0) → PushCert.cred C (suc (fpc fs)) ≡ 0
    opened (pro-room z _) = ⊥-elim (out≢ (trans (sym z) zi))
      where out≢ : z-pro ≡ z-in → ⊥
            out≢ ()
    opened (pro-open _ c) = c
    go : _ → PBudget hv prog fs′
    go (oz-out e)    = ⊥-elim (out≢ (trans (sym (trans (ZoneRules.z-fall (PushCert.rules C) _ _ f refl (inj₁ e)) e)) zi))
      where out≢ : z-out ≡ z-in → ⊥
            out≢ ()
    go (oz-pro e bc) =
      pb-move (Budget.bg-started bg) C (λ _ → front-lim′ bg) (ir-in zi)
        (subst (λ c → hfront hv + slots c ≤ fbase fs) (sym ((opened (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f e))))
           (subst (_≤ fbase fs) (sym (+-identityʳ (hfront hv))) (≤-trans (front-lim′ bg) (lim-fbase bg))))
        (ch-base bc (Budget.saved-le bg))
        (Budget.bg-cert bg) (Budget.bg-ff bg) pc′ fb′ mq rq sq

-- (W1) a check outside whose next pc is in a region opens it: a zero check
open-r0 : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {k : Once.CCC.Machine.SMCore.Room}
        → (bg : Budget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-room k)
        → PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ z-in → k ≡ r0
open-r0 {prog = prog} {fs} {k} bg f zi = go (Budget.bg-out bg)
  where
    C = Budget.bg-pc bg
    pro : ProI prog (PushCert.zone C) (PushCert.cred C) (fpc fs) (instr-room k) → k ≡ r0
    pro (pro-room _ _) = refl
    pro (pro-open _ _) = refl
    go : _ → k ≡ r0
    go (oz-out e)   = ⊥-elim (out≢ (trans (sym (trans (ZoneRules.z-fall (PushCert.rules C) _ _ f refl (inj₁ e)) e)) zi))
      where out≢ : z-out ≡ z-in → ⊥
            out≢ ()
    go (oz-pro e _) = pro (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f e)

-- PAST A PROLOGUE, FALLING THROUGH what spends no credit: frames kept
pb-on : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
      → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
      → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≤ PushCert.cred (pb-pc pb) (fpc fs)
      → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
      → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
      → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
      → PBudget hv′ prog fs′
pb-on {hv} {hv′} {prog} {fs} {fs′} {i} pb f fl cl zi le hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (ow-in C f zi) fl cl) (pb-lim pb)) (ir-in zn)
    ((subst (λ h → h + slots (PushCert.cred C (suc (fpc fs))) ≤ fbase fs) (sym hf)
          (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) ((pb-credit pb)))))
    (chain-view hf hl (chain-on (proj₁ (bu-in C f zi) fl) (pb-chain pb))) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) i f fl (inj₂ zi)) zi

-- …JUMPING to a label with no more credit
pb-jump : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr} {ℓ : _} {t : ℕ}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → jumps-k (kind i) ℓ → find-label prog ℓ ≡ just t
        → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → PushCert.cred (pb-pc pb) t ≤ PushCert.cred (pb-pc pb) (fpc fs)
        → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
        → fpc fs′ ≡ t → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
        → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
        → PBudget hv′ prog fs′
pb-jump {hv} {hv′} {prog} {fs} {fs′} {i} {ℓ} {t} pb f j fl zi le hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (proj₂ (ow-in C f zi)) ℓ t j fl) (pb-lim pb)) (ir-in zt)
    ((subst (λ h → h + slots (PushCert.cred C t) ≤ fbase fs) (sym hf)
          (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) ((pb-credit pb)))))
    (chain-view hf hl (chain-on (proj₁ (proj₂ (bu-in C f zi)) ℓ t j fl) (pb-chain pb))) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    zt : PushCert.zone C t ≡ z-in
    zt = trans (ZoneRules.z-jump (PushCert.rules C) (fpc fs) i ℓ t f j fl) zi

-- A WORD PUSHED: one slot of credit spent, the frame it saved one slot up
pb-keep : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
        → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → suc (PushCert.cred (pb-pc pb) (suc (fpc fs))) ≤ PushCert.cred (pb-pc pb) (fpc fs)
        → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
        → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs ∸ slots 1 → marks (falloc fs′) ≡ false ∷ marks (falloc fs)
        → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ (current-frame (falloc fs) , frame-slots (falloc fs)) ∷ saved-frames (falloc fs)
        → PBudget hv′ prog fs′
pb-keep {hv} {hv′} {prog} {fs} {fs′} {i} pb f fl cl zi le hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (ow-in C f zi) fl cl) (pb-lim pb)) (ir-in zn)
    ((subst (λ h → h + slots c′ ≤ fbase fs ∸ slots 1) (sym hf) (m+n≤o⇒m≤o∸n (hfront hv + slots c′) spent)))
    (ch-push refl (sym (m∸n+n≡m one≤)) (chain-view hf hl (chain-on (proj₁ (bu-in C f zi) fl) (pb-chain pb))))
    (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    c′ = PushCert.cred C (suc (fpc fs))
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) i f fl (inj₂ zi)) zi
    cr : hfront hv + slots (PushCert.cred C (fpc fs)) ≤ fbase fs
    cr = (pb-credit pb)
    spent : hfront hv + slots c′ + slots 1 ≤ fbase fs
    spent = subst (_≤ fbase fs) (sym (sl-suc (hfront hv) c′)) (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) cr)
    one≤ : slots 1 ≤ fbase fs
    one≤ = ≤-trans (m≤n+m (slots 1) (hfront hv + slots c′)) spent

-- ★ (the other tree walks W2) A CHECKED PUSH (`c-push`, `c-push-at` with a word that is no null): its check found the
-- word's room (the frontier at a whole word below the stack pointer, `room-word`), no credit past it (`PushZones.InI`)
pb-cpush : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
         → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
         → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0
         → hfront hv + slots 1 ≤ fbase fs
         → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
         → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs ∸ slots 1 → marks (falloc fs′) ≡ false ∷ marks (falloc fs)
         → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ (current-frame (falloc fs) , frame-slots (falloc fs)) ∷ saved-frames (falloc fs)
         → PBudget hv′ prog fs′
pb-cpush {hv} {hv′} {prog} {fs} {fs′} {i} pb f fl cl zi z0 rm hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (ow-in C f zi) fl cl) (pb-lim pb)) (ir-in zn)
    (subst (λ c → hfront hv′ + slots c ≤ fbase fs ∸ slots 1) (sym z0)
       (subst (λ h → h + slots 0 ≤ fbase fs ∸ slots 1) (sym hf) (m+n≤o⇒m≤o∸n (hfront hv + slots 0) spent)))
    (ch-push refl (sym (m∸n+n≡m one≤)) (chain-view hf hl (chain-on (proj₁ (bu-in C f zi) fl) (pb-chain pb))))
    (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) i f fl (inj₂ zi)) zi
    spent : hfront hv + slots 0 + slots 1 ≤ fbase fs
    spent = subst (λ h → h + slots 1 ≤ fbase fs) (sym (+-identityʳ (hfront hv))) rm
    one≤ : slots 1 ≤ fbase fs
    one≤ = ≤-trans (m≤n+m (slots 1) (hfront hv)) rm

-- …A NULL WORD NOT PUSHED (`c-push-at`): frames kept, no credit past it
pb-cskip : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
         → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
         → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0
         → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
         → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
         → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
         → PBudget hv′ prog fs′
pb-cskip pb f fl cl zi z0 = pb-on pb f fl cl zi (≤-trans (≤-reflexive z0) z≤n)

-- A WORD POPPED: the frame it saved back in force, one slot of credit back
pb-pop : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
       → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
       → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≤ suc (PushCert.cred (pb-pc pb) (fpc fs))
       → by-call (marks (falloc fs)) ≡ false
       → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
       → fpc fs′ ≡ suc (fpc fs) → fret fs′ ≡ fret fs
       → (∀ f x frs → saved-frames (falloc fs) ≡ (f , x) ∷ frs
            → fbase fs′ ≡ frame-base f × marks (falloc fs′) ≡ under (marks (falloc fs)) × saved-frames (falloc fs′) ≡ frs)
       → PBudget hv′ prog fs′
pb-pop {hv} {hv′} {prog} {fs} {fs′} {i} pb f fl cl zi le nb hf hl hs pc′ rq lv = go (pop-view (pb-chain pb) nb)
  where
    C = pb-pc pb
    c′ = PushCert.cred C (suc (fpc fs))
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) i f fl (inj₂ zi)) zi
    cr : hfront hv + slots (PushCert.cred C (fpc fs)) ≤ fbase fs
    cr = (pb-credit pb)
    go : _ → PBudget hv′ prog fs′
    go (f₁ , x , frs′ , sq , fb , ch) =
      pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (ow-in C f zi) fl cl) (pb-lim pb)) (ir-in zn)
        ((subst (λ h → h + slots c′ ≤ frame-base f₁) (sym hf)
              (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le))
                 (subst (_≤ frame-base f₁) (sl-suc (hfront hv) (PushCert.cred C (fpc fs)))
                    (subst (hfront hv + slots (PushCert.cred C (fpc fs)) + slots 1 ≤_) (sym fb) (+-monoˡ-≤ (slots 1) cr))))))
        (chain-view hf hl (chain-on (proj₁ (bu-in C f zi) fl) ch)) (pb-cert pb) (pb-ff pb) pc′ (proj₁ l) (proj₁ (proj₂ l)) rq (proj₂ (proj₂ l))
      where l = lv f₁ x frs′ sq

-- ★ ITS OWN TOP CALL: the return word on the credit, its return's credit left above the frontier, the callee's
-- prologue entered with the frame its entry takes (D930)
pb-top : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {g : _} {j : ℕ}
       → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-top g))
       → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → find-fn prog g ≡ just j
       → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
       → fpc fs′ ≡ j → fbase fs′ ≡ fbase fs ∸ slots 1 → marks (falloc fs′) ≡ true ∷ marks (falloc fs)
       → fret fs′ ≡ suc (fpc fs) ∷ fret fs
       → saved-frames (falloc fs′) ≡ (current-frame (falloc fs) , frame-slots (falloc fs)) ∷ saved-frames (falloc fs)
       → PBudget hv′ prog fs′
pb-top {hv} {hv′} {prog} {fs} {fs′} {g} {j} pb f zi fj hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₂ (proj₂ (ow-in C f zi)) j fj) (pb-lim pb)) (ir-pro zj refl)
    (subst (λ h → h + slots (PushCert.cred C j) ≤ fbase fs ∸ slots 1) (sym hf) (m+n≤o⇒m≤o∸n (hfront hv + slots (PushCert.cred C j)) left))
    (ch-call refl zn (subst (λ h → h + slots (PushCert.cred C (suc (fpc fs))) ≤ fbase fs) (sym hf)
                       (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono (proj₁ (proj₂ ii)))) cr))
             (m∸n≤m (fbase fs) (slots 1)) (proj₂ (proj₂ (proj₂ bu)) g j refl fj)
             (chain-view hf hl (chain-on (proj₁ bu refl) (pb-chain pb))))
    (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    ii = ZoneRules.z-in-i (PushCert.rules C) (fpc fs) _ f zi
    zj : PushCert.zone C j ≡ z-pro
    zj = proj₁ (proj₂ (proj₂ ii) j fj)
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) _ f refl (inj₂ zi)) zi
    cr : hfront hv + slots (PushCert.cred C (fpc fs)) ≤ fbase fs
    cr = (pb-credit pb)
    bu = bu-in C f zi
    -- (the return word, and the frame the callee's entry takes)
    left : hfront hv + slots (PushCert.cred C j) + slots 1 ≤ fbase fs
    left = subst (_≤ fbase fs) (sym (sl-suc (hfront hv) (PushCert.cred C j)))
             (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono (proj₂ (proj₂ (proj₂ ii) j fj)))) cr)

-- IN A PROLOGUE, its entry (`b` its frame, the credit there) or its zero check (`b` 0): the frame in force, a call's,
-- `b` slots lower, no credit past it
pb-pro : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr} {b : ℕ}
       → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → falls-k (kind i) ≡ true → clears i ≡ false
       → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-pro → PushCert.zone (pb-pc pb) (suc (fpc fs)) ≡ z-pro
       → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0
       → by-call (marks (falloc fs)) ≡ true → b ≤ PushCert.cred (pb-pc pb) (fpc fs)
       → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
       → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs ∸ slots b → marks (falloc fs′) ≡ marks (falloc fs)
       → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
       → PBudget hv′ prog fs′
pb-pro {hv} {hv′} {prog} {fs} {fs′} {b = b} pb f fl cl zp zn zc bt le hf hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ (ow-pro C f zp) fl cl) (pb-lim pb)) (ir-pro zn bt)
    (subst (λ c → hfront hv′ + slots c ≤ fbase fs ∸ slots b) (sym zc)
       (subst (_≤ fbase fs ∸ slots b) (sym (+-identityʳ (hfront hv′)))
          (subst (_≤ fbase fs ∸ slots b) (sym hf) (m+n≤o⇒m≤o∸n (hfront hv) (≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) (pb-credit pb))))))
    (chain-view hf hl (chain-lower bt (m∸n≤m (fbase fs) (slots b)) (chain-on (proj₁ (bu-pro C f zp) fl) (pb-chain pb))))
    (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where C = pb-pc pb

-- …its `l-room`, its check passed: the credit armed (a prologue's, or — plan 0.159 step 4a — a check past one, before a
-- SigOp's call)
pb-arm : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {n : ℕ}
       → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-list (l-room n))
       → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
       → hfront hv′ + slots n ≤ fbase fs
       → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
       → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
       → PBudget hv′ prog fs′
pb-arm {hv} {hv′} {prog} {fs} {fs′} {n} pb f hf hl hs chk pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (lim-ow {hv} {hv′} hf hl (proj₁ ow refl refl) (pb-lim pb)) (ir-in (proj₁ a))
    ((≤-trans (+-monoʳ-≤ (hfront hv′) (sl-mono (proj₂ a))) chk))
    (chain-view hf hl (chain-on (proj₁ (proj₂ (proj₂ (here (pb-in pb)))) refl) (pb-chain pb))) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    arm : ∀ {p} → ProI prog (PushCert.zone C) (PushCert.cred C) p (instr-list (l-room n))
        → PushCert.zone C (suc p) ≡ z-in × PushCert.cred C (suc p) ≤ n
    arm (pro-lroom _ z c) = z , c
    here : InR C (fpc fs) (marks (falloc fs)) → (PushCert.zone C (suc (fpc fs)) ≡ z-in × PushCert.cred C (suc (fpc fs)) ≤ n)
                            × OwedI prog (PushCert.zone C) (PushCert.cred C) (PushCert.owed C) (fpc fs) (instr-list (l-room n))
                            × BumpI prog (PushCert.cred C) (PushCert.bmp C) (fpc fs) (instr-list (l-room n))
    here (ir-in z)    = (trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) _ f refl (inj₂ z)) z , ZoneRules.z-in-i (PushCert.rules C) (fpc fs) _ f z)
                        , ow-in C f z , bu-in C f z
    here (ir-pro z _) = arm (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f z) , ow-pro C f z , bu-pro C f z
    a = proj₁ (here (pb-in pb))
    ow = proj₁ (proj₂ (here (pb-in pb)))

-- ★ A RETURN (its frame a call's): back to an in-region call's return, or out of the region (its base's rows: the
-- main budget's return, `Budget.bg-ret-from`)
pb-ret : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {rpc : ℕ} {rest : List ℕ}
           {f₀ : Frame} {b₀ : ℕ} {frs : List (Frame × ℕ)}
       → (pb : PBudget hv prog fs) → by-call (marks (falloc fs)) ≡ true → PushCert.owed (pb-pc pb) (fpc fs) ≡ false
       → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
       → fret fs ≡ rpc ∷ rest → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
       → fpc fs′ ≡ rpc → fbase fs′ ≡ frame-base f₀ → marks (falloc fs′) ≡ under (marks (falloc fs))
       → fret fs′ ≡ rest → saved-frames (falloc fs′) ≡ frs
       → PBudget hv′ prog fs′ ⊎ SavedOK hv prog (PushCert.zone (pb-pc pb)) (fret fs) (saved-frames (falloc fs))
pb-ret {hv} {hv′} {prog} {fs} {fs′} {rpc} {rest} {f₀} {b₀} {frs} pb bt ol hf hl hs req feq pc′ fb′ mq rq sq =
  go (ret-view (pb-chain pb) bt)
  where
    C = pb-pc pb
    go : RetView hv C (marks (falloc fs)) (fret fs) (saved-frames (falloc fs)) → _
    go (rv-base sv) = inj₂ sv
    go (rv-call {r} {rs′} {f₁} {x} {frs′} rq₁ sq₁ z cr ch) = inj₁ (same (trans (sym rq₁) req) (trans (sym sq₁) feq))
      where
        same : r ∷ rs′ ≡ rpc ∷ rest → (f₁ , x) ∷ frs′ ≡ (f₀ , b₀) ∷ frs → PBudget hv′ prog fs′
        same refl refl =
          pb-move (trans hs (pb-started pb)) C (λ _ → lim-mv {hv} {hv′} hf hl (pb-lim pb ol)) (ir-in z)
            ((subst (λ h → h + slots (PushCert.cred C r) ≤ frame-base f₁) (sym hf) cr))
            (chain-view hf hl ch) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq

------------------------------------------------------------------------
-- ★ THE STEPS AN INVARIANT KEEPS, as the engine's shared steps ask them (`EventDispatch`): the main budget's
-- (`budget-ops`) and the region's (`region-ops`). What the region reads of a step's credit is its `CredKeep`/`CredTo`,
-- which the main budget ignores.
------------------------------------------------------------------------
record InvOps (Inv : HeapView → AbstractTrace → FlatState → Set) : Set₁ where
  field
    o-str   : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} (i : AbstractInstr)
            → Inv hv prog fs → fetch prog (fpc fs) ≡ just i → room? i ≡ false → spend-at prog fs i ≡ r0 → leaves? i ≡ false
            → proShape? i ≡ false → CredKeep prog i → clears i ≡ false
            → Inv hv prog (flat-step-straight i fs)
    o-plain : ∀ {hv : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {i : AbstractInstr}
            → Inv hv prog fs → fetch prog (fpc fs) ≡ just i → room? i ≡ false → leaves? i ≡ false → proShape? i ≡ false
            → CredKeep prog i → clears i ≡ false
            → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs
            → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs) → marks (falloc fs′) ≡ marks (falloc fs)
            → Inv hv prog fs′
    o-label : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {m : LabelId} {j : ℕ} {i : AbstractInstr}
            → Inv hv prog fs → RunLow prog fs → fetch prog (fpc fs) ≡ just i → jumps-k (kind i) m
            → find-label prog m ≡ just j → CredTo prog i j
            → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
            → fpc fs′ ≡ j → fbase fs′ ≡ fbase fs
            → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs) → marks (falloc fs′) ≡ marks (falloc fs)
            → Inv hv′ prog fs′

budget-ops : InvOps Budget
budget-ops = record
  { o-str   = λ i bg f nr z lv np _ _ → bg-str i bg f nr z lv np
  ; o-plain = λ bg f nr lv np _ _ pc′ fb′ rq sq _ → bg-plain bg f nr lv np pc′ fb′ rq sq
  ; o-label = λ bg r f j fl _ hf hl hs pc′ fb′ rq sq _ → bg-label bg r f j fl hf hl hs pc′ fb′ rq sq }

private
  -- a straight step's run keeps what entered each frame
  ea-marks : ∀ (i : AbstractInstr) (s : LocState FS) (al : AllocState {FS})
           → marks (proj₂ (AbstractExec.exec-abstract {FS} i s al)) ≡ marks al
  ea-marks (instr-load _ _)            s al = refl
  ea-marks (instr-store _ _)           s al = refl
  ea-marks instr-call-closure          s al = refl
  ea-marks (instr-sigop _)             s al = refl
  ea-marks instr-save-closure-reg      s al = refl
  ea-marks (instr-alloc-heap _ _)      s al = refl
  ea-marks (instr-reg-op _)            s al = refl
  ea-marks (instr-ctrl _)              s al = refl
  ea-marks (instr-free-heap _)         s al = refl
  ea-marks (instr-room _)              s al = refl
  ea-marks (instr-free-chain _ cf cl)  s al =
    cong marks (proj₂ (AbstractExec.chain-alloc {FS} _ (suc (AllocState.next-heap-ref al)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s al))
  ea-marks (instr-list k)              s al = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ marks (λ _ _ _ → refl) k s al

  go-saved : ∀ (i : AbstractInstr) (fs : FlatState) → saved-frames (falloc (straight-go i fs)) ≡ saved-frames (falloc fs)
  go-saved i fs = exec-abstract-preserves-saved i (floc fs) (falloc fs)
    where open import Once.CCC.Machine.SMPrimitives using (module InstrPrimitives)
          open InstrPrimitives {FS} using (exec-abstract-preserves-saved)

  falls-of : ∀ (i : AbstractInstr) → leaves? i ≡ false → falls-k (kind i) ≡ true
  falls-of i lv = go (falls-k (kind i)) refl
    where go : ∀ c → falls-k (kind i) ≡ c → falls-k (kind i) ≡ true
          go true  e = e
          go false e = t≢f (trans (sym (cong Data.Bool.not e)) lv)
            where import Data.Bool

  -- in the region a step that is no prologue's is past one
  past-pro : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {i : AbstractInstr}
           → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → proShape? i ≡ false
           → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in
  past-pro {prog = prog} {i = i} pb f np = go (pb-in pb)
    where go : InR (pb-pc pb) _ _ → _
          go (ir-in z)  = z
          go (ir-pro z _) = ⊥-elim (notPro prog (PushCert.zone (pb-pc pb)) (PushCert.cred (pb-pc pb)) np
                                    (ZoneRules.z-pro-i (PushCert.rules (pb-pc pb)) _ i f z))

  -- …and so is a jump (no prologue jumps)
  past-jump : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {i : AbstractInstr} {m : LabelId}
            → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → jumps-k (kind i) m
            → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in
  past-jump {prog = prog} {fs} {i} {m} pb f jk = go (pb-in pb)
    where pro : ∀ {i′} → ProI prog (PushCert.zone (pb-pc pb)) (PushCert.cred (pb-pc pb)) (fpc fs) i′ → jumps-k (kind i′) m → ⊥
          pro (pro-entry _ _ _ _ _) ()
          pro (pro-room _ _)    ()
          pro (pro-lroom _ _ _) ()
          pro (pro-open _ _)    ()
          go : InR (pb-pc pb) _ _ → _
          go (ir-in z)  = z
          go (ir-pro z _) = ⊥-elim (pro (ZoneRules.z-pro-i (PushCert.rules (pb-pc pb)) _ i f z) jk)

-- AN ENTRY IN THE REGION is a prologue's (a callee's, entered by a top call): the frame in force its call's, its frame
-- on the credit there, the prologue goes on with none
pb-entry-pro : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {e : Once.CCC.Label.EntryId} {b : ℕ}
             → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-ctrl (Once.CCC.Machine.SMCore.c-entry e b))
             → (b ≤ PushCert.cred (pb-pc pb) (fpc fs)) × (by-call (marks (falloc fs)) ≡ true)
               × (PushCert.zone (pb-pc pb) (fpc fs) ≡ z-pro) × (PushCert.zone (pb-pc pb) (suc (fpc fs)) ≡ z-pro)
               × (PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0)
pb-entry-pro {prog = prog} {fs} {e} {b} pb f = go (pb-in pb)
  where C = pb-pc pb
        pro : ProI prog (PushCert.zone C) (PushCert.cred C) (fpc fs) (instr-ctrl (Once.CCC.Machine.SMCore.c-entry e b))
            → (PushCert.zone C (suc (fpc fs)) ≡ z-pro) × (PushCert.cred C (suc (fpc fs)) ≡ 0) × (b ≤ PushCert.cred C (fpc fs))
        pro (pro-entry _ _ zn zc le) = zn , zc , le
        plain : ∀ {A : Set} → false ≡ true × A → ⊥
        plain (() , _)
        go : InR C (fpc fs) (marks (falloc fs)) → _
        go (ir-in z)     = ⊥-elim (plain (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) _ f z))
        go (ir-pro z bt) = let p = pro (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f z) in proj₂ (proj₂ p) , bt , z , proj₁ p , proj₁ (proj₂ p)

-- …so its frame fits above the frontier
pb-front-pro : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {b : ℕ}
             → (pb : PBudget hv prog fs) → b ≤ PushCert.cred (pb-pc pb) (fpc fs) → hfront hv + slots b ≤ fbase fs
pb-front-pro {hv} pb le = ≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) (pb-credit pb)


-- A ROOM IN THE REGION is a zero one (past the prologue its rule, in it the prologue's), and keeps the invariant
pb-room0 : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {k : Once.CCC.Machine.SMCore.Room}
         → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-room k) → k ≡ r0
pb-room0 {prog = prog} {fs} {k} pb f = go (pb-in pb)
  where C = pb-pc pb
        pro : ProI prog (PushCert.zone C) (PushCert.cred C) (fpc fs) (instr-room k) → k ≡ r0
        pro (pro-room _ _) = refl
        pro (pro-open _ _) = refl
        go : InR C (fpc fs) (marks (falloc fs)) → k ≡ r0
        go (ir-in z)  = proj₁ (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) _ f z)
        go (ir-pro z _) = pro (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f z)

pb-zroom : ∀ {hv : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {k : Once.CCC.Machine.SMCore.Room}
         → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-room k)
         → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
         → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
         → PBudget hv prog fs′
pb-zroom {hv} {prog} {fs} {fs′} {k} pb f pc′ fb′ mq rq sq = go (pb-in pb)
  where C = pb-pc pb
        pro : PushCert.zone C (fpc fs) ≡ z-pro → by-call (marks (falloc fs)) ≡ true → ProI prog (PushCert.zone C) (PushCert.cred C) (fpc fs) (instr-room k)
            → PBudget hv prog fs′
        pro zp bt (pro-room z′ c) = pb-pro {hv} {hv} {prog} {fs} {fs′} {instr-room k} {0} pb f refl refl zp z′ c bt z≤n refl refl refl pc′ fb′ mq rq sq
        -- (W1) a walk's prologue entered by a top call: its region opened at no credit, the frontier below the frame
        pro zp bt (pro-open z′ c) =
          pb-move (pb-started pb) C (lim-ow {hv} {hv} refl refl (proj₁ (ow-pro C f zp) refl refl) (pb-lim pb)) (ir-in z′)
            (subst (λ c′ → hfront hv + slots c′ ≤ fbase fs) (sym c) (pb-front-pro pb z≤n))
            (chain-on (proj₁ (bu-pro C f zp) refl) (pb-chain pb)) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
        go : InR C (fpc fs) (marks (falloc fs)) → PBudget hv prog fs′
        go (ir-in z)  = pb-on {hv} {hv} {prog} {fs} {fs′} {instr-room k} pb f refl refl z (proj₂ (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) _ f z))
                          refl refl refl pc′ fb′ mq rq sq
        go (ir-pro z bt) = pro z bt (ZoneRules.z-pro-i (PushCert.rules C) (fpc fs) _ f z)

-- in the region, a step no prologue's is past one
pb-in-z : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {i : AbstractInstr}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → proShape? i ≡ false
        → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in
pb-in-z = past-pro

-- past the prologue, with credit: a word above the frontier
pb-word : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState}
        → (pb : PBudget hv prog fs) → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → 1 ≤ PushCert.cred (pb-pc pb) (fpc fs)
        → hfront hv + slot-size ≤ fbase fs
pb-word {hv} {prog} {fs} pb z one =
  ≤-trans (≤-reflexive (cong (hfront hv +_) (sym (+-identityʳ slot-size))))
    (≤-trans (+-monoʳ-≤ (hfront hv) (*-monoˡ-≤ slot-size one))
       ((pb-credit pb)))
  where open import Data.Nat.Properties using (+-identityʳ)

-- (plan 0.159 step 4a) …and room for as many words as the credit covers (a SigOp's call)
pb-words : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {w : ℕ}
         → (pb : PBudget hv prog fs) → PushCert.zone (pb-pc pb) (fpc fs) ≡ z-in → w ≤ PushCert.cred (pb-pc pb) (fpc fs)
         → hfront hv + slots w ≤ fbase fs
pb-words {hv} {fs = fs} pb z le =
  ≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) ((pb-credit pb))

-- in the region, a step no prologue's: its rule against the credit
pb-in-i : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {i : AbstractInstr}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just i → proShape? i ≡ false
        → InI prog (PushCert.zone (pb-pc pb)) (PushCert.cred (pb-pc pb)) (fpc fs) i
pb-in-i {fs = fs} {i} pb f np = ZoneRules.z-in-i (PushCert.rules (pb-pc pb)) (fpc fs) i f (past-pro pb f np)

-- ★ (D834 option a) A CELL BUMPED UNDER THE STACK POINTER (`l-bumpt`), its check passed: the frontier risen at a new
-- view, still below the frame in force; no credit past it; the frontier owed (above the limit, maybe) up to l-fits
pb-bump : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState} {d : _} {n : ℕ}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-list (l-bumpt d n))
        → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0
        → hfront hv′ ≤ fbase fs → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
        → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
        → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
        → PBudget hv′ prog fs′
pb-bump {hv} {hv′} {prog} {fs} {fs′} {d} {n} pb f c0 le hl hs pc′ fb′ mq rq sq =
  pb-move (trans hs (pb-started pb)) C (λ e → t≢f (trans (sym ow) e)) (ir-in zn)
    (subst (λ c → hfront hv′ + slots c ≤ fbase fs) (sym c0)
       (subst (_≤ fbase fs) (sym (+-identityʳ (hfront hv′))) le))
    (chain-on (proj₁ (bu-in C f zi) refl) (chain-bump (proj₁ (proj₂ (proj₂ (bu-in C f zi))) _ _ refl) le hl (pb-chain pb))) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    zi : PushCert.zone C (fpc fs) ≡ z-in
    zi = past-pro pb f refl
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) _ f refl (inj₂ zi)) zi
    ow : PushCert.owed C (suc (fpc fs)) ≡ true
    ow = proj₂ (proj₂ (ow-in C f zi))

-- ★ (D834 option a) THE LIMIT READ WHERE A BUMPING FUNCTION IS LEFT (`l-fits`), its check passed: the frontier below
-- it again (owed or not), the credit not raised, the view as it was
pb-fits : ∀ {hv : HeapView} {prog : AbstractTrace} {fs fs′ : FlatState}
        → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-list l-fits)
        → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≤ PushCert.cred (pb-pc pb) (fpc fs)
        → hfront hv ≤ hlim hv
        → fpc fs′ ≡ suc (fpc fs) → fbase fs′ ≡ fbase fs → marks (falloc fs′) ≡ marks (falloc fs)
        → fret fs′ ≡ fret fs → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
        → PBudget hv prog fs′
pb-fits {hv} {prog} {fs} {fs′} pb f le fit pc′ fb′ mq rq sq =
  pb-move (pb-started pb) C (λ _ → fit) (ir-in zn)
    ((≤-trans (+-monoʳ-≤ (hfront hv) (sl-mono le)) ((pb-credit pb))))
    (chain-on (proj₁ (bu-in C f zi) refl) (pb-chain pb)) (pb-cert pb) (pb-ff pb) pc′ fb′ mq rq sq
  where
    C = pb-pc pb
    zi : PushCert.zone C (fpc fs) ≡ z-in
    zi = past-pro pb f refl
    zn : PushCert.zone C (suc (fpc fs)) ≡ z-in
    zn = trans (ZoneRules.z-fall (PushCert.rules C) (fpc fs) _ f refl (inj₂ zi)) zi

-- (…as the step goes, past its gate: `straight-go`)
pb-bump-go : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {fs : FlatState} {d : _} {n : ℕ}
           → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-list (l-bumpt d n))
           → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≡ 0
           → hfront hv′ ≤ fbase fs → hlim hv′ ≡ hlim hv → hstarted hv′ ≡ hstarted hv
           → PBudget hv′ prog (straight-go (instr-list (l-bumpt d n)) fs)
pb-bump-go {fs = fs} {d} {n} pb f c0 le hl hs =
  pb-bump pb f c0 le hl hs refl (go-frame (instr-list (l-bumpt d n)) fs) (ea-marks (instr-list (l-bumpt d n)) (floc fs) (falloc fs))
    refl (go-saved (instr-list (l-bumpt d n)) fs)

pb-fits-go : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState}
           → (pb : PBudget hv prog fs) → fetch prog (fpc fs) ≡ just (instr-list l-fits)
           → PushCert.cred (pb-pc pb) (suc (fpc fs)) ≤ PushCert.cred (pb-pc pb) (fpc fs)
           → hfront hv ≤ hlim hv
           → PBudget hv prog (straight-go (instr-list l-fits) fs)
pb-fits-go {fs = fs} pb f le fit =
  pb-fits pb f le fit refl (go-frame (instr-list l-fits) fs) (ea-marks (instr-list l-fits) (floc fs) (falloc fs))
    refl (go-saved (instr-list l-fits) fs)

-- a straight step that raises no credit (a SigOp's call too: its callee's words are given back at its return)
pb-str : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} (i : AbstractInstr)
       → PBudget hv prog fs → fetch prog (fpc fs) ≡ just i → leaves? i ≡ false → proShape? i ≡ false → CredKeep prog i → clears i ≡ false
       → PBudget hv prog (flat-step-straight i fs)
pb-str {hv} {prog} {fs} i pb f lv np ck cl =
  straight-keeps (PBudget hv prog) i fs
    (pb-on {hv} {hv} {prog} {fs} {straight-go i fs} {i} pb f (falls-of i lv) cl zi
       (ck (PushCert.zone C) (PushCert.cred C) (fpc fs) (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) i f zi))
       refl refl refl refl (go-frame i fs) (ea-marks i (floc fs) (falloc fs)) refl (go-saved i fs))
    (mkPB (pb-started pb) (pb-pc pb) (pb-lim pb) (pb-in pb) (pb-credit pb) (pb-chain pb) (pb-cert pb) (pb-ff pb))
  where
    C = pb-pc pb
    zi = past-pro pb f np

region-ops : InvOps PBudget
region-ops = record
  { o-str   = λ i pb f nr z lv np ck cl → pb-str i pb f lv np ck cl
  ; o-plain = λ {hv} {prog} {fs} {fs′} {i} pb f nr lv np ck cl pc′ fb′ rq sq mq →
      let C = pb-pc pb ; zi = past-pro pb f np in
      pb-on {hv} {hv} {prog} {fs} {fs′} {i} pb f (falls-of i lv) cl zi
        (ck (PushCert.zone C) (PushCert.cred C) (fpc fs) (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) i f zi))
        refl refl refl pc′ fb′ mq rq sq
  ; o-label = λ {hv} {hv′} {prog} {fs} {fs′} {m} {j} {i} pb r f jk fl ct hf hl hs pc′ fb′ rq sq mq →
      let C = pb-pc pb ; zi = past-jump pb f jk in
      pb-jump {hv} {hv′} {prog} {fs} {fs′} {i} {m} {j} pb f jk fl zi
        (ct (PushCert.zone C) (PushCert.cred C) (fpc fs) (ZoneRules.z-in-i (PushCert.rules C) (fpc fs) i f zi))
        hf hl hs pc′ fb′ mq rq sq }

-- A POP'S FRAME: a push's (its mark false), and the frame under it one slot up — the chain's push row
pb-push-mark : ∀ (sv : List (Frame × ℕ)) (ms : List Bool) → by-push sv ms ≡ true → by-call ms ≡ false
pb-push-mark (_ ∷ _) (false ∷ _) _  = refl
pb-push-mark (_ ∷ _) (true ∷ _)  ()
pb-push-mark (_ ∷ _) []          ()
pb-push-mark []      _           ()

pb-restores : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState}
            → (pb : PBudget hv prog fs) → by-call (marks (falloc fs)) ≡ false
            → fbase fs + slot-size ≡ frame-base (current-frame (leave-frame (falloc fs)))
pb-restores {fs = fs} pb nb = go (pop-view (pb-chain pb) nb)
  where
    open import Data.Nat.Properties using (+-identityʳ)
    go : _ → fbase fs + slot-size ≡ frame-base (current-frame (leave-frame (falloc fs)))
    go (f₁ , x , frs′ , sq , fb , ch) =
      trans (cong (fbase fs +_) (sym (+-identityʳ slot-size)))
        (trans (sym fb) (cong (λ sv → frame-base (current-frame (leave-frame-aux sv (falloc fs)))) (sym sq)))
