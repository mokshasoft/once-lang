-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.PushZones — plan 0.159 arm 2 (tree-general) B, step 3c-C3: WHERE A FUNCTION RUNS WITH WORDS
-- PUSHED, AND THE ROOM IT HAS LEFT.
--
-- A push function (the tree recursion, `VCode.Compile.Lower` `TreeRecCode`) asks the room for its words once, at its
-- top (`l-room n`: frontier + n words ≤ stack pointer), then pushes (`c-keep`), pops (`c-pop`) and calls itself
-- (`c-call-top`, one return word) with no other check. Its words may lie below the limit `L` (D837): what keeps them
-- off the heap is that room, spent down by the pushes. Two tables say it, per pc of the image:
--
--   * `zone`: `z-out` outside every push function; `z-pro` a push function's prologue (its entry, a zero check, up
--     to its `l-room`); `z-in` past it;
--   * `cred`: in `z-in`, the words still asked and not yet pushed (the push credit).
--
-- `PushCert` is the tables with their LOCAL rules (each pc against its successors, as `StackDepth.Cert` is): a
-- push takes one word of credit, a pop gives one back, a top call needs one (its return word) and gets it back,
-- `l-room n` arms `n`; nothing but these, plain register and pointer work, labels, jumps and returns runs in `z-in`.
-- The budget reads them (`FlatCore.Budget`: outside `z-in` as before; inside, frontier + credit ≤ frame base).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Codegen.PushZones {FS : FrameSemantics} where

open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; instr-ctrl; instr-load; instr-store; instr-reg-op; instr-room; instr-list; instr-sigop
        ; s-reg; s-word; s-addr-at; s-addr-slot; p-slot; s-tag; s-const; p-at; p-rec; l-link; l-next; l-room; l-bumpt; l-fits
        ; c-entry; c-start; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; c-ret; c-pop; c-keep; c-call-top; c-push; c-push-at)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Maybe using (just)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.CCC.Codegen.StackDepth using (kind; falls-k; jumps-k; sigop-need)
open import Once.CCC.Codegen.RoomChecks using (r0)
open FlatMachine {FS} using (fetch; find-label; find-fn)

data Zone : Set where
  z-out z-pro z-in : Zone

inZ : Zone → Bool
inZ z-in  = true
inZ z-out = false
inZ z-pro = false

-- what plain work runs with words pushed: register and pointer moves, register ops, a block linked to a list and the
-- allocator record's word stored (a free's list head)
inPlain : AbstractInstr → Bool
inPlain (instr-load (s-reg _) _)          = true
inPlain (instr-load (s-word (p-at _ _)) _) = true
inPlain (instr-load (s-addr-at _ _) _)    = true
inPlain (instr-load (s-tag _) _)          = true
inPlain (instr-load (s-const _ _) _)      = true
inPlain (instr-store _ (p-at _ _))        = true
inPlain (instr-store _ (p-rec _))         = true
-- (D834 option a) a push function's allocation pops its class's head first: the head's read
inPlain (instr-load (s-word (p-rec _)) _) = true
-- (plan 0.159 step 4a) a walk with a frame: its arguments stored, its frame's address taken, a word of it read
inPlain (instr-load (s-word (p-slot _)) _) = true
inPlain (instr-load (s-addr-slot _) _)    = true
inPlain (instr-store _ (p-slot _))        = true
inPlain (instr-reg-op _)                  = true
inPlain (instr-list (l-link _ _))         = true
inPlain (instr-list (l-next _ _))         = true
inPlain (instr-ctrl (c-label _))          = true
{-# CATCHALL #-}
inPlain _                                 = false

-- a prologue's shape (a bare entry, a check, an `l-room`): what else runs there is refuted by `refl`
proShape? : AbstractInstr → Bool
proShape? (instr-ctrl (c-entry _ _)) = true
proShape? (instr-room _)             = true
proShape? (instr-list (l-room _))    = true
{-# CATCHALL #-}
proShape? _                          = false

-- the push function's own steps: nowhere but past its `l-room`
pushOnly : AbstractInstr → Bool
pushOnly (instr-ctrl (c-keep _))     = true
pushOnly (instr-ctrl (c-pop _))      = true
pushOnly (instr-ctrl (c-call-top _)) = true
-- (the other tree walks W5) a walk's checked pushes: in its region only
pushOnly (instr-ctrl (c-push _))     = true
pushOnly (instr-ctrl (c-push-at _ _)) = true
-- (D834 option a) a cell bumped under the stack pointer, and the limit read where the function is left: a push
-- function's own (outside, the allocation is the class's, `instr-alloc-heap`)
pushOnly (instr-list (l-bumpt _ _)) = true
pushOnly (instr-list l-fits)        = true
{-# CATCHALL #-}
pushOnly _                           = false

module _ (prog : AbstractTrace) (zone : ℕ → Zone) (cred : ℕ → ℕ) where

  -- a prologue's instructions: its entry, a zero check, its `l-room` (which arms the credit). In a prologue `cred` is the
  -- frame its entry reserves (plan 0.159 step 4a), which an in-region call leaves room for, past its return word
  -- (D930, `InI`'s top call)
  data ProI (pc : ℕ) : AbstractInstr → Set where
    pro-entry : ∀ e b → zone (suc pc) ≡ z-pro → cred (suc pc) ≡ 0 → b ≤ cred pc → ProI pc (instr-ctrl (c-entry e b))
    pro-room  : zone (suc pc) ≡ z-pro → cred (suc pc) ≡ 0 → ProI pc (instr-room r0)
    pro-lroom : ∀ n → zone (suc pc) ≡ z-in → cred (suc pc) ≤ n → ProI pc (instr-list (l-room n))
    -- (the other tree walks W1) …or, a walk's (a function whose words are pushed each checked), its last zero check:
    -- the region opened with no credit
    pro-open  : zone (suc pc) ≡ z-in → cred (suc pc) ≡ 0 → ProI pc (instr-room r0)

  -- past it, each instruction against the credit
  InI : ℕ → AbstractInstr → Set
  InI pc (instr-ctrl (c-keep _))     = suc (cred (suc pc)) ≤ cred pc
  InI pc (instr-ctrl (c-pop _))      = cred (suc pc) ≤ suc (cred pc)
  -- (the other tree walks W1) a checked push (`push-room`: the frontier below the stack pointer) arms its own word and
  -- spends it: no credit past it, whether it pushed (`c-push-at`: a null word is not pushed)
  InI pc (instr-ctrl (c-push _))     = cred (suc pc) ≡ 0
  InI pc (instr-ctrl (c-push-at _ _)) = cred (suc pc) ≡ 0
  InI pc (instr-ctrl (c-call-top f)) = 1 ≤ cred pc × cred (suc pc) ≤ cred pc × (∀ j → find-fn prog f ≡ just j → zone j ≡ z-pro × suc (cred j) ≤ cred pc)
  InI pc (instr-ctrl (c-jmp ℓ))      = ∀ t → find-label prog ℓ ≡ just t → cred t ≤ cred pc
  InI pc (instr-ctrl (c-branch-tag-zero ℓ)) = (∀ t → find-label prog ℓ ≡ just t → cred t ≤ cred pc) × cred (suc pc) ≤ cred pc
  InI pc (instr-ctrl (c-branch-reg c b ℓ))  = (∀ t → find-label prog ℓ ≡ just t → cred t ≤ cred pc) × cred (suc pc) ≤ cred pc
  InI pc (instr-ctrl (c-ret _))      = ⊤
  InI pc (instr-room k)              = k ≡ r0 × cred (suc pc) ≤ cred pc
  -- (D834 option a) a cell bumped under the stack pointer: checked against it, no credit past it (the frontier may
  -- be up to the stack pointer); the limit's read where the function is left
  InI pc (instr-list (l-bumpt _ _))  = cred (suc pc) ≡ 0
  InI pc (instr-list l-fits)         = cred (suc pc) ≤ cred pc
  -- (plan 0.159 step 4a) a check in a region arms the credit anew; a SigOp's call spends its callee's words of it
  InI pc (instr-list (l-room n))     = cred (suc pc) ≤ n
  InI pc (instr-sigop si)            = sigop-need (FrameSemantics.fs-rooms FS) si ≤ cred pc × cred (suc pc) ≤ cred pc
  {-# CATCHALL #-}
  InI pc i                           = inPlain i ≡ true × cred (suc pc) ≤ cred pc

  -- outside: no push function's own step, no `l-room`
  OutI : AbstractInstr → Set
  OutI i = (∀ n → i ≡ instr-list (l-room n) → ⊥) × pushOnly i ≡ false

  -- not a prologue's instruction, at any pc
  NotProI : AbstractInstr → Set
  NotProI i = ∀ {p} → ProI p i → ⊥

  notPro : ∀ {i} → proShape? i ≡ false → NotProI i
  notPro () (pro-entry _ _ _ _ _)
  notPro () (pro-room _ _)
  notPro () (pro-lroom _ _ _)
  notPro () (pro-open _ _)

  -- control keeps its zone: falling through (outside and past the prologue), jumping, and a call's return
  record ZoneRules : Set where
    field
      z-fall  : ∀ pc i → fetch prog pc ≡ just i → falls-k (kind i) ≡ true → zone pc ≡ z-out ⊎ zone pc ≡ z-in
              → zone (suc pc) ≡ zone pc
      z-jump  : ∀ pc i ℓ t → fetch prog pc ≡ just i → jumps-k (kind i) ℓ → find-label prog ℓ ≡ just t → zone t ≡ zone pc
      z-entry : ∀ pc e b → fetch prog pc ≡ just (instr-ctrl (c-entry e b)) → zone pc ≡ z-out ⊎ zone pc ≡ z-pro
      z-out-i : ∀ pc i → fetch prog pc ≡ just i → zone pc ≡ z-out → OutI i
      z-pro-i : ∀ pc i → fetch prog pc ≡ just i → zone pc ≡ z-pro → ProI pc i
      z-in-i  : ∀ pc i → fetch prog pc ≡ just i → zone pc ≡ z-in → InI pc i

-- (D834 option a) THE FRONTIER OWED UNDER THE LIMIT: `owed` true where it may be above it (past a bump, up to the
-- l-fits that reads it under). In a region (past a prologue or in one): a bump sets it, a return needs it clear (so
-- the frontier is under the limit wherever a region is left, and wherever an in-region call returns), a top call
-- needs it clear if its callee starts clear; falling and jumping carry it.
-- (a fall past it carries the owed frontier, but for the read that clears it)
clears : AbstractInstr → Bool
clears (instr-list l-fits) = true
{-# CATCHALL #-}
clears _                   = false

module _ (prog : AbstractTrace) (zone : ℕ → Zone) (cred : ℕ → ℕ) (owed : ℕ → Bool) where
  OwedX : ℕ → AbstractInstr → Set
  OwedX pc (instr-list (l-bumpt _ _))  = owed (suc pc) ≡ true
  OwedX pc (instr-ctrl (c-ret _))      = owed pc ≡ false
  OwedX pc (instr-ctrl (c-call-top f)) = ∀ j → find-fn prog f ≡ just j → owed pc ≡ true → owed j ≡ true
  {-# CATCHALL #-}
  OwedX pc _                           = ⊤

  -- falling and jumping carry it; and each instruction's own rule
  OwedI : ℕ → AbstractInstr → Set
  OwedI pc i = (falls-k (kind i) ≡ true → clears i ≡ false → owed pc ≡ true → owed (suc pc) ≡ true)
             × (∀ ℓ t → jumps-k (kind i) ℓ → find-label prog ℓ ≡ just t → owed pc ≡ true → owed t ≡ true)
             × OwedX pc i

-- (D930) THE FUNCTIONS THAT BUMP: `bmp` true where a cell may be bumped under the stack pointer before the function is
-- left, by it or by one it calls. A callee that bumps leaves no credit at its return: a bump deeper is checked against
-- the stack pointer only, so a credit above it would be spent where the bump may have put cells. One that bumps nothing
-- leaves the credit as it was, whatever the rest of the program does.
module _ (prog : AbstractTrace) (cred : ℕ → ℕ) (bmp : ℕ → Bool) where
  BumpI : ℕ → AbstractInstr → Set
  BumpI pc i = (falls-k (kind i) ≡ true → bmp (suc pc) ≡ true → bmp pc ≡ true)
             × (∀ ℓ t → jumps-k (kind i) ℓ → find-label prog ℓ ≡ just t → bmp t ≡ true → bmp pc ≡ true)
             × (∀ d n → i ≡ instr-list (l-bumpt d n) → bmp pc ≡ true)
             × (∀ f j → i ≡ instr-ctrl (c-call-top f) → find-fn prog f ≡ just j → bmp j ≡ true
                  → cred (suc pc) ≡ 0 × bmp (suc pc) ≡ true)

-- ★ THE CERTIFICATE: the tables and their rules
record PushCert (prog : AbstractTrace) : Set where
  field
    zone  : ℕ → Zone
    cred  : ℕ → ℕ
    rules : ZoneRules prog zone cred
    -- (D834 option a)
    owed    : ℕ → Bool
    o-rules : ∀ pc i → fetch prog pc ≡ just i → (zone pc ≡ z-out → ⊥) → OwedI prog zone cred owed pc i
    -- (D930)
    bmp     : ℕ → Bool
    b-rules : ∀ pc i → fetch prog pc ≡ just i → (zone pc ≡ z-out → ⊥) → BumpI prog cred bmp pc i

-- ★ WHAT A STEP DOES TO THE CREDIT, at any tables. `InI` reduces at a concrete step, so its supplier gives
-- `λ _ _ _ → proj₂` (a plain step), `λ _ _ _ x → x t fl` (a jump's target).
CredKeep : AbstractTrace → AbstractInstr → Set
CredKeep prog i = ∀ (zone : ℕ → Zone) (cred : ℕ → ℕ) pc → InI prog zone cred pc i → cred (suc pc) ≤ cred pc

CredTo : AbstractTrace → AbstractInstr → ℕ → Set
CredTo prog i t = ∀ (zone : ℕ → Zone) (cred : ℕ → ℕ) pc → InI prog zone cred pc i → cred t ≤ cred pc

------------------------------------------------------------------------
-- OUTSIDE THE REGION, step by step (what `Budget` reads)
------------------------------------------------------------------------
module Rules {prog : AbstractTrace} (C : PushCert prog) where
  open PushCert C
  open ZoneRules (PushCert.rules C)

  private
    t≢f : true ≡ false → ∀ {A : Set} → A
    t≢f ()

  -- falling through, not in a prologue: outside
  out-fall : ∀ p i → fetch prog p ≡ just i → falls-k (kind i) ≡ true → NotProI prog zone cred i → inZ (zone p) ≡ false
           → zone (suc p) ≡ z-out
  out-fall p i f fl np o = go (zone p) refl
    where
      go : ∀ z → zone p ≡ z → zone (suc p) ≡ z-out
      go z-out e = trans (z-fall p i f fl (inj₁ e)) e
      go z-pro e = ⊥-elim (np (z-pro-i p i f e))
      go z-in  e = t≢f (trans (sym (cong inZ e)) o)

  -- jumping (no prologue jumps): outside
  out-jump : ∀ p i ℓ t → fetch prog p ≡ just i → jumps-k (kind i) ℓ → find-label prog ℓ ≡ just t
           → inZ (zone p) ≡ false → zone t ≡ z-out
  out-jump p i ℓ t f j fl o = trans (z-jump p i ℓ t f j fl) (go (zone p) refl)
    where
      pro : ∀ {i′} → ProI prog zone cred p i′ → jumps-k (kind i′) ℓ → ⊥
      pro (pro-entry _ _ _ _ _) ()
      pro (pro-room _ _)    ()
      pro (pro-lroom _ _ _) ()
      go : ∀ z → zone p ≡ z → zone p ≡ z-out
      go z-out e = e
      go z-pro e = ⊥-elim (pro (z-pro-i p i f e) j)
      go z-in  e = t≢f (trans (sym (cong inZ e)) o)

  -- an entry is never past a prologue
  out-entry : ∀ p e b → fetch prog p ≡ just (instr-ctrl (c-entry e b)) → inZ (zone p) ≡ false
  out-entry p e b f = go (z-entry p e b f)
    where go : zone p ≡ z-out ⊎ zone p ≡ z-pro → inZ (zone p) ≡ false
          go (inj₁ e′) = cong inZ e′
          go (inj₂ e′) = cong inZ e′

  -- a push function's own step does not run outside
  out-push : ∀ p i → fetch prog p ≡ just i → pushOnly i ≡ true → inZ (zone p) ≡ false → ⊥
  out-push p i f po o = go (zone p) refl
    where
      pro : ∀ {i′} → ProI prog zone cred p i′ → pushOnly i′ ≡ true → ⊥
      pro (pro-entry _ _ _ _ _) ()
      pro (pro-room _ _)    ()
      pro (pro-lroom n z c) ()
      go : ∀ z → zone p ≡ z → ⊥
      go z-out e = t≢f (trans (sym po) (proj₂ (z-out-i p i f e)))
      go z-pro e = pro (z-pro-i p i f e) po
      go z-in  e = t≢f (trans (sym (cong inZ e)) o)

  -- the start runs in no push region
  out-start : ∀ p b r → fetch prog p ≡ just (instr-ctrl (c-start b r)) → zone p ≡ z-out
  out-start p b r f = go (zone p) refl
    where
      pro : ∀ {i′} → ProI prog zone cred p i′ → i′ ≡ instr-ctrl (c-start b r) → ⊥
      pro (pro-entry _ _ _ _ _) ()
      pro (pro-room _ _)    ()
      pro (pro-lroom _ _ _) ()
      f≢t : false ≡ true → ∀ {A : Set} → A
      f≢t ()
      go : ∀ z → zone p ≡ z → zone p ≡ z-out
      go z-out e = e
      go z-pro e = ⊥-elim (pro (z-pro-i p _ f e) refl)
      go z-in  e = f≢t (proj₁ (z-in-i p _ f e))
