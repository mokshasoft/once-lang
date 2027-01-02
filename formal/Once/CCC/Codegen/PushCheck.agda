-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.PushCheck — plan 0.159 arm 2 (tree-general) B, step 3c-C3: THE PUSH TABLES, DECIDED ON AN IMAGE.
--
-- `PushZones.PushCert` is two tables per pc and their local rules. Here the tables are computed from the image and
-- the rules checked pc by pc (as `covered?` decides the covered instructions, D819), so a program whose image passes
-- (`pushOK? prog ≡ true`) has its certificate (`pushCert`) with nothing owed:
--
--   * `zones`, one scan forward: an entry with no frame whose next instructions are zero checks up to an `l-room` is a
--     push function's prologue (`z-pro`); past its `l-room` the zone is `z-in` up to the next entry; else `z-out`;
--   * `creds`, one scan backward: a keep needs one word more than what follows, a pop one less, a top call one at least,
--     a jump what its label needs (the label's credit as the scan saw it), a return none.
--
-- Nothing is proved about the tables: what the certificate needs is only that the rules hold at them, and `okAt`
-- checks exactly those (`fallC`, `jumpC`, `entryC`, `outC`, `proC`, `inC`, each with its soundness lemma).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Codegen.PushCheck {FS : FrameSemantics} where

open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; room
        ; instr-ctrl; instr-load; instr-store; instr-reg-op; instr-room; instr-list; instr-call-closure; instr-sigop
        ; instr-save-closure-reg; instr-alloc-heap; instr-free-heap; instr-free-chain
        ; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code
        ; l-take; l-give; l-bump; l-bumpt; l-fits; l-room; l-link; l-next
        ; c-entry; c-start; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; c-ret; c-call-fn; c-leave
        ; c-push; c-pop; c-push-at; c-keep; c-call-top)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_)
open import Once.Spec.Name using (CanonicalName)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_; T)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤ᵇ_; _⊔_; _∸_; _+_; s≤s)
open import Data.Nat.Properties using (≤ᵇ⇒≤; +-identityʳ; +-suc; n≤0⇒n≡0; m+[n∸m]≡n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Codegen.StackDepth
  using (sigop-need; Kind; kind; falls-k; jumps-k; k-call; k-clo; k-sig; k-entry; k-label; k-jump; k-branch; k-ret; k-start
        ; k-none; k-top)
open import Once.CCC.Codegen.PushZones {FS}
  using (Zone; z-out; z-pro; z-in; inPlain; pushOnly; ProI; pro-entry; pro-room; pro-lroom; pro-open; InI; OutI; ZoneRules
        ; PushCert; OwedI; OwedX; BumpI; clears)
open FlatMachine {FS} using (fetch; find-label; find-fn)
import Data.Nat.Show
import Data.String
open import Data.String using (String)

------------------------------------------------------------------------
-- Bool and zone helpers
------------------------------------------------------------------------
private
  ∧₁ : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧₁ {true} _ = refl

  ∧₂ : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧₂ {true} e = e

  -- "if c then d": what a rule asks only where its premise holds
  imp : Bool → Bool → Bool
  imp c d = if c then d else true

  imp-e : ∀ {c d} → imp c d ≡ true → c ≡ true → d ≡ true
  imp-e {true} e _ = e

  not-e : ∀ {a} → not a ≡ true → a ≡ false
  not-e {false} _ = refl

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  leb : ∀ {m n} → (m ≤ᵇ n) ≡ true → m ≤ n
  leb {m} {n} e = ≤ᵇ⇒≤ m n (subst T (sym e) tt)

_==Z_ : Zone → Zone → Bool
z-out ==Z z-out = true
z-pro ==Z z-pro = true
z-in  ==Z z-in  = true
{-# CATCHALL #-}
_ ==Z _ = false

==Z-ok : ∀ a b → (a ==Z b) ≡ true → a ≡ b
==Z-ok z-out z-out _ = refl
==Z-ok z-pro z-pro _ = refl
==Z-ok z-in  z-in  _ = refl
==Z-ok z-out z-pro ()
==Z-ok z-out z-in  ()
==Z-ok z-pro z-out ()
==Z-ok z-pro z-in  ()
==Z-ok z-in  z-out ()
==Z-ok z-in  z-pro ()

isOut isPro isIn notPro notIn : Zone → Bool
isOut z = z ==Z z-out
isPro z = z ==Z z-pro
isIn  z = z ==Z z-in
notPro z = not (isPro z)
notIn  z = not (isIn z)

notIn-ok : ∀ z → notIn z ≡ true → z ≡ z-out ⊎ z ≡ z-pro
notIn-ok z-out _ = inj₁ refl
notIn-ok z-pro _ = inj₂ refl
notIn-ok z-in  ()

notPro-of : ∀ z → z ≡ z-out ⊎ z ≡ z-in → notPro z ≡ true
notPro-of .z-out (inj₁ refl) = refl
notPro-of .z-in  (inj₂ refl) = refl

isLroom : AbstractInstr → Bool
isLroom (instr-list (l-room _)) = true
{-# CATCHALL #-}
isLroom _ = false

isR0 : ℕ → ℕ → Bool
isR0 zero zero = true
{-# CATCHALL #-}
isR0 _ _ = false

------------------------------------------------------------------------
-- THE TABLES
------------------------------------------------------------------------

-- a prologue ahead: zero checks up to an `l-room`
proAhead : List AbstractInstr → Bool
proAhead (instr-room (room zero zero) ∷ is) = proAhead is
proAhead (instr-list (l-room _) ∷ _)        = true
{-# CATCHALL #-}
proAhead _                                  = false

-- (the other tree walks W1) …or a walk's: a zero check, and a checked push before the next entry
pushesOn : List AbstractInstr → Bool
pushesOn []                                = false
pushesOn (instr-ctrl (c-entry _ _) ∷ _)    = false
pushesOn (instr-ctrl (c-push _) ∷ _)       = true
pushesOn (instr-ctrl (c-push-at _ _) ∷ _)  = true
-- (D929) …or a recursion's whose parameter is moved, or stored, before its `l-room`
pushesOn (instr-ctrl (c-keep _) ∷ _)       = true
pushesOn (instr-ctrl (c-call-top _) ∷ _)   = true
{-# CATCHALL #-}
pushesOn (_ ∷ is)                          = pushesOn is

walkAhead : List AbstractInstr → Bool
walkAhead (instr-room (room zero zero) ∷ is) = pushesOn is
{-# CATCHALL #-}
walkAhead _                                  = false

-- …a walk's region opens past its last zero check (no `l-room` follows)
opens : List AbstractInstr → Bool
opens (instr-room (room zero zero) ∷ _) = false
opens (instr-list (l-room _) ∷ _)       = false
{-# CATCHALL #-}
opens _                                 = true

-- the zone of an instruction, given the zone falling into it (an entry starts its own)
zoneHere : Zone → AbstractInstr → List AbstractInstr → Zone
zoneHere _ (instr-ctrl (c-entry _ _))       is = if proAhead is ∨ walkAhead is then z-pro else z-out
{-# CATCHALL #-}
zoneHere z _                                _  = z

-- …and the zone it hands on (a prologue's `l-room` opens the region; a walk's last zero check, W1)
zoneNext : Zone → AbstractInstr → List AbstractInstr → Zone
zoneNext z-pro (instr-list (l-room _))       _  = z-in
zoneNext z-pro (instr-room (room zero zero)) is = if opens is then z-in else z-pro
{-# CATCHALL #-}
zoneNext z     _                             _  = z

zones : Zone → List AbstractInstr → List Zone
zones _ []       = []
zones z (i ∷ is) = zs (zoneHere z i is) i is
  where
    zs : Zone → AbstractInstr → List AbstractInstr → List Zone
    zs h i′ is′ = h ∷ zones (zoneNext h i′ is′) is′

-- the credit, backward: the labels seen (later in the image) with their credit
Lbls : Set
Lbls = List (LabelId × ℕ)

look : Lbls → LabelId → ℕ
look []            _ = 0
look ((m , c) ∷ L) ℓ = if m ≡ᵇᴵ ℓ then c else look L ℓ

-- (D929) the frame a called function's entry reserves: an in-region call leaves room for it past its return word
entryFrame : Maybe AbstractInstr → ℕ
entryFrame (just (instr-ctrl (c-entry _ b))) = b
{-# CATCHALL #-}
entryFrame _                                 = 0

frameAt : AbstractTrace → CanonicalName → ℕ
frameAt prog f = at (find-fn prog f)
  where at : Maybe ℕ → ℕ
        at (just j) = entryFrame (fetch prog j)
        at nothing  = 0

credStep : (CanonicalName → ℕ) → Lbls → ℕ → AbstractInstr → ℕ
credStep F L n (instr-ctrl (c-keep _))                = suc n
credStep F L n (instr-ctrl (c-pop _))                 = n ∸ 1
credStep F L n (instr-ctrl (c-push _))                = 0
credStep F L n (instr-ctrl (c-push-at _ _))           = 0
credStep F L n (instr-ctrl (c-call-top f))            = suc (F f) ⊔ n
credStep F L n (instr-ctrl (c-jmp ℓ))                 = look L ℓ
credStep F L n (instr-ctrl (c-branch-tag-zero ℓ))     = look L ℓ ⊔ n
credStep F L n (instr-ctrl (c-branch-reg _ _ ℓ))      = look L ℓ ⊔ n
credStep F L n (instr-ctrl (c-ret _))                 = 0
-- (plan 0.159 step 4a) an entry's: the frame it reserves; before a check none is owed; a SigOp's call needs its callee's
credStep F L n (instr-ctrl (c-entry _ b))             = b
credStep F L n (instr-list (l-room _))                = 0
credStep F L n (instr-sigop si)                       = sigop-need (FrameSemantics.fs-rooms FS) si ⊔ n
{-# CATCHALL #-}
credStep F L n _                                      = n

addL : Lbls → ℕ → AbstractInstr → Lbls
addL L c (instr-ctrl (c-label ℓ)) = (ℓ , c) ∷ L
{-# CATCHALL #-}
addL L _ _                        = L

record Back : Set where
  constructor back
  field
    lbls : Lbls
    top  : ℕ
    tbl  : List ℕ

backStep : (CanonicalName → ℕ) → AbstractInstr → Back → Back
backStep F i (back L n t) = at (credStep F L n i)
  where at : ℕ → Back
        at c = back (addL L c i) c (c ∷ t)

creds : (CanonicalName → ℕ) → List AbstractInstr → Back
creds F []       = back [] 0 []
creds F (i ∷ is) = backStep F i (creds F is)

-- (D929) THE BUMP TABLE: a function's, one value all through it: a cell bumped before the next entry
isBumpt : AbstractInstr → Bool
isBumpt (instr-list (l-bumpt _ _)) = true
{-# CATCHALL #-}
isBumpt _                          = false

calleeOf : AbstractInstr → Maybe CanonicalName
calleeOf (instr-ctrl (c-call-top f)) = just f
{-# CATCHALL #-}
calleeOf _                           = nothing

bumpsOn : List AbstractInstr → Bool
bumpsOn []                             = false
bumpsOn (instr-ctrl (c-entry _ _) ∷ _) = false
{-# CATCHALL #-}
bumpsOn (i ∷ is)                       = isBumpt i ∨ bumpsOn is

bumpHere : Bool → AbstractInstr → List AbstractInstr → Bool
bumpHere _ (instr-ctrl (c-entry _ _)) is = bumpsOn is
{-# CATCHALL #-}
bumpHere b _                          _  = b

bumps : Bool → List AbstractInstr → List Bool
bumps _ []       = []
bumps b (i ∷ is) = at (bumpHere b i is)
  where at : Bool → List Bool
        at h = h ∷ bumps h is

-- (D833 option a) THE OWED TABLE, forward: past a bump the frontier may be above the limit, up to an l-fits. Per
-- function: clear at an entry and past l-fits, set past l-bumpt; at a label, what falls in or what the jumps to it
-- carried (the previous pass's map); a return or a jump does not fall. Passes by fuel, each only raising a label's
-- value; nothing is proved of the table, its rules are checked (`owedI`).
LblsB : Set
LblsB = List (LabelId × Bool)

lookB : LblsB → LabelId → Bool
lookB []            _ = false
lookB ((m , b) ∷ L) ℓ = ((m ≡ᵇᴵ ℓ) ∧ b) ∨ lookB L ℓ

owedNext : Bool → AbstractInstr → Bool
owedNext _ (instr-list (l-bumpt _ _)) = true
owedNext _ (instr-list l-fits)        = false
owedNext _ (instr-ctrl (c-ret _))     = false
owedNext _ (instr-ctrl (c-jmp _))     = false
{-# CATCHALL #-}
owedNext o _                          = o

owedHere : LblsB → Bool → AbstractInstr → Bool
owedHere M o (instr-ctrl (c-label ℓ))   = o ∨ lookB M ℓ
owedHere M _ (instr-ctrl (c-entry _ _)) = false
{-# CATCHALL #-}
owedHere M o _                          = o

owedJump : Bool → AbstractInstr → LblsB → LblsB
owedJump o (instr-ctrl (c-jmp ℓ))             J = (ℓ , o) ∷ J
owedJump o (instr-ctrl (c-branch-tag-zero ℓ)) J = (ℓ , o) ∷ J
owedJump o (instr-ctrl (c-branch-reg _ _ ℓ))  J = (ℓ , o) ∷ J
{-# CATCHALL #-}
owedJump o _                                  J = J

record Fwd : Set where
  constructor fwd
  field
    tblO : List Bool
    jmps : LblsB

owedPass : LblsB → Bool → List AbstractInstr → Fwd
owedPass M o []       = fwd [] []
owedPass M o (i ∷ is) = at (owedHere M o i)
  where at : Bool → Fwd
        at h = let r = owedPass M (owedNext h i) is in fwd (h ∷ Fwd.tblO r) (owedJump h i (Fwd.jmps r))

owedIter : ℕ → LblsB → List AbstractInstr → List Bool
owedIter zero    M is = Fwd.tblO (owedPass M false is)
owedIter (suc n) M is = owedIter n (Fwd.jmps (owedPass M false is)) is

-- (a pass a label: the labels' count bounds the passes a fixpoint takes)
nLabels : List AbstractInstr → ℕ
nLabels []                             = 0
nLabels (instr-ctrl (c-label _) ∷ is)  = suc (nLabels is)
{-# CATCHALL #-}
nLabels (_ ∷ is)                       = nLabels is

lookupD : ∀ {A : Set} → A → List A → ℕ → A
lookupD d []       _       = d
lookupD d (x ∷ _)  zero    = x
lookupD d (_ ∷ xs) (suc n) = lookupD d xs n

-- the four tables of an image
record Tables : Set where
  constructor tables
  field
    zoneT : List Zone
    credT : List ℕ
    bumpT : List Bool
    owedT : List Bool

tablesOf : AbstractTrace → Tables
tablesOf prog = tables (zones z-out prog) (Back.tbl (creds (frameAt prog) prog)) (bumps false prog) (owedIter (nLabels prog) [] prog)

------------------------------------------------------------------------
-- THE CHECK, at one image and any tables (an argument, so that a run of the check computes them once, D930: nothing is
-- proved of them but that they pass)
------------------------------------------------------------------------
module At (prog : AbstractTrace) (ts : Tables) where

  Z : ℕ → Zone
  Z = lookupD z-out (Tables.zoneT ts)

  C : ℕ → ℕ
  C = lookupD 0 (Tables.credT ts)

  B : ℕ → Bool
  B = lookupD false (Tables.bumpT ts)

  O : ℕ → Bool
  O = lookupD false (Tables.owedT ts)

  -- a target's zone / credit, where the target is found
  jt : Maybe ℕ → Zone → Bool
  jt (just t) z = Z t ==Z z
  jt nothing  _ = true

  jt-ok : ∀ m t z → m ≡ just t → jt m z ≡ true → Z t ≡ z
  jt-ok .(just t) t z refl h = ==Z-ok (Z t) z h

  cl : Maybe ℕ → ℕ → Bool
  cl (just t) n = C t ≤ᵇ n
  cl nothing  _ = true

  cl-ok : ∀ m t n → m ≡ just t → cl m n ≡ true → C t ≤ n
  cl-ok .(just t) t n refl h = leb h

  -- control keeps its zone falling through (outside and past a prologue)
  fallC : ℕ → AbstractInstr → Bool
  fallC pc i = imp (falls-k (kind i) ∧ notPro (Z pc)) (Z (suc pc) ==Z Z pc)

  -- …and jumping
  jumpC : ℕ → Kind → Bool
  jumpC pc (k-jump m)   = jt (find-label prog m) (Z pc)
  jumpC pc (k-branch m) = jt (find-label prog m) (Z pc)
  {-# CATCHALL #-}
  jumpC pc _            = true

  -- an entry is never past a prologue
  entryC : ℕ → AbstractInstr → Bool
  entryC pc (instr-ctrl (c-entry _ _)) = notIn (Z pc)
  {-# CATCHALL #-}
  entryC pc _                          = true

  -- outside: no `l-room`, no push function's own step
  outC : ℕ → AbstractInstr → Bool
  outC pc i = imp (isOut (Z pc)) (not (isLroom i) ∧ not (pushOnly i))

  -- a prologue's instructions
  proI : ℕ → AbstractInstr → Bool
  proI pc (instr-ctrl (c-entry _ b))       = (Z (suc pc) ==Z z-pro) ∧ ((C (suc pc) ≤ᵇ 0) ∧ (b ≤ᵇ C pc))
  proI pc (instr-room (room zero zero))    = ((Z (suc pc) ==Z z-pro) ∧ (C (suc pc) ≤ᵇ 0)) ∨ ((Z (suc pc) ==Z z-in) ∧ (C (suc pc) ≤ᵇ 0))
  proI pc (instr-list (l-room n))          = (Z (suc pc) ==Z z-in) ∧ (C (suc pc) ≤ᵇ n)
  {-# CATCHALL #-}
  proI pc _                                = false

  proC : ℕ → AbstractInstr → Bool
  proC pc i = imp (isPro (Z pc)) (proI pc i)

  -- past it, against the credit
  keepsC : ℕ → Bool
  keepsC pc = C (suc pc) ≤ᵇ C pc

  inI : ℕ → AbstractInstr → Bool
  inI pc (instr-ctrl (c-keep _))             = suc (C (suc pc)) ≤ᵇ C pc
  inI pc (instr-ctrl (c-pop _))              = C (suc pc) ≤ᵇ suc (C pc)
  inI pc (instr-ctrl (c-push _))             = C (suc pc) ≤ᵇ 0
  inI pc (instr-ctrl (c-push-at _ _))        = C (suc pc) ≤ᵇ 0
  inI pc (instr-ctrl (c-call-top f))         = (1 ≤ᵇ C pc) ∧ (keepsC pc ∧ (jt (find-fn prog f) z-pro ∧ cl (find-fn prog f) (C pc ∸ 1)))
  inI pc (instr-ctrl (c-jmp ℓ))              = cl (find-label prog ℓ) (C pc)
  inI pc (instr-ctrl (c-branch-tag-zero ℓ))  = cl (find-label prog ℓ) (C pc) ∧ keepsC pc
  inI pc (instr-ctrl (c-branch-reg _ _ ℓ))   = cl (find-label prog ℓ) (C pc) ∧ keepsC pc
  inI pc (instr-ctrl (c-ret _))              = true
  inI pc (instr-room (room h s))             = isR0 h s ∧ keepsC pc
  inI pc (instr-list (l-bumpt _ _))          = C (suc pc) ≤ᵇ 0
  inI pc (instr-list l-fits)                 = keepsC pc
  inI pc (instr-list (l-room n))             = C (suc pc) ≤ᵇ n
  inI pc (instr-sigop si)                    = (sigop-need (FrameSemantics.fs-rooms FS) si ≤ᵇ C pc) ∧ keepsC pc
  {-# CATCHALL #-}
  inI pc i                                   = inPlain i ∧ keepsC pc

  inC : ℕ → AbstractInstr → Bool
  inC pc i = imp (isIn (Z pc)) (inI pc i)

  -- (D833 option a) the owed table's rules, in a region
  ot : Maybe ℕ → Bool → Bool
  ot (just t) o = imp o (O t)
  ot nothing  _ = true

  ot-ok : ∀ m t o → m ≡ just t → ot m o ≡ true → o ≡ true → O t ≡ true
  ot-ok .(just t) t o refl h e = imp-e h e

  owedX : ℕ → AbstractInstr → Bool
  owedX pc (instr-list (l-bumpt _ _))  = O (suc pc)
  owedX pc (instr-ctrl (c-ret _))      = not (O pc)
  owedX pc (instr-ctrl (c-call-top f)) = ot (find-fn prog f) (O pc)
  {-# CATCHALL #-}
  owedX pc _                           = true

  owedJ : ℕ → Kind → Bool
  owedJ pc (k-jump m)   = ot (find-label prog m) (O pc)
  owedJ pc (k-branch m) = ot (find-label prog m) (O pc)
  {-# CATCHALL #-}
  owedJ pc _            = true

  owedI : ℕ → AbstractInstr → Bool
  owedI pc i = imp (falls-k (kind i) ∧ not (clears i)) (imp (O pc) (O (suc pc))) ∧ (owedJ pc (kind i) ∧ owedX pc i)

  -- (D929) the bump table's rules, in a region
  bumpT : Maybe ℕ → ℕ → Bool
  bumpT (just t) pc = imp (B t) (B pc)
  bumpT nothing  _  = true

  bumpJ : ℕ → Kind → Bool
  bumpJ pc (k-jump m)   = bumpT (find-label prog m) pc
  bumpJ pc (k-branch m) = bumpT (find-label prog m) pc
  {-# CATCHALL #-}
  bumpJ pc _            = true

  bumpF : Maybe ℕ → ℕ → Bool
  bumpF (just j) pc = imp (B j) ((C (suc pc) ≤ᵇ 0) ∧ B (suc pc))
  bumpF nothing  _  = true

  bumpC : ℕ → Maybe CanonicalName → Bool
  bumpC pc (just f) = bumpF (find-fn prog f) pc
  bumpC pc nothing  = true

  bumpI : ℕ → AbstractInstr → Bool
  bumpI pc i = imp (falls-k (kind i)) (imp (B (suc pc)) (B pc)) ∧ (bumpJ pc (kind i) ∧ (imp (isBumpt i) (B pc) ∧ bumpC pc (calleeOf i)))

  owedC : ℕ → AbstractInstr → Bool
  owedC pc i = imp (not (isOut (Z pc))) (owedI pc i ∧ bumpI pc i)

  okAt0 : ℕ → AbstractInstr → Bool
  okAt0 pc i = fallC pc i ∧ (jumpC pc (kind i) ∧ (entryC pc i ∧ (outC pc i ∧ (proC pc i ∧ inC pc i))))

  okAt : ℕ → AbstractInstr → Bool
  okAt pc i = okAt0 pc i ∧ owedC pc i

  ----------------------------------------------------------------------
  -- each check, sound
  ----------------------------------------------------------------------
  jumpS : ∀ pc k → jumpC pc k ≡ true → ∀ ℓ t → jumps-k k ℓ → find-label prog ℓ ≡ just t → Z t ≡ Z pc
  jumpS pc (k-jump m)   h .m t refl fl = jt-ok (find-label prog m) t (Z pc) fl h
  jumpS pc (k-branch m) h .m t refl fl = jt-ok (find-label prog m) t (Z pc) fl h
  jumpS pc (k-call _)    _ ℓ t () _
  jumpS pc k-clo         _ ℓ t () _
  jumpS pc (k-sig _)     _ ℓ t () _
  jumpS pc (k-entry _ _) _ ℓ t () _
  jumpS pc (k-label _)   _ ℓ t () _
  jumpS pc k-ret         _ ℓ t () _
  jumpS pc (k-start _)   _ ℓ t () _
  jumpS pc k-none        _ ℓ t () _
  jumpS pc k-top         _ ℓ t () _

  proS : ∀ pc i → proI pc i ≡ true → ProI prog Z C pc i
  proS pc (instr-ctrl (c-entry e b))    h =
    pro-entry e b (==Z-ok _ _ (∧₁ h)) (n≤0⇒n≡0 (leb (∧₁ (∧₂ {Z (suc pc) ==Z z-pro} h)))) (leb (∧₂ {C (suc pc) ≤ᵇ 0} (∧₂ {Z (suc pc) ==Z z-pro} h)))
  proS pc (instr-room (room zero zero)) h = or ((Z (suc pc) ==Z z-pro) ∧ (C (suc pc) ≤ᵇ 0)) refl
    where
      or : ∀ b → ((Z (suc pc) ==Z z-pro) ∧ (C (suc pc) ≤ᵇ 0)) ≡ b → ProI prog Z C pc (instr-room (room zero zero))
      or true  e = pro-room (==Z-ok _ _ (∧₁ e)) (n≤0⇒n≡0 (leb (∧₂ {Z (suc pc) ==Z z-pro} e)))
      or false e = pro-open (==Z-ok _ _ (∧₁ h′)) (n≤0⇒n≡0 (leb (∧₂ {Z (suc pc) ==Z z-in} h′)))
        where h′ = trans (sym (cong (_∨ ((Z (suc pc) ==Z z-in) ∧ (C (suc pc) ≤ᵇ 0))) e)) h
  proS pc (instr-list (l-room n))       h = pro-lroom n (==Z-ok _ _ (∧₁ h)) (leb (∧₂ {Z (suc pc) ==Z z-in} h))
  proS pc (instr-room (room (suc _) _))        ()
  proS pc (instr-room (room zero (suc _)))     ()
  proS pc (instr-ctrl (c-label _))             ()
  proS pc (instr-ctrl (c-jmp _))               ()
  proS pc (instr-ctrl (c-branch-tag-zero _))   ()
  proS pc (instr-ctrl (c-branch-reg _ _ _))    ()
  proS pc (instr-ctrl (c-ret _))               ()
  proS pc (instr-ctrl (c-call-fn _))           ()
  proS pc (instr-ctrl (c-start _ _))           ()
  proS pc (instr-ctrl c-leave)                 ()
  proS pc (instr-ctrl (c-push _))              ()
  proS pc (instr-ctrl (c-pop _))               ()
  proS pc (instr-ctrl (c-push-at _ _))         ()
  proS pc (instr-ctrl (c-keep _))              ()
  proS pc (instr-ctrl (c-call-top _))          ()
  proS pc (instr-list (l-take _ _))            ()
  proS pc (instr-list (l-give _ _))            ()
  proS pc (instr-list (l-bump _ _))            ()
  proS pc (instr-list (l-bumpt _ _))           ()
  proS pc (instr-list l-fits)                  ()
  proS pc (instr-list (l-link _ _))            ()
  proS pc (instr-list (l-next _ _))            ()
  proS pc (instr-load _ _)                     ()
  proS pc (instr-store _ _)                    ()
  proS pc instr-call-closure                   ()
  proS pc (instr-sigop _)                      ()
  proS pc instr-save-closure-reg               ()
  proS pc (instr-alloc-heap _ _)               ()
  proS pc (instr-reg-op _)                     ()
  proS pc (instr-free-heap _)                  ()
  proS pc (instr-free-chain _ _ _)             ()

  private
    plain : ∀ pc i → inPlain i ∧ keepsC pc ≡ true → inPlain i ≡ true × C (suc pc) ≤ C pc
    plain pc i h = ∧₁ h , leb (∧₂ {inPlain i} h)

    r0-ok : ∀ h s → isR0 h s ≡ true → room h s ≡ room 0 0
    r0-ok zero zero _ = refl
    r0-ok zero (suc _) ()
    r0-ok (suc _) _ ()

  inS : ∀ pc i → inI pc i ≡ true → InI prog Z C pc i
  inS pc (instr-ctrl (c-keep _))  h = leb h
  inS pc (instr-ctrl (c-pop _))   h = leb h
  inS pc (instr-ctrl (c-call-top f)) h =
    leb (∧₁ h) , leb (∧₁ (∧₂ {1 ≤ᵇ C pc} h))
    , λ j e → let both = ∧₂ {keepsC pc} (∧₂ {1 ≤ᵇ C pc} h) in
        jt-ok (find-fn prog f) j z-pro e (∧₁ both)
        , subst (suc (C j) ≤_) (m+[n∸m]≡n (leb {1} {C pc} (∧₁ h)))
            (s≤s (cl-ok (find-fn prog f) j (C pc ∸ 1) e (∧₂ {jt (find-fn prog f) z-pro} both)))
  inS pc (instr-ctrl (c-jmp ℓ))   h = λ t e → cl-ok (find-label prog ℓ) t (C pc) e h
  inS pc (instr-ctrl (c-branch-tag-zero ℓ)) h =
    (λ t e → cl-ok (find-label prog ℓ) t (C pc) e (∧₁ h)) , leb (∧₂ {cl (find-label prog ℓ) (C pc)} h)
  inS pc (instr-ctrl (c-branch-reg _ _ ℓ)) h =
    (λ t e → cl-ok (find-label prog ℓ) t (C pc) e (∧₁ h)) , leb (∧₂ {cl (find-label prog ℓ) (C pc)} h)
  inS pc (instr-ctrl (c-ret _))   _ = tt
  inS pc (instr-room (room hh s)) h = r0-ok hh s (∧₁ h) , leb (∧₂ {isR0 hh s} h)
  inS pc (instr-ctrl (c-label ℓ))        h = plain pc (instr-ctrl (c-label ℓ)) h
  inS pc (instr-ctrl (c-entry e b))      h = plain pc (instr-ctrl (c-entry e b)) h
  inS pc (instr-ctrl (c-call-fn g))      h = plain pc (instr-ctrl (c-call-fn g)) h
  inS pc (instr-ctrl (c-start b r))      h = plain pc (instr-ctrl (c-start b r)) h
  inS pc (instr-ctrl c-leave)            h = plain pc (instr-ctrl c-leave) h
  inS pc (instr-ctrl (c-push r))         h = n≤0⇒n≡0 (leb h)
  inS pc (instr-ctrl (c-push-at r n))    h = n≤0⇒n≡0 (leb h)
  inS pc (instr-list (l-bumpt _ _))      h = n≤0⇒n≡0 (leb h)
  inS pc (instr-list l-fits)             h = leb h
  inS pc (instr-list (l-take d k))       h = plain pc (instr-list (l-take d k)) h
  inS pc (instr-list (l-give d k))       h = plain pc (instr-list (l-give d k)) h
  inS pc (instr-list (l-bump d k))       h = plain pc (instr-list (l-bump d k)) h
  inS pc (instr-list (l-room n))         h = leb h
  inS pc (instr-list (l-link r w))       h = plain pc (instr-list (l-link r w)) h
  inS pc (instr-list (l-next r w))       h = plain pc (instr-list (l-next r w)) h
  inS pc (instr-load s r)                h = plain pc (instr-load s r) h
  inS pc (instr-store r p)               h = plain pc (instr-store r p) h
  inS pc instr-call-closure              h = plain pc instr-call-closure h
  inS pc (instr-sigop si)                h = leb (∧₁ h) , leb (∧₂ {sigop-need (FrameSemantics.fs-rooms FS) si ≤ᵇ C pc} h)
  inS pc instr-save-closure-reg          h = plain pc instr-save-closure-reg h
  inS pc (instr-alloc-heap r n)          h = plain pc (instr-alloc-heap r n) h
  inS pc (instr-reg-op o)                h = plain pc (instr-reg-op o) h
  inS pc (instr-free-heap n)             h = plain pc (instr-free-heap n) h
  inS pc (instr-free-chain n f l)        h = plain pc (instr-free-chain n f l) h

  owedJS : ∀ pc k → owedJ pc k ≡ true → ∀ ℓ t → jumps-k k ℓ → find-label prog ℓ ≡ just t → O pc ≡ true → O t ≡ true
  owedJS pc (k-jump m)   h .m t refl fl = ot-ok (find-label prog m) t (O pc) fl h
  owedJS pc (k-branch m) h .m t refl fl = ot-ok (find-label prog m) t (O pc) fl h

  owedXS : ∀ pc i → owedX pc i ≡ true → OwedX prog Z C O pc i
  owedXS pc (instr-list (l-bumpt _ _)) h = h
  owedXS pc (instr-ctrl (c-ret _))     h = not-e h
  owedXS pc (instr-ctrl (c-call-top f)) h =
    λ j e → ot-ok (find-fn prog f) j (O pc) e h
  owedXS pc (instr-ctrl (c-label _))      _ = tt
  owedXS pc (instr-ctrl (c-entry _ _))    _ = tt
  owedXS pc (instr-ctrl (c-jmp _))        _ = tt
  owedXS pc (instr-ctrl (c-branch-tag-zero _)) _ = tt
  owedXS pc (instr-ctrl (c-branch-reg _ _ _))  _ = tt
  owedXS pc (instr-ctrl (c-call-fn _))    _ = tt
  owedXS pc (instr-ctrl (c-start _ _))    _ = tt
  owedXS pc (instr-ctrl c-leave)          _ = tt
  owedXS pc (instr-ctrl (c-push _))       _ = tt
  owedXS pc (instr-ctrl (c-pop _))        _ = tt
  owedXS pc (instr-ctrl (c-push-at _ _))  _ = tt
  owedXS pc (instr-ctrl (c-keep _))       _ = tt
  owedXS pc (instr-list (l-take _ _))     _ = tt
  owedXS pc (instr-list (l-give _ _))     _ = tt
  owedXS pc (instr-list (l-bump _ _))     _ = tt
  owedXS pc (instr-list (l-room _))       _ = tt
  owedXS pc (instr-list (l-link _ _))     _ = tt
  owedXS pc (instr-list (l-next _ _))     _ = tt
  owedXS pc (instr-list l-fits)           _ = tt
  owedXS pc (instr-load _ _)              _ = tt
  owedXS pc (instr-store _ _)             _ = tt
  owedXS pc instr-call-closure            _ = tt
  owedXS pc (instr-sigop _)               _ = tt
  owedXS pc instr-save-closure-reg        _ = tt
  owedXS pc (instr-alloc-heap _ _)        _ = tt
  owedXS pc (instr-reg-op _)              _ = tt
  owedXS pc (instr-free-heap _)           _ = tt
  owedXS pc (instr-free-chain _ _ _)      _ = tt
  owedXS pc (instr-room _)                _ = tt

  owedS : ∀ pc i → owedI pc i ≡ true → OwedI prog Z C O pc i
  owedS pc i h =
    (λ fl cl → imp-e (imp-e (∧₁ h) (∧-intro fl (not-f cl))))
    , owedJS pc (kind i) (∧₁ (∧₂ {imp (falls-k (kind i) ∧ not (clears i)) (imp (O pc) (O (suc pc)))} h))
    , owedXS pc i (∧₂ {owedJ pc (kind i)} (∧₂ {imp (falls-k (kind i) ∧ not (clears i)) (imp (O pc) (O (suc pc)))} h))
    where
      ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
      ∧-intro refl refl = refl
      not-f : ∀ {a} → a ≡ false → not a ≡ true
      not-f refl = refl

  -- (D929) …and the bump table's
  bumpTS : ∀ m t pc → m ≡ just t → bumpT m pc ≡ true → B t ≡ true → B pc ≡ true
  bumpTS .(just t) t pc refl h = imp-e h

  bumpJS : ∀ pc k → bumpJ pc k ≡ true → ∀ ℓ t → jumps-k k ℓ → find-label prog ℓ ≡ just t → B t ≡ true → B pc ≡ true
  bumpJS pc (k-jump m)   h .m t refl fl = bumpTS (find-label prog m) t pc fl h
  bumpJS pc (k-branch m) h .m t refl fl = bumpTS (find-label prog m) t pc fl h

  bumpFS : ∀ m j pc → m ≡ just j → bumpF m pc ≡ true → B j ≡ true → C (suc pc) ≡ 0 × B (suc pc) ≡ true
  bumpFS .(just j) j pc refl h b = let r = imp-e h b in n≤0⇒n≡0 (leb (∧₁ r)) , ∧₂ {C (suc pc) ≤ᵇ 0} r

  bumpS : ∀ pc i → bumpI pc i ≡ true → BumpI prog C B pc i
  bumpS pc i h = (λ fl → imp-e (imp-e (∧₁ h) fl)) , bumpJS pc (kind i) (∧₁ h₂)
    , (λ d n e → imp-e (∧₁ h₃) (cong isBumpt e))
    , (λ f j e fe → bumpFS (find-fn prog f) j pc fe (subst (λ c → bumpC pc c ≡ true) (cong calleeOf e) (∧₂ {imp (isBumpt i) (B pc)} h₃)))
    where h₂ = ∧₂ {imp (falls-k (kind i)) (imp (B (suc pc)) (B pc))} h
          h₃ = ∧₂ {bumpJ pc (kind i)} h₂

  -- the check over every pc
  allFrom : (ℕ → AbstractInstr → Bool) → ℕ → AbstractTrace → Bool
  allFrom c n []       = true
  allFrom c n (i ∷ is) = c n i ∧ allFrom c (suc n) is

  allFrom-at : ∀ (c : ℕ → AbstractInstr → Bool) n (p : AbstractTrace) pc i
             → allFrom c n p ≡ true → fetch p pc ≡ just i → c (n + pc) i ≡ true
  allFrom-at c n []       pc       i h ()
  allFrom-at c n (j ∷ is) zero     i h refl = subst (λ x → c x j ≡ true) (sym (+-identityʳ n)) (∧₁ h)
  allFrom-at c n (j ∷ is) (suc pc) i h f =
    subst (λ x → c x i ≡ true) (sym (+-suc n pc)) (allFrom-at c (suc n) is pc i (∧₂ {c n j} h) f)

-- ★ THE DECISION, and the certificate it gives
pushOK? : AbstractTrace → Bool
pushOK? prog = okAll (tablesOf prog)
  where okAll : Tables → Bool
        okAll ts = At.allFrom prog ts (At.okAt prog ts) 0 prog

pushCert : ∀ prog → pushOK? prog ≡ true → PushCert prog
pushCert prog ok = record
  { zone  = Z
  ; cred  = C
  ; rules = record
      { z-fall  = λ pc i f fl o → ==Z-ok _ _ (imp-e (fall pc i f) (fl-pre pc i fl o))
      ; z-jump  = λ pc i ℓ t f j fl → jumpS pc (kind i) (∧₁ (∧₂ {fallC pc i} (at pc i f))) ℓ t j fl
      ; z-entry = λ pc e b f → notIn-ok (Z pc) (entry pc (instr-ctrl (c-entry e b)) f)
      ; z-out-i = λ pc i f e → out-i pc i f e
      ; z-pro-i = λ pc i f e → proS pc i (imp-e (pro pc i f) (cong isPro e))
      ; z-in-i  = λ pc i f e → inS pc i (imp-e (in′ pc i f) (cong isIn e))
      }
  ; owed    = O
  ; o-rules = λ pc i f nz → owedS pc i (∧₁ (imp-e (ow pc i f) (not-out (Z pc) nz)))
  ; bmp     = B
  ; b-rules = λ pc i f nz → bumpS pc i (∧₂ {owedI pc i} (imp-e (ow pc i f) (not-out (Z pc) nz)))
  }
  where
    open At prog (tablesOf prog)
    at′ : ∀ pc i → fetch prog pc ≡ just i → okAt pc i ≡ true
    at′ pc i f = allFrom-at okAt 0 prog pc i ok f
    at : ∀ pc i → fetch prog pc ≡ just i → okAt0 pc i ≡ true
    at pc i f = ∧₁ (at′ pc i f)
    ow : ∀ pc i → fetch prog pc ≡ just i → owedC pc i ≡ true
    ow pc i f = ∧₂ {okAt0 pc i} (at′ pc i f)
    not-out : ∀ z → (z ≡ z-out → ⊥) → not (isOut z) ≡ true
    not-out z-out n = ⊥-elim (n refl)
    not-out z-pro _ = refl
    not-out z-in  _ = refl
    fall : ∀ pc i → fetch prog pc ≡ just i → fallC pc i ≡ true
    fall pc i f = ∧₁ (at pc i f)
    rest : ∀ pc i → fetch prog pc ≡ just i → entryC pc i ∧ (outC pc i ∧ (proC pc i ∧ inC pc i)) ≡ true
    rest pc i f = ∧₂ {jumpC pc (kind i)} (∧₂ {fallC pc i} (at pc i f))
    entry : ∀ pc i → fetch prog pc ≡ just i → entryC pc i ≡ true
    entry pc i f = ∧₁ (rest pc i f)
    rest2 : ∀ pc i → fetch prog pc ≡ just i → proC pc i ∧ inC pc i ≡ true
    rest2 pc i f = ∧₂ {outC pc i} (∧₂ {entryC pc i} (rest pc i f))
    outc : ∀ pc i → fetch prog pc ≡ just i → outC pc i ≡ true
    outc pc i f = ∧₁ (∧₂ {entryC pc i} (rest pc i f))
    pro : ∀ pc i → fetch prog pc ≡ just i → proC pc i ≡ true
    pro pc i f = ∧₁ (rest2 pc i f)
    in′ : ∀ pc i → fetch prog pc ≡ just i → inC pc i ≡ true
    in′ pc i f = ∧₂ {proC pc i} (rest2 pc i f)
    fl-pre : ∀ pc i → falls-k (kind i) ≡ true → Z pc ≡ z-out ⊎ Z pc ≡ z-in → falls-k (kind i) ∧ notPro (Z pc) ≡ true
    fl-pre pc i fl o = subst (λ x → x ∧ notPro (Z pc) ≡ true) (sym fl) (notPro-of (Z pc) o)
    out-i : ∀ pc i → fetch prog pc ≡ just i → Z pc ≡ z-out → OutI prog Z C i
    out-i pc i f e = (λ n q → t≢f (trans (sym (cong isLroom q)) (not-e (∧₁ both)))) , not-e (∧₂ {not (isLroom i)} both)
      where both : not (isLroom i) ∧ not (pushOnly i) ≡ true
            both = imp-e (outc pc i f) (cong isOut e)

------------------------------------------------------------------------
-- WHY NOT (for the report, `Driver.pushLines`): the first pc the check refuses, its neighbours and the rules it fails
------------------------------------------------------------------------
private
  showN : ℕ → String
  showN = Data.Nat.Show.show

  showZ : Zone → String
  showZ z-out = "out"
  showZ z-pro = "pro"
  showZ z-in  = "in"

  tagC : Once.CCC.Machine.SMCore.FlatCtrl → String
  tagC (c-label ℓ)             = "label"
  tagC (c-jmp ℓ)               = "jmp"
  tagC (c-branch-tag-zero ℓ)   = "btz"
  tagC (c-branch-reg _ _ ℓ)    = "breg"
  tagC (c-entry _ b)           = "entry/" Data.String.++ showN b
  tagC (c-ret _)               = "ret"
  tagC (c-call-fn _)           = "call"
  tagC (c-start _ _)           = "start"
  tagC c-leave                 = "leave"
  tagC (c-push _)              = "push"
  tagC (c-pop _)               = "pop"
  tagC (c-push-at _ _)         = "push-at"
  tagC (c-keep _)              = "keep"
  tagC (c-call-top _)          = "call-top"

  tagL : Once.CCC.Machine.SMCore.ListOp → String
  tagL (l-take _ _)  = "l-take"
  tagL (l-give _ _)  = "l-give"
  tagL (l-bump _ _)  = "l-bump"
  tagL (l-bumpt _ _) = "l-bumpt"
  tagL l-fits        = "l-fits"
  tagL (l-room n)    = "l-room/" Data.String.++ showN n
  tagL (l-link _ _)  = "l-link"
  tagL (l-next _ _)  = "l-next"

  tagI : AbstractInstr → String
  tagI (instr-load s _)          = "load/" Data.String.++ tagS s
    where tagS : Once.CCC.Machine.SMCore.Src → String
          tagS (s-reg _)       = "reg"
          tagS (s-word _)      = "word"
          tagS (s-addr-slot _) = "addr-slot"
          tagS (s-addr-at _ _) = "addr-at"
          tagS (s-tag _)       = "tag"
          tagS (s-const _ _)   = "const"
          tagS (s-code _)      = "code"
  tagI (instr-store _ _)         = "store"
  tagI instr-call-closure        = "call-closure"
  tagI (instr-sigop _)           = "sigop"
  tagI instr-save-closure-reg    = "save-closure-reg"
  tagI (instr-alloc-heap _ _)    = "alloc-heap"
  tagI (instr-reg-op _)          = "reg-op"
  tagI (instr-ctrl c)            = tagC c
  tagI (instr-free-heap _)       = "free-heap"
  tagI (instr-free-chain _ _ _)  = "free-chain"
  tagI (instr-room (room h s))   = "room/" Data.String.++ showN h Data.String.++ "," Data.String.++ showN s
  tagI (instr-list l)            = tagL l

  yn1 : Bool → String → String
  yn1 true  _ = ""
  yn1 false s = " " Data.String.++ s

  around : AbstractTrace → Tables → ℕ → ℕ → String
  around prog ts pc zero    = ""
  around prog ts pc (suc k) = at (fetch prog pc) Data.String.++ around prog ts (suc pc) k
    where at : Maybe AbstractInstr → String
          at (just i) = " [" Data.String.++ showN pc Data.String.++ " " Data.String.++ tagI i
                        Data.String.++ " " Data.String.++ showZ (At.Z prog ts pc) Data.String.++ " c" Data.String.++ showN (At.C prog ts pc) Data.String.++ "]"
          at nothing  = ""

pushWhy : AbstractTrace → String
pushWhy prog = why (tablesOf prog)
  where
  why : Tables → String
  why ts = go 0 prog
   where
    open At prog ts
    go : ℕ → AbstractTrace → String
    go n []       = "ok"
    go n (i ∷ is) = if okAt n i then go (suc n) is else
      ("pc " Data.String.++ showN n Data.String.++ " fails:"
       Data.String.++ yn1 (fallC n i) "fall" Data.String.++ yn1 (jumpC n (kind i)) "jump" Data.String.++ yn1 (entryC n i) "entry"
       Data.String.++ yn1 (outC n i) "out" Data.String.++ yn1 (proC n i) "pro" Data.String.++ yn1 (inC n i) "in"
       Data.String.++ " around:" Data.String.++ around prog ts (n ∸ 4) 8)
