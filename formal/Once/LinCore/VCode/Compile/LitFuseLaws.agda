-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.LitFuseLaws — plan 0.159 P1: `LitFuse.Pass.fuse` RUNS AS THE IMAGE IT REWRITES.
--
-- The rewrite (`Fz`) keeps every instruction but a fired pair, `g := e(as) ; g := g + k` ↦ `g := e(as) + k ; g := g`,
-- four register ops the target computes inline, killing nothing, at operands it reads (`FzGood`, what the pass's test
-- gives at the frame semantics: `rsig-eq`, `rkill-eq`, `memop`). Each pair is two steps in both runs, which pass or
-- fault together (`gate-eq`), and end in the same state (`two-step`: register `g` written twice is written once, up to
-- function extensionality). Between them the runs differ in `g` alone (`Run.Rel`'s `r-mid`), and no run arrives there
-- but by the pair's first step: a jump or entry lands on a label or an entry, a return one past a call (`RunWF`'s
-- `RetMatch`), and none of these is a pair's first instruction. So the result's run is the original's, chain for chain
-- (`Run.steps-back`), sound where it is (`Run.sound-fwd`), with its events and control steps (`Run.events-same`,
-- `Run.ctrls-same`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics; fs-numerics; fs-ffi)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Once.CCC.Machine.SMCore using (RegOps; AbstractInstr)
import Once.SigOp.Info
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.LinCore.VCode.Compile.LitFuseLaws {FS : FrameSemantics} (m : Bool) (ro : RegOps) (size : AbstractInstr → ℕ)
  (memop : m ≡ FrameSemantics.fs-memop FS)
  (rsig-eq : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) ls → FrameSemantics.fs-rsig FS si ls ≡ (RegOps.inline ro si ∨ RegOps.inlineL ro si ls))
  (rkill-eq : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) ls → FrameSemantics.fs-rkill FS si ls ≡ RegOps.rkill ro si ls)
  where

open import Data.Nat.Base using (zero; suc; _≡ᵇ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.Integer.Base using (+_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; rk-ok)
open import Once.SigOp.Info using (SigOpInfo; mk-info'; blockV; effect)
open import Once.Spec.Type using (Base; ∅ₖ; b-Int; b-*)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Machine.IR using (MArithIR; aadd; alit; ainput; shape-as-type)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.Type using (fits-in-reg?; fits-int)
open import Once.LinCore.VCode.Compile.LitFuse
  using (Info; Blk; AddE; AddOp; IdOp; PlusV; pv; plusV; AddV; av; addV; plusI; dstP; module Pass)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Machine.ZeroFlag using (after; Guard; ZfGuard; forgets)
open import Once.CCC.Machine.FrameFree using (ImageI)
open import Once.Spec.Name using (CanonicalName)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.Adequacy.ArchCorrectness.FlatCore.RunWF
import Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive
import Once.IR.Semantics.Out
import Once.Postulates
import Data.Nat.Properties
import Data.Nat.Base
import Once.CCC.Label

open FlatMachine {FS}
open FlatState using (floc; fpc; falloc; fret)
open Pass m ro size
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_; Sound)

private
  M = FrameSemantics.fs-memop FS
  Im = FrameSemantics.fs-immop FS

------------------------------------------------------------------------
-- WHAT THE PASS'S TEST GIVES, at the frame semantics
------------------------------------------------------------------------

FzGood : AbstractInstr → Set
FzGood (instr-reg-op (r-sigop si as d)) =
  (FrameSemantics.fs-rsig FS si (ropndLits as) ≡ true) × ((FrameSemantics.fs-rkill FS si (ropndLits as) ≡ false) × (ropnds-fit M Im as ≡ true))
{-# CATCHALL #-}
FzGood _ = ⊥

private
  ∧-l : ∀ a b → (a ∧ b) ≡ true → a ≡ true
  ∧-l true  b e = refl
  ∧-l false b ()

  ∧-r : ∀ a b → (a ∧ b) ≡ true → b ≡ true
  ∧-r true  b e = e
  ∧-r false b ()

  not-t : ∀ b → not b ≡ true → b ≡ false
  not-t false _ = refl
  not-t true  ()

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

good-rs : ∀ {A B} (si : SigOpInfo A B) as d → good (instr-reg-op (r-sigop si as d)) ≡ true → FzGood (instr-reg-op (r-sigop si as d))
good-rs si as d e =
  trans (rsig-eq si (ropndLits as)) (∧-l a (b ∧ c) e)
  , trans (rkill-eq si (ropndLits as)) (not-t _ (∧-l b c (∧-r a (b ∧ c) e)))
  , ropnds-fit-mm M Im as (subst (λ x → ropnds-fit x x as ≡ true) memop (∧-r b c (∧-r a (b ∧ c) e)))
  where
    a = RegOps.inline ro si ∨ RegOps.inlineL ro si (ropndLits as)
    b = not (RegOps.rkill ro si (ropndLits as))
    c = ropnds-fit m m as

------------------------------------------------------------------------
-- THE REWRITE AS A RELATION
------------------------------------------------------------------------

data FzPair : AbstractInstr → AbstractInstr → AbstractInstr → AbstractInstr → Set where
  pair : ∀ {sh} n (e : MArithIR sh NInt) bA as g n₂ k
       → FzGood (Blk n e bA as g) → FzGood (AddOp n₂ g k) → FzGood (Blk n (aadd e (alit (+ k))) bA as g) → FzGood (IdOp n₂ g)
       → FzPair (Blk n e bA as g) (AddOp n₂ g k) (Blk n (aadd e (alit (+ k))) bA as g) (IdOp n₂ g)

data Fz : AbstractTrace → AbstractTrace → Set where
  fz-[] : Fz [] []
  fz-∷  : ∀ {i t t′} → Fz t t′ → Fz (i ∷ t) (i ∷ t′)
  fz-2  : ∀ {i j i′ j′ t t′} → FzPair i j i′ j′ → Fz t t′ → Fz (i ∷ j ∷ t) (i′ ∷ j′ ∷ t′)

private
  fire : ∀ {sh} n (e : MArithIR sh NInt) bA as g₁ n₂ g k t r₂ → g₁ ≡ g
       → fires (Blk n e bA as g₁) (AddOp n₂ g k) (Blk n (aadd e (alit (+ k))) bA as g₁) (IdOp n₂ g) ≡ true → Fz t r₂
       → Fz (Blk n e bA as g₁ ∷ AddOp n₂ g k ∷ t) (Blk n (aadd e (alit (+ k))) bA as g₁ ∷ IdOp n₂ g ∷ r₂)
  fire n e bA as g₁ n₂ .g₁ k t r₂ refl f h =
    fz-2 (pair n e bA as g₁ n₂ k (good-rs (Info n e bA) as (Gp g₁) (∧-l a b (∧-l (a ∧ b) R f)))
                                (good-rs (Info n₂ AddE (b-* b-Int b-Int)) (ro-reg (Gp g₁) ∷ ro-lit k ∷ []) (Gp g₁) (∧-r a b (∧-l (a ∧ b) R f)))
                                (good-rs (Info n (aadd e (alit (+ k))) bA) as (Gp g₁) (∧-l c d (∧-l (c ∧ d) z (∧-r (a ∧ b) R f))))
                                (good-rs (Info {shape-int} n₂ (ainput here-int) b-Int) (ro-reg (Gp g₁) ∷ []) (Gp g₁) (∧-r c d (∧-l (c ∧ d) z (∧-r (a ∧ b) R f))))) h
    where
      a = good (Blk n e bA as g₁)
      b = good (AddOp n₂ g₁ k)
      c = good (Blk n (aadd e (alit (+ k))) bA as g₁)
      d = good (IdOp n₂ g₁)
      z = Data.Nat.Base._<ᵇ_ (size (Blk n (aadd e (alit (+ k))) bA as g₁) Data.Nat.Base.+ size (IdOp n₂ g₁))
                             (size (Blk n e bA as g₁) Data.Nat.Base.+ size (AddOp n₂ g₁ k))
      R = (c ∧ d) ∧ z

  pairOf-fz : ∀ {i j} (p : PlusV i) (a : AddV j) t {r₂ r₁} → Fz t r₂ → Fz (j ∷ t) r₁ → Fz (i ∷ j ∷ t) (pairOf p a r₂ r₁)
  pairOf-fz (pv n e bA as g₁) (av n₂ g k) t {r₂} {r₁} h₂ h₁ = by _ refl
    where
      C : Bool
      C = (g₁ ≡ᵇ g) ∧ fires (Blk n e bA as g₁) (AddOp n₂ g k) (Blk n (aadd e (alit (+ k))) bA as g₁) (IdOp n₂ g)

      by : ∀ b → C ≡ b → Fz (Blk n e bA as g₁ ∷ AddOp n₂ g k ∷ t)
                             (if b then Blk n (aadd e (alit (+ k))) bA as g₁ ∷ IdOp n₂ g ∷ r₂ else Blk n e bA as g₁ ∷ r₁)
      by false c = fz-∷ h₁
      by true  c = fire n e bA as g₁ n₂ g k t r₂
                     (Data.Nat.Properties.≡ᵇ⇒≡ g₁ g (subst Data.Bool.Base.T (sym (∧-l (g₁ ≡ᵇ g) F c)) tt)) (∧-r (g₁ ≡ᵇ g) F c) h₂
        where
          F = fires (Blk n e bA as g₁) (AddOp n₂ g k) (Blk n (aadd e (alit (+ k))) bA as g₁) (IdOp n₂ g)

  pairAt-fz : ∀ i j (p : Maybe (PlusV i)) (a : Maybe (AddV j)) t {r₂ r₁} → Fz t r₂ → Fz (j ∷ t) r₁ → Fz (i ∷ j ∷ t) (pairAt i j p a r₂ r₁)
  pairAt-fz i j (just p) (just a) t h₂ h₁ = pairOf-fz p a t h₂ h₁
  pairAt-fz i j (just p) nothing  t h₂ h₁ = fz-∷ h₁
  pairAt-fz i j nothing  a        t h₂ h₁ = fz-∷ h₁

mutual
  -- ★ the pass is the relation
  fuse-fz : ∀ t → Fz t (fuse t)
  fuse-fz []      = fz-[]
  fuse-fz (i ∷ t) = fuseAt-fz i t

  fuseAt-fz : ∀ i t → Fz (i ∷ t) (fuseAt i t)
  fuseAt-fz i []      = fz-∷ fz-[]
  fuseAt-fz i (j ∷ t) = pairAt-fz i j (plusV i) (addV j) t (fuse-fz t) (fuseAt-fz j t)

------------------------------------------------------------------------
-- POSITIONS: a pair's second instruction, and the view of a position
------------------------------------------------------------------------

Second : ∀ {t t′} → Fz t t′ → ℕ → Set
Second fz-[]       p             = ⊥
Second (fz-∷ f)    zero          = ⊥
Second (fz-∷ f)    (suc p)       = Second f p
Second (fz-2 _ f)  zero          = ⊥
Second (fz-2 _ f)  (suc zero)    = ⊤
Second (fz-2 _ f)  (suc (suc p)) = Second f p

second-0 : ∀ {t t′} (f : Fz t t′) → Second f 0 → ⊥
second-0 fz-[]      ()
second-0 (fz-∷ f)   ()
second-0 (fz-2 _ f) ()

IsReg : Maybe AbstractInstr → Set
IsReg mi = Σ RegOp (λ o → mi ≡ just (instr-reg-op o))

-- a pair's second instruction is a register op, and so is the one before it
second-reg : ∀ {t t′} (f : Fz t t′) p → Second f p → Σ ℕ (λ q → (p ≡ suc q) × (IsReg (fetch t q) × IsReg (fetch t p)))
second-reg fz-[]      p ()
second-reg (fz-∷ f)   zero ()
second-reg (fz-∷ f)   (suc p) s = let (q , e , a , b) = second-reg f p s in suc q , cong suc e , a , b
second-reg (fz-2 (pair n e bA as g n₂ k _ _ _ _) f) zero ()
second-reg (fz-2 (pair n e bA as g n₂ k _ _ _ _) f) (suc zero) s = zero , refl , (_ , refl) , (_ , refl)
second-reg (fz-2 (pair n e bA as g n₂ k _ _ _ _) f) (suc (suc p)) s = let (q , e , a , b) = second-reg f p s in suc (suc q) , cong (λ x → suc (suc x)) e , a , b

data FzView {t t′} (f : Fz t t′) (p : ℕ) : Set where
  v-same   : fetch t p ≡ fetch t′ p → (Second f p → ⊥) → (Second f (suc p) → ⊥) → FzView f p
  v-first  : ∀ {i j i′ j′} → FzPair i j i′ j′ → fetch t p ≡ just i → fetch t (suc p) ≡ just j → fetch t′ p ≡ just i′
           → fetch t′ (suc p) ≡ just j′ → (Second f p → ⊥) → (Second f (suc (suc p)) → ⊥) → FzView f p
  v-second : Second f p → FzView f p

private
  sh1 : ∀ {i t t′} {f : Fz t t′} {p} → FzView f p → FzView (fz-∷ {i} f) (suc p)
  sh1 (v-same e a b)              = v-same e a b
  sh1 (v-first pr a b c d x y)    = v-first pr a b c d x y
  sh1 (v-second s)                = v-second s

  sh2 : ∀ {i j i′ j′ t t′} {pr : FzPair i j i′ j′} {f : Fz t t′} {p} → FzView f p → FzView (fz-2 pr f) (suc (suc p))
  sh2 (v-same e a b)              = v-same e a b
  sh2 (v-first pr a b c d x y)    = v-first pr a b c d x y
  sh2 (v-second s)                = v-second s

view : ∀ {t t′} (f : Fz t t′) p → FzView f p
view fz-[]        p             = v-same refl (λ ()) (λ ())
view (fz-∷ f)     zero          = v-same refl (λ ()) (second-0 f)
view (fz-∷ f)     (suc p)       = sh1 (view f p)
view (fz-2 pr f)  zero          = v-first pr refl refl refl refl (λ ()) (second-0 f)
view (fz-2 pr f)  (suc zero)    = v-second tt
view (fz-2 pr f)  (suc (suc p)) = sh2 (view f p)

------------------------------------------------------------------------
-- LABELS AND ENTRIES KEPT
------------------------------------------------------------------------

private
  fl-match-eq : ∀ b {t t′} tg acc → (∀ a → fl-go t tg a ≡ fl-go t′ tg a) → fl-label-match b t tg acc ≡ fl-label-match b t′ tg acc
  fl-match-eq true  tg acc ih = refl
  fl-match-eq false tg acc ih = ih (suc acc)

  fl-at-eq : ∀ (ml : Maybe LabelId) {t t′} tg acc → (∀ a → fl-go t tg a ≡ fl-go t′ tg a) → fl-at ml t tg acc ≡ fl-at ml t′ tg acc
  fl-at-eq (just l) tg acc ih = fl-match-eq (Once.CCC.Label._≡ᵇᴵ_ l tg) tg acc ih
  fl-at-eq nothing  tg acc ih = ih (suc acc)

  ft-match-eq : ∀ b {t t′} tg acc → (∀ a → ft-go t tg a ≡ ft-go t′ tg a) → ft-match b t tg acc ≡ ft-match b t′ tg acc
  ft-match-eq true  tg acc ih = refl
  ft-match-eq false tg acc ih = ih (suc acc)

  ft-at-eq : ∀ (me : Maybe EntryId) {t t′} tg acc → (∀ a → ft-go t tg a ≡ ft-go t′ tg a) → ft-at me t tg acc ≡ ft-at me t′ tg acc
  ft-at-eq (just e) tg acc ih = ft-match-eq (Once.CCC.Label._≡ᵇᴱ_ e tg) tg acc ih
  ft-at-eq nothing  tg acc ih = ih (suc acc)

fl-go-fz : ∀ {t t′} → Fz t t′ → ∀ tg acc → fl-go t tg acc ≡ fl-go t′ tg acc
fl-go-fz fz-[]                                       tg acc = refl
fl-go-fz (fz-∷ {i} f)                                tg acc = fl-at-eq (label-of? i) tg acc (fl-go-fz f tg)
fl-go-fz (fz-2 (pair n e bA as g n₂ k _ _ _ _) f)   tg acc = fl-go-fz f tg (suc (suc acc))

ft-go-fz : ∀ {t t′} → Fz t t′ → ∀ tg acc → ft-go t tg acc ≡ ft-go t′ tg acc
ft-go-fz fz-[]                                       tg acc = refl
ft-go-fz (fz-∷ {i} f)                                tg acc = ft-at-eq (entry-of? i) tg acc (ft-go-fz f tg)
ft-go-fz (fz-2 (pair n e bA as g n₂ k _ _ _ _) f)   tg acc = ft-go-fz f tg (suc (suc acc))

------------------------------------------------------------------------
-- THE GATE: a pair's first instructions pass or fault together
------------------------------------------------------------------------

gate-form : ∀ {A B} (si : SigOpInfo A B) as d → FzGood (instr-reg-op (r-sigop si as d)) → ∀ loc al
          → gate-ok (instr-reg-op (r-sigop si as d)) loc al
            ≡ (opnds-gated al loc as ∧ (present (decodeM (SigOpInfo.baseA si) (opndWords loc as)) ∧ (regIn FS d ∧ true)))
gate-form si as d (rs , rk , ft) loc al =
  cong (λ x → opnds-gated al loc as ∧ (present (decodeM (SigOpInfo.baseA si) (opndWords loc as)) ∧ (regIn FS d ∧ x))) (inner _ _ _ rs ft rk)
  where
    inner : ∀ x y z → x ≡ true → y ≡ true → z ≡ false → (x ∧ (y ∧ rk-ok z as d)) ≡ true
    inner .true .true .false refl refl refl = refl

gate-eq : ∀ {i j i′ j′} → FzPair i j i′ j′ → ∀ loc al → gate-ok i loc al ≡ gate-ok i′ loc al
gate-eq (pair n e bA as g n₂ k gi gj gi′ gj′) loc al = trans (gate-form (Info n e bA) as (Gp g) gi loc al) (sym (gate-form (Info n (aadd e (alit (+ k))) bA) as (Gp g) gi′ loc al))

------------------------------------------------------------------------
-- THE TWO STEPS: both pairs end in the same state
------------------------------------------------------------------------

-- the state past a register op into `g`
Upd : FlatState → ℕ → StoredValue FS → FlatState
Upd fs g v = record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) (Gp g) v } ; fpc = suc (fpc fs) }

private
  straight-true : ∀ i fs → gate-ok i (floc fs) (falloc fs) ≡ true → flat-step-straight i fs ≡ straight-go i fs
  straight-true i fs g = cong (λ b → straight-at b i fs) g

  straight-rs : ∀ {A B} (si : SigOpInfo A B) as g fs x → FrameSemantics.fs-rkill FS si (ropndLits as) ≡ false
              → decodeM (SigOpInfo.baseA si) (opndWords (floc fs) as) ≡ just x
              → straight-go (instr-reg-op (r-sigop si as (Gp g))) fs ≡ Upd fs g (rSigopVal si (effect si) (fits-in-reg? B) (just x))
  straight-rs {A} {B} si as g fs x rk dx =
    cong₂ (λ b d → record fs { floc = record (floc fs) { regs = writeReg (rkill b (LocState.regs (floc fs))) (Gp g) (rSigopVal si (effect si) (fits-in-reg? B) d) }
                             ; fpc = suc (fpc fs) })
          rk dx

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  rd-at : ∀ x c y (v z : StoredValue FS) → x ≡ true → c ≡ true → ifRd (x ∧ (if c then true else y)) (just (if c then v else z)) ≡ just v
  rd-at .true .true y v z refl refl = refl

  -- the register just written is read back
  opnd-g : ∀ (loc : LocState FS) g v → regIn FS (Gp g) ≡ true
         → opndWord (record loc { regs = writeReg (LocState.regs loc) (Gp g) v }) (ro-reg (Gp g)) ≡ just v
  opnd-g loc g v ri = rd-at (regIn FS (Gp g)) (g ≡ᵇ g) _ v _ ri (≡ᵇ-refl g)

  if2 : ∀ {X : Set} (b a z : X) c → (if c then b else (if c then a else z)) ≡ (if c then b else z)
  if2 b a z true  = refl
  if2 b a z false = refl

  -- ★ a register written twice is written once (the registers are functions: extensionality)
  upd2 : ∀ (R : Registers FS) g a b → writeReg (writeReg R (Gp g) a) (Gp g) b ≡ writeReg R (Gp g) b
  upd2 R g a b =
    cong₂ (λ x y → record R { gp = x ; gp-ok = y })
          (Once.Postulates.extensionality (λ j → if2 b a (Registers.gp R j) (j ≡ᵇ g)))
          (Once.Postulates.extensionality (λ j → if2 true true (Registers.gp-ok R j) (j ≡ᵇ g)))

  present-just : ∀ {X : Set} (mx : Maybe X) → present mx ≡ true → Σ X (λ x → mx ≡ just x)
  present-just (just x) _ = x , refl
  present-just nothing  ()

-- ★ the two steps of a pair, from a state where its first passes the gate, end in one state, two on
two-step : ∀ {i j i′ j′} → FzPair i j i′ j′ → ∀ fs → gate-ok i (floc fs) (falloc fs) ≡ true
         → Σ FlatState (λ fs″ → (flat-step-straight j (straight-go i fs) ≡ fs″) × ((flat-step-straight j′ (straight-go i′ fs) ≡ fs″)
                                 × (fpc fs″ ≡ suc (suc (fpc fs)))))
two-step (pair {sh} n e bA as g n₂ k gi gj gi′ gj′) fs gate = Fin , old , new , refl
  where
    loc = floc fs
    al  = falloc fs
    R₀  = LocState.regs loc

    gt : (opnds-gated al loc as ∧ (present (decodeM bA (opndWords loc as)) ∧ (regIn FS (Gp g) ∧ true))) ≡ true
    gt = trans (sym (gate-form (Info n e bA) as (Gp g) gi loc al)) gate

    O = opnds-gated al loc as
    P = present (decodeM bA (opndWords loc as))
    Q = regIn FS (Gp g)

    ri : regIn FS (Gp g) ≡ true
    ri = ∧-l Q true (∧-r P (Q ∧ true) (∧-r O (P ∧ (Q ∧ true)) gt))

    dec = present-just (decodeM bA (opndWords loc as)) (∧-l P (Q ∧ true) (∧-r O (P ∧ (Q ∧ true)) gt))
    x   = proj₁ dec

    v₁  = rSigopVal (mk-info' n (blockV e refl refl) bA b-Int) Once.SigOp.Info.Pure (just fits-int) (just x)
    v₁′ = rSigopVal (mk-info' n (blockV (aadd e (alit (+ k))) refl refl) bA b-Int) Once.SigOp.Info.Pure (just fits-int) (just x)

    fs₁  = Upd fs g v₁
    fs₁′ = Upd fs g v₁′

    s1 : straight-go (Blk n e bA as g) fs ≡ fs₁
    s1 = straight-rs (Info n e bA) as g fs x (proj₁ (proj₂ gi)) (proj₂ dec)

    s1′ : straight-go (Blk n (aadd e (alit (+ k))) bA as g) fs ≡ fs₁′
    s1′ = straight-rs (Info n (aadd e (alit (+ k))) bA) as g fs x (proj₁ (proj₂ gi′)) (proj₂ dec)

    Fin : FlatState
    Fin = record fs { floc = record loc { regs = writeReg R₀ (Gp g) v₁′ } ; fpc = suc (suc (fpc fs)) }

    -- the add, at the written register
    dj : decodeM (b-* b-Int b-Int) (opndWords (floc fs₁) (ro-reg (Gp g) ∷ ro-lit k ∷ []))
         ≡ decodeM (b-* b-Int b-Int) (consW (just v₁) (consW (opndWord (floc fs₁) (ro-lit k)) (just [])))
    dj = cong (λ o → decodeM (b-* b-Int b-Int) (consW o (consW (opndWord (floc fs₁) (ro-lit k)) (just [])))) (opnd-g loc g v₁ ri)

    gj-ok : gate-ok (AddOp n₂ g k) (floc fs₁) al ≡ true
    gj-ok = trans (gate-form (Info n₂ AddE (b-* b-Int b-Int)) (ro-reg (Gp g) ∷ ro-lit k ∷ []) (Gp g) gj (floc fs₁) al) (cong₂ (λ p r → true ∧ (p ∧ (r ∧ true))) (cong present dj) ri)

    old : flat-step-straight (AddOp n₂ g k) (straight-go (Blk n e bA as g) fs) ≡ Fin
    old = trans (cong (flat-step-straight (AddOp n₂ g k)) s1)
            (trans (straight-true (AddOp n₂ g k) fs₁ gj-ok)
              (trans (straight-rs (Info n₂ AddE (b-* b-Int b-Int)) (ro-reg (Gp g) ∷ ro-lit k ∷ []) g fs₁ _ (proj₁ (proj₂ gj)) dj)
                (cong (λ r → record fs { floc = record loc { regs = r } ; fpc = suc (suc (fpc fs)) }) (upd2 R₀ g v₁ v₁′))))

    -- the identity, at the written register
    di : decodeM b-Int (opndWords (floc fs₁′) (ro-reg (Gp g) ∷ [])) ≡ decodeM b-Int (consW (just v₁′) (just []))
    di = cong (λ o → decodeM b-Int (consW o (just []))) (opnd-g loc g v₁′ ri)

    gi-ok : gate-ok (IdOp n₂ g) (floc fs₁′) al ≡ true
    gi-ok = trans (gate-form (Info {shape-int} n₂ (ainput here-int) b-Int) (ro-reg (Gp g) ∷ []) (Gp g) gj′ (floc fs₁′) al) (cong₂ (λ p r → true ∧ (p ∧ (r ∧ true))) (cong present di) ri)

    new : flat-step-straight (IdOp n₂ g) (straight-go (Blk n (aadd e (alit (+ k))) bA as g) fs) ≡ Fin
    new = trans (cong (flat-step-straight (IdOp n₂ g)) s1′)
            (trans (straight-true (IdOp n₂ g) fs₁′ gi-ok)
              (trans (straight-rs (Info {shape-int} n₂ (ainput here-int) b-Int) (ro-reg (Gp g) ∷ []) g fs₁′ _ (proj₁ (proj₂ gj′)) di)
                (cong (λ r → record fs { floc = record loc { regs = r } ; fpc = suc (suc (fpc fs)) }) (upd2 R₀ g v₁′ v₁′))))

------------------------------------------------------------------------
-- THE GUARD: past a pair nothing is known, in either image (`ZeroFlag.ZfGuard`, what the flags' proof reads)
------------------------------------------------------------------------

fz-guard : ∀ z {t t′} → Fz t t′ → Guard z t → Guard z t′
fz-guard z fz-[]          g       = tt
fz-guard z (fz-∷ {i} f)   (k , g) = k , fz-guard (after z i) f g
fz-guard z (fz-2 {t′ = t′} (pair {sh} n e bA as g₁ n₂ k _ _ _ _) f) (_ , _ , g) =
  tt , tt , subst (λ w → Guard w t′) (sym (forgets (IdOp n₂ g₁) refl (λ _ → refl) (after z (Blk n (aadd e (alit (+ k))) bA as g₁))))
              (fz-guard nothing f (subst (λ w → Guard w _) (forgets (AddOp n₂ g₁ k) refl (λ _ → refl) (after z (Blk n e bA as g₁))) g))

fz-zf : ∀ {t t′} → Fz t t′ → ZfGuard t → ZfGuard t′
fz-zf f g = fz-guard nothing f g

------------------------------------------------------------------------
-- ★ THE RUN
------------------------------------------------------------------------

module Run (o : CanonicalName) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size)
           {t t′ : AbstractTrace} (fz : Fz t t′) (img : All ImageI t)
           (grd : Once.Adequacy.ArchCorrectness.FlatCore.RunContext.GuardAt o FS slot-size word-eq t) where

  open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Reachable; reach-step; reach-sound)
  open Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
    using (run-frame-wf; module FrameWF; RetMatch; rm-w; rm-∷; PastCall; pcView)
  open Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive o FS slot-size word-eq
    using (Lands; ld-suc; ld-halt; ld-label; ld-entry; ld-ret; lands-view)

  fl : ∀ tg → find-label t tg ≡ find-label t′ tg
  fl tg = fl-go-fz fz tg 0

  fe : ∀ tg → find-entry t tg ≡ find-entry t′ tg
  fe tg = ft-go-fz fz tg 0

  -- a state the two runs share: halted, or at no pair's second instruction
  NotSecond : FlatState → Set
  NotSecond fs = (LocState.halted (floc fs) ≡ true) ⊎ (Second fz (fpc fs) → ⊥)

  -- ★ the relation: the same state, or the pair's first steps taken
  data Rel : FlatState → FlatState → Set where
    r-eq  : ∀ {fs} → NotSecond fs → Rel fs fs
    r-mid : ∀ {fs i j i′ j′} → FzPair i j i′ j′ → fetch t (fpc fs) ≡ just i → fetch t (suc (fpc fs)) ≡ just j
          → fetch t′ (suc (fpc fs)) ≡ just j′ → LocState.halted (floc fs) ≡ false
          → gate-ok i (floc fs) (falloc fs) ≡ true → (Second fz (suc (suc (fpc fs))) → ⊥)
          → Rel (straight-go i fs) (straight-go i′ fs)

  rel-halted : ∀ {a b} → Rel a b → LocState.halted (floc a) ≡ LocState.halted (floc b)
  rel-halted (r-eq _)                                       = refl
  rel-halted (r-mid (pair n e bA as g n₂ k _ _ _ _) _ _ _ _ _ _) = refl

  rel-faulted : ∀ {a b} → Rel a b → LocState.faulted (floc a) ≡ LocState.faulted (floc b)
  rel-faulted (r-eq _)                                       = refl
  rel-faulted (r-mid (pair n e bA as g n₂ k _ _ _ _) _ _ _ _ _ _) = refl

  rel-left : ∀ {a b} → Rel a b → LocState.left (floc a) ≡ LocState.left (floc b)
  rel-left (r-eq _)                                       = refl
  rel-left (r-mid (pair n e bA as g n₂ k _ _ _ _) _ _ _ _ _ _) = refl

  rel-start : ∀ {fs} → fpc fs ≡ 0 → Rel fs fs
  rel-start e = r-eq (inj₂ (λ s → second-0 fz (subst (Second fz) e s)))

  private
    f≢t : false ≡ true → ⊥
    f≢t ()

    nj : ∀ {x : AbstractInstr} → just x ≡ nothing → ⊥
    nj ()

    not-sec : ∀ {fs} → NotSecond fs → LocState.halted (floc fs) ≡ false → Second fz (fpc fs) → ⊥
    not-sec (inj₁ ht) h s = f≢t (trans (sym h) ht)
    not-sec (inj₂ x)  h s = x s

    rm-head : ∀ {L ms r rs} → RetMatch t L ms (r ∷ rs) → PastCall t r
    rm-head (rm-w x)   = rm-head x
    rm-head (rm-∷ p x) = p

  -- ★ a step of the original from a state at no pair's first or second lands at no pair's second: one on, halted, on
  -- a label or an entry, or one past a call
  land : ∀ fs i → Reachable t 0 fs → fetch t (fpc fs) ≡ just i → (Second fz (suc (fpc fs)) → ⊥) → NotSecond (flat-exec-instr i t fs)
  land fs i rc fi ns1 = by (lands-view t fs i (pcView i (fetch-All img fi)))
    where
      nx = flat-exec-instr i t fs

      not-reg : ∀ {c} → fetch t (fpc nx) ≡ just c → (∀ o′ → c ≡ instr-reg-op o′ → ⊥) → NotSecond nx
      not-reg e k = inj₂ (λ s → let (q , _ , _ , (o′ , r)) = second-reg fz (fpc nx) s in k o′ (just-inj (trans (sym e) r)))

      past : PastCall t (fpc nx) → Second fz (fpc nx) → ⊥
      past (c , pe , c′ , fc , ci) s =
        let (q , qe , (o′ , rq) , _) = second-reg fz (fpc nx) s
            cq = Data.Nat.Properties.suc-injective (trans (sym pe) qe)
        in subst CallI (just-inj (trans (sym fc) (subst (λ x → fetch t x ≡ just (instr-reg-op o′)) (sym cq) rq))) ci

      by : Lands t fs i → NotSecond nx
      by (ld-suc e)        = inj₂ (λ s → ns1 (subst (Second fz) e s))
      by (ld-halt h)       = inj₁ h
      by (ld-label m e)    = not-reg e (λ o′ ())
      by (ld-entry en b e) = not-reg e (λ o′ ())
      by (ld-ret rest e)   = inj₂ (past (rm-head (subst (RetMatch t _ _) e (FrameWF.fw-stack (run-frame-wf t img grd fs rc)))))

  -- what a step of the result is in the original
  record Next (fs₁ fs₂ : FlatState) (i′ : AbstractInstr) : Set where
    field
      old    : AbstractInstr
      old-at : fetch t (fpc fs₁) ≡ just old
      ev     : FlatEventTrace.event-of {FS} i′ fs₂ ≡ FlatEventTrace.event-of {FS} old fs₁
      ct     : FlatEventTrace.ctrl-of {FS} i′ ≡ FlatEventTrace.ctrl-of {FS} old
      rel    : Rel (flat-exec-instr old t fs₁) (flat-exec-instr i′ t′ fs₂)

  private
    first-step : ∀ fs {i j i′ j′} → FzPair i j i′ j′ → fetch t (fpc fs) ≡ just i → fetch t (suc (fpc fs)) ≡ just j
               → fetch t′ (suc (fpc fs)) ≡ just j′ → LocState.halted (floc fs) ≡ false → (Second fz (suc (suc (fpc fs))) → ⊥) → Next fs fs i′
    first-step fs pr@(pair n e bA as g n₂ k _ _ _ _) fi fj fj′ h ns2 =
      record { old = Blk n e bA as g ; old-at = fi ; ev = refl ; ct = refl ; rel = by (gate-ok (Blk n e bA as g) (floc fs) (falloc fs)) refl }
      where
        I  = Blk n e bA as g
        I′ = Blk n (aadd e (alit (+ k))) bA as g

        by : ∀ b → gate-ok I (floc fs) (falloc fs) ≡ b
           → Rel (straight-at (gate-ok I (floc fs) (falloc fs)) I fs) (straight-at (gate-ok I′ (floc fs) (falloc fs)) I′ fs)
        by true  ge = subst₂ Rel (cong (λ b → straight-at b I fs) (sym ge))
                                 (cong (λ b → straight-at b I′ fs) (sym (trans (sym (gate-eq pr (floc fs) (falloc fs))) ge)))
                                 (r-mid pr fi fj fj′ h ge ns2)
        by false ge = subst₂ Rel (cong (λ b → straight-at b I fs) (sym ge))
                                 (cong (λ b → straight-at b I′ fs) (sym (trans (sym (gate-eq pr (floc fs) (falloc fs))) ge)))
                                 (r-eq (inj₁ refl))

  -- ★ each step of the result is one of the original, and keeps the relation
  step-rel : ∀ {fs₁ fs₂ i′} → Rel fs₁ fs₂ → Reachable t 0 fs₁ → LocState.halted (floc fs₂) ≡ false → fetch t′ (fpc fs₂) ≡ just i′ → Next fs₁ fs₂ i′
  step-rel {fs} {.fs} {i′} (r-eq ns) rc h fi′ = at-view (view fz (fpc fs))
    where
      at-view : FzView fz (fpc fs) → Next fs fs i′
      at-view (v-second s)                      = ⊥-elim (not-sec {fs} ns h s)
      at-view (v-same e _ ns1)                  =
        record { old = i′ ; old-at = trans e fi′ ; ev = refl ; ct = refl
               ; rel = subst (Rel (flat-exec-instr i′ t fs)) (flat-exec-instr-agree i′ t t′ fs fl fe) (r-eq (land fs i′ rc (trans e fi′) ns1)) }
      at-view (v-first pr fi fj fi″ fj′ _ ns2) = subst (Next fs fs) (just-inj (trans (sym fi″) fi′)) (first-step fs pr fi fj fj′ h ns2)
  step-rel {i′ = i′} (r-mid {fs} pr@(pair n e bA as g n₂ k _ _ _ _) fi fj fj′ h ge ns2) rc h′ fi′ =
    subst (Next (straight-go (Blk n e bA as g) fs) (straight-go (Blk n (aadd e (alit (+ k))) bA as g) fs)) (just-inj (trans (sym fj′) fi′))
      (record { old = AddOp n₂ g k ; old-at = fj ; ev = refl ; ct = refl
              ; rel = subst₂ Rel (sym (proj₁ (proj₂ T))) (sym (proj₁ (proj₂ (proj₂ T))))
                        (r-eq (inj₂ (λ s → ns2 (subst (Second fz) (proj₂ (proj₂ (proj₂ T))) s)))) })
    where
      T = two-step pr fs ge

  nothing-rel : ∀ {fs₁ fs₂} → Rel fs₁ fs₂ → LocState.halted (floc fs₂) ≡ false → fetch t′ (fpc fs₂) ≡ nothing → fetch t (fpc fs₁) ≡ nothing
  nothing-rel {fs} (r-eq ns) h n = at-view (view fz (fpc fs))
    where
      at-view : FzView fz (fpc fs) → fetch t (fpc fs) ≡ nothing
      at-view (v-same e _ _)              = trans e n
      at-view (v-first _ _ _ fi′ _ _ _)  = ⊥-elim (nj (trans (sym fi′) n))
      at-view (v-second s)                = ⊥-elim (not-sec {fs} ns h s)
  nothing-rel (r-mid _ _ _ fj′ _ _ _) h n = ⊥-elim (nj (trans (sym fj′) n))

  -- ★ a chain of the result is one of the original, to a related state
  steps-back : ∀ {n fs₁ fs₂ fs₂′} → Rel fs₁ fs₂ → Reachable t 0 fs₁ → FlatSteps t′ n fs₂ fs₂′
             → Σ FlatState (λ fs₁′ → FlatSteps t n fs₁ fs₁′ × Rel fs₁′ fs₂′)
  steps-back r rc []                              = _ , [] , r
  steps-back {fs₁ = fs₁} r rc ((h , f) ∷ rest) =
    let nx = step-rel r rc h f
        h₁ = trans (rel-halted r) h
        (fs₁′ , c , r′) = steps-back (Next.rel nx) (reach-step (Next.old nx) fs₁ rc (Next.old-at nx) h₁) rest
    in fs₁′ , ((h₁ , Next.old-at nx) ∷ c) , r′

  -- ★ so the result's run is sound where the original's is
  sound-fwd : ∀ {fs} → fpc fs ≡ 0 → Reachable t 0 fs → Sound t′ fs
  sound-fwd pc rc c = let (_ , c₁ , r′) = steps-back (rel-start pc) rc c in trans (sym (rel-faulted r′)) (reach-sound rc c₁)

  -- ★ …with the original's events and control steps
  events-same : ∀ n {fs₁ fs₂} → Rel fs₁ fs₂ → Reachable t 0 fs₁ → FlatEventTrace.flat-events {FS} n t′ fs₂ ≡ FlatEventTrace.flat-events {FS} n t fs₁
  events-same zero    r rc = refl
  events-same (suc n) {fs₁} {fs₂} r rc = stepE (LocState.halted (floc fs₂)) refl
    where
      open FlatEventTrace {FS} using (flat-events-step; flat-events-fetch)

      fetchE : LocState.halted (floc fs₂) ≡ false → ∀ mi → fetch t′ (fpc fs₂) ≡ mi
             → flat-events-fetch (fetch t′ (fpc fs₂)) n t′ fs₂ ≡ flat-events-fetch (fetch t (fpc fs₁)) n t fs₁
      fetchE hb nothing   e = trans (cong (λ x → flat-events-fetch x n t′ fs₂) e) (sym (cong (λ x → flat-events-fetch x n t fs₁) (nothing-rel r hb e)))
      fetchE hb (just i′) e =
        let nx = step-rel r rc hb e
        in trans (cong (λ x → flat-events-fetch x n t′ fs₂) e)
             (trans (cong₂ Once.IR.Semantics.Out._▹_ (Next.ev nx)
                           (events-same n (Next.rel nx) (reach-step (Next.old nx) fs₁ rc (Next.old-at nx) (trans (rel-halted r) hb))))
                    (sym (cong (λ x → flat-events-fetch x n t fs₁) (Next.old-at nx))))

      stepE : ∀ b → LocState.halted (floc fs₂) ≡ b → flat-events-step (LocState.halted (floc fs₂)) n t′ fs₂ ≡ flat-events-step (LocState.halted (floc fs₁)) n t fs₁
      stepE true  hb = trans (cong (λ b → flat-events-step b n t′ fs₂) hb)
                         (trans (cong (λ l → Once.IR.Semantics.Out.ended (Once.IR.Semantics.Out.end-of-left l)) (sym (rel-left r)))
                                (sym (cong (λ b → flat-events-step b n t fs₁) (trans (rel-halted r) hb))))
      stepE false hb = trans (cong (λ b → flat-events-step b n t′ fs₂) hb)
                         (trans (fetchE hb (fetch t′ (fpc fs₂)) refl) (sym (cong (λ b → flat-events-step b n t fs₁) (trans (rel-halted r) hb))))

  ctrls-same : ∀ n {fs₁ fs₂} → Rel fs₁ fs₂ → Reachable t 0 fs₁ → FlatEventTrace.flat-ctrls {FS} n t′ fs₂ ≡ FlatEventTrace.flat-ctrls {FS} n t fs₁
  ctrls-same zero    r rc = refl
  ctrls-same (suc n) {fs₁} {fs₂} r rc = stepC (LocState.halted (floc fs₂)) refl
    where
      open FlatEventTrace {FS} using (flat-ctrls-step; flat-ctrls-fetch)

      fetchC : LocState.halted (floc fs₂) ≡ false → ∀ mi → fetch t′ (fpc fs₂) ≡ mi
             → flat-ctrls-fetch (fetch t′ (fpc fs₂)) n t′ fs₂ ≡ flat-ctrls-fetch (fetch t (fpc fs₁)) n t fs₁
      fetchC hb nothing   e = trans (cong (λ x → flat-ctrls-fetch x n t′ fs₂) e) (sym (cong (λ x → flat-ctrls-fetch x n t fs₁) (nothing-rel r hb e)))
      fetchC hb (just i′) e =
        let nx = step-rel r rc hb e
        in trans (cong (λ x → flat-ctrls-fetch x n t′ fs₂) e)
             (trans (cong₂ Data.Nat.Base._+_ (Next.ct nx)
                           (ctrls-same n (Next.rel nx) (reach-step (Next.old nx) fs₁ rc (Next.old-at nx) (trans (rel-halted r) hb))))
                    (sym (cong (λ x → flat-ctrls-fetch x n t fs₁) (Next.old-at nx))))

      stepC : ∀ b → LocState.halted (floc fs₂) ≡ b → flat-ctrls-step (LocState.halted (floc fs₂)) n t′ fs₂ ≡ flat-ctrls-step (LocState.halted (floc fs₁)) n t fs₁
      stepC true  hb = trans (cong (λ b → flat-ctrls-step b n t′ fs₂) hb) (sym (cong (λ b → flat-ctrls-step b n t fs₁) (trans (rel-halted r) hb)))
      stepC false hb = trans (cong (λ b → flat-ctrls-step b n t′ fs₂) hb)
                         (trans (fetchC hb (fetch t′ (fpc fs₂)) refl) (sym (cong (λ b → flat-ctrls-step b n t fs₁) (trans (rel-halted r) hb))))

------------------------------------------------------------------------
-- POINTWISE: each instruction kept, or a register op for a register op (what the image's static facts read)
------------------------------------------------------------------------

data Kin : AbstractInstr → AbstractInstr → Set where
  kin-≡  : ∀ {i} → Kin i i
  kin-rs : ∀ {A B A′ B′} {si : SigOpInfo A B} {si′ : SigOpInfo A′ B′} {as as′ d d′}
         → Kin (instr-reg-op (r-sigop si as d)) (instr-reg-op (r-sigop si′ as′ d′))

fz-pw : ∀ {t t′} → Fz t t′ → Pointwise Kin t t′
fz-pw fz-[]                                     = []
fz-pw (fz-∷ f)                                  = kin-≡ ∷ fz-pw f
fz-pw (fz-2 (pair n e bA as g n₂ k _ _ _ _) f) = kin-rs ∷ kin-rs ∷ fz-pw f

-- an instruction no register op
NotRsI : AbstractInstr → Set
NotRsI (instr-reg-op (r-sigop _ _ _)) = ⊥
{-# CATCHALL #-}
NotRsI _                             = ⊤

kin-back : ∀ {i i′} → Kin i i′ → NotRsI i′ → i ≡ i′
kin-back kin-≡  _ = refl
kin-back kin-rs ()

kin-fwd : ∀ {i i′} → Kin i i′ → NotRsI i → i′ ≡ i
kin-fwd kin-≡  _ = refl
kin-fwd kin-rs ()

data FetchKin : Maybe AbstractInstr → Maybe AbstractInstr → Set where
  fk-none : FetchKin nothing nothing
  fk-just : ∀ {i i′} → Kin i i′ → FetchKin (just i) (just i′)

fetch-kin : ∀ {t t′} → Pointwise Kin t t′ → ∀ k → FetchKin (fetch t k) (fetch t′ k)
fetch-kin []      k       = fk-none
fetch-kin (s ∷ p) zero    = fk-just s
fetch-kin (s ∷ p) (suc k) = fetch-kin p k

private
  fkb : ∀ {a b : Maybe AbstractInstr} {i′} → FetchKin a b → b ≡ just i′ → NotRsI i′ → a ≡ just i′
  fkb fk-none     () n
  fkb (fk-just s) refl n = cong just (kin-back s n)

  fkf : ∀ {a b : Maybe AbstractInstr} {i} → FetchKin a b → a ≡ just i → NotRsI i → b ≡ just i
  fkf fk-none     () n
  fkf (fk-just s) refl n = cong just (kin-fwd s n)

  fkp : ∀ {a b : Maybe AbstractInstr} {i′} → FetchKin a b → b ≡ just i′ → Σ AbstractInstr (λ i → (a ≡ just i) × Kin i i′)
  fkp fk-none     ()
  fkp (fk-just s) refl = _ , refl , s

kfetch-back : ∀ {t t′} → Pointwise Kin t t′ → ∀ p {i′} → fetch t′ p ≡ just i′ → NotRsI i′ → fetch t p ≡ just i′
kfetch-back pw p e n = fkb (fetch-kin pw p) e n

kfetch-fwd : ∀ {t t′} → Pointwise Kin t t′ → ∀ p {i} → fetch t p ≡ just i → NotRsI i → fetch t′ p ≡ just i
kfetch-fwd pw p e n = fkf (fetch-kin pw p) e n

kfetch-pair : ∀ {t t′} → Pointwise Kin t t′ → ∀ p {i′} → fetch t′ p ≡ just i′ → Σ AbstractInstr (λ i → (fetch t p ≡ just i) × Kin i i′)
kfetch-pair pw p e = fkp (fetch-kin pw p) e

-- a property every register op has
all-kin : ∀ {P : AbstractInstr → Set} → (∀ {A B} (si : SigOpInfo A B) as d → P (instr-reg-op (r-sigop si as d)))
        → ∀ {t t′} → Pointwise Kin t t′ → All P t → All P t′
all-kin pr []            []       = []
all-kin pr (kin-≡ ∷ pw)  (p ∷ ps) = p ∷ all-kin pr pw ps
all-kin pr (kin-rs ∷ pw) (p ∷ ps) = pr _ _ _ ∷ all-kin pr pw ps

-- an op call of the result is the original's
ksig-back : ∀ {t t′} → Pointwise Kin t t′ → ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ t′ → instr-sigop si ∈ t
ksig-back (kin-≡ ∷ pw)  si (here e)  = here e
ksig-back (kin-rs ∷ pw) si (here ())
ksig-back (kin-≡ ∷ pw)  si (there m) = there (ksig-back pw si m)
ksig-back (kin-rs ∷ pw) si (there m) = there (ksig-back pw si m)
