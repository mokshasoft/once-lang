-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.EmittedFields (was `VImgEm`, T4b) — plan 0.159 (D743 item 7, the VCode image's shape
-- facts): ★ `Emitted`'s instruction-wise fields and the expansion's
-- record-word facts OF `progC mainF fs`, for ANY main and functions (no
-- program evaluated, D700), by `VCode.Image.EveryInstruction.Forms.progQ`:
--   * held by every emitted program: its start at pc 0 and nowhere else
--     (`em-zero`, `em-start`), every instruction `ImageI` (`em-image`), no
--     record word read or written (`no-lrec`, `no-srec`);
--   * from the VCode's own facts: a cell's size one word at least
--     (`em-alloc`, from `AllF SzI`); a direct call's callee found (`em-calls`,
--     from each function's `callsF`, the shape's); a code word's thunk found
--     (`em-code`, from `AllF (CodeP VP)`: a `vcode`'s label a trampoline of
--     the program).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.EmittedFields (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Once.CCC.Label using (EntryId)
open import Data.Bool.ListAction using (all)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)
open import Once.CCC.Label using (e-fn; e-thunk)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.FrameFree using (EmittableI; ImageI; emittable-image)
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.AllocTo using (AllocTo)
open import Once.CCC.Machine.TagBound using (TagW; TagI)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VIns; _⨾_; jmp; brt; ret; leave; valloc; vfree; vfreec; vcode; vtag)
open import Once.LinCore.VCode.Check.Soundness fmt using (lookupF; lookupF-eq; callI; callsC; callsF)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF; allF-any; module Forms; OpndOk; EmitCond; ec-tag; ec-cmp)
import Once.LinCore.Compile.Loader
open import Once.LinCore.VCode.Compile.ZfJoin using (NotZfI)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; fetch-All; find-fn; find-thunk; find-entry; entry-of?; ZfGuard)

------------------------------------------------------------------------
-- ★ the literal loader's form (as `ImageAll.LoadConst`), the compiler's
------------------------------------------------------------------------

LdC : (∀ {b} → Lit b → AbstractInstr) → Set
LdC ldConst = ∀ {b} (v : Lit b) → Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x

ld-loader : LdC Once.LinCore.Compile.Loader.ldConst
ld-loader {int}   v = _ , _ , v , refl
ld-loader {float} v = _ , _ , v , refl

------------------------------------------------------------------------
-- ★ the properties
------------------------------------------------------------------------

-- no allocator record word (the expansion adds them, D470)
NoRecI : AbstractInstr → Set
NoRecI (instr-load (s-word (p-rec _)) _) = ⊥
NoRecI (instr-store _ (p-rec _))         = ⊥
{-# CATCHALL #-}
NoRecI _                                 = ⊤

-- the arch layer's shape of an instruction past the start
VS : AbstractInstr → Set
VS i = EmittableI i × NoRecI i

-- a VCode cell's size, one word at least (D482: a free's too, D640: a chain's)
SzI : VIns ℕ → Set
SzI (valloc d j)   = 1 ≤ j
SzI (vfree p j)    = 1 ≤ j
SzI (vfreec f l j) = 1 ≤ j
{-# CATCHALL #-}
SzI _              = ⊤

-- D765 continued: a VCode tag, a coproduct injection's (`TagBound`)
TgI : VIns ℕ → Set
TgI (vtag d t) = TagW t
{-# CATCHALL #-}
TgI _          = ⊤

-- a code word's label: a trampoline of the program `VP`
CodeP : List (VFun ℕ) → VIns ℕ → Set
CodeP VP (vcode d ℓ) = Σ (VFun ℕ) λ F → lookupF VP (e-thunk ℓ) ≡ just F
{-# CATCHALL #-}
CodeP VP _           = ⊤

-- in an image: a direct call's callee found, a code word's thunk found
CallR : AbstractTrace → AbstractInstr → Set
CallR img (instr-ctrl (c-call-fn f)) = Σ ℕ λ j → find-fn img f ≡ just j
{-# CATCHALL #-}
CallR img _                          = ⊤

CodeR : AbstractTrace → AbstractInstr → Set
CodeR img (instr-load (s-code ℓ) _) = Σ ℕ λ j → find-thunk img ℓ ≡ just j
{-# CATCHALL #-}
CodeR img _                         = ⊤

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  allB : ∀ (p : VBlock ℕ → Bool) bs → all p bs ≡ true → All (λ b → p b ≡ true) bs
  allB p []       e = []
  allB p (b ∷ bs) e = ∧-l {p b} e ∷ allB p bs (∧-r {p b} e)

  just-of : ∀ {A : Set} (p : A → Bool) (m : Maybe A) → Data.Maybe.maybe′ p false m ≡ true → Σ A λ a → m ≡ just a
  just-of p (just a) e = a , refl
  just-of p nothing  ()

-- ★ a code's calls checked: each instruction's
callsAll : ∀ VP c → callsC VP c ≡ true → AllC (λ i → callI VP i ≡ true) c
callsAll VP (i ⨾ c)             e = ∧-l {callI VP i} e , callsAll VP c (∧-r {callI VP i} e)
callsAll VP (jmp l as)          e = tt
callsAll VP (brt t l₀ a₀ l₁ a₁) e = tt
callsAll VP (ret xs)            e = tt
callsAll VP leave               e = tt

callsAllF : ∀ VP f → callsF VP f ≡ true → AllF (λ i → callI VP i ≡ true) f
callsAllF VP f e =
  callsAll VP (VFun.entry f) (∧-l {callsC VP (VFun.entry f)} e)
  , Data.List.Relation.Unary.All.map (λ {b} → callsAll VP (VBlock.body b)) (allB (λ b → callsC VP (VBlock.body b)) (VFun.blocks f) (∧-r {callsC VP (VFun.entry f)} e))

------------------------------------------------------------------------
-- ★★ AT THE EMISSION
------------------------------------------------------------------------

module E (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Forms ldConst k ro free using (QR; tailOf; progQ)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (progC; frOf)

  -- a literal's load, by its form
  litQ : ∀ {Q : AbstractInstr → Set} → (∀ {A} (p : FitsInReg A) (x : LitPayload p) → Q (instr-load-const p x)) → ∀ {b} (v : Lit b) → Q (ldConst v)
  litQ {Q} qk v = subst Q (sym (proj₂ (proj₂ (proj₂ (ld v))))) (qk (proj₁ (proj₂ (ld v))) (proj₁ (proj₂ (proj₂ (ld v)))))

  ldNE : ∀ {b} (v : Lit b) → entry-of? (ldConst v) ≡ nothing
  ldNE = litQ {λ i → entry-of? i ≡ nothing} (λ p x → refl)

  ----------------------------------------------------------------------
  -- held by every emitted program
  ----------------------------------------------------------------------

  QS : QR VS (λ _ → ⊤)
  QS = record
    { q-lreg = λ _ _ → tt , tt ; q-lconst = λ _ _ → tt , tt ; q-lslot = λ _ _ → tt , tt ; q-lat = λ _ _ _ → tt , tt ; q-lads = λ _ _ → tt , tt
    ; q-lada = λ _ _ _ → tt , tt ; q-ltag = λ _ _ _ _ → tt , tt ; q-lcode = λ _ _ _ _ → tt , tt
    ; q-sslot = λ _ _ → tt , tt ; q-sat = λ _ _ _ → tt , tt
    ; q-alloc = λ _ _ _ _ → tt , tt ; q-free = λ _ _ _ → tt , tt ; q-chain = λ _ _ _ _ → tt , tt
    ; q-op = λ _ → tt , tt ; q-sig = λ _ _ _ _ → tt , tt ; q-lit = λ d v _ → litQ {VS} (λ p x → tt , tt) v
    ; q-call = λ _ _ _ _ → tt , tt ; q-cc = λ _ _ _ _ _ → tt , tt ; q-sv = tt , tt
    ; q-jmp = λ _ → tt , tt ; q-br = λ _ _ _ → tt , tt ; q-lab = λ _ → tt , tt ; q-ret = λ _ → tt , tt
    ; q-lv = tt , tt ; q-ent = λ _ _ → tt , tt }

  tailS : ∀ mainF fs → All VS (tailOf mainF fs)
  tailS mainF fs = progQ QS mainF fs (allF-any (λ _ → tt) mainF) (Data.List.Relation.Unary.All.tabulate (λ {f} _ → allF-any (λ _ → tt) f))

  em-zero : ∀ mainF fs → fetch (progC mainF fs) 0 ≡ just (instr-ctrl (c-start (frOf mainF) start-stack-words))
  em-zero mainF fs = refl

  em-start : ∀ mainF fs → ∀ p b r → fetch (progC mainF fs) p ≡ just (instr-ctrl (c-start b r)) → p ≡ 0
  em-start mainF fs zero    b r e = refl
  em-start mainF fs (suc p) b r e = ⊥-elim (proj₁ (fetch-All {VS} {tailOf mainF fs} {p} (tailS mainF fs) e))

  em-image : ∀ mainF fs → All ImageI (progC mainF fs)
  em-image mainF fs = tt ∷ Data.List.Relation.Unary.All.map (λ {i} v → emittable-image i (proj₁ v)) (tailS mainF fs)

  no-lrec : ∀ mainF fs → ∀ p w r → fetch (progC mainF fs) p ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
  no-lrec mainF fs zero    w r ()
  no-lrec mainF fs (suc p) w r e = proj₂ (fetch-All {VS} {tailOf mainF fs} {p} (tailS mainF fs) e)

  no-srec : ∀ mainF fs → ∀ p w r → fetch (progC mainF fs) p ≡ just (instr-store r (p-rec w)) → ⊥
  no-srec mainF fs zero    w r ()
  no-srec mainF fs (suc p) w r e = proj₂ (fetch-All {VS} {tailOf mainF fs} {p} (tailS mainF fs) e)

  -- (decision B) no compare with 0 as a condition: the emission writes a tag's or a compare's
  -- (`VCode.Compile.ZfJoin` writes them, in the file's image), so the guard holds vacuously
  notZf-br : ∀ {r} → EmitCond ro r → ∀ z ℓ → NotZfI (instr-ctrl (c-branch-reg r z ℓ))
  notZf-br (ec-tag _)     z ℓ = tt
  notZf-br (ec-cmp _ _ _ _) z ℓ = tt

  QZ : QR NotZfI (λ _ → ⊤)
  QZ = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ _ _ _ _ → tt
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {NotZfI} (λ p x → tt) v
    ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ r z ℓ {c} → notZf-br c z ℓ ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-zf : ∀ mainF fs → ZfGuard (progC mainF fs)
  em-zf mainF fs zero    r z ℓ ()
  em-zf mainF fs (suc p) r z ℓ e =
    ⊥-elim (fetch-All {NotZfI} {tailOf mainF fs} {p}
              (progQ QZ mainF fs (allF-any (λ _ → tt) mainF) (Data.List.Relation.Unary.All.tabulate (λ {f} _ → allF-any (λ _ → tt) f))) e)

  ----------------------------------------------------------------------
  -- from the VCode's facts
  ----------------------------------------------------------------------

  QA : QR AllocMinI SzI
  QA = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ _ _ _ _ → tt
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ s _ → s ; q-free = λ _ _ s → s ; q-chain = λ _ _ _ s → s
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {AllocMinI} (λ p x → tt) v
    ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-alloc : ∀ mainF fs → AllF SzI mainF → All (AllF SzI) fs → All AllocMinI (progC mainF fs)
  em-alloc mainF fs am afs = tt ∷ progQ QA mainF fs am afs

  -- (plan 0.159) an allocation's register: any where the target's allocator writes any, else Output
  QO : QR (AllocTo (RegOps.alloc-any ro)) (λ _ → ⊤)
  QO = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ _ _ _ _ → tt
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ _ _ {a} → a ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {AllocTo (RegOps.alloc-any ro)} (λ p x → tt) v
    ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-to : ∀ mainF fs → All (AllocTo (RegOps.alloc-any ro)) (progC mainF fs)
  em-to mainF fs = tt ∷ progQ QO mainF fs (allF-any (λ _ → tt) mainF) (Data.List.Relation.Unary.All.tabulate (λ {f} _ → allF-any (λ _ → tt) f))

  -- (decision c) a compare's operand is one a machine at memop flag `m` reads, where the emission leaves a
  -- memory or immediate operand only on a target that has them
  module _ {m : Bool} (mo : RegOps.mem-opnd ro ≡ true → m ≡ true) (im : RegOps.imm-opnd ro ≡ true → m ≡ true) where
    private
      fit-true : ∀ x → m ≡ true → ropnds-fit m (x ∷ []) ≡ true
      fit-true x refl = refl

      fit-reg : ∀ b r → ropnds-fit b (ro-reg r ∷ []) ≡ true
      fit-reg true  r = refl
      fit-reg false r = refl

      fit-of : ∀ x → OpndOk ro x → ropnds-fit m (x ∷ []) ≡ true
      fit-of (ro-reg r)  k = fit-reg m r
      fit-of (ro-at r j) k = fit-true (ro-at r j) (mo k)
      fit-of (ro-lit n)  k = fit-true (ro-lit n) (im k)

      fit-br : ∀ {r} → EmitCond ro r → ∀ z ℓ → CmpFit m (instr-ctrl (c-branch-reg r z ℓ))
      fit-br (ec-tag _)       z ℓ = tt
      fit-br (ec-cmp _ _ x k) z ℓ = fit-of x k

      QF : QR (CmpFit m) (λ _ → ⊤)
      QF = record
        { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
        ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ _ _ _ _ → tt
        ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
        ; q-alloc = λ _ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
        ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {CmpFit m} (λ p x → tt) v
        ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
        ; q-jmp = λ _ → tt ; q-br = λ r z ℓ {c} → fit-br c z ℓ ; q-lab = λ _ → tt ; q-ret = λ _ → tt
        ; q-lv = tt ; q-ent = λ _ _ → tt }

    em-fit : ∀ mainF fs → All (CmpFit m) (progC mainF fs)
    em-fit mainF fs = tt ∷ progQ QF mainF fs (allF-any (λ _ → tt) mainF) (Data.List.Relation.Unary.All.tabulate (λ {f} _ → allF-any (λ _ → tt) f))

  -- D765 continued: a tag the image loads is a `vtag`'s, so a coproduct injection's when the VCode's is
  QT : QR TagI TgI
  QT = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ w _ → w ; q-lcode = λ _ _ _ _ → tt
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {TagI} (λ p x → tt) v
    ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-tags : ∀ mainF fs → AllF TgI mainF → All (AllF TgI) fs → All TagI (progC mainF fs)
  em-tags mainF fs tm tfs = tt ∷ progQ QT mainF fs tm tfs

  -- the call's scan, by `VCode.Emit.ImageFacts.Entries` (`fr`: any frame, `findFn`'s is not read)
  module EN = Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst k ro free ldNE VFun.frame

  found : ∀ mainF VP q {F} → lookupF VP q ≡ just F → Σ ℕ λ j → find-entry (progC mainF VP) q ≡ just j
  found mainF VP q {F} e =
    let r = EN.entryAt mainF VP q {F} (trans (lookupF-eq {FS} Data.Nat._≟_ ldConst VFun.frame VP q) e)
    in proj₁ r , proj₁ (proj₂ r)

  QC : ∀ mainF VP → QR (CallR (progC mainF VP)) (λ i → callI VP i ≡ true)
  QC mainF VP = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ _ _ _ _ → tt
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {CallR (progC mainF VP)} (λ p x → tt) v
    ; q-call = λ f as rs e → let F = just-of _ (lookupF VP (e-fn f)) e in found mainF VP (e-fn f) (proj₂ F)
    ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-calls : ∀ mainF VP → callsF VP mainF ≡ true → All (λ f → callsF VP f ≡ true) VP
           → ∀ p f → fetch (progC mainF VP) p ≡ just (instr-ctrl (c-call-fn f)) → Σ ℕ λ j → find-fn (progC mainF VP) f ≡ just j
  em-calls mainF VP cm cs zero    f ()
  em-calls mainF VP cm cs (suc p) f e =
    fetch-All {CallR (progC mainF VP)} {tailOf mainF VP} {p}
      (progQ (QC mainF VP) mainF VP (callsAllF VP mainF cm) (Data.List.Relation.Unary.All.map (λ {g} → callsAllF VP g) cs)) e

  QK : ∀ mainF VP → QR (CodeR (progC mainF VP)) (CodeP VP)
  QK mainF VP = record
    { q-lreg = λ _ _ → tt ; q-lconst = λ _ _ → tt ; q-lslot = λ _ _ → tt ; q-lat = λ _ _ _ → tt ; q-lads = λ _ _ → tt
    ; q-lada = λ _ _ _ → tt ; q-ltag = λ _ _ _ _ → tt ; q-lcode = λ d ℓ c r → found mainF VP (e-thunk ℓ) (proj₂ c)
    ; q-sslot = λ _ _ → tt ; q-sat = λ _ _ _ → tt
    ; q-alloc = λ _ _ _ _ → tt ; q-free = λ _ _ _ → tt ; q-chain = λ _ _ _ _ → tt
    ; q-op = λ _ → tt ; q-sig = λ _ _ _ _ → tt ; q-lit = λ d v _ → litQ {CodeR (progC mainF VP)} (λ p x → tt) v
    ; q-call = λ _ _ _ _ → tt ; q-cc = λ _ _ _ _ _ → tt ; q-sv = tt
    ; q-jmp = λ _ → tt ; q-br = λ _ _ _ → tt ; q-lab = λ _ → tt ; q-ret = λ _ → tt
    ; q-lv = tt ; q-ent = λ _ _ → tt }

  em-code : ∀ mainF VP → AllF (CodeP VP) mainF → All (AllF (CodeP VP)) VP
          → ∀ p ℓ r → fetch (progC mainF VP) p ≡ just (instr-load (s-code ℓ) r) → Σ ℕ λ j → find-thunk (progC mainF VP) ℓ ≡ just j
  em-code mainF VP cm cs zero    ℓ r ()
  em-code mainF VP cm cs (suc p) ℓ r e = fetch-All {CodeR (progC mainF VP)} {tailOf mainF VP} {p} (progQ (QK mainF VP) mainF VP cm cs) e
