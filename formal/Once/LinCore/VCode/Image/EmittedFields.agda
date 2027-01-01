-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.EmittedFields (was `VImgEm`, T4b) — plan 0.159 (D743 item 7, the VCode image's shape
-- facts): ★ `Emitted`'s instruction-wise fields and the expansion's record-word facts OF `progC mainF fs`, for ANY
-- main and functions (no program evaluated, D700), read off the emitted forms (`VCode.Image.EveryInstruction`):
--   * `Shape`, from the form alone: its start at pc 0 and nowhere else (`em-zero`, `em-start`), every instruction
--     `ImageI` (`em-image`), no record word read or written (`no-lrec`, `no-srec`), an allocation's register
--     (`em-to`), a compare's operand (`em-fit`);
--   * `Meant`, from what is known of the instruction it is emitted for (`Known`): a cell's size one word at least
--     (`em-alloc`), a tag an injection's (`em-tags`), a direct call's callee found (`em-calls`), a code word's
--     thunk found (`em-code`: a `vcode`'s label a trampoline of the program).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VIns; _⨾_; jmp; brt; ret; leave; valloc; vfree; vfreec; vtake; vgive; vbump; vbumpt; vcode; vtag)
open import Once.LinCore.VCode.Check.Soundness fmt using (lookupF; lookupF-eq; callI; callOK; callsC; callsF)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS}
open import Once.LinCore.VCode.Compile.ZfJoin using (NotZfI)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; fetch-All; find-fn; find-thunk; find-entry; entry-of?)
open import Once.CCC.Machine.ZeroFlag using (ZfGuard; NoZf; zfBranch; guard-none)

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
SzI (vtake d j)    = 1 ≤ j
SzI (vgive s j)    = 1 ≤ j
SzI (vbump d j)    = 1 ≤ j
SzI (vbumpt d j)   = 1 ≤ j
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
CallR img i = ∀ f → FnCall i f → Σ ℕ λ j → find-fn img f ≡ just j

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

-- what is known of an instruction of the program `VP`: from how it is made, and its call checked
record Made (VP : List (VFun ℕ)) (i : VIns ℕ) : Set where
  constructor made
  field
    size : SzI i
    tag  : TgI i
    code : CodeP VP i

record Known (VP : List (VFun ℕ)) (i : VIns ℕ) : Set where
  constructor known
  field
    is   : Made VP i
    call : callI VP i ≡ true

knownF : ∀ VP f → AllF (Made VP) f → callsF VP f ≡ true → AllF (Known VP) f
knownF VP f m c = allF-map (λ i (m , c) → known m c) f (allF-zip f m (callsAllF VP f c))

-- ★ of an image's instruction: from its form alone (`any`: the target's allocator writes any register; `ro`'s
-- memory and immediate operands `m`'s)
record Shape (any m mi : Bool) (i : AbstractInstr) : Set where
  constructor shp
  field
    vs  : VS i
    zf  : NotZfI i
    to  : AllocTo any i
    fit : CmpFit m mi i

-- …and from what is known of the instruction it is emitted for
record Meant (img : AbstractTrace) (i : AbstractInstr) : Set where
  constructor mnt
  field
    min  : AllocMinI i
    tag  : TagI i
    call : CallR img i
    code : CodeR img i

private
  triv : ∀ {any m mi i} → EmittableI i → NoRecI i → NotZfI i → AllocTo any i → CmpFit m mi i → Shape any m mi i
  triv a b c d e = shp (a , b) c d e

plain-shape : ∀ {any m mi i} → Plain i → Shape any m mi i
plain-shape (p-lreg _ _)    = triv tt tt tt tt tt
plain-shape (p-lslot _ _)   = triv tt tt tt tt tt
plain-shape (p-lat _ _ _)   = triv tt tt tt tt tt
plain-shape (p-const _ _ _) = triv tt tt tt tt tt
plain-shape (p-lads _ _)    = triv tt tt tt tt tt
plain-shape (p-lada _ _ _)  = triv tt tt tt tt tt
plain-shape (p-sslot _ _)   = triv tt tt tt tt tt
plain-shape (p-sat _ _ _)   = triv tt tt tt tt tt
plain-shape (p-op _)        = triv tt tt tt tt tt
plain-shape p-sv            = triv tt tt tt tt tt

plain-meant : ∀ {img i} → Plain i → Meant img i
plain-meant (p-lreg _ _)    = mnt tt tt (λ _ ()) tt
plain-meant (p-lslot _ _)   = mnt tt tt (λ _ ()) tt
plain-meant (p-lat _ _ _)   = mnt tt tt (λ _ ()) tt
plain-meant (p-const _ _ _) = mnt tt tt (λ _ ()) tt
plain-meant (p-lads _ _)    = mnt tt tt (λ _ ()) tt
plain-meant (p-lada _ _ _)  = mnt tt tt (λ _ ()) tt
plain-meant (p-sslot _ _)   = mnt tt tt (λ _ ()) tt
plain-meant (p-sat _ _ _)   = mnt tt tt (λ _ ()) tt
plain-meant (p-op _)        = mnt tt tt (λ _ ()) tt
plain-meant p-sv            = mnt tt tt (λ _ ()) tt

-- (decision c) a compare's operand is one a machine at memop flag `m` and immediate flag `mi` (D917) reads, where the emission leaves a
-- memory or immediate operand only on a target that has them
Opnds : RegOps → Bool → Bool → Set
Opnds ro m mi = (RegOps.mem-opnd ro ≡ true → m ≡ true) × (RegOps.imm-opnd ro ≡ true → mi ≡ true)

private
  fit-true : ∀ {m} mi x → m ≡ true → ropnds-fit m mi (x ∷ []) ≡ true
  fit-true mi x refl = refl

  fit-reg : ∀ b mi r → ropnds-fit b mi (ro-reg r ∷ []) ≡ true
  fit-reg true  mi r = refl
  fit-reg false mi r = refl

  fit-lit : ∀ b {mi} n → mi ≡ true → ropnds-fit b mi (ro-lit n ∷ []) ≡ true
  fit-lit true  n refl = refl
  fit-lit false n refl = refl

  fit-of : ∀ {ro m mi} → Opnds ro m mi → ∀ x → OpndOk ro x → ropnds-fit m mi (x ∷ []) ≡ true
  fit-of {m = m} {mi} o (ro-reg r)  k = fit-reg m mi r
  fit-of {m = m} {mi} o (ro-at r j) k = fit-true mi (ro-at r j) (proj₁ o k)
  fit-of {m = m} {mi} o (ro-lit n)  k = fit-lit m n (proj₂ o k)

br-shape : ∀ {ro any m mi cd} → Opnds ro m mi → EmitCond ro cd → ∀ z ℓ → Shape any m mi (instr-ctrl (c-branch-reg cd z ℓ))
br-shape o (ec-tag _)       z ℓ = triv tt tt tt tt tt
br-shape o (ec-cmp _ _ x k) z ℓ = triv tt tt tt tt (fit-of o x k)
br-shape o (ec-mem _ _ _)   z ℓ = triv tt tt tt tt tt

straight-shape : ∀ {ro m mi P i} → SForm ro P i → Shape (RegOps.alloc-any ro) m mi i
straight-shape (x-plain p)                  = plain-shape p
straight-shape (x-tag _ _)                  = triv tt tt tt tt tt
straight-shape (x-code _ _)                 = triv tt tt tt tt tt
straight-shape (x-alloc _ _ a)              = triv tt tt tt a tt
straight-shape (x-free _ _ _)                   = triv tt tt tt tt tt
straight-shape (x-chain _ _ _)                  = triv tt tt tt tt tt
straight-shape (x-sig _)                    = triv tt tt tt tt tt
straight-shape (x-fn _)                     = triv tt tt tt tt tt
straight-shape (x-top _)                    = triv tt tt tt tt tt
straight-shape (x-clos _)                   = triv tt tt tt tt tt
straight-shape (x-stack _ (so-push _ _))    = triv tt tt tt tt tt
straight-shape (x-stack _ (so-pushz _ _ _)) = triv tt tt tt tt tt
straight-shape (x-stack _ (so-keep _ _))    = triv tt tt tt tt tt
straight-shape (x-stack _ (so-pop _ _))     = triv tt tt tt tt tt
straight-shape (x-list _ _)                 = triv tt tt tt tt tt

shape : ∀ {ro m mi P i} → Opnds ro m mi → PForm ro P i → Shape (RegOps.alloc-any ro) m mi i
shape o (x-b (x-s s))      = straight-shape s
shape o (x-b (x-jmp _))    = triv tt tt tt tt tt
shape o (x-b (x-br c z ℓ)) = br-shape o c z ℓ
shape o (x-b (x-ret _))    = triv tt tt tt tt tt
shape o (x-b x-lv)         = triv tt tt tt tt tt
shape o (x-b (x-lab _))    = triv tt tt tt tt tt
shape o (x-ent _ _)        = triv tt tt tt tt tt

module E (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Forms ldConst ld k ro H free using (tailOf; progF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (progC; frOf)

  ----------------------------------------------------------------------
  -- held by every emitted program
  ----------------------------------------------------------------------

  shapes : ∀ {m mi} → Opnds ro m mi → ∀ mainF fs → All (Shape (RegOps.alloc-any ro) m mi) (tailOf mainF fs)
  shapes o mainF fs = Data.List.Relation.Unary.All.map (shape o) (progF mainF fs (anyF mainF) (anyFs fs))

  private
    shapes′ : ∀ mainF fs → All (Shape (RegOps.alloc-any ro) true true) (tailOf mainF fs)
    shapes′ = shapes ((λ _ → refl) , (λ _ → refl))

  tailS : ∀ mainF fs → All VS (tailOf mainF fs)
  tailS mainF fs = Data.List.Relation.Unary.All.map Shape.vs (shapes′ mainF fs)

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

  -- (decision B) no compare with 0 as a condition (`VCode.Compile.ZfJoin` writes them, in the file's image), so
  -- the guard holds vacuously
  no-zf : ∀ mainF fs → All NoZf (progC mainF fs)
  em-zf : ∀ mainF fs → ZfGuard (progC mainF fs)
  em-zf mainF fs = guard-none nothing (progC mainF fs) (no-zf mainF fs)

  no-zf mainF fs = refl ∷ Data.List.Relation.Unary.All.map (λ {i} s → none i (Shape.zf s)) (shapes′ mainF fs)
    where
      none : ∀ i → NotZfI i → NoZf i
      none (instr-ctrl (c-branch-reg (cd-zf r) _ _))    ()
      none (instr-ctrl (c-branch-reg (cd-tag r) _ _))   _ = refl
      none (instr-ctrl (c-branch-reg (cd-cmp _ _ _) _ _)) _ = refl
      none (instr-ctrl (c-branch-reg (cd-mem _ _) _ _)) _ = refl
      none (instr-ctrl (c-label _))           _ = refl
      none (instr-ctrl (c-jmp _))             _ = refl
      none (instr-ctrl (c-branch-tag-zero _)) _ = refl
      none (instr-ctrl (c-entry _ _))         _ = refl
      none (instr-ctrl (c-ret _))             _ = refl
      none (instr-ctrl (c-call-fn _))         _ = refl
      none (instr-ctrl (c-start _ _))         _ = refl
      none (instr-ctrl c-leave)               _ = refl
      none (instr-ctrl (c-push _))            _ = refl
      none (instr-ctrl (c-pop _))             _ = refl
      none (instr-ctrl (c-push-at _ _))       _ = refl
      none (instr-ctrl (c-keep _))            _ = refl
      none (instr-ctrl (c-call-top _))        _ = refl
      none (instr-load _ _)        _ = refl
      none (instr-store _ _)       _ = refl
      none (instr-free-heap _)     _ = refl
      none (instr-free-chain _ _ _)    _ = refl
      none instr-call-closure      _ = refl
      none (instr-sigop _)         _ = refl
      none instr-save-closure-reg  _ = refl
      none (instr-alloc-heap _ _)  _ = refl
      none (instr-reg-op _)        _ = refl
      none (instr-room _)          _ = refl
      none (instr-list _)          _ = refl
  -- (plan 0.159) an allocation's register: any where the target's allocator writes any, else Output
  em-to : ∀ mainF fs → All (AllocTo (RegOps.alloc-any ro)) (progC mainF fs)
  em-to mainF fs = tt ∷ Data.List.Relation.Unary.All.map Shape.to (shapes′ mainF fs)

  em-fit : ∀ {m mi} → Opnds ro m mi → ∀ mainF fs → All (CmpFit m mi) (progC mainF fs)
  em-fit o mainF fs = tt ∷ Data.List.Relation.Unary.All.map Shape.fit (shapes o mainF fs)

  ----------------------------------------------------------------------
  -- from the VCode's facts
  ----------------------------------------------------------------------

  -- the call's scan, by `VCode.Emit.ImageFacts.Entries` (`fr`: any frame, `findFn`'s is not read)
  module EN = Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst ld k ro H free VFun.frame

  found : ∀ mainF VP q {F} → lookupF VP q ≡ just F → Σ ℕ λ j → find-entry (progC mainF VP) q ≡ just j
  found mainF VP q {F} e =
    let r = EN.entryAt mainF VP q {F} (trans (lookupF-eq {FS} Data.Nat._≟_ ldConst VFun.frame VP q) e)
    in proj₁ r , proj₁ (proj₂ r)

  module _ (mainF : VFun ℕ) (VP : List (VFun ℕ)) where
    private
      img = progC mainF VP

      callee : ∀ f as rs → callOK VP f as rs ≡ true → Σ ℕ λ j → find-fn img f ≡ just j
      callee f as rs e = found mainF VP (e-fn f) (proj₂ (just-of _ (lookupF VP (e-fn f)) e))

    meant-s : ∀ {i} → SForm ro (Known VP) i → Meant img i
    meant-s (x-plain p)                    = plain-meant p
    meant-s (x-tag w _)                    = mnt tt (Made.tag (Known.is w)) (λ _ ()) tt
    meant-s (x-code {ℓ = ℓ} w _)           = mnt tt tt (λ _ ()) (found mainF VP (e-thunk ℓ) (proj₂ (Made.code (Known.is w))))
    meant-s (x-alloc w _ _)                = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-free w _ _)                     = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-chain w _ _)                = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-sig _)                      = mnt tt tt (λ _ ()) tt
    meant-s (x-fn {f} {as} {rs} w)         = mnt tt tt (λ { _ fc-fn → callee f as rs (Known.call w) }) tt
    meant-s (x-top {f} {as} {rs} w)        = mnt tt tt (λ { _ fc-top → callee f as rs (Known.call w) }) tt
    meant-s (x-clos _)                     = mnt tt tt (λ _ ()) tt
    meant-s (x-stack _ (so-push _ _))      = mnt tt tt (λ _ ()) tt
    meant-s (x-stack _ (so-pushz _ _ _))   = mnt tt tt (λ _ ()) tt
    meant-s (x-stack _ (so-keep _ _))      = mnt tt tt (λ _ ()) tt
    meant-s (x-stack _ (so-pop _ _))       = mnt tt tt (λ _ ()) tt
    meant-s (x-list w (lo-take _ _ _))     = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-list w (lo-give _ _ _))     = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-list w (lo-bump _ _ _))     = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-list w (lo-bumpt _ _ _))    = mnt (Made.size (Known.is w)) tt (λ _ ()) tt
    meant-s (x-list w lo-fits)             = mnt tt tt (λ _ ()) tt
    meant-s (x-list w (lo-room _))         = mnt tt tt (λ _ ()) tt

    meant : ∀ {i} → PForm ro (Known VP) i → Meant img i
    meant (x-b (x-s s))      = meant-s s
    meant (x-b (x-jmp _))    = mnt tt tt (λ _ ()) tt
    meant (x-b (x-br _ _ _)) = mnt tt tt (λ _ ()) tt
    meant (x-b (x-ret _))    = mnt tt tt (λ _ ()) tt
    meant (x-b x-lv)         = mnt tt tt (λ _ ()) tt
    meant (x-b (x-lab _))    = mnt tt tt (λ _ ()) tt
    meant (x-ent _ _)        = mnt tt tt (λ _ ()) tt

    module Facts (km : AllF (Known VP) mainF) (ks : All (AllF (Known VP)) VP) where

      meants : All (Meant img) (tailOf mainF VP)
      meants = Data.List.Relation.Unary.All.map meant (progF mainF VP km ks)

      em-alloc : All AllocMinI img
      em-alloc = tt ∷ Data.List.Relation.Unary.All.map Meant.min meants

      -- D765 continued: a tag the image loads is a `vtag`'s, so a coproduct injection's when the VCode's is
      em-tags : All TagI img
      em-tags = tt ∷ Data.List.Relation.Unary.All.map Meant.tag meants

      em-calls : ∀ p i f → fetch img p ≡ just i → FnCall i f → Σ ℕ λ j → find-fn img f ≡ just j
      em-calls zero    ._ f refl ()
      em-calls (suc p) i  f e    c = Meant.call (fetch-All {Meant img} {tailOf mainF VP} {p} meants e) f c

      em-code : ∀ p ℓ r → fetch img p ≡ just (instr-load (s-code ℓ) r) → Σ ℕ λ j → find-thunk img ℓ ≡ just j
      em-code zero    ℓ r ()
      em-code (suc p) ℓ r e = Meant.code (fetch-All {Meant img} {tailOf mainF VP} {p} meants e)
