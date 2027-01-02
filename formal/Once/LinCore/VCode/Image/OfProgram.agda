-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.OfProgram — plan 0.159 P1 (was `Image.AtProgram`, `Image.Owed`'s op calls and
-- `Image.Symbols`' invariants, each at the lowering's own program): ★ THE IMAGE OF ANY PROGRAM WITH `ProgOK`
-- (`VCode.Check.Program`): what the arch layer reads of it (`emitted`), its op calls (`named-op`), its symbol invariants
-- (`sym-inv`, D535).
--
-- The program is a variable, so nothing here is compared by running the lowering (D700). Its ops are the one thing not
-- decided: `OpsIn U`, every op one of `U`'s as the lowering writes it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module Once.LinCore.VCode.Image.OfProgram (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                              (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≢_; sym; trans; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Nullary
open import Once.Adequacy.RewriteOwned using (Named)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)
open import Once.CCC.Machine.AllocTo using (AllocTo)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps; instr-load; instr-store; instr-sigop; s-word; p-rec; instr-list; CmpFit)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Machine.FrameFree using (CoveredI; RoomL)
open import Once.LinCore.Apex.ImageInterface using (shaped)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (Sig; sig; module Sig)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (Univ; module Univ)
open import Once.LinCore.Lower (fs-numerics FS) bw using (cmpOf; opSig; EntName; Fam; nameF)
open import Once.LinCore.VCode.Syntax (fs-numerics FS)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (lookupF; callOK; targetsF; allI; allIF)
import Once.LinCore.VCode.Check.Program
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS}
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (Made; Known; knownF; module E)
open import Once.LinCore.VCode.Image.Ops (fs-numerics FS) bw {FS} using (OpIn; OpsIn)
open import Once.LinCore.VCode.Image.FreeLeaves (fs-numerics FS) (fs-ffi FS) bw {FS} using (StackI)
import Data.Bool.ListAction
import Data.List.Relation.Unary.All
import Data.Maybe.Base
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Codegen.RoomChecksFacts
import Once.CCC.Codegen.RoomReserve
import Once.CCC.Machine.LeafPoints
import Once.LinCore.Image.ArithBlocks
import Once.LinCore.ImageOwned
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Emit.Mates {FS} using (entry-eq)
import Once.LinCore.VCode.Image.Emitted
import Once.LinCore.VCode.Image.EmittedImage
import Once.LinCore.VCode.Image.ProgramVia
import Once.LinCore.VCode.Image.ThroughRegister
import Once.LinCore.VCode.Image.FreeLeaves
import Once.LinCore.VCode.Image.SymbolsAny

open FlatMachine {FS} using (fetch; fetch-All; find-entry)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} e = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  t≢f : true ≡ false → ⊥
  t≢f ()

  -- a Boolean check of every instruction, as a proof
  allC-of : ∀ p c → allI p c ≡ true → AllC (λ i → p i ≡ true) c
  allC-of p (i ⨾ c)             e = ∧-l {p i} e , allC-of p c (∧-r {p i} e)
  allC-of p (jmp l as)          e = tt
  allC-of p (brt t l₀ a₀ l₁ a₁) e = tt
  allC-of p (ret xs)            e = tt
  allC-of p leave               e = tt

  allF-of : ∀ p f → allIF p f ≡ true → AllF (λ i → p i ≡ true) f
  allF-of p f e = allC-of p (VFun.entry f) (∧-l {allI p (VFun.entry f)} e) , go (VFun.blocks f) (∧-r {allI p (VFun.entry f)} e)
    where
      go : ∀ bs → Data.Bool.ListAction.all (λ b → allI p (VBlock.body b)) bs ≡ true → All (λ b → AllC (λ i → p i ≡ true) (VBlock.body b)) bs
      go []       e = []
      go (b ∷ bs) e = allC-of p (VBlock.body b) (∧-l {allI p (VBlock.body b)} e) ∷ go bs (∧-r {allI p (VBlock.body b)} e)

  -- a function found: one of the program's, so named
  lookup-named : ∀ {Q : EntryId → Set} VP x {F} → lookupF VP x ≡ just F → All (λ g → Q (VFun.name g)) VP → Q x
  lookup-named {Q} (f ∷ fs) x e (q ∷ qs) = go (VFun.name f ≟ᴱ x) e
    where
      go : (d : Dec (VFun.name f ≡ x)) → (Data.Bool.Base.if Relation.Nullary.does d then just f else lookupF fs x) ≡ just _ → Q x
      go (yes p) _ = subst Q p q
      go (no _)  e = lookup-named {Q} fs x e qs

module P (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool)
         (N : ℕ) (mainF : VFun ℕ) (VP : List (VFun ℕ))
         (ok : Once.LinCore.VCode.Check.Program.P.ProgOK (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
                (Once.LinCore.VCode.Check.Program.P.cvP (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP)) where
  open Once.LinCore.VCode.Check.Program.P (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
    using (FunIs; module FunIs; module ProgOK; cvP; cvPush; in-push; push-free; push-vop; checkedF)
  open ProgOK ok
  open Once.LinCore.VCode.Emit.Vop.VopShape (fs-numerics FS) {FS} ldConst using (vopI; vopP; vopI⇒vopP)
  private
    module EM = Once.LinCore.VCode.Image.Emitted.Em o FS slot-size word-eq ldConst ld k ro H free using (VFacts; emitted)
    module FL = Once.LinCore.VCode.Image.FreeLeaves.F (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro H free using (StackFree; module At)
    module SY = Once.LinCore.VCode.Image.SymbolsAny.F (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro H free using (entsDst; entsShape; jumpsIn; labsDst; labsShape)
    module EE = E ldConst ld k ro H free using (em-fit; em-to; found; no-lrec; no-srec; no-zf)
    module EI = Once.LinCore.VCode.Image.EmittedImage.Image o FS slot-size word-eq bw ldConst ld k ro H free using (emittedR; ents-eq; jmps-eq; labs-eq; progFR)
    module PV = Once.LinCore.VCode.Image.ProgramVia.Image (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro H free using (progR-tail; tailR; via)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog (fs-numerics FS) ldConst k ro H free using (progC; progR; frOf)
  open Forms ldConst ld k ro H free using (progF)
  open Once.LinCore.VCode.Image.ThroughRegister {FS} (Once.LinCore.VCode.Compile.Emit.EmitAt.rF (fs-numerics FS) ldConst k ro H)
    using (same; sw-ld; sw-st; sw-ad₀; sw-ad; via-all; back-own; mates)

  -- ★ the image emitted, shaped at main's frame
  image : AbstractTrace
  image = progR mainF VP

  tail : AbstractTrace
  tail = PV.tailR mainF VP

  image-shaped : image ≡ shaped (frOf mainF) tail
  image-shaped = PV.progR-tail mainF VP

  private
    vf : ∀ {g} → FunIs cvP g → EM.VFacts VP g
    vf i = record { targets = FunIs.targets i ; calls = FunIs.calls i ; mades = FunIs.mades i }

    vfs : All (EM.VFacts VP) VP
    vfs = Data.List.Relation.Unary.All.map vf funs-are
    tgs : All (λ g → targetsF g ≡ true) VP
    tgs = Data.List.Relation.Unary.All.map FunIs.targets funs-are

    -- ★ (plan 0.159 step 4a (3g)) the plain image, through the frame's register the one emitted
    via : Once.LinCore.VCode.Image.ThroughRegister.Via {FS} (Once.LinCore.VCode.Compile.Emit.EmitAt.rF (fs-numerics FS) ldConst k ro H) (progC mainF VP) image
    via = PV.via mainF VP apart (FunIs.targets main-is) tgs (Data.List.Relation.Unary.All.map checkedF funs-are)

    forms : ∀ {Q} → AllF Q mainF → All (AllF Q) VP → All (PForm ro Q) tail
    forms = EI.progFR mainF VP apart (FunIs.targets main-is) tgs (Data.List.Relation.Unary.All.map checkedF funs-are)

    covered : ∀ {g} → FunIs cvP g → AllF (λ i → vopP i ≡ true) g
    covered {g} i = at (allIF vopI g) refl
      where
        at : ∀ x → allIF vopI g ≡ x → AllF (λ i → vopP i ≡ true) g
        at true  e = allF-map (λ j q → vopI⇒vopP j q) g (allF-of vopI g e)
        at false e = allF-of vopP g (push-vop g (in-push i e))

    -- an instruction today's cover holds neither pushes nor pops
    no-stack : ∀ i → vopI i ≡ true → StackI i ≡ true → ⊥
    no-stack (vpush _)        () _
    no-stack (vpop _)         () _
    no-stack (vpushz _ _)     () _
    no-stack (vkeep _)        () _
    no-stack (vcallt _ _ _)   () _

  -- ★ it holds no free list, and pushes only in the push mode: its instructions are the covered ones
  private
    cv-of : ∀ {i} → PForm ro (λ j → vopP j ≡ true) i → CoveredI i
    cv-of (x-b (x-s (x-plain (p-lreg _ _))))            = tt
    cv-of (x-b (x-s (x-plain (p-lslot _ _))))           = tt
    cv-of (x-b (x-s (x-plain (p-lat _ _ _))))           = tt
    cv-of (x-b (x-s (x-plain (p-const _ _ _))))         = tt
    cv-of (x-b (x-s (x-plain (p-lads _ _))))            = tt
    cv-of (x-b (x-s (x-plain (p-lada _ _ _))))          = tt
    cv-of (x-b (x-s (x-plain (p-sslot _ _))))           = tt
    cv-of (x-b (x-s (x-plain (p-sat _ _ _))))           = tt
    cv-of (x-b (x-s (x-plain (p-op _))))                = tt
    cv-of (x-b (x-s (x-plain p-sv)))                    = tt
    cv-of (x-b (x-s (x-tag _ _)))                       = tt
    cv-of (x-b (x-s (x-code _ _)))                      = tt
    cv-of (x-b (x-s (x-alloc _ _ _)))                   = tt
    cv-of (x-b (x-s (x-free _ _ _)))                        = tt
    cv-of (x-b (x-s (x-chain _ _ _)))                       = tt
    cv-of (x-b (x-s (x-sig _)))                         = tt
    cv-of (x-b (x-s (x-fn _)))                          = tt
    cv-of (x-b (x-s (x-top _)))                        = tt
    cv-of (x-b (x-s (x-clos _)))                        = tt
    cv-of (x-b (x-s (x-list () (lo-take _ _ _))))
    cv-of (x-b (x-s (x-list () (lo-give _ _ _))))
    cv-of (x-b (x-s (x-list () (lo-bump _ _ _))))
    cv-of (x-b (x-s (x-list _ (lo-bumpt _ _ _))))      = tt
    cv-of (x-b (x-s (x-list _ lo-fits)))               = tt
    cv-of (x-b (x-s (x-list _ (lo-room _))))           = tt
    cv-of (x-b (x-jmp _))                               = tt
    cv-of (x-b (x-br _ _ _))                            = tt
    cv-of (x-b (x-ret _))                               = tt
    cv-of (x-b x-lv)                                    = tt
    cv-of (x-b (x-lab _))                               = tt
    cv-of (x-ent _ _)                                   = tt
    cv-of (x-b (x-s (x-stack _ (so-push _ _))))       = tt
    cv-of (x-b (x-s (x-stack _ (so-pushz _ _ _))))    = tt
    cv-of (x-b (x-s (x-stack _ (so-keep _ _))))        = tt
    cv-of (x-b (x-s (x-stack _ (so-pop _ _))))         = tt

    -- an emitted list op is a room ask (the image holds `instr-free-chain`; its `l-link` comes at the expansion)
    pf-list : ∀ {o} → PForm ro (λ j → vopP j ≡ true) (instr-list o) → RoomL o
    pf-list (x-b (x-s (x-list () (lo-take _ _ _))))
    pf-list (x-b (x-s (x-list () (lo-give _ _ _))))
    pf-list (x-b (x-s (x-list () (lo-bump _ _ _))))
    pf-list (x-b (x-s (x-list _ (lo-bumpt _ _ _)))) = tt
    pf-list (x-b (x-s (x-list _ lo-fits))) = tt
    pf-list (x-b (x-s (x-list _ (lo-room _)))) = tt

    img-nolist : All (λ i → ∀ o → i ≡ instr-list o → RoomL o) image
    img-nolist = (λ _ ()) ∷ Data.List.Relation.Unary.All.map (λ { pf o refl → pf-list pf })
                   (forms (covered main-is) (Data.List.Relation.Unary.All.map covered funs-are))

  -- ★★ what the arch layer reads of it
  emitted : RegOps.align-1 ro ≡ FrameSemantics.frame-align FS
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq image
  emitted al = EI.emittedR via (EE.no-zf mainF VP)
    (EM.emitted mainF VP
      (subst (λ a → Once.CCC.Machine.LeafPoints.Leaves {FS} a (progC mainF VP)) al
             (FL.At.leaves mainF VP free-ok (FunIs.targets main-is) tgs main-retw funs-retw
                (stackless main-is) (Data.List.Relation.Unary.All.map stackless funs-are)))
      plain-covered
      (vf main-is) vfs)
    where
      plain-covered : All CoveredI (progC mainF VP)
      plain-covered = tt ∷ Data.List.Relation.Unary.All.map cv-of
                        (progF mainF VP (covered main-is) (Data.List.Relation.Unary.All.map covered funs-are))

      stackless : ∀ {g} → FunIs cvP g → FL.StackFree g
      stackless {g} i = at (allIF vopI g) refl
        where
          at : ∀ x → allIF vopI g ≡ x → FL.StackFree g
          at true  e = allF-map (λ j q s → ⊥-elim (no-stack j q s)) g (allF-of vopI g e)
          at false e = allF-map (λ j q s → push-free g (in-push i e)) g (allF-of vopP g (push-vop g (in-push i e)))

  -- ★ no record word (any emitted program)
  no-lrec : ∀ p w r → fetch image p ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
  no-lrec p w r e = EE.no-lrec mainF VP p w r (back-own via p (λ { same → refl }) e)

  no-srec : ∀ p w r → fetch image p ≡ just (instr-store r (p-rec w)) → ⊥
  no-srec p w r e = EE.no-srec mainF VP p w r (back-own via p (λ { same → refl }) e)

  -- ★ an allocation writes any register only where the target's allocator does; a compare's operand is one a machine at
  -- memop flag `m` reads
  alloc-to : All (AllocTo (RegOps.alloc-any ro)) image
  alloc-to = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) via (EE.em-to mainF VP)

  core-fit : ∀ {m mi} → (RegOps.mem-opnd ro ≡ true → m ≡ true) → (RegOps.imm-opnd ro ≡ true → mi ≡ true) → All (CmpFit m mi) image
  core-fit mo im = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) via (EE.em-fit (mo , im) mainF VP)

  -- ★ no loop of it holds a free list: its one list op is a push's room ask (`RoomL`)
  no-list : ∀ p l → fetch image p ≡ just (instr-list l) → RoomL l
  no-list p l e = fetch-All {λ i → ∀ o → i ≡ instr-list o → RoomL o} {image} {p} img-nolist e l refl

  ----------------------------------------------------------------------
  -- ★★ given its ops: the op calls, the symbols
  ----------------------------------------------------------------------

  module Ops (U : Univ) (ops : OpsIn U mainF VP) where

    -- an op call is what an op of the universe lowers to
    SigIn : AbstractInstr → Set
    SigIn i = ∀ {A B} (si : SigOpInfo A B) → i ≡ instr-sigop si → Σ Sig λ s → s ∈ Univ.ops U × sig si ≡ opSig s (cmpOf s)

    private
      none : ∀ {i} → (∀ {A B} (si : SigOpInfo A B) → i ≡ instr-sigop si → ⊥) → SigIn i
      none h si e = ⊥-elim (h si e)

      plain-sig : ∀ {i} → Plain i → SigIn i
      plain-sig (p-lreg _ _)    = none (λ _ ())
      plain-sig (p-lslot _ _)   = none (λ _ ())
      plain-sig (p-lat _ _ _)   = none (λ _ ())
      plain-sig (p-const _ _ _) = none (λ _ ())
      plain-sig (p-lads _ _)    = none (λ _ ())
      plain-sig (p-lada _ _ _)  = none (λ _ ())
      plain-sig (p-sslot _ _)   = none (λ _ ())
      plain-sig (p-sat _ _ _)   = none (λ _ ())
      plain-sig (p-op _)        = none (λ _ ())
      plain-sig p-sv            = none (λ _ ())

      straight-sig : ∀ {i} → SForm ro (OpIn U) i → SigIn i
      straight-sig (x-plain p)       = plain-sig p
      straight-sig (x-sig (s′ , m , e)) si refl = s′ , m , e
      straight-sig (x-tag _ _)       = none (λ _ ())
      straight-sig (x-code _ _)      = none (λ _ ())
      straight-sig (x-alloc _ _ _)   = none (λ _ ())
      straight-sig (x-free _ _ _)        = none (λ _ ())
      straight-sig (x-chain _ _ _)       = none (λ _ ())
      straight-sig (x-fn _)          = none (λ _ ())
      straight-sig (x-top _)         = none (λ _ ())
      straight-sig (x-clos _)        = none (λ _ ())
      straight-sig (x-stack _ _)     = none (λ _ ())
      straight-sig (x-list _ _)      = none (λ _ ())

      sig-of : ∀ {i} → PForm ro (OpIn U) i → SigIn i
      sig-of (x-b (x-s s))      = straight-sig s
      sig-of (x-b (x-jmp _))    = none (λ _ ())
      sig-of (x-b (x-br _ _ _)) = none (λ _ ())
      sig-of (x-b (x-ret _))    = none (λ _ ())
      sig-of (x-b x-lv)         = none (λ _ ())
      sig-of (x-b (x-lab _))    = none (λ _ ())
      sig-of (x-ent _ _)        = none (λ _ ())

    private
      image-sig : All SigIn image
      image-sig = (λ si ()) ∷ Data.List.Relation.Unary.All.map sig-of (forms (proj₁ ops) (proj₂ ops))

    private
      sig-re : ∀ n i → SigIn i → SigIn (Once.CCC.Codegen.RoomChecks.re n i)
      sig-re n i s {A} {B} si e = s si (Once.CCC.Codegen.RoomReserve.re-keep n i (instr-sigop si) e (λ _ _ ()))

    -- ★ every op call of the room-checked image: an op of the universe, lowered
    sigops : ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) image → Σ Sig λ s → s ∈ Univ.ops U × sig si ≡ opSig s (cmpOf s)
    sigops {A} {B} si m =
      Data.List.Relation.Unary.All.lookup {P = SigIn} (Once.CCC.Codegen.RoomChecksFacts.All-room (FrameSemantics.fs-rooms FS) {P = SigIn} image (λ _ si ()) sig-re image-sig) m {A} {B} si refl

    -- ★★ `named-op`: the universe's ops among `Uo`'s, `Uo`'s canonical, so each call names one of `Uo`'s blocks
    named-op : (Uo : Univ) → (∀ {s} → s ∈ Univ.ops U → s ∈ Univ.ops Uo) → (∀ {s} → s ∈ Univ.ops Uo → Canonical (Sig.info s))
             → ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) image
             → Named (Once.LinCore.Image.ArithBlocks.imageBlocks (fs-numerics FS) bw Uo) si
    named-op Uo incl canon si m =
      Once.LinCore.ImageOwned.named-call (fs-numerics FS) bw Uo canon si
        (proj₁ (sigops si m) , incl (proj₁ (proj₂ (sigops si m))) , proj₂ (proj₂ (sigops si m)))

    ----------------------------------------------------------------------
    -- ★★ the symbol invariants, at a universe `Uo` covering its ops
    ----------------------------------------------------------------------

    module R (Uo : Univ) (incl : ∀ {s} → s ∈ Univ.ops U → s ∈ Univ.ops Uo)
             (canon : ∀ {s} → s ∈ Univ.ops Uo → Canonical (Sig.info s)) where
      private
        module I = Once.LinCore.ImageSyms.Inv (fs-numerics FS) (fs-ffi FS) bw {FS}
                     (Once.LinCore.Image.ArithBlocks.imageBlocks (fs-numerics FS) bw Uo) (frOf mainF) tail using (RefI; SymInv; image)

        -- an entry the program has: the image's scan finds it (`found`, of the plain image; the same scan)
        found′ : ∀ q {F} → lookupF VP q ≡ just F → Σ ℕ λ j → find-entry I.image q ≡ just j
        found′ q e = subst (λ im → Σ ℕ λ j → find-entry im q ≡ just j) image-shaped (let (j , f) = EE.found mainF VP q e in j , trans (entry-eq (mates via) q) f)

        NameOK : EntryId → Set
        NameOK = EntName

        names : All (λ g → NameOK (VFun.name g)) VP
        names = Data.List.Relation.Unary.All.map (λ (i , _ , q) → i , q) funs-named

        -- what is read of an instruction: how it was made, its call checked, its op
        At : VIns ℕ → Set
        At i = Known VP i × OpIn U i

        atF : ∀ {g} → FunIs cvP g → AllF (OpIn U) g → AllF At g
        atF {g} i q = allF-zip g (knownF VP g (FunIs.mades i) (FunIs.calls i)) q

        atFs : ∀ {gs} → All (FunIs cvP) gs → All (AllF (OpIn U)) gs → All (AllF At) gs
        atFs []       []       = []
        atFs (i ∷ is) (q ∷ qs) = atF i q ∷ atFs is qs

        fn-name : ∀ {f} → NameOK (e-fn f) → Σ Fam λ φ → Σ ℕ λ j → f ≡ nameF φ j
        fn-name (j , inj₁ (φ , refl)) = φ , j , refl
        fn-name (j , inj₂ ())

        call-found : ∀ f as rs → callOK VP f as rs ≡ true → Σ (VFun ℕ) λ F → lookupF VP (e-fn f) ≡ just F
        call-found f as rs = go (lookupF VP (e-fn f)) refl
          where
            go : ∀ m → lookupF VP (e-fn f) ≡ m → Data.Maybe.Base.maybe′ _ false m ≡ true → Σ (VFun ℕ) λ F → lookupF VP (e-fn f) ≡ just F
            go (just F) q _ = F , q

        callRef : ∀ f as rs → callOK VP f as rs ≡ true
                → (Σ Fam λ φ → Σ ℕ λ j → f ≡ nameF φ j) × Σ ℕ (λ j → find-entry I.image (e-fn f) ≡ just j)
        callRef f as rs e =
          let (F , q) = call-found f as rs e
          in fn-name (lookup-named {NameOK} VP (e-fn f) q names) , found′ (e-fn f) q

        ref-s : ∀ {i} → SForm ro At i → I.RefI i
        ref-s (x-plain (p-lreg _ _))    = tt
        ref-s (x-plain (p-lslot _ _))   = tt
        ref-s (x-plain (p-lat _ _ _))   = tt
        ref-s (x-plain (p-const _ _ _)) = tt
        ref-s (x-plain (p-lads _ _))    = tt
        ref-s (x-plain (p-lada _ _ _))  = tt
        ref-s (x-plain (p-sslot _ _))   = tt
        ref-s (x-plain (p-sat _ _ _))   = tt
        ref-s (x-plain (p-op _))        = tt
        ref-s (x-plain p-sv)            = tt
        ref-s (x-tag _ _)               = tt
        ref-s (x-code {ℓ = ℓ} (w , _) _)      = found′ (e-thunk ℓ) (proj₂ (Made.code (Known.is w)))
        ref-s (x-alloc _ _ _)           = tt
        ref-s (x-free _ _ _)                = tt
        ref-s (x-chain _ _ _)               = tt
        ref-s (x-sig {s = s} (_ , p , m , e))        = Once.LinCore.ImageOwned.named-call (fs-numerics FS) bw Uo canon (Sig.info s) (p , incl m , e)
        ref-s (x-fn {f} {as} {rs} (w , _))    = callRef f as rs (Known.call w)
        ref-s (x-top {f} {as} {rs} (w , _))   = callRef f as rs (Known.call w)
        ref-s (x-clos _)                = tt
        ref-s (x-stack _ (so-push _ _))    = tt
        ref-s (x-stack _ (so-pushz _ _ _)) = tt
        ref-s (x-stack _ (so-keep _ _))    = tt
        ref-s (x-stack _ (so-pop _ _))     = tt
        ref-s (x-list _ _)              = tt

        ref : ∀ {i} → PForm ro At i → I.RefI i
        ref (x-b (x-s s))      = ref-s s
        ref (x-b (x-jmp _))    = tt
        ref (x-b (x-br _ _ _)) = tt
        ref (x-b (x-ret _))    = tt
        ref (x-b x-lv)         = tt
        ref (x-b (x-lab _))    = tt
        ref (x-ent _ _)        = tt

      sym-inv : I.SymInv
      sym-inv = record
        { labs-shape = subst (All _) (sym (EI.labs-eq via)) labs
        ; ents-shape = subst (All _) (sym (EI.ents-eq via)) (SY.entsShape {NameOK} mainF VP names)
        ; labs-dst   = subst (AllPairs _≢_) (sym (EI.labs-eq via)) (SY.labsDst mainF VP apart labs)
        ; ents-dst   = subst (AllPairs _≢_) (sym (EI.ents-eq via)) (SY.entsDst mainF VP (proj₂ apart))
        ; jumps-in   = subst₂ (λ ls js → All (λ l → l ∈ ls) js) (sym (EI.labs-eq via)) (sym (EI.jmps-eq via)) (SY.jumpsIn mainF VP (FunIs.targets main-is) tgs)
        ; refs       = Data.List.Relation.Unary.All.map ref (forms (atF main-is (proj₁ ops)) (atFs funs-are (proj₂ ops))) }
        where labs = SY.labsShape mainF VP (proj₁ main-named) (proj₂ (proj₂ main-named)) names
