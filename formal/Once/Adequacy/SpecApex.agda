-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.SpecApex — the compiler over the Spec's source (plan 0.119
-- D6): `Spec.Correct` instantiated with `Spec.Source`'s `Source`, `Typed`,
-- `_⊢_`, `behaviour` and `Admissible`, its signatures the Spec's and its
-- implementations a Spec Interpretation with, per target, callees that conform
-- to it (`Implementation`, plan 0.111 S2.3, D769: `Spec.ABI.Conform`).
--
-- The compiler runs on its own front end (`Once.Adequacy.Compile`): a source's
-- module texts are parsed by the compiler's parser, and a binary is run
-- against a Spec Interpretation through its translation (`SpecInterp`). What
-- the compiler proves about its own typed programs (`correctᵈ`) becomes the
-- Spec's claim through two bridges, which are this module's PARAMETERS — the
-- exact statement of what is left to prove:
--
--   * SOUNDNESS of the front end and the meaning: a source the compiler types
--     denotes, in the Spec, a typed program the target can express, and the
--     compiler's meaning of its program is the Spec's behaviour, against every
--     Interpretation.
--   * COMPLETENESS of the front end: a source that denotes an expressible
--     Spec program parses, and types in the compiler.
--
-- They are parameters rather than postulates on purpose: until the compiler
-- follows D314 (a signature is the body's principal type), soundness is
-- FALSE for a program whose signature is wider than its body's type, and a
-- postulated false statement would make the apex inconsistent.
------------------------------------------------------------------------

open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (Arch)
import Once.CCC.Codegen.AllocExpandClasses
import Once.Adequacy.Compile as Compile
import Once.Program as Program
open import Data.Bool using (Bool)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Data.Maybe
import Data.Product
import Data.Sum
import Once.Parser.Module.Core
import Once.IR
import Once.IRTy
import Once.Spec.Type
import Once.Denotation.Admissible
import Once.Compile
import Once.Compile.Emit
import Once.LinCore.Compile.Driver
import Once.Adequacy.CertifiedFile
import Once.Adequacy.CPU
open import Once.Adequacy.CPU.Implementing using (ImplementingAt; implementing-at)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)

module Once.Adequacy.SpecApex
  -- plan 0.111 W3 (D797): the callees' declared stack words on each arch, the words the compiler's room
  -- checks run at (the CLI reads them off the stub files); the claim is over the implementations
  -- whose callees keep within them (`Implementation.within`)
  (needs : Arch → CanonicalName → ℕ)
  (arch-correct : ∀ (ι : Interp) (arch : Arch) (cs : Once.Adequacy.CPU.CalleesOf arch) (nd : CanonicalName → ℕ) → ImplementingAt arch ι cs nd → Compile.ArchCorrect arch ι cs nd)
  -- plan 0.146 (D466): a program Builds (the compiler's file)
  (core-built : ∀ (arch : Arch) (doOpt : Bool) (m : Once.Parser.Module.Core.Resolved)
                  (ir : Once.IR.IR (Once.IRTy.⌊_⌋ (Once.Spec.Type.Unit {0})) (Once.IRTy.⌊_⌋ (Once.Spec.Type.Unit {0}))) →
                Once.Denotation.Admissible.AdmissibleM arch (Once.Parser.Module.Core.Resolved.rmodule m) →
                Once.Compile.moduleToIR m ≡ Data.Maybe.just ir →
                Data.Product.Σ (Once.Compile.Emit.FileOf arch) (λ F → Once.LinCore.Compile.Driver.coreFileAt Once.Adequacy.CertifiedFile.certified doOpt arch (needs arch) m ≡ Data.Sum.inj₂ F)) where

open import Data.Bool using (Bool)
open import Data.List using (List; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Adequacy.SpecFront.SigFacts using (rname)
open import Data.Maybe using (Maybe; just; _>>=_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.Sum using (inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (yes; no)

open import Once.Adequacy.CPU.Interface using (Byte)
open import Once.Adequacy.CPU using (CalleesOf; abi-machine; callees-at)
open import Once.Target.ABI using (convention)
import Once.Spec.ABI.Conform as Conform
open import Once.Target.Arch using (arch-numerics)
import Once.Denotation.Behavior as B
open import Once.Spec.Trace using (Tr; _≈ᵗ⟨_⟩_; _⊑ᵗ⟨_⟩_)
open import Once.Metatheory.Trace using (⊑≈-trans)
open import Once.Adequacy.MachineTrace using (silentTr)
open import Once.Spec.Correct using (CorrectCompiler)
open import Once.Spec.Signature using (Signature; WellFormed)
import Once.Spec.Observation as Obs
import Once.Spec.Core.Program as CoreProgram
import Once.Spec.Source as SP
open SP using (Source; Typed; _⊢_; behaviour; Admissible)
open SP.Typed using (signature; program)
open import Once.Adequacy.SpecInterp using (toInterp; wellFormed?)
open import Once.Core.Decl using (toISig)
open import Once.Adequacy.ModuleLaws using (teleSig≡entrySig)
open import Once.Adequacy.SpecSource using (parseModules; toSource)
open import Data.Sum using (_⊎_)
import Once.Parser as Parser
import Once.Parser.Module.Core as PM
open import Once.Parser.Module.Resolve using (collectUnaliased; collectAliases; importedOf)
import Once.Parser.Relation.Parsing as LPa
import Once.Parser.Relation.Resolution as LR
import Once.Module as LM
open import Once.Denotation.Admissible using (AdmissibleM)
import Once.Adequacy.CoreBridge as CB
import Once.Spec.Surface.Syntax as SS
import Once.Adequacy.SpecGrammar.Decl as GD
import Once.Adequacy.SpecFront.Modules as Modules
import Once.Adequacy.SpecFront.Lits as Lits
import Once.Adequacy.SpecFront.Denote
import Once.Adequacy.SpecFront.Meaning
import Once.Adequacy.SpecFront.Words as Words
open Words using (KeysW)
import Once.Adequacy.SpecGrammar.Written as Written
import Once.Adequacy.SpecFront.TypedBack

module VC = Compile.WithCPU needs arch-correct core-built
  using (Admissible; SigOf; compile; correctᵈ; exec; ⟦_⟧ᵈᴵ)

------------------------------------------------------------------------
-- The compiler's reading of a Spec source
------------------------------------------------------------------------

compile : Arch → Bool → Source → Maybe (List Byte)
compile arch doOpt src = toSource src >>= VC.compile arch doOpt

------------------------------------------------------------------------
-- An implementation of a signature (plan 0.111 S2.3, D769)
------------------------------------------------------------------------

-- What the author of an interpretation provides, both halves (design §1):
-- its MEANING (`interp`, a Spec Interpretation: the model and the world), and
-- on every target its CODE, one callee per declaration over the target's
-- machine (`CPU.abi-machine`) and calling convention (`Target.ABI.convention`),
-- with the obligation that each callee tracks its declaration's meaning
-- (`Spec.ABI.Conform.Conforms`, D767). `Spec.Correct`'s claim is over every
-- implementation, so over every interpretation with conforming callees.
-- An external call of the binary's run is its callee's (S3); `conforms` reaches
-- the simulation (`CPU.Implementing`), where S4 proves the SigOp contract from it.
record Implementation (Σ : Signature) : Set where
  field
    interp   : Obs.Interp Σ
    callees  : ∀ arch → Conform.Callees Σ (abi-machine arch) (convention arch) (arch-numerics arch)
    conforms : ∀ arch → Conform.Conforms Σ (abi-machine arch) (convention arch) (arch-numerics arch) interp (callees arch)
    -- …and keeps within the declared words on each arch (D776, D797: its stub's `#once stack` lines)
    within   : ∀ arch → Conform.Within Σ (abi-machine arch) (convention arch) (arch-numerics arch) (callees arch) (needs arch)

-- the callees, as each arch's run takes them
calleesOf : ∀ {Σ} → Implementation Σ → (arch : Arch) → CalleesOf arch
calleesOf {Σ} I arch = callees-at arch Σ (Implementation.callees I arch)

-- A binary run against an implementation of a well-formed signature: its
-- interpretation as the compiler's, and its callees. (Every Spec program's
-- signature is well-formed; for any other the run is the silent one.)
exec : Arch → (Σ : Signature) → Implementation Σ → List Byte → Tr ⊤
exec arch Σ I bytes with wellFormed? Σ
... | yes wf = VC.exec (toInterp (arch-numerics arch) Σ wf (Implementation.interp I)) (calleesOf I) arch bytes
... | no  _  = silentTr

_≈_ : Tr ⊤ → Tr ⊤ → Set
b₁ ≈ b₂ = b₁ ≈ᵗ⟨ _≡_ ⟩ b₂

-- The claim's relation (`Spec.Correct`'s `_⊑_`, D374): the run follows the
-- meaning up to running out. The bridges below prove the stronger `_≈_`.
_⊑_ : Tr ⊤ → Tr ⊤ → Set
b₁ ⊑ b₂ = b₁ ⊑ᵗ⟨ _≡_ ⟩ b₂

------------------------------------------------------------------------
-- The bridges still owed
------------------------------------------------------------------------

record Bridges : Set₁ where
  field
    -- The front end and the meaning, soundly: what the compiler types is a
    -- Spec program, and the compiler's meaning of it is the Spec's behaviour.
    -- (plan 0.122: over the program's own signature, which declares the
    -- compiler's FFI words, in every Interpretation `J` of it)
    sound : ∀ (arch : Arch) (src : Source) (srcC : B.Source) (tp : Program.Typed)
          → toSource src ≡ just srcC → srcC Program.⊢R tp → VC.Admissible arch tp
          → Σ[ tp′ ∈ Typed ]
              (src ⊢ tp′) × Admissible (arch-numerics arch) tp′
              × Σ[ u ∈ VC.SigOf tp (signature tp′) ]
                  (∀ (J : Obs.Interp (signature tp′))
                   → VC.⟦ arch ⟧ᵈᴵ tp (signature tp′) u J ≈ behaviour (arch-numerics arch) tp′ J)
    -- The front end, completely: what the Spec types, the compiler parses and types.
    complete : ∀ (arch : Arch) (src : Source) (tp′ : Typed)
             → src ⊢ tp′ → Admissible (arch-numerics arch) tp′
             → Σ[ srcC ∈ B.Source ] (toSource src ≡ just srcC)
               × Σ[ tp ∈ Program.Typed ] (srcC Program.⊢R tp) × VC.Admissible arch tp

------------------------------------------------------------------------
-- The Spec's claim, from the compiler's and the bridges
------------------------------------------------------------------------

module _ (br : Bridges) where
  open Bridges br

  private
    bind-just : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {b}
              → (m >>= f) ≡ just b → Σ[ a ∈ A ] (m ≡ just a) × (f a ≡ just b)
    bind-just (just a) f eq = a , refl , eq

    -- A program's signature is well-formed, so `exec` runs the translation.
    exec-wf : ∀ arch (tp′ : Typed) I bytes
            → Σ[ wf ∈ WellFormed (signature tp′) ]
                exec arch (signature tp′) I bytes
                ≡ VC.exec (toInterp (arch-numerics arch) (signature tp′) wf (Implementation.interp I)) (calleesOf I) arch bytes
    exec-wf arch tp′ I bytes with wellFormed? (signature tp′)
    ... | yes wf = wf , refl
    ... | no ¬wf = ⊥-elim′ (¬wf (CoreProgram.Library.wf (CoreProgram.Program.library (program tp′))))
      where
        open import Data.Empty using (⊥-elim)
        ⊥-elim′ = ⊥-elim

  correct : ∀ arch doOpt src →
      ( ∀ bytes → compile arch doOpt src ≡ just bytes →
          Σ[ tp ∈ Typed ] ((src ⊢ tp) × Admissible (arch-numerics arch) tp
                           × (∀ I → exec arch (signature tp) I bytes ⊑ behaviour (arch-numerics arch) tp (Implementation.interp I))) )
    × ( ∀ tp → src ⊢ tp → Admissible (arch-numerics arch) tp →
          Σ[ bytes ∈ List Byte ] (compile arch doOpt src ≡ just bytes) )
  correct arch doOpt src = soundness , completeness
    where
      soundness : ∀ bytes → compile arch doOpt src ≡ just bytes →
          Σ[ tp ∈ Typed ] ((src ⊢ tp) × Admissible (arch-numerics arch) tp
                           × (∀ I → exec arch (signature tp) I bytes ⊑ behaviour (arch-numerics arch) tp (Implementation.interp I)))
      -- (plan 0.144: the pieces taken apart by `let`, not abstracted by `with`: 8.6 s)
      soundness bytes eq =
        let (srcC , eqS , eqC)              = bind-just (toSource src) (VC.compile arch doOpt) eq
            (tp , ⊢tp , adm , runs)         = proj₁ (VC.correctᵈ arch doOpt srcC) bytes eqC
            (tp′ , ⊢tp′ , adm′ , u , means) = sound arch src srcC tp eqS ⊢tp adm
        in tp′ , ⊢tp′ , adm′ , λ I →
             let (wf , eqE) = exec-wf arch tp′ I bytes
                 J          = Implementation.interp I
             in subst (λ x → x ⊑ behaviour (arch-numerics arch) tp′ J) (sym eqE)
                      (⊑≈-trans trans (runs (signature tp′) u wf J (calleesOf I)
                         (implementing-at arch (signature tp′) wf (VC.SigOf.uniq u) (VC.SigOf.words u) J (Implementation.callees I arch) (Implementation.conforms I arch) (needs arch) (Implementation.within I arch))) (means J))

      completeness : ∀ tp → src ⊢ tp → Admissible (arch-numerics arch) tp →
          Σ[ bytes ∈ List Byte ] (compile arch doOpt src ≡ just bytes)
      completeness tp′ ⊢tp′ adm′ with complete arch src tp′ ⊢tp′ adm′
      ... | srcC , eqS , tp , ⊢tp , adm with proj₂ (VC.correctᵈ arch doOpt srcC) tp ⊢tp adm
      ...   | bytes , eqC = bytes , compile-eq
        where
          compile-eq : compile arch doOpt src ≡ just bytes
          compile-eq rewrite eqS = eqC

  -- `Spec.Correct`, over the Spec's source.
  spec-compiler : CorrectCompiler
  spec-compiler = record
    { Arch           = Arch
    ; Source         = Source
    ; Bytes          = List Byte
    ; Behavior       = Tr ⊤
    ; Signature      = Signature
    ; Implementation = Implementation
    ; Typed          = Typed
    ; _⊢_            = _⊢_
    ; sigOf          = signature
    ; ⟦_⟧ˢ           = λ arch tp I → behaviour (arch-numerics arch) tp (Implementation.interp I)
    ; exec           = exec
    ; _⊑_            = _⊑_
    ; Admissible     = λ arch → Admissible (arch-numerics arch)
    ; compile        = compile
    ; correct        = correct
    }

------------------------------------------------------------------------
-- The soundness bridge (plan 0.121)
------------------------------------------------------------------------

-- A generator the compiler finds by its rendered name is Σ's declaration of
-- that name, for Σ's names are word names (`SpecFront.Words`, R13).
private
  bind-just′ : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {b}
             → (m >>= f) ≡ just b → Σ[ a ∈ A ] (m ≡ just a) × (f a ≡ just b)
  bind-just′ (just a) f eq = a , refl , eq

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  -- `sound`'s conclusion, over the extractor's result (so the compiler's readings reduce)
  Goal-ef : Arch → Source → (m : PM.Resolved) (ef : String ⊎ List Parser.Entry)
          → (mt : LM.ModuleTyped-ef m ef) → LM.HasValidMain-ef m ef mt → CB.Dist-ef ef → Set
  Goal-ef arch src m ef mt hvm dist =
    Σ[ tp′ ∈ Typed ]
      (src ⊢ tp′) × Admissible (arch-numerics arch) tp′
      × Σ[ u ∈ CB.SigView-ef m ef mt (signature tp′) ] (toISig (signature tp′) ≡ LM.moduleSig-ef ef)
          × Unique (map rname (signature tp′)) × KeysW (signature tp′)
          × (∀ (J : Obs.Interp (signature tp′))
             → CB.coreTr (arch-numerics arch) (signature tp′) (CB.typedProgram-ef m ef mt hvm dist (signature tp′) u) J
               ≈ behaviour (arch-numerics arch) tp′ J)

  sound-ef : ∀ arch (src : Source) {mm dsU dsR}
           → parseModules (SP.Source.modules src) ≡ just mm
           → LPa.ParsesText (SP.Source.text src) (SS.mkModule dsU)
           → LR.ResolvesDecls mm (collectUnaliased mm dsU) (collectAliases dsU) dsU dsR
           → AdmissibleM arch (SS.mkModule dsR)
           → (ef : String ⊎ List Parser.Entry) → (eq : Parser.extractFunctions (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) ≡ ef)
           → (mt : LM.ModuleTyped-ef (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) ef)
             (hvm : LM.HasValidMain-ef (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) ef mt)
           → Goal-ef arch src (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) ef mt hvm (CB.dist-ef (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) eq)
  sound-ef arch src {mm} {dsU} {dsR} pm pt rds adm (inj₂ es) eq mt (ms , mi) =
    tp′ , (mm , pt′ , pms , Dn.Denoted.denotes D) , Lits.admissible-of arch rds adm ,
    Mn.view D , trans (sym (Dn.Denoted.sig-eq D)) (teleSig≡entrySig mt) , Dn.Denoted.uniq D , Dn.Denoted.keysW D , Mn.same-trace D
    where
      module Dn = Once.Adequacy.SpecFront.Denote (arch-numerics arch)
      module Mn = Once.Adequacy.SpecFront.Meaning (arch-numerics arch)
      pms = Modules.modules-of (SP.Source.modules src) pm
      pt′ = GD.parses→ {SP.Source.text src} pt
      D = Dn.denote (Words.mods-words pms) (Words.decls-words {SP.Source.text src} pt′) rds eq (CB.dist-ef (PM.resolved (SS.mkModule dsR) (importedOf mm dsU)) eq) mt ms mi
      tp′ : Typed
      tp′ = record { module′ = SS.mkModule dsU ; signature = Dn.Denoted.Σₛ D ; program = Mn.progS D }

sound-of : ∀ (arch : Arch) (src : Source) (srcC : B.Source) (tp : Program.Typed)
         → toSource src ≡ just srcC → srcC Program.⊢R tp → VC.Admissible arch tp
         → Σ[ tp′ ∈ Typed ]
             (src ⊢ tp′) × Admissible (arch-numerics arch) tp′
             × Σ[ u ∈ VC.SigOf tp (signature tp′) ]
                 (∀ (J : Obs.Interp (signature tp′))
                  → VC.⟦ arch ⟧ᵈᴵ tp (signature tp′) u J ≈ behaviour (arch-numerics arch) tp′ J)
sound-of arch src srcC (mR , mt , hvm) ts (mU , pt , rmod) adm =
  let (mm , pm , e) = bind-just′ (parseModules (SP.Source.modules src)) _ ts
  in at (just-inj e) pm pt rmod
  where
    at : ∀ {mm} → B.mkSource mm (SP.Source.text src) ≡ srcC → parseModules (SP.Source.modules src) ≡ just mm
       → LPa.ParsesText (B.Source.srcText srcC) mU
       → LR.ResolvesModule (B.Source.srcImports srcC) mU mR
       → _
    at refl pm pt (LR.rm rds) =
      let (tp′ , ⊢tp′ , adm′ , u , same , uniq , words , means) =
            sound-ef arch src pm pt rds adm (Parser.extractFunctions mR) refl mt hvm
      in tp′ , ⊢tp′ , adm′ , record { view = u ; same = same ; uniq = uniq ; words = words } , means

------------------------------------------------------------------------
-- The completeness bridge (plan 0.121)
------------------------------------------------------------------------

-- What the Spec types, the compiler reads (`Modules.source-of←`), parses
-- (`Decl.parses←`), resolves and types (`TypedBack`), within its target's
-- range (`Lits.admissible←`).
complete-of : ∀ (arch : Arch) (src : Source) (tp′ : Typed)
            → src ⊢ tp′ → Admissible (arch-numerics arch) tp′
            → Σ[ srcC ∈ B.Source ] (toSource src ≡ just srcC)
              × Σ[ tp ∈ Program.Typed ] (srcC Program.⊢R tp) × VC.Admissible arch tp
complete-of arch src tp′ (mm , pt′ , pms , den) adm =
  B.mkSource mm (SP.Source.text src) , Modules.source-of← src pms
  , (PM.resolved (SS.mkModule (TC.dsR T)) _ , TC.mt T , TC.hvm T)
  , (Typed.module′ tp′ , GD.parses← {SP.Source.text src} pt′ , LR.rm (TC.rds T)) , Lits.admissible← arch (TC.rds T) adm
  where
    module TB = Once.Adequacy.SpecFront.TypedBack
    module TC = TB.TypedC
    T = TB.typed← (Words.mods-words pms) (Words.decls-words {SP.Source.text src} pt′)
                  (Written.decls-written {SP.Source.text src} pt′) den

-- The bridges, proved.
bridges : Bridges
bridges = record { sound = sound-of ; complete = complete-of }
