-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.SymbolsAny (was `VImgSymF`, T4b) — plan 0.159 (D743 item 7, D535's `SymInv` for
-- the --vcode image): ★ THE EMISSION'S SYMBOL FACTS, for ANY main and
-- functions (no program evaluated, D700). Over the image
-- `c-start (frOf mainF) … ∷ tailOf mainF VP` (`ImageSyms.Inv.image`'s
-- spelling at `frOf mainF`/`tailOf mainF VP`):
--
--   * labels: a function's labels are its own (`labOf` its name: its
--     blocks' and its one branch stub's, `EveryInstruction.Forms.bodyO`), so `jl` where it is named `e-fn (nameF φ j)`, a trampoline's own
--     (`LabelsI.ImgLab`'s `i-tr`) where it is named `e-thunk (tl j)`;
--   * labels apart: each label of the image counted once at most
--     (`VCode.Emit.ImageFacts.ImageCnt.imageCnt`, names unique), so distinct (`dst-of`);
--   * entries: one per function, its name (`VCode.Emit.ImageFacts.Entries.restNE`),
--     main none (`bodyNE`);
--   * jumps: every jump of a function names a label it defines: a block's
--     (`targetsF`: the block is there, so its label) or the branch's stub,
--     defined in the same code (`CovP`); the instructions' own code jumps
--     nowhere (`insJ`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.VCode.Image.SymbolsAny (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_; s≤s; z≤n; _≡ᵇ_)
open import Data.Nat.Properties using (≤-trans; m≤n+m; +-identityʳ; +-suc)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; e-thunk; _≡ᵇᴵ_; ≡ᵇᴵ-refl)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Check.Soundness fmt using (tgtOK; tgt-at; codeT; targetsF)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS}
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Once.LinCore.Lower fmt bw using (nameOf; jl; tl; nameF; fam-b; EntName)
open import Once.LinCore.LabelsI fmt ans bw using (ImgLab; i-jl; i-tr)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open import Once.LinCore.Jumps fmt ans bw using (Jmps; Jmps-++; NoJ; Jmps-nj; module Closed)
open import Once.LinCore.Machine.LabelCount {FS} using (cnt; labN; bit)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (label-of?; entry-of?)
open LabsC {FS} using (Labs; Labs-++; Ents; Ents-++)
open Closed {FS} using (Cov; cov-++; in-pre; in-suf)

------------------------------------------------------------------------
-- ★ the predicates
------------------------------------------------------------------------

-- no label; no jump
NL0 : AbstractInstr → Set
NL0 x = label-of? x ≡ nothing

NJ : AbstractInstr → Set
NJ x = jump-of x ≡ nothing

-- an instruction's label an image's (`LabelsI.ImgLab`)
JL : AbstractInstr → Set
JL x = ∀ l → label-of? x ≡ just l → ImgLab l

-- a label of owner `o`'s
-- (a record: its instruction is found by unification, D700)
record OwnL (o : EntryId) (x : AbstractInstr) : Set where
  constructor own
  field own-f : ∀ l → label-of? x ≡ just l → Σ ℕ λ t → l ≡ labOf o t

private
  nj≢ : ∀ {A : Set} {a : A} → nothing ≢ just a
  nj≢ ()

  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  allB : ∀ (p : VBlock ℕ → Bool) bs → all p bs ≡ true → All (λ b → p b ≡ true) bs
  allB p []       e = []
  allB p (b ∷ bs) e = ∧-l {p b} e ∷ allB p bs (∧-r {p b} e)

noneO : ∀ {o x} → NL0 x → OwnL o x
noneO e = own (λ l q → ⊥-elim (nj≢ (trans (sym e) q)))

-- from the emission's forms: a label its owner's, no jump in an instruction's own code
own-b : ∀ {ro P o i} → BForm ro P (λ ℓ → Σ ℕ λ t → ℓ ≡ labOf o t) i → OwnL o i
own-b (x-s s)           = noneO (go s)
  where
    plain : ∀ {i} → Plain i → NL0 i
    plain (p-lreg _ _)    = refl
    plain (p-lslot _ _)   = refl
    plain (p-lat _ _ _)   = refl
    plain (p-const _ _ _) = refl
    plain (p-lads _ _)    = refl
    plain (p-lada _ _ _)  = refl
    plain (p-sslot _ _)   = refl
    plain (p-sat _ _ _)   = refl
    plain (p-op _)        = refl
    plain p-sv            = refl
    go : ∀ {ro P i} → SForm ro P i → NL0 i
    go (x-plain p)                  = plain p
    go (x-tag _ _)                  = refl
    go (x-code _ _)                 = refl
    go (x-alloc _ _ _)              = refl
    go (x-free _ _ _)                   = refl
    go (x-chain _ _ _)                  = refl
    go (x-sig _)                    = refl
    go (x-fn _)                     = refl
    go (x-top _)                    = refl
    go (x-clos _)                   = refl
    go (x-stack _ (so-push _ _))    = refl
    go (x-stack _ (so-pushz _ _ _)) = refl
    go (x-stack _ (so-keep _ _))    = refl
    go (x-stack _ (so-pop _ _))     = refl
    go (x-list _ _)                 = refl
own-b (x-jmp _)         = noneO refl
own-b (x-br _ _ _)      = noneO refl
own-b (x-ret _)         = noneO refl
own-b x-lv              = noneO refl
own-b (x-lab (t , refl)) = own (λ { l refl → t , refl })

nj-plain : ∀ {i} → Plain i → NJ i
nj-plain (p-lreg _ _)    = refl
nj-plain (p-lslot _ _)   = refl
nj-plain (p-lat _ _ _)   = refl
nj-plain (p-const _ _ _) = refl
nj-plain (p-lads _ _)    = refl
nj-plain (p-lada _ _ _)  = refl
nj-plain (p-sslot _ _)   = refl
nj-plain (p-sat _ _ _)   = refl
nj-plain (p-op _)        = refl
nj-plain p-sv            = refl

nj-s : ∀ {ro P i} → SForm ro P i → NJ i
nj-s (x-plain p)                  = nj-plain p
nj-s (x-tag _ _)                  = refl
nj-s (x-code _ _)                 = refl
nj-s (x-alloc _ _ _)              = refl
nj-s (x-free _ _ _)                   = refl
nj-s (x-chain _ _ _)                  = refl
nj-s (x-sig _)                    = refl
nj-s (x-fn _)                     = refl
nj-s (x-top _)                    = refl
nj-s (x-clos _)                   = refl
nj-s (x-stack _ (so-push _ _))    = refl
nj-s (x-stack _ (so-pushz _ _ _)) = refl
nj-s (x-stack _ (so-keep _ _))    = refl
nj-s (x-stack _ (so-pop _ _))     = refl
nj-s (x-list _ _)                 = refl

noJ : ∀ {t} → All Plain t → NoJ t
noJ = Data.List.Relation.Unary.All.map nj-plain

-- an image's function: of either family (`e-fn (nameF φ j)`) or a block's trampoline (`e-thunk (tl j)`)
FunOK : VFun ℕ → Set
FunOK g = EntName (VFun.name g)

-- its labels are an image's
ownJL : ∀ {o} → EntName o → ∀ {x} → OwnL o x → JL x
ownJL (j , inj₁ (φ , refl)) h l q = subst ImgLab (sym (proj₂ (OwnL.own-f h l q))) (i-jl φ j (proj₁ (OwnL.own-f h l q)))
ownJL (j , inj₂ refl)       h l q = subst ImgLab (sym (proj₂ (OwnL.own-f h l q))) (i-tr fam-b j (proj₁ (OwnL.own-f h l q)))

------------------------------------------------------------------------
-- ★ a trace's labels: their shape, apart when each counted once
------------------------------------------------------------------------

labs-of : ∀ xs → All JL xs → All ImgLab (Labs xs)
labs-of []       []       = []
labs-of (x ∷ xs) (p ∷ ps) = go (label-of? x) p (labs-of xs ps)
  where
    go : ∀ mo → (∀ l → mo ≡ just l → ImgLab l) → All ImgLab (Labs xs) → All ImgLab (LabsC.lab {FS} mo (Labs xs))
    go (just l) h a = h l refl ∷ a
    go nothing  h a = a

mem-cnt : ∀ xs {L} → L ∈ Labs xs → 1 ≤ cnt L xs
mem-cnt (x ∷ xs) {L} p = go (label-of? x) p
  where
    go : ∀ mo → L ∈ LabsC.lab {FS} mo (Labs xs) → 1 ≤ labN mo L + cnt L xs
    go (just m) (here refl) = subst (λ b → 1 ≤ bit b + cnt L xs) (sym (≡ᵇᴵ-refl L)) (s≤s z≤n)
    go (just m) (there q)   = ≤-trans (mem-cnt xs q) (m≤n+m (cnt L xs) (bit (m ≡ᵇᴵ L)))
    go nothing  q           = mem-cnt xs q

-- ★ each label counted once at most: the labels apart
dst-of : ∀ xs → All (λ L → cnt L xs ≤ 1) (Labs xs) → AllPairs _≢_ (Labs xs)
dst-of []       _ = []
dst-of (x ∷ xs) c = go (label-of? x) c
  where
    apart : ∀ l L → L ∈ Labs xs → l ≡ L → labN (just l) l + cnt l xs ≤ 1 → ⊥
    apart l .l m refl q = one≰0 (≤-trans (mem-cnt xs m) (pred≤ (subst (λ b → bit b + cnt l xs ≤ 1) (≡ᵇᴵ-refl l) q)))
      where
        pred≤ : ∀ {n} → suc n ≤ 1 → n ≤ 0
        pred≤ (s≤s le) = le
        one≰0 : 1 ≤ 0 → ⊥
        one≰0 ()
    go : ∀ mo → All (λ L → labN mo L + cnt L xs ≤ 1) (LabsC.lab {FS} mo (Labs xs)) → AllPairs _≢_ (LabsC.lab {FS} mo (Labs xs))
    go nothing  a       = dst-of xs a
    go (just l) (q ∷ a) =
      Data.List.Relation.Unary.All.tabulate (λ {L} m e → apart l L m e q)
      ∷ dst-of xs (Data.List.Relation.Unary.All.map (λ {L} r → ≤-trans (m≤n+m (cnt L xs) (bit (l ≡ᵇᴵ L))) r) a)

-- a trace with no entry: none
ents-ne : ∀ xs → All (λ x → entry-of? x ≡ nothing) xs → Ents xs ≡ []
ents-ne []       []       = refl
ents-ne (x ∷ xs) (p ∷ ps) = go (entry-of? x) p
  where
    go : ∀ mo → mo ≡ nothing → LabsC.ent {FS} mo (Ents xs) ≡ []
    go nothing refl = ents-ne xs ps

------------------------------------------------------------------------
-- ★ jumps covered: by a label of the trace, or a block's (`BL`)
------------------------------------------------------------------------

module CovB (BL : LabelId → Set) where
  CovP : AbstractTrace → Set
  CovP xs = All (λ L → L ∈ Labs xs ⊎ BL L) (Jmps xs)

  widen : ∀ {A B : List LabelId} → (∀ {l} → l ∈ A → l ∈ B) → ∀ {ls} → All (λ L → L ∈ A ⊎ BL L) ls → All (λ L → L ∈ B ⊎ BL L) ls
  widen sub = Data.List.Relation.Unary.All.map (λ { (inj₁ p) → inj₁ (sub p) ; (inj₂ q) → inj₂ q })

  cov-nj : ∀ {xs} → NoJ xs → CovP xs
  cov-nj {xs} p = subst (All (λ L → L ∈ Labs xs ⊎ BL L)) (sym (Jmps-nj p)) []

  cov++ : ∀ xs ys → CovP xs → CovP ys → CovP (xs ++ ys)
  cov++ xs ys cx cy =
    subst (All (λ L → L ∈ Labs (xs ++ ys) ⊎ BL L)) (sym (Jmps-++ xs ys)) (++⁺ (widen (in-pre xs ys) cx) (widen (in-suf xs ys) cy))

  cov-lab : ∀ L xs → CovP xs → CovP (instr-ctrl (c-label L) ∷ xs)
  cov-lab L xs c = widen there c

------------------------------------------------------------------------
-- ★★ AT THE EMISSION
------------------------------------------------------------------------

module F (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; usesF; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)
  open Forms ldConst ld k ro H free using (tailOf; progC-tail)
  private
    module FO = Forms ldConst ld k ro H free using (bodyO; restO; saveF; enterF; module In)

  -- the image, as `ImageSyms.Inv.image` spells it at main's frame and the program past its start
  img : VFun ℕ → List (VFun ℕ) → AbstractTrace
  img mainF VP = instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ tailOf mainF VP

  ----------------------------------------------------------------------
  -- ★ a code of an owner
  ----------------------------------------------------------------------

  module C (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
    open InFun owner B fb col us
    open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (brI; tagT; Ways; codeI)
    private
      module FI = FO.In owner B fb col us using (insF; opRegsF; regF; tagF; brF; movesToF; retF)

    retC : List ℕ → AbstractTrace
    retC xs = (if inRegsN (length xs) then namesToRegs 0 xs else restore-input B ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ []

    movesJ : ∀ ps l as → NoJ (movesTo ps l as)
    movesJ ps l as = noJ (FI.movesToF ps l as)

    -- (jumps) a block's label: the block there
    BL : ℕ → LabelId → Set
    BL nb L = Σ ℕ λ t → t < nb × L ≡ lab t

    module J (bs : List (VBlock ℕ)) where
      open CovB (BL (length bs))

      bl : ∀ {t} → t < length bs → BL (length bs) (lab t)
      bl {t} lt = t , lt , refl

      tgt< : ∀ l as → tgtOK bs l as ≡ true → l < length bs
      tgt< l as q = Once.LinCore.VCode.Emit.ImageFacts.blockAt-< fmt {FS} bs l (proj₁ (proj₂ (tgt-at bs l as q)))

      gotoC : ∀ nx l → l < length bs → CovP (goto nx l)
      gotoC nx l lt = go (l ≡ᵇ nx)
        where
          go : ∀ b → CovP (if b then [] else instr-ctrl (c-jmp (lab l)) ∷ [])
          go true  = []
          go false = inj₂ (bl lt) ∷ []

      jumpC : ∀ ps nx l as → l < length bs → CovP (jumpTo ps nx l as)
      jumpC ps nx l as lt = cov++ (movesTo ps l as) (goto nx l) (cov-nj {movesTo ps l as} (movesJ ps l as)) (gotoC nx l lt)

      -- a branch on a condition (a tag's or a comparison's) after its setup `pre`
      brtKCv : ∀ nx m pre cd l₀ l₁ J₀ J₁ → NoJ pre → NoJ J₀ → NoJ J₁ → l₀ < length bs → l₁ < length bs
             → CovP (proj₁ (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁))
      brtKCv nx m pre cd l₀ l₁ [] [] qp N₀ N₁ b₀ b₁ =
        cov++ pre (if l₀ ≡ᵇ nx then brI cd false (lab l₁) ∷ [] else brI cd true (lab l₀) ∷ goto nx l₁) (cov-nj {pre} qp) (go (l₀ ≡ᵇ nx))
        where
          go : ∀ b → CovP (if b then brI cd false (lab l₁) ∷ [] else brI cd true (lab l₀) ∷ goto nx l₁)
          go true  = inj₂ (bl b₁) ∷ []
          go false = inj₂ (bl b₀) ∷ gotoC nx l₁ b₁
      brtKCv nx m pre cd l₀ l₁ [] (j ∷ js) qp N₀ N₁ b₀ b₁ =
        cov++ pre (brI cd true (lab l₀) ∷ (j ∷ js) ++ goto nx l₁) (cov-nj {pre} qp)
          (inj₂ (bl b₀) ∷ cov++ (j ∷ js) (goto nx l₁) (cov-nj {j ∷ js} N₁) (gotoC nx l₁ b₁))
      brtKCv nx m pre cd l₀ l₁ (i ∷ is) [] qp N₀ N₁ b₀ b₁ =
        cov++ pre (brI cd false (lab l₁) ∷ (i ∷ is) ++ goto nx l₀) (cov-nj {pre} qp)
          (inj₂ (bl b₁) ∷ cov++ (i ∷ is) (goto nx l₀) (cov-nj {i ∷ is} N₀) (gotoC nx l₀ b₀))
      brtKCv nx m pre cd l₀ l₁ (i ∷ is) (j ∷ js) qp N₀ N₁ b₀ b₁ =
        cov++ pre (brI cd true (lab m) ∷ Sw) (cov-nj {pre} qp) (inj₁ inS ∷ covS)
        where
          Uw : AbstractTrace
          Uw = (i ∷ is) ++ goto nx l₀
          Sw : AbstractTrace
          Sw = (j ∷ js) ++ instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw
          covU : CovP Uw
          covU = cov++ (i ∷ is) (goto nx l₀) (cov-nj {i ∷ is} N₀) (gotoC nx l₀ b₀)
          covS : CovP Sw
          covS = cov++ (j ∷ js) (instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw) (cov-nj {j ∷ js} N₁)
                   (inj₂ (bl b₁) ∷ cov-lab (lab m) Uw covU)
          -- the stub's label, defined after the arm
          inS : lab m ∈ Labs Sw
          inS = in-suf (j ∷ js) (instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw) (here refl)

      -- ★ a code whose targets check: its jumps to its own labels or a block's
      codeCv : ∀ ps nx m c → codeT bs c ≡ true → CovP (proj₁ (codeC ps nx m c))
      codeCv ps nx m c = codeI W c
        where
          arm : ∀ n {l₀ a₀ l₁ a₁} → (tgtOK bs l₀ a₀ ∧ tgtOK bs l₁ a₁) ≡ true → tgtOK bs (pickL n l₀ l₁) (pickL n a₀ a₁) ≡ true
          arm zero    {l₀} {a₀} t = ∧-l {tgtOK bs l₀ a₀} t
          arm (suc n) {l₀} {a₀} t = ∧-r {tgtOK bs l₀ a₀} t
          W : Ways ps nx m (λ c → codeT bs c ≡ true) (λ r → CovP (proj₁ r))
          W = record
            { h-tail  = λ h → h
            ; h-arm   = λ {t} {l₀} {a₀} {l₁} {a₁} n h → arm n {l₀} {a₀} {l₁} {a₁} h
            ; w-ins   = λ {i} {c} {r} _ q → cov++ (insC i) (proj₁ r) (cov-nj {insC i} (Data.List.Relation.Unary.All.map nj-s (FI.insF {P = λ _ → ⊤} i tt))) q
            ; w-op    = λ mf s as {t} {cc} {ars} {r} e q →
                cov++ (vopReg s as (t ∷ []) (just (cc , ars))) (proj₁ r)
                      (cov-nj {vopReg s as (t ∷ []) (just (cc , ars))} (noJ (FI.regF s as t (proj₁ (FI.opRegsF mf _ as e))))) q
            ; w-bit   = λ mf s as {t} {cc} {ars} {r} e q →
                cov++ (tagT s as t cc ars) (proj₁ r) (cov-nj {tagT s as t cc ars} (noJ (FI.tagF s as t (proj₁ (FI.opRegsF mf _ as e))))) q
            ; w-jmp   = λ {l} {as} h → jumpC ps nx l as (tgt< l as h)
            ; w-brt   = λ {t} {l₀} {a₀} {l₁} {a₁} {pre} {cd} h b →
                brtKCv nx m pre cd l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (noJ (proj₁ (FI.brF b))) (movesJ ps l₀ a₀) (movesJ ps l₁ a₁)
                       (tgt< l₀ a₀ (∧-l {tgtOK bs l₀ a₀} h)) (tgt< l₁ a₁ (∧-r {tgtOK bs l₀ a₀} h))
            ; w-ret   = λ xs _ → cov-nj {retC xs} (++⁺ (noJ (FI.retF xs)) (refl ∷ []))
            ; w-leave = cov-nj {instr-ctrl c-leave ∷ []} (refl ∷ []) }

      blocksCv : ∀ ps l m bs′ → All (λ b → codeT bs (VBlock.body b) ≡ true) bs′ → CovP (blocksC ps l m bs′)
      blocksCv ps l m []        []       = []
      blocksCv ps l m (b ∷ bs′) (q ∷ qs) =
        cov-lab (lab l) (proj₁ (codeC ps (suc l) m (VBlock.body b)) ++ blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
          (cov++ (proj₁ (codeC ps (suc l) m (VBlock.body b))) (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
                 (codeCv ps (suc l) m (VBlock.body b) q) (blocksCv ps (suc l) _ bs′ qs))

      -- a block's label stands among the blocks'
      blockLab : ∀ ps l m bs′ t → t < length bs′ → lab (l + t) ∈ Labs (blocksC ps l m bs′)
      blockLab ps l m (b ∷ bs′) zero    lt       = here (cong lab (+-identityʳ l))
      blockLab ps l m (b ∷ bs′) (suc t) (s≤s lt) =
        there (in-suf (proj₁ (codeC ps (suc l) m (VBlock.body b))) (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
                 (subst (λ z → lab z ∈ Labs (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)) (sym (+-suc l t))
                        (blockLab ps (suc l) _ bs′ t lt)))

      -- ★ a body over these blocks: every jump to a label it defines
      bodyJ : ∀ ps e → codeT bs e ≡ true → All (λ b → codeT bs (VBlock.body b) ≡ true) bs
            → All (λ L → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs))
                  (Jmps (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs))
      bodyJ ps e qe qs =
        Data.List.Relation.Unary.All.map close
          (cov++ (proj₁ (codeC ps 0 (length bs) e)) (blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
                 (codeCv ps 0 (length bs) e qe) (blocksCv ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs qs))
        where
          close : ∀ {L} → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs) ⊎ BL (length bs) L
                → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
          close (inj₁ p)              = p
          close (inj₂ (t , lt , refl)) =
            in-suf (proj₁ (codeC ps 0 (length bs) e)) (blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
                   (blockLab ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs t lt)

    bodyCl : ∀ f → targetsF f ≡ true → All (λ L → L ∈ Labs (bodyC f)) (Jmps (bodyC f))
    bodyCl f tg =
      J.bodyJ (VFun.blocks f) (paramsAt (VFun.blocks f)) (VFun.entry f) (∧-l {codeT (VFun.blocks f) (VFun.entry f)} tg)
        (allB (λ b → codeT (VFun.blocks f) (VBlock.body b)) (VFun.blocks f) (∧-r {codeT (VFun.blocks f) (VFun.entry f)} tg))

  ----------------------------------------------------------------------
  -- ★ a function
  ----------------------------------------------------------------------

  module IF (f : VFun ℕ) = C (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
  module EN = Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst ld k ro H free VFun.frame

  -- a function's parameters' copy-in, its body
  paramsF : VFun ℕ → AbstractTrace
  paramsF f = (if Once.LinCore.VCode.Compile.Emit.Emit.argsInRegs fmt ldConst k ro (length (VFun.params f))
              then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f)
              else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f))
              ++ Once.LinCore.VCode.Compile.Emit.EmitAt.setF fmt ldConst k ro H (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f)

  bodyF : VFun ℕ → AbstractTrace
  bodyF f = InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

  -- (D778 stage B) the entry's keep of the area's address
  saveF : VFun ℕ → AbstractTrace
  saveF f = saveIf (inRegsN (retsF f)) (bufOf f)

  -- a function's labels are its own
  bodyOwn : ∀ f → All (OwnL (VFun.name f)) (bodyF f)
  bodyOwn f = Data.List.Relation.Unary.All.map own-b (FO.bodyO f (anyF f))

  funOwn : ∀ f → All (OwnL (VFun.name f)) (funC f)
  funOwn f = noneO refl ∷ Data.List.Relation.Unary.All.map own-b (FO.restO f (anyF f))

  funEnts : ∀ f → Ents (funC f) ≡ VFun.name f ∷ []
  funEnts f = cong (VFun.name f ∷_) (ents-ne (Data.List.drop 1 (funC f)) (EN.restNE f))

  -- (D788, the module's time) a function's jumps are its body's, stated at the three pieces' names so the
  -- chain's implicit endpoints stay small
  jmpsF : ∀ f → Jmps (saveF f ++ (paramsF f ++ bodyF f)) ≡ Jmps (bodyF f)
  jmpsF f = trans (Jmps-++ (saveF f) (paramsF f ++ bodyF f))
              (trans (cong (_++ Jmps (paramsF f ++ bodyF f)) (Jmps-nj (noJ (FO.saveF (inRegsN (retsF f)) (bufOf f)))))
                (trans (Jmps-++ (paramsF f) (bodyF f))
                   (cong (_++ Jmps (bodyF f)) (Jmps-nj (noJ (FO.enterF f))))))

  funCl : ∀ f → targetsF f ≡ true → All (λ L → L ∈ Labs (funC f)) (Jmps (funC f))
  funCl f tg =
    subst (All (λ L → L ∈ Labs (saveF f ++ (paramsF f ++ bodyF f)))) (sym (jmpsF f))
          (Data.List.Relation.Unary.All.map (λ {L} x → in-suf (saveF f) (paramsF f ++ bodyF f) {L} (in-suf (paramsF f) (bodyF f) {L} x)) (IF.bodyCl f f tg))

  ----------------------------------------------------------------------
  -- ★★ the image
  ----------------------------------------------------------------------

  private
    funsJL : ∀ VP → All FunOK VP → All JL (funsC VP)
    funsJL []       []       = []
    funsJL (g ∷ gs) (o ∷ os) = ++⁺ (Data.List.Relation.Unary.All.map (ownJL o) (funOwn g)) (funsJL gs os)

  -- ★ the labels: blocks' and trampolines'
  labsShape : ∀ mainF VP n → VFun.name mainF ≡ e-fn (nameOf n) → All FunOK VP → All ImgLab (Labs (img mainF VP))
  labsShape mainF VP n e oks =
    labs-of (img mainF VP) ((λ l ()) ∷ ++⁺ (Data.List.Relation.Unary.All.map (ownJL (n , inj₁ (fam-b , e))) (bodyOwn mainF)) (funsJL VP oks))

  private
    module IC = Once.LinCore.VCode.Emit.ImageFacts.ImageCnt fmt {FS} ldConst ld k ro H free VFun.frame using (imageCnt)

  -- ★ apart (names unique)
  labsDst : ∀ mainF VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP) → All ImgLab (Labs (img mainF VP))
          → AllPairs _≢_ (Labs (img mainF VP))
  labsDst mainF VP nu sh =
    dst-of (img mainF VP)
      (Data.List.Relation.Unary.All.map once≤ sh)
    where
      once≤ : ∀ {L} → ImgLab L → cnt L (img mainF VP) ≤ 1
      once≤ (i-jl φ j t) = subst (λ im → cnt (labOf (e-fn (nameF φ j)) t) im ≤ 1) (progC-tail mainF VP) (IC.imageCnt mainF VP (e-fn (nameF φ j)) t nu)
      once≤ (i-tr φ j t) = subst (λ im → cnt (labOf (e-thunk (Once.CCC.Label.mkLabelId (nameF φ j) [] 0)) t) im ≤ 1) (progC-tail mainF VP)
                             (IC.imageCnt mainF VP (e-thunk (Once.CCC.Label.mkLabelId (nameF φ j) [] 0)) t nu)

  -- ★ the entries: the functions' names
  private
    entsFuns : ∀ VP → Ents (funsC VP) ≡ map VFun.name VP
    entsFuns []       = refl
    entsFuns (g ∷ gs) = trans (Ents-++ (funC g) (funsC gs)) (cong₂ _++_ (funEnts g) (entsFuns gs))

  entsImg : ∀ mainF VP → Ents (img mainF VP) ≡ map VFun.name VP
  entsImg mainF VP =
    trans (Ents-++ (bodyF mainF) (funsC VP))
          (cong₂ _++_ (ents-ne (bodyF mainF)
                               (EN.bodyNE mainF))
                      (entsFuns VP))

  entsShape : ∀ {P : EntryId → Set} mainF VP → All (λ g → P (VFun.name g)) VP → All P (Ents (img mainF VP))
  entsShape {P} mainF VP a = subst (All P) (sym (entsImg mainF VP)) (Data.List.Relation.Unary.All.Properties.map⁺ a)

  private
    nuAP : ∀ VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} VP → AllPairs _≢_ (map VFun.name VP)
    nuAP []       _        = []
    nuAP (g ∷ gs) (a , nu) = Data.List.Relation.Unary.All.Properties.map⁺ a ∷ nuAP gs nu

  entsDst : ∀ mainF VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} VP → AllPairs _≢_ (Ents (img mainF VP))
  entsDst mainF VP nu = subst (AllPairs _≢_) (sym (entsImg mainF VP)) (nuAP VP nu)

  -- ★ the jumps: to labels the image defines
  private
    toCov : ∀ {xs} → All (λ L → L ∈ Labs xs) (Jmps xs) → Cov (Labs xs) [] xs
    toCov = Data.List.Relation.Unary.All.map inj₁

    funsCov : ∀ VP → All (λ f → targetsF f ≡ true) VP → Cov (Labs (funsC VP)) [] (funsC VP)
    funsCov []       []       = []
    funsCov (g ∷ gs) (t ∷ ts) = cov-++ (funC g) (funsC gs) (toCov {funC g} (funCl g t)) (funsCov gs ts)

  jumpsIn : ∀ mainF VP → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) VP
          → All (λ L → L ∈ Labs (img mainF VP)) (Jmps (img mainF VP))
  jumpsIn mainF VP tm ts =
    Data.List.Relation.Unary.All.map (λ { (inj₁ p) → p ; (inj₂ ()) })
      (cov-++ (bodyF mainF) (funsC VP) (toCov {bodyF mainF} (IF.bodyCl mainF mainF tm)) (funsCov VP ts))
