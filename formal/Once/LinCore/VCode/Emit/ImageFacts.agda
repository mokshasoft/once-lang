-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ImageFacts (was `EmitImage`, T4b):
-- Plan 0.159 R4 (g) D591: THE IMAGE'S FACTS, part 1 — a function's emitted
-- code has no entry instruction but its first: every instruction of its
-- parameters' copy-in and its body is not a `c-entry` (`entry-of? ≡ nothing`),
-- so the call's scan (`ft-go`) runs past every body to the entry it seeks.
-- By the emission helpers' generic `All Q` lemmas (`Forms.synQ`, `OpStep`'s
-- `toBuf-all`…), at `Q` = no entry.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.ImageFacts (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
import Data.Bool
open import Data.Unit using (tt)
open import Data.Empty using (⊥)
import Data.List.Relation.Unary.All
import Data.Unit
import Relation.Nullary
open import Relation.Nullary using (does)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (EntryId; LabelId; _≡ᵇᴵ_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS}
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Data.Nat.Properties
import Data.List.Properties
import Data.List

open FlatMachine {FS} using (entry-of?; label-of?)
open import Once.LinCore.Machine.LabelCount {FS} using (NL; nl; module NL; bit; cnt; cnt-++; cnt-NL; cntI; cntI-split; cntI-≤1)

-- an instruction no entry
NE : AbstractInstr → Set
NE x = entry-of? x ≡ nothing

----------------------------------------------------------------------
-- ★ what the emitted forms (`VCode.Image.EveryInstruction`) are not: an entry; a label but a body's own
----------------------------------------------------------------------

-- neither an entry nor a label
record Dull (i : AbstractInstr) : Set where
  constructor dull
  field
    no-ent : NE i
    no-lab : label-of? i ≡ nothing

plain-dull : ∀ {i} → Plain i → Dull i
plain-dull (p-lreg _ _)    = dull refl refl
plain-dull (p-lslot _ _)   = dull refl refl
plain-dull (p-lat _ _ _)   = dull refl refl
plain-dull (p-const _ _ _) = dull refl refl
plain-dull (p-lads _ _)    = dull refl refl
plain-dull (p-lada _ _ _)  = dull refl refl
plain-dull (p-sslot _ _)   = dull refl refl
plain-dull (p-sat _ _ _)   = dull refl refl
plain-dull (p-op _)        = dull refl refl
plain-dull p-sv            = dull refl refl

straight-dull : ∀ {ro P i} → SForm ro P i → Dull i
straight-dull (x-plain p)                  = plain-dull p
straight-dull (x-tag _ _)                  = dull refl refl
straight-dull (x-code _ _)                 = dull refl refl
straight-dull (x-alloc _ _ _)              = dull refl refl
straight-dull (x-free _ _ _)                   = dull refl refl
straight-dull (x-chain _ _ _)              = dull refl refl
straight-dull (x-sig _)                    = dull refl refl
straight-dull (x-fn _)                     = dull refl refl
straight-dull (x-top _)                    = dull refl refl
straight-dull (x-clos _)                   = dull refl refl
straight-dull (x-stack _ (so-push _ _))    = dull refl refl
straight-dull (x-stack _ (so-pushz _ _ _)) = dull refl refl
straight-dull (x-stack _ (so-keep _ _))    = dull refl refl
straight-dull (x-stack _ (so-pop _ _))     = dull refl refl
straight-dull (x-list _ _)                 = dull refl refl

body-ne : ∀ {ro P L i} → BForm ro P L i → NE i
body-ne (x-s s)      = Dull.no-ent (straight-dull s)
body-ne (x-jmp _)    = refl
body-ne (x-br _ _ _) = refl
body-ne (x-ret _)    = refl
body-ne x-lv         = refl
body-ne (x-lab _)    = refl

dull-nl : ∀ {L i} → Dull i → NL L i
dull-nl d = nl (λ m q → absurd (trans (sym (Dull.no-lab d)) q))
  where
    absurd : ∀ {L m} → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
    absurd ()

-- a body none of whose labels is `L`
body-nl : ∀ {ro P L i} → BForm ro P (λ ℓ → (ℓ ≡ᵇᴵ L) ≡ false) i → NL L i
body-nl (x-s s)      = dull-nl (straight-dull s)
body-nl (x-jmp _)    = nl (λ m ())
body-nl (x-br _ _ _) = nl (λ m ())
body-nl (x-ret _)    = nl (λ m ())
body-nl x-lv         = nl (λ m ())
body-nl (x-lab e)    = nl (λ { m refl → e })

----------------------------------------------------------------------
-- ★★ (D592) THE ENTRIES: the call's scan finds a function where `findFn` does, its code there
----------------------------------------------------------------------

open FlatMachine {FS} using (ft-go; ft-at; ft-match; find-entry; ft-go-++-miss)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷)
open import Once.CCC.Label using (_≟ᴱ_; _≡ᵇᴱ_)
import Data.Nat

-- a trace with no entry: the scan misses
ne-go : ∀ {q} xs i → All NE xs → ft-go xs q i ≡ nothing
ne-go []       i []       = refl
ne-go {q} (x ∷ xs) i (p ∷ ps) = trans (cong (λ mo → ft-at mo xs q i) p) (ne-go xs (suc i) ps)

module Entries (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
               (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun; inRegsN; argsInRegs; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; regFramed; setF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Forms ldConst ld k ro H free using (bodyOf; bodyO; restO)

  -- a body, a function's code but its entry: no entry
  bodyNE : ∀ f → All NE (bodyOf f)
  bodyNE f = Data.List.Relation.Unary.All.map body-ne (bodyO f (anyF f))

  restNE : ∀ f → All NE (Data.List.drop 1 (funC f))
  restNE f = Data.List.Relation.Unary.All.map body-ne (restO f (anyF f))

  -- ★ from `pc` on the functions `fs`: the scan finds `q` where `findFn` does
  entry-go : ∀ {img} q fs pc {F} → findFn fs q ≡ just F → At img pc (funsC fs)
           → Σ ℕ λ j → ft-go (funsC fs) q pc ≡ just j × At img j (funC F)
  entry-go {img} q (f ∷ fs) pc {F} e at = go (does (VFun.name f ≟ᴱ q)) refl e
    where
      rest = Data.List.drop 1 (funC f)
      go : ∀ b → does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F
         → Σ ℕ λ j → ft-go (funsC (f ∷ fs)) q pc ≡ just j × At img j (funC F)
      go true  d refl = pc , cong (λ b → ft-match b (rest ++ funsC fs) q pc) d , At-++ˡ img pc (funC f) (funsC fs) at
      go false d e′   =
        let r = entry-go {img} q fs (Data.List.length (funC f) + pc) e′
                  (subst (λ p → At img p (funsC fs)) (Data.Nat.Properties.+-comm pc (Data.List.length (funC f)))
                         (At-++ʳ img pc (funC f) (funsC fs) at))
        in proj₁ r
           , trans (cong (λ b → ft-match b (rest ++ funsC fs) q pc) d)
               (trans (ft-go-++-miss rest (funsC fs) q (suc pc) (ne-go rest (suc pc) (restNE f)))
                 (trans (cong (ft-go (funsC fs) q) (Data.Nat.Properties.+-suc (Data.List.length rest) pc))
                        (proj₁ (proj₂ r))))
           , proj₂ (proj₂ r)

  -- ★★ the program's image: a function `findFn` finds, the call's scan finds at its code
  entryAt : ∀ mainF VP q {F} → findFn VP q ≡ just F
          → Σ ℕ λ j → find-entry (progC mainF VP) q ≡ just j × At (progC mainF VP) j (funC F)
  entryAt mainF VP q e =
    let img = progC mainF VP
        bm  = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
        L   = Data.List.length bm
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        at₁ = subst (λ p → At img p (funsC VP)) (Data.Nat.Properties.+-comm 1 L) (At-++ʳ img 1 bm (funsC VP) at₀)
        r   = entry-go {img} q VP (L + 1) e at₁
        mB  = bodyNE mainF
    in proj₁ r , trans (ft-go-++-miss bm (funsC VP) q 1 (ne-go bm 1 mB)) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  -- (over an image and its equation, matched here, as `FunLabels.label-main`)
  entry-in : ∀ img mainF VP q {F} → img ≡ progC mainF VP → findFn VP q ≡ just F
           → Σ ℕ λ j → find-entry img q ≡ just j × At img j (funC F)
  entry-in _ mainF VP q {F} refl e = entryAt mainF VP q {F} e

----------------------------------------------------------------------
-- ★★ (D593) THE LABELS, part 1: a code's output has no label but its branches' stubs (`lab m′`, `m′` at least
-- the counter it starts from), and its counter only grows
----------------------------------------------------------------------

module Labels (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN; argsInRegs)
  open InFun owner B fb col us
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (brI; Ways; codeI)
  private
    module FI = Forms.In ldConst ld k ro H free owner B fb col us using (codeF; entryF)

  -- ★ a code from counter `m`: no label `L`, when `L` is no stub from `m` on; its counter past `m`
  codeNL : ∀ L ps nx m c → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false) → All (NL L) (proj₁ (codeC ps nx m c))
  codeNL L ps nx m c h = Data.List.Relation.Unary.All.map body-nl (FI.codeF ps nx m c (h m Data.Nat.Properties.≤-refl) (anyC c))

  brtKM : ∀ nx m pre cd l₀ l₁ J₀ J₁ → m ≤ proj₂ (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁)
  brtKM nx m pre cd l₀ l₁ []       []       = Data.Nat.Properties.≤-refl
  brtKM nx m pre cd l₀ l₁ []       (j ∷ js) = Data.Nat.Properties.≤-refl
  brtKM nx m pre cd l₀ l₁ (i ∷ is) []       = Data.Nat.Properties.≤-refl
  brtKM nx m pre cd l₀ l₁ (i ∷ is) (j ∷ js) = Data.Nat.Properties.n≤1+n m

  code-m : ∀ ps nx m c → m ≤ proj₂ (codeC ps nx m c)
  code-m ps nx m c = codeI W c tt
    where
      W : Ways ps nx m (λ _ → Data.Unit.⊤) (λ r → m ≤ proj₂ r)
      W = record
        { h-tail = λ _ → tt ; h-arm = λ _ _ → tt ; w-ins = λ _ r → r ; w-op = λ _ _ _ _ r → r ; w-bit = λ _ _ _ _ r → r
        ; w-jmp = λ _ → Data.Nat.Properties.≤-refl
        ; w-brt = λ {t} {l₀} {a₀} {l₁} {a₁} {pre} {cd} _ _ → brtKM nx m pre cd l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
        ; w-ret = λ _ _ → Data.Nat.Properties.≤-refl ; w-leave = Data.Nat.Properties.≤-refl }

  -- (D778) the entry's parameters in: from the registers, or the copy-in
  entryNL : ∀ L prs → All (NL L) (if argsInRegs (Data.List.length prs) then regsToNames (Once.LinCore.VCode.Compile.Alloc.argBase fmt) prs else paramsIn 0 prs)
  entryNL L prs = Data.List.Relation.Unary.All.map (λ p → dull-nl (plain-dull p)) (FI.entryF prs)

----------------------------------------------------------------------
-- ★ (D594) the labels apart: `labOf` is injective (an owner's path keeps a function's labels off a closure's)
----------------------------------------------------------------------

open import Once.CCC.Label using (mkLabelId; module LabelId; e-fn; e-thunk; ≡ᵇᴵ-true)
open Once.LinCore.VCode.Compile.Emit fmt using (labOf)

private
  len-∷ʳ : ∀ (xs : List ℕ) x → [] ≢ xs ++ x ∷ []
  len-∷ʳ [] x ()
  len-∷ʳ (_ ∷ _) x ()

  idx-suc : ∀ {a b} → suc a ≡ suc b → a ≡ b
  idx-suc refl = refl

labOf-inj : ∀ o o′ l l′ → labOf o l ≡ labOf o′ l′ → o ≡ o′ × l ≡ l′
labOf-inj (e-fn f) (e-fn g) l l′ e = cong e-fn (cong LabelId.owner e) , idx-suc (cong LabelId.idx e)
labOf-inj (e-fn f) (e-thunk ℓ) l l′ e = Data.Empty.⊥-elim (len-∷ʳ (LabelId.path ℓ) (LabelId.idx ℓ) (cong LabelId.path e))
  where import Data.Empty
labOf-inj (e-thunk ℓ) (e-fn g) l l′ e = Data.Empty.⊥-elim (len-∷ʳ (LabelId.path ℓ) (LabelId.idx ℓ) (sym (cong LabelId.path e)))
  where import Data.Empty
labOf-inj (e-thunk ℓ) (e-thunk ℓ′) l l′ e =
  let pi = Data.List.Properties.∷ʳ-injective (LabelId.path ℓ) (LabelId.path ℓ′) (cong LabelId.path e)
  in cong e-thunk (lab-eq (cong LabelId.owner e) (proj₁ pi) (proj₂ pi)) , idx-suc (cong LabelId.idx e)
  where
    lab-eq : ∀ {a b} → LabelId.owner ℓ ≡ a → LabelId.path ℓ ≡ b → LabelId.idx ℓ ≡ LabelId.idx ℓ′ → ℓ ≡ mkLabelId a b (LabelId.idx ℓ′)
    lab-eq refl refl q = cong (mkLabelId (LabelId.owner ℓ) (LabelId.path ℓ)) q

-- ★ two labels of different owners or indices: the scan's test false
labOf-apart : ∀ o o′ l l′ → (o ≢ o′ ⊎ l ≢ l′) → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ false
labOf-apart o o′ l l′ d = go (labOf o l ≡ᵇᴵ labOf o′ l′) refl
  where
    go : ∀ b → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ b → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ false
    go true  e = Data.Empty.⊥-elim (bad (labOf-inj o o′ l l′ (≡ᵇᴵ-true _ _ e)) d)
      where
        import Data.Empty
        bad : o ≡ o′ × l ≡ l′ → (o ≢ o′ ⊎ l ≢ l′) → ⊥
        bad (p , q) (inj₁ n) = n p
        bad (p , q) (inj₂ n) = n q
    go false e = e

----------------------------------------------------------------------
-- ★★ (D595) THE BLOCK LABELS: the jump's scan finds block `l` of the running function, its code after it
----------------------------------------------------------------------

open FlatMachine {FS} using (fl-go; fl-at; fl-label-match; find-label; fl-go-++-miss; fetch)
open import Once.CCC.Label using (≡ᵇᴵ-refl)

-- a trace with no label `L`: the scan misses
nl-go : ∀ {L} xs i → All (NL L) xs → fl-go xs L i ≡ nothing
nl-go []       i []       = refl
nl-go {L} (x ∷ xs) i (p ∷ ps) = go (label-of? x) refl
  where
    go : ∀ mo → label-of? x ≡ mo → fl-at mo xs L i ≡ nothing
    go nothing  e = nl-go xs (suc i) ps
    go (just m) e = trans (cong (λ b → fl-label-match b xs L i) (NL.nl-f p m e)) (nl-go xs (suc i) ps)

module BlockLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
                   (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN; argsInRegs)
  open InFun owner B fb col us
  private
    module LB = Labels ldConst ld k ro H free owner B fb col us using (code-m; codeNL)

  -- the blocks from label `l`, counter `m`: no label `L`, when no block label and no stub from `m` is `L`
  blocksNL : ∀ L ps l m bs → (∀ l′ → l ≤ l′ → (lab l′ ≡ᵇᴵ L) ≡ false) → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false)
           → All (NL L) (blocksC ps l m bs)
  blocksNL L ps l m []       hl hm = []
  blocksNL L ps l m (b ∷ bs) hl hm =
    nl (λ m′ e → hd m′ e) ∷ ++⁺ (LB.codeNL L ps (suc l) m (VBlock.body b) hm)
                             (blocksNL L ps (suc l) _ bs (λ l′ q → hl l′ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n l) q))
                                (λ m′ q → hm m′ (Data.Nat.Properties.≤-trans (LB.code-m ps (suc l) m (VBlock.body b)) q)))
    where
      hd : ∀ m′ → just (lab l) ≡ just m′ → (m′ ≡ᵇᴵ L) ≡ false
      hd m′ refl = hl l Data.Nat.Properties.≤-refl

  -- ★ block `j` from label `l`: the scan for its label `t = l + j` lands on it, its code after; the next label after that
  blocks-go : ∀ {img} ps nb l m bs j t {b} pc → Once.LinCore.VCode.Compile.Alloc.blockAt fmt bs j ≡ just b → l + j ≡ t → l + Data.List.length bs ≡ nb
            → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false)
            → At img pc (blocksC ps l m bs)
            → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m bs) (lab t) pc ≡ just pcB
                × At img pcB (instr-ctrl (c-label (lab t)) ∷ proj₁ (codeC ps (suc t) labB (VBlock.body b)))
                × (suc t < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc t) labB (VBlock.body b))))
                                ≡ just (instr-ctrl (c-label (lab (suc t)))))
                × proj₁ (codeC ps (suc t) labB (VBlock.body b)) ⊆ blocksC ps l m bs
  blocks-go {img} ps nb l m (b ∷ bs) zero t pc refl e ln hm at = subst G (sym tl) (here bs ln at)
    where
      tl : t ≡ l
      tl = trans (sym e) (Data.Nat.Properties.+-identityʳ l)
      G : ℕ → Set
      G z = Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m (b ∷ bs)) (lab z) pc ≡ just pcB
              × At img pcB (instr-ctrl (c-label (lab z)) ∷ proj₁ (codeC ps (suc z) labB (VBlock.body b)))
              × (suc z < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc z) labB (VBlock.body b))))
                              ≡ just (instr-ctrl (c-label (lab (suc z)))))
              × proj₁ (codeC ps (suc z) labB (VBlock.body b)) ⊆ blocksC ps l m (b ∷ bs)
      r = codeC ps (suc l) m (VBlock.body b)
      R = proj₁ r
      here : ∀ bs′ → l + Data.List.length (b ∷ bs′) ≡ nb → At img pc (blocksC ps l m (b ∷ bs′)) → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m (b ∷ bs′)) (lab l) pc ≡ just pcB
              × At img pcB (instr-ctrl (c-label (lab l)) ∷ proj₁ (codeC ps (suc l) labB (VBlock.body b)))
              × (suc l < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc l) labB (VBlock.body b))))
                              ≡ just (instr-ctrl (c-label (lab (suc l)))))
              × proj₁ (codeC ps (suc l) labB (VBlock.body b)) ⊆ blocksC ps l m (b ∷ bs′)
      here bs′ ln′ at′ =
        pc , m
        , cong (λ x → fl-label-match x (R ++ blocksC ps (suc l) (proj₂ r) bs′) (lab l) pc) (≡ᵇᴵ-refl (lab l))
        , At-++ˡ img pc (instr-ctrl (c-label (lab l)) ∷ R) (blocksC ps (suc l) (proj₂ r) bs′) at′
        , nxt bs′ ln′ at′
        , (λ x∈ → there (∈-++⁺ˡ x∈))
        where
          nxt : ∀ bs″ → l + Data.List.length (b ∷ bs″) ≡ nb → At img pc (blocksC ps l m (b ∷ bs″))
              → suc l < nb → fetch img (suc pc + Data.List.length R) ≡ just (instr-ctrl (c-label (lab (suc l))))
          nxt [] ln″ at″ lt = Data.Empty.⊥-elim (Data.Nat.Properties.<-irrefl (trans (Data.Nat.Properties.+-comm 1 l) ln″) lt)
            where import Data.Empty
          nxt (b′ ∷ bs″) ln″ at″ lt =
            subst (λ p → fetch img p ≡ just (instr-ctrl (c-label (lab (suc l)))))
                  (trans (Data.Nat.Properties.+-identityʳ _) (Data.Nat.Properties.+-suc pc (Data.List.length R)))
                  (At-++ʳ img pc (instr-ctrl (c-label (lab l)) ∷ R) (blocksC ps (suc l) (proj₂ r) (b′ ∷ bs″)) at″ 0 _ refl)
  blocks-go {img} ps nb l m (b′ ∷ bs) (suc j) t pc e q ln hm at =
    let r   = codeC ps (suc l) m (VBlock.body b′)
        R   = proj₁ r
        lt  : l Data.Nat.< t
        lt  = subst (l Data.Nat.<_) q (Data.Nat.Properties.m<m+n l (Data.Nat.s≤s Data.Nat.z≤n))
        ne  : (lab l ≡ᵇᴵ lab t) ≡ false
        ne  = labOf-apart owner owner l t (inj₂ (Data.Nat.Properties.<⇒≢ lt))
        miss = nl-go R (suc pc) (LB.codeNL (lab t) ps (suc l) m (VBlock.body b′) hm)
        q′  : suc l + j ≡ t
        q′  = trans (sym (Data.Nat.Properties.+-suc l j)) q
        ln′ : suc l + Data.List.length bs ≡ nb
        ln′ = trans (sym (Data.Nat.Properties.+-suc l (Data.List.length bs))) ln
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (LB.code-m ps (suc l) m (VBlock.body b′)) le)
        at₁ : At img (suc pc) (R ++ blocksC ps (suc l) (proj₂ r) bs)
        at₁ = At-∷ img pc _ (R ++ blocksC ps (suc l) (proj₂ r) bs) at
        at₂ = subst (λ p → At img p (blocksC ps (suc l) (proj₂ r) bs)) (Data.Nat.Properties.+-comm (suc pc) (Data.List.length R))
                    (At-++ʳ img (suc pc) R (blocksC ps (suc l) (proj₂ r) bs) at₁)
        IH  = blocks-go {img} ps nb (suc l) (proj₂ r) bs j t (Data.List.length R + suc pc) e q′ ln′ hm′ at₂
    in proj₁ IH , proj₁ (proj₂ IH)
       , trans (cong (λ x → fl-label-match x (R ++ blocksC ps (suc l) (proj₂ r) bs) (lab t) pc) ne)
           (trans (fl-go-++-miss R (blocksC ps (suc l) (proj₂ r) bs) (lab t) (suc pc) miss) (proj₁ (proj₂ (proj₂ IH))))
       , proj₁ (proj₂ (proj₂ (proj₂ IH))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ IH))))
       , (λ x∈ → there (∈-++⁺ʳ R (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ IH)))) x∈)))

-- a block found: its index below the blocks' count
blockAt-< : ∀ bs t {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt bs t ≡ just b → t Data.Nat.< Data.List.length bs
blockAt-< (b ∷ bs) zero    e = Data.Nat.s≤s Data.Nat.z≤n
blockAt-< (b ∷ bs) (suc t) e = Data.Nat.s≤s (blockAt-< bs t e)

----------------------------------------------------------------------
-- ★★ (D596) the block labels over the image: main's body and the earlier functions hold none of the running
-- function's labels (other owners); in its own code the entry's stubs are past its blocks
----------------------------------------------------------------------

open import Once.CCC.Label using (≡ᵇᴱ-true; ≡ᵇᴱ-refl)

-- ★ a label's scan in an image, with what holds where it lands. `T` a parameter: a record's declaration normalises its
-- fields' types, and a block's emission in one (the allocator's result for an unknown function) does not come to an end
record Landed (img : AbstractTrace) (L : LabelId) (T : ℕ → ℕ → Set) : Set where
  constructor landed
  field
    pcB labB : ℕ
    found    : find-label img L ≡ just pcB
    tail     : T pcB labB

to-landed : ∀ {img L T} → (Σ ℕ λ pcB → Σ ℕ λ labB → find-label img L ≡ just pcB × T pcB labB) → Landed img L T
to-landed (pc , lb , fd , tl) = landed pc lb fd tl

module FunLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
                 (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun; inRegsN; argsInRegs; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; regFramed; setF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  module IF (f : VFun ℕ) = InFun (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
  module BL (f : VFun ℕ) = BlockLabels ldConst ld k ro H free (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) using (blocks-go; blocksNL)
  module LB (f : VFun ℕ) = Labels ldConst ld k ro H free (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) using (code-m; codeNL; entryNL)

  psOf : VFun ℕ → ℕ → List ℕ
  psOf f = IF.paramsAt f (VFun.blocks f)

  -- ★ block `t` of `F` (its owner `o`): its label then its code at `pcB` (laid out before block `t+1`), block
  -- `t+1`'s label after it when there is one; its code part of `F`'s body
  LabTail : AbstractTrace → VFun ℕ → EntryId → ℕ → VBlock ℕ → ℕ → ℕ → Set
  LabTail img F o t b pcB labB =
    At img pcB (instr-ctrl (c-label (labOf o t)) ∷ proj₁ (IF.codeC F (psOf F) (suc t) labB (VBlock.body b)))
    × (suc t Data.Nat.< Data.List.length (VFun.blocks F)
       → fetch img (suc pcB + Data.List.length (proj₁ (IF.codeC F (psOf F) (suc t) labB (VBlock.body b))))
         ≡ just (instr-ctrl (c-label (labOf o (suc t)))))
    × proj₁ (IF.codeC F (psOf F) (suc t) labB (VBlock.body b)) ⊆ IF.bodyC F F

  -- ★ a function of another owner: none of `o`'s labels
  bodyNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (IF.bodyC g g)
  bodyNL-other g o t ne =
    ++⁺ (LB.codeNL g (labOf o t) (psOf g) 0 (Data.List.length (VFun.blocks g)) (VFun.entry g) (λ m′ _ → ap m′))
        (BL.blocksNL g (labOf o t) (psOf g) 0 _ (VFun.blocks g) (λ l′ _ → ap l′) (λ m′ _ → ap m′))
    where
      ap : ∀ x → (labOf (VFun.name g) x ≡ᵇᴵ labOf o t) ≡ false
      ap x = labOf-apart (VFun.name g) o x t (inj₁ ne)

  saveNL : ∀ L b B′ → All (NL L) (saveIf b B′)
  saveNL L true  B′ = []
  saveNL L false B′ = nl (λ m ()) ∷ nl (λ m ()) ∷ []

  -- (the parameters in, the frame's register set)
  enterNL : ∀ f L → All (NL L) ((if argsInRegs (Data.List.length (VFun.params f)) then IF.regsToNames f (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f)
                                 else IF.paramsIn f 0 (VFun.params f)) ++ setF (regFramed f))
  enterNL f L = ++⁺ (LB.entryNL f L (VFun.params f)) (setNL (regFramed f))
    where
      setNL : ∀ b → All (NL L) (setF b)
      setNL true  = nl (λ m ()) ∷ []
      setNL false = []

  funNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (funC g)
  funNL-other g o t ne =
    nl (λ m ()) ∷ ++⁺ (saveNL (labOf o t) (inRegsN (retsF g)) (bufOf g))
                      (++⁺ (enterNL g (labOf o t)) (bodyNL-other g o t ne))

  -- ★ the running function's own body: the scan for block `t` lands on it
  body-go : ∀ {img} f t {b} pc → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks f) t ≡ just b → At img pc (IF.bodyC f f)
          → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (IF.bodyC f f) (labOf (VFun.name f) t) pc ≡ just pcB
              × LabTail img f (VFun.name f) t b pcB labB
  body-go {img} f t {b} pc e at =
    let bs  = VFun.blocks f
        n   = Data.List.length bs
        L   = labOf (VFun.name f) t
        r   = IF.codeC f (psOf f) 0 n (VFun.entry f)
        E   = proj₁ r
        tn  = blockAt-< bs t e
        hm  : ∀ m′ → n ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm m′ le = labOf-apart (VFun.name f) (VFun.name f) m′ t
                     (inj₂ (λ q → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans tn le) (sym q)))
        miss = nl-go E pc (LB.codeNL f L (psOf f) 0 n (VFun.entry f) hm)
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (LB.code-m f (psOf f) 0 n (VFun.entry f)) le)
        at₁ = subst (λ p → At img p (IF.blocksC f (psOf f) 0 (proj₂ r) bs)) (Data.Nat.Properties.+-comm pc (Data.List.length E))
                    (At-++ʳ img pc E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) at)
        G   = BL.blocks-go f {img} (psOf f) n 0 (proj₂ r) bs t t (Data.List.length E + pc) e refl refl hm′ at₁
    in proj₁ G , proj₁ (proj₂ G)
       , trans (fl-go-++-miss E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) L pc miss) (proj₁ (proj₂ (proj₂ G)))
       , proj₁ (proj₂ (proj₂ (proj₂ G))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ G))))
       , (λ x∈ → ∈-++⁺ʳ E (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ G)))) x∈))

  -- a scan that finds in a prefix finds in the whole
  fl-go-++-hit : ∀ xs ys L i j → fl-go xs L i ≡ just j → fl-go (xs ++ ys) L i ≡ just j
  fl-go-++-hit []       ys L i j ()
  fl-go-++-hit (x ∷ xs) ys L i j e = at-hit (label-of? x) e
    where
      match-hit : ∀ b → fl-label-match b xs L i ≡ just j → fl-label-match b (xs ++ ys) L i ≡ just j
      match-hit true  e′ = e′
      match-hit false e′ = fl-go-++-hit xs ys L (suc i) j e′
      at-hit : ∀ mo → fl-at mo xs L i ≡ just j → fl-at mo (xs ++ ys) L i ≡ just j
      at-hit nothing  e′ = fl-go-++-hit xs ys L (suc i) j e′
      at-hit (just m) e′ = match-hit (m ≡ᵇᴵ L) e′

  private
    ne-of : ∀ a o → does (a ≟ᴱ o) ≡ false → a ≢ o
    ne-of a o d q = absurd (trans (sym d) (subst (λ z → (z ≡ᵇᴱ o) ≡ true) (sym q) (≡ᵇᴱ-refl o)))
      where
        absurd : false ≡ true → ⊥
        absurd ()

  -- ★ over the functions from `pc`: the scan for `o`'s block `t` lands on it in the function `findFn` finds
  label-go : ∀ {img} o fs pc {F} t {b} → findFn fs o ≡ just F → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b
           → At img pc (funsC fs)
           → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC fs) (labOf o t) pc ≡ just pcB
               × LabTail img F o t b pcB labB
  label-go {img} o (f ∷ fs) pc {F} t {b} e eb at = go (does (VFun.name f ≟ᴱ o)) refl e
    where
      L = labOf o t
      go : ∀ x → does (VFun.name f ≟ᴱ o) ≡ x → (if x then just f else findFn fs o) ≡ just F
         → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC (f ∷ fs)) L pc ≡ just pcB
             × LabTail img F o t b pcB labB
      go true d refl =
        let no  : VFun.name f ≡ o
            no  = ≡ᵇᴱ-true (VFun.name f) o d
            S   = saveIf (inRegsN (retsF f)) (bufOf f)
            P₀  = (if argsInRegs (Data.List.length (VFun.params f))
                   then IF.regsToNames f (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f) else IF.paramsIn f 0 (VFun.params f)) ++ setF (regFramed f)
            P   = S ++ P₀
            Bd  = IF.bodyC f f
            R   = funsC fs
            at₁ : At img (suc pc) (P ++ Bd)
            at₁ = subst (At img (suc pc)) (sym (Data.List.Properties.++-assoc S P₀ Bd)) (At-∷ img pc _ _ (At-++ˡ img pc (funC f) R at))
            at₂ = subst (λ p → At img p Bd) (Data.Nat.Properties.+-comm (suc pc) (Data.List.length P))
                        (At-++ʳ img (suc pc) P Bd at₁)
            G   = body-go {img} f t (Data.List.length P + suc pc) eb at₂
            asc : (S ++ (P₀ ++ Bd)) ++ R ≡ P ++ (Bd ++ R)
            asc = trans (Data.List.Properties.++-assoc S (P₀ ++ Bd) R)
                    (trans (cong (S ++_) (Data.List.Properties.++-assoc P₀ Bd R)) (sym (Data.List.Properties.++-assoc S P₀ (Bd ++ R))))
            sc  : fl-go (funsC (f ∷ fs)) (labOf (VFun.name f) t) pc ≡ just (proj₁ G)
            sc  = trans (cong (λ z → fl-go z (labOf (VFun.name f) t) (suc pc)) asc)
                    (trans (fl-go-++-miss P (Bd ++ R) (labOf (VFun.name f) t) (suc pc)
                              (nl-go P (suc pc) (++⁺ (saveNL (labOf (VFun.name f) t) (inRegsN (retsF f)) (bufOf f))
                                                     (enterNL f (labOf (VFun.name f) t)))))
                           (fl-go-++-hit Bd R (labOf (VFun.name f) t) _ _ (proj₁ (proj₂ (proj₂ G)))))
        in proj₁ G , proj₁ (proj₂ G)
           , subst (λ z → fl-go (funsC (f ∷ fs)) (labOf z t) pc ≡ just (proj₁ G)) no sc
           , subst (λ z → LabTail img f z t b (proj₁ G) (proj₁ (proj₂ G))) no (proj₂ (proj₂ (proj₂ G)))
      go false d e′ =
        let ne  = ne-of (VFun.name f) o d
            miss = nl-go (funC f) pc (funNL-other f o t ne)
            r   = label-go {img} o fs (Data.List.length (funC f) + pc) t e′ eb
                    (subst (λ p → At img p (funsC fs)) (Data.Nat.Properties.+-comm pc (Data.List.length (funC f)))
                           (At-++ʳ img pc (funC f) (funsC fs) at))
        in proj₁ r , proj₁ (proj₂ r)
           , trans (fl-go-++-miss (funC f) (funsC fs) L pc miss) (proj₁ (proj₂ (proj₂ r)))
           , proj₂ (proj₂ (proj₂ r))

  -- ★★ the program's image: block `t` of a function `findFn` finds (main of another name), its label found, code after
  labelAt : ∀ mainF VP o {F} t {b} → VFun.name mainF ≢ o → findFn VP o ≡ just F
          → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b
          → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf o t) ≡ just pcB
              × LabTail (progC mainF VP) F o t b pcB labB
  labelAt mainF VP o t ne e eb =
    let img = progC mainF VP
        bm  = IF.bodyC mainF mainF
        L   = Data.List.length bm
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        at₁ = subst (λ p → At img p (funsC VP)) (Data.Nat.Properties.+-comm 1 L) (At-++ʳ img 1 bm (funsC VP) at₀)
        r   = label-go {img} o VP (L + 1) t e eb at₁
    in proj₁ r , proj₁ (proj₂ r)
       , trans (fl-go-++-miss bm (funsC VP) (labOf o t) 1 (nl-go bm 1 (bodyNL-other mainF o t ne))) (proj₁ (proj₂ (proj₂ r)))
       , proj₂ (proj₂ (proj₂ r))

  -- ★★ main's own blocks: its body comes first, so the scan lands in it
  labelAt-main : ∀ mainF VP t {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks mainF) t ≡ just b
               → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf (VFun.name mainF) t) ≡ just pcB
                   × LabTail (progC mainF VP) mainF (VFun.name mainF) t b pcB labB
  labelAt-main mainF VP t eb =
    let img = progC mainF VP
        bm  = IF.bodyC mainF mainF
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        G   = body-go {img} mainF t 1 eb (At-++ˡ img 1 bm (funsC VP) at₀)
    in proj₁ G , proj₁ (proj₂ G)
       , fl-go-++-hit bm (funsC VP) (labOf (VFun.name mainF) t) 1 _ (proj₁ (proj₂ (proj₂ G)))
       , proj₂ (proj₂ (proj₂ G))

  -- ★ the same facts as one `Landed`: block `t` of `F` in `img`. Opaque: two of them are compared by what they are of,
  -- never by the code emitted (which does not come to an end for an unknown function); read by `landedOf`
  opaque
    LabelIn : AbstractTrace → VFun ℕ → ℕ → VBlock ℕ → Set
    LabelIn img F t b = Landed img (labOf (VFun.name F) t) (LabTail img F (VFun.name F) t b)

    -- (over an image and its equation, matched here: a `subst` at the use has the two images to solve, and unfolds them)
    label-main : ∀ img mainF VP t b → img ≡ progC mainF VP → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks mainF) t ≡ just b
               → LabelIn img mainF t b
    label-main _ mainF VP t b refl eb = to-landed (labelAt-main mainF VP t {b} eb)

    label-called : ∀ img mainF VP F t b → img ≡ progC mainF VP → VFun.name mainF ≢ VFun.name F → findFn VP (VFun.name F) ≡ just F
                 → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b → LabelIn img F t b
    label-called _ mainF VP F t b refl ne e eb = to-landed (labelAt mainF VP (VFun.name F) {F} t {b} ne e eb)

    -- where the image holds a function: main's body first, the called ones after (main named apart)
    label-home : ∀ img mainF VP F t b → img ≡ progC mainF VP → F ≡ mainF ⊎ ((VFun.name mainF ≡ VFun.name F → ⊥) × findFn VP (VFun.name F) ≡ just F)
               → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b → LabelIn img F t b
    label-home img mainF VP F t b e (inj₁ refl)      eb = label-main img mainF VP t b e eb
    label-home img mainF VP F t b e (inj₂ (ne , fe)) eb = label-called img mainF VP F t b e ne fe eb

    landedOf : ∀ img F t b → LabelIn img F t b → Landed img (labOf (VFun.name F) t) (LabTail img F (VFun.name F) t b)
    landedOf img F t b l = l

----------------------------------------------------------------------
-- ★★ (D601) LABELS COUNTED: a label occurring once is where the scan lands
----------------------------------------------------------------------

module Counts (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (t : ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN; argsInRegs)
  open InFun owner B fb col us
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (brI; Ways; codeI)
  private
    module FI = Forms.In ldConst ld k ro H free owner B fb col us using (brF; brtKF; gotoF; insF; jumpF; movesToF; opRegsF; regF; retF; tagF)

  L = lab t

  bit≤1 : ∀ b → bit b ≤ 1
  bit≤1 true  = Data.Nat.Properties.≤-refl
  bit≤1 false = Data.Nat.z≤n

  -- a stub `lab m` counted: only when `m` is `t`
  lab-bit : ∀ m → bit (lab m ≡ᵇᴵ L) ≤ bit (m Data.Nat.≡ᵇ t)
  lab-bit m = go (m Data.Nat.≡ᵇ t) refl
    where
      go : ∀ b → (m Data.Nat.≡ᵇ t) ≡ b → bit (lab m ≡ᵇᴵ L) ≤ bit b
      go true  _ = bit≤1 (lab m ≡ᵇᴵ L)
      go false e = Data.Nat.Properties.≤-reflexive (cong bit (labOf-apart owner owner m t
                     (inj₂ (λ q → subst Data.Bool.T e (Data.Nat.Properties.≡⇒≡ᵇ m t q)))))

  -- ★ a code from counter `m`: its out-counter `m + d`, and `L` counted at most as `t` among `m … m+d-1`
  CntG : AbstractTrace × ℕ → ℕ → Set
  CntG X m = Σ ℕ λ d → proj₂ X ≡ m + d × cnt L (proj₁ X) ≤ cntI t m d

  private
    seqCnt : ∀ m T X → All (NL L) T → CntG X m → CntG (consT T X) m
    seqCnt m T X N (d , e₁ , le) =
      d , e₁ , subst (_≤ cntI t m d) (sym (trans (cnt-++ L T (proj₁ X)) (cong (_+ cnt L (proj₁ X)) (cnt-NL L T N)))) le

    -- a trace with no label, the counter kept
    noCnt : ∀ m {T} → All (NL L) T → CntG (T , m) m
    noCnt m {T} N = 0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.Properties.≤-reflexive (cnt-NL L T N)

    -- code with no label at all
    bare : ∀ {T} → All (BForm ro Any (λ _ → ⊥)) T → All (NL L) T
    bare = Data.List.Relation.Unary.All.map go
      where
        go : ∀ {i} → BForm ro Any (λ _ → ⊥) i → NL L i
        go (x-s s)      = dull-nl (straight-dull s)
        go (x-jmp _)    = nl (λ m ())
        go (x-br _ _ _) = nl (λ m ())
        go (x-ret _)    = nl (λ m ())
        go x-lv         = nl (λ m ())
        go (x-lab ())

    plainN : ∀ {T} → All Plain T → All (NL L) T
    plainN = Data.List.Relation.Unary.All.map (λ p → dull-nl (plain-dull p))

  -- a branch, its two sides' moves given: the stub's label once, where both sides have moves
  brtKCnt : ∀ nx m {pre cd} l₀ l₁ J₀ J₁ → All Plain pre × EmitCond ro cd → All Plain J₀ → All Plain J₁
          → CntG (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁) m
  brtKCnt nx m l₀ l₁ []       []       p N₀ N₁ = noCnt m (bare (FI.brtKF nx m l₀ l₁ [] [] (λ ()) p N₀ N₁))
  brtKCnt nx m l₀ l₁ []       (j ∷ js) p N₀ N₁ = noCnt m (bare (FI.brtKF nx m l₀ l₁ [] (j ∷ js) (λ ()) p N₀ N₁))
  brtKCnt nx m l₀ l₁ (i ∷ is) []       p N₀ N₁ = noCnt m (bare (FI.brtKF nx m l₀ l₁ (i ∷ is) [] (λ _ ()) p N₀ N₁))
  brtKCnt nx m {pre} {cd} l₀ l₁ (i ∷ is) (j ∷ js) (p , c) N₀ N₁ =
    let J₀ = i ∷ is
        J₁ = j ∷ js
        bI = brI cd true (lab m)
        jI = instr-ctrl (c-jmp (lab l₁))
        Sb = instr-ctrl (c-label (lab m))
        Post = J₀ ++ goto nx l₀
        Pre = pre ++ bI ∷ (J₁ ++ jI ∷ [])
        tr : proj₁ (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁) ≡ Pre ++ Sb ∷ Post
        tr = sym (trans (Data.List.Properties.++-assoc pre (bI ∷ (J₁ ++ jI ∷ [])) (Sb ∷ Post))
                        (cong (λ Y → pre ++ bI ∷ Y) (Data.List.Properties.++-assoc J₁ (jI ∷ []) (Sb ∷ Post))))
        NPre : All (NL L) Pre
        NPre = ++⁺ (plainN p) (nl (λ m ()) ∷ ++⁺ (plainN N₁) (nl (λ m ()) ∷ []))
        e : cnt L (proj₁ (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁)) ≡ bit (lab m ≡ᵇᴵ L) + 0
        e = trans (cong (cnt L) tr)
              (trans (cnt-++ L Pre (Sb ∷ Post))
                (cong₂ _+_ (cnt-NL L Pre NPre) (cong (bit (lab m ≡ᵇᴵ L) +_) (cnt-NL L Post (++⁺ (plainN N₀) (bare (FI.gotoF nx l₀)))))))
    in 1 , sym (Data.Nat.Properties.+-comm m 1)
       , subst (_≤ bit (m Data.Nat.≡ᵇ t) + 0) (sym e) (Data.Nat.Properties.+-monoˡ-≤ 0 (lab-bit m))

  codeCnt : ∀ ps nx m c → CntG (codeC ps nx m c) m
  codeCnt ps nx m c = codeI W c tt
    where
      W : Ways ps nx m (λ _ → Data.Unit.⊤) (λ r → CntG r m)
      W = record
        { h-tail  = λ _ → tt
        ; h-arm   = λ _ _ → tt
        ; w-ins   = λ {i} {_} {r} _ C → seqCnt m (insC i) r (Data.List.Relation.Unary.All.map (λ s → dull-nl (straight-dull s)) (FI.insF {Any} i tt)) C
        ; w-op    = λ mf s as {t = x} {r = r} e C → seqCnt m _ r (plainN (FI.regF s as x (proj₁ (FI.opRegsF mf _ as e)))) C
        ; w-bit   = λ mf s as {t = x} {r = r} e C → seqCnt m _ r (plainN (FI.tagF s as x (proj₁ (FI.opRegsF mf _ as e)))) C
        ; w-jmp   = λ {l} {as} _ → noCnt m (bare (FI.jumpF ps nx l as))
        ; w-brt   = λ {x} {l₀} {a₀} {l₁} {a₁} _ b →
                      brtKCnt nx m l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (FI.brF b) (FI.movesToF ps l₀ a₀) (FI.movesToF ps l₁ a₁)
        ; w-ret   = λ xs _ → noCnt m (++⁺ (plainN (FI.retF xs)) (nl (λ m′ ()) ∷ []))
        ; w-leave = noCnt m {instr-ctrl c-leave ∷ []} (nl (λ m′ ()) ∷ []) }

  private
    swap4 : ∀ a b c d → a + (b + (c + d)) ≡ (a + c) + (b + d)
    swap4 a b c d = trans (cong (a +_) (trans (sym (Data.Nat.Properties.+-assoc b c d))
                                         (trans (cong (_+ d) (Data.Nat.Properties.+-comm b c)) (Data.Nat.Properties.+-assoc c b d))))
                          (sym (Data.Nat.Properties.+-assoc a c (b + d)))

  -- ★ the blocks from label `l`, counter `m`: `L` counted at most as `t` among the labels `l …` and the stubs `m …`
  blocksCnt : ∀ ps l m bs → Σ ℕ λ d → cnt L (blocksC ps l m bs) ≤ cntI t l (Data.List.length bs) + cntI t m d
  blocksCnt ps l m []       = 0 , Data.Nat.z≤n
  blocksCnt ps l m (b ∷ bs) =
    let r   = codeC ps (suc l) m (VBlock.body b)
        C   = codeCnt ps (suc l) m (VBlock.body b)
        d₀  = proj₁ C
        IH  = blocksCnt ps (suc l) (proj₂ r) bs
        d₁  = proj₁ IH
        n   = Data.List.length bs
        ih′ : cnt L (blocksC ps (suc l) (proj₂ r) bs) ≤ cntI t (suc l) n + cntI t (m + d₀) d₁
        ih′ = subst (λ x → cnt L (blocksC ps (suc l) (proj₂ r) bs) ≤ cntI t (suc l) n + cntI t x d₁) (proj₁ (proj₂ C)) (proj₂ IH)
        le  : cnt L (blocksC ps l m (b ∷ bs)) ≤ bit (l Data.Nat.≡ᵇ t) + (cntI t m d₀ + (cntI t (suc l) n + cntI t (m + d₀) d₁))
        le  = subst (_≤ bit (l Data.Nat.≡ᵇ t) + (cntI t m d₀ + (cntI t (suc l) n + cntI t (m + d₀) d₁))) (sym (cong (bit (lab l ≡ᵇᴵ L) +_) (cnt-++ L (proj₁ r) (blocksC ps (suc l) (proj₂ r) bs))))
                (Data.Nat.Properties.+-mono-≤ (lab-bit l) (Data.Nat.Properties.+-mono-≤ (proj₂ (proj₂ C)) ih′))
    in d₀ + d₁
       , subst (cnt L (blocksC ps l m (b ∷ bs)) ≤_)
           (trans (swap4 (bit (l Data.Nat.≡ᵇ t)) (cntI t m d₀) (cntI t (suc l) n) (cntI t (m + d₀) d₁))
                  (cong (cntI t l (suc n) +_) (sym (cntI-split t m d₀ d₁))))
           le

  -- ★ a function's body (its owner's): `L` once at most
  bodyCnt : ∀ f → cnt L (bodyC f) ≤ 1
  bodyCnt f =
    let bs  = VFun.blocks f
        n   = Data.List.length bs
        ps  = paramsAt bs
        e   = codeC ps 0 n (VFun.entry f)
        E   = codeCnt ps 0 n (VFun.entry f)
        dE  = proj₁ E
        Bk  = blocksCnt ps 0 (proj₂ e) bs
        d₁  = proj₁ Bk
        bk′ : cnt L (blocksC ps 0 (proj₂ e) bs) ≤ cntI t 0 n + cntI t (n + dE) d₁
        bk′ = subst (λ x → cnt L (blocksC ps 0 (proj₂ e) bs) ≤ cntI t 0 n + cntI t x d₁) (proj₁ (proj₂ E)) (proj₂ Bk)
        le  : cnt L (bodyC f) ≤ cntI t 0 (n + (dE + d₁))
        le  = subst (_≤ cntI t 0 (n + (dE + d₁))) (sym (cnt-++ L (proj₁ e) (blocksC ps 0 (proj₂ e) bs)))
                (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                  (trans (cong₂ _+_ refl (sym (cntI-split t n dE d₁)))
                         (sym (cntI-split t 0 n (dE + d₁))))
                  (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                     (trans (Data.Nat.Properties.+-comm (cntI t n dE + cntI t (n + dE) d₁) (cntI t 0 n)) refl)
                     (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                        (trans (sym (Data.Nat.Properties.+-assoc (cntI t n dE) (cntI t 0 n) (cntI t (n + dE) d₁)))
                          (trans (cong (_+ cntI t (n + dE) d₁) (Data.Nat.Properties.+-comm (cntI t n dE) (cntI t 0 n)))
                            (trans (Data.Nat.Properties.+-assoc (cntI t 0 n) (cntI t n dE) (cntI t (n + dE) d₁))
                              (Data.Nat.Properties.+-comm (cntI t 0 n) (cntI t n dE + cntI t (n + dE) d₁)))))
                        (Data.Nat.Properties.+-mono-≤ (proj₂ (proj₂ E)) bk′))))
    in Data.Nat.Properties.≤-trans le (cntI-≤1 t 0 (n + (dE + d₁)))

----------------------------------------------------------------------
-- ★★ (D602) over the image: with the program's names unique, each label once at most
----------------------------------------------------------------------

-- the functions' names pairwise apart (for review: the front end's names are unique)
NamesU : List (VFun ℕ) → Set
NamesU []       = Data.Unit.⊤
NamesU (f ∷ fs) = All (λ g → VFun.name f ≢ VFun.name g) fs × NamesU fs

module ImageCnt (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool)
                (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun; inRegsN; argsInRegs; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; regFramed; setF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)
  private
    module FL = FunLabels ldConst ld k ro H free fr using (bodyNL-other; enterNL; funNL-other; saveNL; module IF)
    module CN (f : VFun ℕ) (t : ℕ) = Counts ldConst ld k ro H free (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) t using (bodyCnt)

  -- a function: its own labels once at most, another owner's none
  funCnt-own : ∀ f t → cnt (labOf (VFun.name f) t) (funC f) ≤ 1
  funCnt-own f t =
    subst (_≤ 1) (sym (trans (cnt-++ L S (P₀ ++ FL.IF.bodyC f f))
                     (trans (cong (_+ cnt L (P₀ ++ FL.IF.bodyC f f)) (cnt-NL _ _ (FL.saveNL L (inRegsN (retsF f)) (bufOf f))))
                       (trans (cnt-++ L P₀ (FL.IF.bodyC f f))
                         (cong (_+ cnt L (FL.IF.bodyC f f)) (cnt-NL _ _ (FL.enterNL f L)))))))
      (CN.bodyCnt f t f)
    where
      L = labOf (VFun.name f) t
      S = saveIf (inRegsN (retsF f)) (bufOf f)
      P₀ = (if argsInRegs (Data.List.length (VFun.params f)) then FL.IF.regsToNames f (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f) else FL.IF.paramsIn f 0 (VFun.params f)) ++ setF (regFramed f)

  funCnt-other : ∀ g o t → VFun.name g ≢ o → cnt (labOf o t) (funC g) ≡ 0
  funCnt-other g o t ne = cnt-NL _ _ (FL.funNL-other g o t ne)

  funsCnt-none : ∀ fs o t → All (λ g → VFun.name g ≢ o) fs → cnt (labOf o t) (funsC fs) ≡ 0
  funsCnt-none []       o t []       = refl
  funsCnt-none (g ∷ fs) o t (n ∷ ns) =
    trans (cnt-++ (labOf o t) (funC g) (funsC fs)) (cong₂ _+_ (funCnt-other g o t n) (funsCnt-none fs o t ns))

  private
    flip-ne : ∀ {o} (fs : List (VFun ℕ)) → All (λ g → o ≢ VFun.name g) fs → All (λ g → VFun.name g ≢ o) fs
    flip-ne []       []       = []
    flip-ne (g ∷ fs) (n ∷ ns) = (λ q → n (sym q)) ∷ flip-ne fs ns

    subst-all : ∀ {a b} (fs : List (VFun ℕ)) → a ≡ b → All (λ g → VFun.name g ≢ a) fs → All (λ g → VFun.name g ≢ b) fs
    subst-all fs refl a = a

  -- ★ the functions, names unique: each label once at most
  funsCnt : ∀ fs o t → NamesU fs → cnt (labOf o t) (funsC fs) ≤ 1
  funsCnt []       o t _          = Data.Nat.z≤n
  funsCnt (f ∷ fs) o t (ap , nu) =
    subst (_≤ 1) (sym (cnt-++ (labOf o t) (funC f) (funsC fs))) (go (VFun.name f ≟ᴱ o))
    where
      go : Relation.Nullary.Dec (VFun.name f ≡ o) → cnt (labOf o t) (funC f) + cnt (labOf o t) (funsC fs) ≤ 1
      go (Relation.Nullary.yes q) =
        subst (λ z → cnt (labOf o t) (funC f) + z ≤ 1) (sym (funsCnt-none fs o t (subst-all fs q (flip-ne fs ap))))
          (subst (_≤ 1) (sym (Data.Nat.Properties.+-identityʳ _)) (subst (λ z → cnt (labOf z t) (funC f) ≤ 1) q (funCnt-own f t)))
      go (Relation.Nullary.no n) =
        subst (λ z → z + cnt (labOf o t) (funsC fs) ≤ 1) (sym (funCnt-other f o t n)) (funsCnt fs o t nu)

  -- ★★ the program's image, names unique: each label once at most
  imageCnt : ∀ mainF VP o t → NamesU (mainF ∷ VP) → cnt (labOf o t) (progC mainF VP) ≤ 1
  imageCnt mainF VP o t (ap , nu) =
    subst (_≤ 1) (sym (cnt-++ (labOf o t) (FL.IF.bodyC mainF mainF) (funsC VP))) (go (VFun.name mainF ≟ᴱ o))
    where
      go : Relation.Nullary.Dec (VFun.name mainF ≡ o) → cnt (labOf o t) (FL.IF.bodyC mainF mainF) + cnt (labOf o t) (funsC VP) ≤ 1
      go (Relation.Nullary.yes q) =
        subst (λ z → cnt (labOf o t) (FL.IF.bodyC mainF mainF) + z ≤ 1) (sym (funsCnt-none VP o t (subst-all VP q (flip-ne VP ap))))
          (subst (_≤ 1) (sym (Data.Nat.Properties.+-identityʳ _))
            (subst (λ z → cnt (labOf z t) (FL.IF.bodyC mainF mainF) ≤ 1) q (CN.bodyCnt mainF t mainF)))
      go (Relation.Nullary.no n) =
        subst (λ z → z + cnt (labOf o t) (funsC VP) ≤ 1) (sym (cnt-NL _ _ (FL.bodyNL-other mainF o t n))) (funsCnt VP o t nu)

  cnt-in : ∀ img mainF VP o t → img ≡ progC mainF VP → NamesU (mainF ∷ VP) → cnt (labOf o t) img ≤ 1
  cnt-in _ mainF VP o t refl nu = imageCnt mainF VP o t nu
