-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Guarded (was `VImgGuard`, T4b) — plan 0.159 (D743 item 7, the VCode image's shape
-- facts): ★ `Emitted.em-guard` OF `progC mainF fs`: every entry is guarded,
-- what precedes it does not fall through (a jump, a return, or the leave).
-- The entries are the functions' first instructions (`VCode.Emit.ImageFacts.Entries.restNE`,
-- `Body.bodyNE`: none inside a body), and a body ENDS in a jump, a return or
-- the leave: its last block's code (or its entry code, when it has no
-- blocks) jumps only to a block there (`targetsF`, the shape's), never to
-- the block laid out next, of which there is none. For ANY main and
-- functions whose targets check (no program evaluated, D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.Guarded (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave; vld; vop)
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (tgtOK; tgt-at; codeT; targetsF)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (LdC; module E)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; entry-of?)

------------------------------------------------------------------------
-- ★ a trace's entries guarded, by a walk beside the instruction before
------------------------------------------------------------------------

-- the instruction before does not fall through
IsGuard : Maybe AbstractInstr → Set
IsGuard mi = (Σ LabelId λ m → mi ≡ just (instr-ctrl (c-jmp m)))
           ⊎ (Σ ℕ λ b → mi ≡ just (instr-ctrl (c-ret b)))
           ⊎ (mi ≡ just (instr-ctrl c-leave))

-- (as `RunContext.GuardAt`)
GuardAtT : AbstractTrace → Set
GuardAtT prog = ∀ p (ℓ : EntryId) (bb : ℕ) → fetch prog p ≡ just (instr-ctrl (c-entry ℓ bb))
              → Σ ℕ (λ q → (p ≡ suc q) × IsGuard (fetch prog q))

GoodG : Maybe AbstractInstr → AbstractTrace → Set
GoodG prev []       = ⊤
GoodG prev (x ∷ xs) = (∀ e bb → x ≡ instr-ctrl (c-entry e bb) → IsGuard prev) × GoodG (just x) xs

lastOr : Maybe AbstractInstr → AbstractTrace → Maybe AbstractInstr
lastOr prev []       = prev
lastOr prev (x ∷ xs) = lastOr (just x) xs

lastOr-++ : ∀ prev a b → lastOr prev (a ++ b) ≡ lastOr (lastOr prev a) b
lastOr-++ prev []      b = refl
lastOr-++ prev (x ∷ a) b = lastOr-++ (just x) a b

good-++ : ∀ prev a b → GoodG prev a → GoodG (lastOr prev a) b → GoodG prev (a ++ b)
good-++ prev []      b _       g′ = g′
good-++ prev (x ∷ a) b (h , g) g′ = h , good-++ (just x) a b g g′

-- a trace whose last instruction does not fall through
record EndsG (t : AbstractTrace) : Set where
  constructor ends
  field at : ∀ prev → IsGuard (lastOr prev t)

ends-++ : ∀ a b → EndsG b → EndsG (a ++ b)
ends-++ a b eb = ends (λ prev → subst IsGuard (sym (lastOr-++ prev a b)) (EndsG.at eb (lastOr prev a)))

ends-++[] : ∀ a → EndsG a → EndsG (a ++ [])
ends-++[] a ea = ends (λ prev → subst IsGuard (sym (lastOr-++ prev a [])) (EndsG.at ea prev))

ends-∷ : ∀ x t → EndsG t → EndsG (x ∷ t)
ends-∷ x t et = ends (λ prev → EndsG.at et (just x))

ends-jmp : ∀ ℓ → EndsG (instr-ctrl (c-jmp ℓ) ∷ [])
ends-jmp ℓ = ends (λ prev → inj₁ (ℓ , refl))

ends-ret : ∀ n → EndsG (instr-ctrl (c-ret n) ∷ [])
ends-ret n = ends (λ prev → inj₂ (inj₁ (n , refl)))

ends-lv : EndsG (instr-ctrl c-leave ∷ [])
ends-lv = ends (λ prev → inj₂ (inj₂ refl))

private
  nj : ∀ {e : EntryId} → just e ≡ nothing → ⊥
  nj ()

  just-inj : ∀ {x y : AbstractInstr} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  noG : IsGuard nothing → ⊥
  noG (inj₁ (_ , ()))
  noG (inj₂ (inj₁ (_ , ())))
  noG (inj₂ (inj₂ ()))

-- a trace with no entry
ne-good : ∀ prev t → All (λ x → entry-of? x ≡ nothing) t → GoodG prev t
ne-good prev []      []       = tt
ne-good prev (x ∷ t) (n ∷ ns) = (λ e bb eq → ⊥-elim (nj (subst (λ i → entry-of? i ≡ nothing) eq n))) , ne-good (just x) t ns

-- ★ from the walk to the positions
guard-at : ∀ prev t → GoodG prev t → ∀ p e bb → fetch t p ≡ just (instr-ctrl (c-entry e bb))
         → (p ≡ 0 × IsGuard prev) ⊎ Σ ℕ (λ q → (p ≡ suc q) × IsGuard (fetch t q))
guard-at prev []      g       p       e bb ()
guard-at prev (x ∷ t) (h , g) zero    e bb eq = inj₁ (refl , h e bb (just-inj eq))
guard-at prev (x ∷ t) (h , g) (suc p) e bb eq = lift p (guard-at (just x) t g p e bb eq)
  where
    lift : ∀ p → (p ≡ 0 × IsGuard (just x)) ⊎ Σ ℕ (λ q → (p ≡ suc q) × IsGuard (fetch t q))
         → (suc p ≡ 0 × IsGuard prev) ⊎ Σ ℕ (λ q → (suc p ≡ suc q) × IsGuard (fetch (x ∷ t) q))
    lift .0       (inj₁ (refl , ig))     = inj₂ (0 , refl , ig)
    lift .(suc q) (inj₂ (q , refl , ig)) = inj₂ (suc q , refl , ig)

guard-of : ∀ t → GoodG nothing t → GuardAtT t
guard-of t g p e bb eq = pick (guard-at nothing t g p e bb eq)
  where
    pick : (p ≡ 0 × IsGuard nothing) ⊎ Σ ℕ (λ q → (p ≡ suc q) × IsGuard (fetch t q)) → Σ ℕ (λ q → (p ≡ suc q) × IsGuard (fetch t q))
    pick (inj₁ (_ , ig)) = ⊥-elim (noG ig)
    pick (inj₂ r)        = r

------------------------------------------------------------------------
-- ★ targets: a checked jump's block there, so never past the last block
------------------------------------------------------------------------

private
  lt-false : ∀ l n → l < n → (l ≡ᵇ n) ≡ false
  lt-false zero    (suc n) _       = refl
  lt-false (suc l) (suc n) (s≤s p) = lt-false l n p

  blockAt-< : ∀ bs l {b} → blockAt bs l ≡ just b → l < length bs
  blockAt-< []       l       ()
  blockAt-< (b ∷ bs) zero    e = s≤s z≤n
  blockAt-< (b ∷ bs) (suc l) e = s≤s (blockAt-< bs l e)

  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  allB : ∀ (p : VBlock ℕ → Bool) bs → all p bs ≡ true → All (λ b → p b ≡ true) bs
  allB p []       e = []
  allB p (b ∷ bs) e = ∧-l {p b} e ∷ allB p bs (∧-r {p b} e)

tgt-nx : ∀ bs nx l as → tgtOK bs l as ≡ true → length bs ≡ nx → (l ≡ᵇ nx) ≡ false
tgt-nx bs nx l as t e = lt-false l nx (subst (l <_) e (blockAt-< bs l (proj₁ (proj₂ (tgt-at bs l as t)))))

------------------------------------------------------------------------
-- ★★ AT THE EMISSION
------------------------------------------------------------------------

module G (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; colOf; usesF; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  private
    module EE = E ldConst ld k ro free

  module In (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
    open InFun owner B fb col us
    private
      module CQ = Once.LinCore.VCode.Emit.ImageFacts.CodeQ fmt {FS} ldConst k ro owner B fb col us

    gotoE : ∀ nx l → (l ≡ᵇ nx) ≡ false → EndsG (goto nx l)
    gotoE nx l e = go (l ≡ᵇ nx) e
      where
        go : ∀ b → b ≡ false → EndsG (if b then [] else instr-ctrl (c-jmp (lab l)) ∷ [])
        go false refl = ends-jmp _

    -- a branch on a condition after its setup `pre` (a tag's test, a comparison's operands)
    brtKE : ∀ nx m pre cd l₀ l₁ J₀ J₁ → (l₀ ≡ᵇ nx) ≡ false → (l₁ ≡ᵇ nx) ≡ false → EndsG (proj₁ (brtK nx m pre (CQ.brI cd) l₀ l₁ J₀ J₁))
    brtKE nx m pre cd l₀ l₁ []       []       e₀ e₁ = ends-++ pre _ (go (l₀ ≡ᵇ nx) e₀)
      where
        go : ∀ b → b ≡ false → EndsG (if b then CQ.brI cd false (lab l₁) ∷ [] else CQ.brI cd true (lab l₀) ∷ goto nx l₁)
        go false refl = ends-∷ _ _ (gotoE nx l₁ e₁)
    brtKE nx m pre cd l₀ l₁ []       (j ∷ js) e₀ e₁ = ends-++ pre _ (ends-∷ _ _ (ends-++ (j ∷ js) _ (gotoE nx l₁ e₁)))
    brtKE nx m pre cd l₀ l₁ (i ∷ is) []       e₀ e₁ = ends-++ pre _ (ends-∷ _ _ (ends-++ (i ∷ is) _ (gotoE nx l₀ e₀)))
    brtKE nx m pre cd l₀ l₁ (i ∷ is) (j ∷ js) e₀ e₁ =
      ends-++ pre _ (ends-∷ _ _ (ends-++ (j ∷ js) _ (ends-∷ _ _ (ends-∷ _ _ (ends-++ (i ∷ is) _ (gotoE nx l₀ e₀))))))

    brtE : ∀ nx m t l₀ l₁ J₀ J₁ → (l₀ ≡ᵇ nx) ≡ false → (l₁ ≡ᵇ nx) ≡ false → EndsG (proj₁ (brtC nx m t l₀ l₁ J₀ J₁))
    brtE nx m t = brtKE nx m (testC t) (cd-tag (if inReg t then gp t else Output))

    -- ★ a code whose targets are blocks of `bs`, laid out before block `length bs` (none): it ends guarded
    codeE : ∀ bs ps nx m c → codeT bs c ≡ true → length bs ≡ nx → EndsG (proj₁ (codeC ps nx m c))
    viewE : ∀ bs ps nx m c → codeT bs c ≡ true → length bs ≡ nx → CQ.CodeV ps nx m c → EndsG (proj₁ (codeC ps nx m c))
    codeE bs ps nx m (i ⨾ c)             ct e = viewE bs ps nx m (i ⨾ c) ct e (CQ.codeV ps nx m i c)
    codeE bs ps nx m (jmp l as)          ct e = ends-++ (movesTo ps l as) _ (gotoE nx l (tgt-nx bs nx l as ct e))
    codeE bs ps nx m (brt t l₀ a₀ l₁ a₁) ct e =
      brtE nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
           (tgt-nx bs nx l₀ a₀ (∧-l {tgtOK bs l₀ a₀} ct) e) (tgt-nx bs nx l₁ a₁ (∧-r {tgtOK bs l₀ a₀} ct) e)
    codeE bs ps nx m (ret xs)            ct e = ends-++ _ _ (ends-ret fb)
    codeE bs ps nx m leave               ct e = ends-lv
    viewE bs ps nx m .(i ⨾ c) ct e (CQ.v-seq i c q) =
      subst (λ r → EndsG (proj₁ r)) (sym q) (ends-++ (insC i) _ (codeE bs ps nx m c ct e))
    viewE bs ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) ct e (CQ.v-reg i s as r c mf cc ars eo q) =
      subst (λ r′ → EndsG (proj₁ r′)) (sym q) (ends-++ (vopReg s as (r ∷ []) (just (cc , ars))) _ (codeE bs ps nx m c ct e))
    viewE bs ps nx m .(i ⨾ c) ct e (CQ.v-jmp i c b l a ar q) =
      subst (λ r′ → EndsG (proj₁ r′)) (sym q)
            (ends-++ (if b then [] else insC i) _ (ends-++ (movesTo ps l a) _ (gotoE nx l (tgt-nx bs nx l a (CQ.arm-T bs ar ct) e))))
    viewE bs ps nx m .(i ⨾ c) ct e (CQ.v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb q) =
      subst (λ r′ → EndsG (proj₁ r′)) (sym q)
            (brtKE nx m pre (cd-cmp o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
                   (tgt-nx bs nx l₀ a₀ (∧-l {tgtOK bs l₀ a₀} (CQ.ends-T bs eb ct)) e) (tgt-nx bs nx l₁ a₁ (∧-r {tgtOK bs l₀ a₀} (CQ.ends-T bs eb ct)) e))

    -- the blocks from `l` on, the last at `length bs - 1`
    blocksE : ∀ bs ps l m b bs′ → All (λ b → codeT bs (VBlock.body b) ≡ true) (b ∷ bs′) → l + length (b ∷ bs′) ≡ length bs
            → EndsG (blocksC ps l m (b ∷ bs′))
    blocksE bs ps l m b []        (a ∷ [])  e =
      ends-∷ _ _ (ends-++[] _ (codeE bs ps (suc l) m (VBlock.body b) a (trans (sym e) (Data.Nat.Properties.+-comm l 1))))
    blocksE bs ps l m b (b′ ∷ bs′) (a ∷ as) e =
      ends-∷ _ _ (ends-++ _ _ (blocksE bs ps (suc l) _ b′ bs′ as (trans (sym (Data.Nat.Properties.+-suc l (length (b′ ∷ bs′)))) e)))

    -- ★ a body whose targets check ends guarded
    bodyE : ∀ f → targetsF f ≡ true → EndsG (bodyC f)
    bodyE (vfun x fr ps c [] w)      t = ends-++[] _ (codeE [] _ 0 _ c (∧-l {codeT [] c} t) refl)
    bodyE (vfun x fr ps c (b ∷ bs′) w) t =
      ends-++ _ _ (blocksE (b ∷ bs′) _ 0 _ b bs′ (allB (λ b₀ → codeT (b ∷ bs′) (VBlock.body b₀)) (b ∷ bs′) (∧-r {codeT (b ∷ bs′) c} t)) refl)

  -- ★ a function: its entry guarded by what precedes it, its end guarded
  funE : ∀ f → targetsF f ≡ true → EndsG (funC f)
  funE f t = ends-∷ _ _ (ends-++ (saveIf (inRegsN (retsF f)) (bufOf f)) _ (ends-++ (if inRegsN (length (VFun.params f)) then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (VFun.params f) else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f)) _
               (In.bodyE (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f t)))

  funG : ∀ prev f → IsGuard prev → GoodG prev (funC f)
  funG prev f ig = (λ e bb eq → ig) , ne-good _ _ (EE.EN.restNE f)

  funsG : ∀ prev fs → IsGuard prev → All (λ f → targetsF f ≡ true) fs → GoodG prev (funsC fs)
  funsG prev []       ig []       = tt
  funsG prev (f ∷ fs) ig (t ∷ ts) = good-++ prev (funC f) (funsC fs) (funG prev f ig) (funsG (lastOr prev (funC f)) fs (EndsG.at (funE f t) prev) ts)

  -- ★★ the program's entries guarded
  em-guard : ∀ mainF fs → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) fs → GuardAtT (progC mainF fs)
  em-guard mainF fs tm ts = guard-of (progC mainF fs) ((λ e bb ()) , good-++ _ bm (funsC fs) (ne-good _ bm bne) (funsG _ fs (EndsG.at bE _) ts))
    where
      bm  = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
      bne = Once.LinCore.VCode.Emit.ImageFacts.Body.bodyNE fmt {FS} ldConst k ro EE.ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
      bE  = In.bodyE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF tm
