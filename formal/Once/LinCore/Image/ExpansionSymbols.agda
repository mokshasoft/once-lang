-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.ExpansionSymbols (was `ImageSymsX`, T4b) — the allocator's expansion of an image keeps its
-- file's symbols well formed (D470/D472, plan 0.146 B1.6 item 3c4).
--
-- What the expansion holds is a kept instruction of the image's, or of an
-- alloc's, a free's or the start's code (`in-exp`). Its labels are the image's
-- and each alloc site's two (`alloc-label`), told apart by owner and index;
-- its entries are the image's.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat using (ℕ)

module Once.LinCore.Image.ExpansionSymbols
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.Nat using (zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Bool.Base using (Bool; true; false)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (LabelId; module LabelId)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)

module X {FS : FrameSemantics} (C : Classes) where
  open FlatMachine {FS} using (fetch; label-of?; entry-of?)
  open LabsC {FS} using (Labs; lab; Labs-++; Ents; ent; Ents-++)
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (exp-view; ExpView; ev-alloc; ev-allocT; ev-free; ev-chain; ev-list; ev-start; ev-same)

  ------------------------------------------------------------------------
  -- ★ What the expansion holds
  ------------------------------------------------------------------------

  data InExp (s : ℕ) (P : AbstractTrace) (i : AbstractInstr) : Set where
    in-kept  : i ∈ P → (∀ r k → i ≡ instr-alloc-heap r k → ⊥) → (∀ k → i ≡ instr-free-heap k → ⊥)
             → (∀ k f l → i ≡ instr-free-chain k f l → ⊥) → InExp s P i
    -- (of an allocation of either kind: `false` plain, `true` with words pushed, D834 option a)
    in-alloc : ∀ b n r k → fetch P n ≡ just (allocI b r k) → i ∈ alloc-codeB C b (n + s) r k → InExp s P i
    in-free  : ∀ k → i ∈ free-code C k → InExp s P i
    -- D634: of a chain free's splice
    in-chain : ∀ k f l → i ∈ chain-code C k f l → InExp s P i
    -- plan 0.159: of an operation on a list whose head is in a register
    in-list  : ∀ o → i ∈ list-code C o → InExp s P i
    in-setup : i ∈ setup C → InExp s P i

  in-exp : ∀ s P {i} → i ∈ expand-from C s P → InExp s P i
  in-exp s []      ()
  in-exp s (x ∷ P) {i} m = by (∈-++⁻ (expand-at C s x) m)
    where
      at : ExpView C s x → i ∈ expand-at C s x → InExp s (x ∷ P) i
      at (ev-alloc r k) m′ = in-alloc false 0 r k refl m′
      at (ev-allocT r k) m′ = in-alloc true 0 r k refl m′
      at (ev-free k)  m′ = in-free k m′
      at (ev-chain k f l) m′ = in-chain k f l m′
      at (ev-list o e) m′ = in-list o (subst (i ∈_) e m′)
      at (ev-start b _) (here refl) = in-kept (here refl) (λ _ _ ()) (λ _ ()) (λ _ _ _ ())
      at (ev-start b _) (there m′)  = in-setup m′
      at (ev-same eq) m′ = one (subst (i ∈_) eq m′)
        where
          one : i ∈ (x ∷ []) → InExp s (x ∷ P) i
          one (here refl) = in-kept (here refl) (λ r k e → not-alloc r k e) (λ k e → not-free k e) (λ k f l e → not-chain k f l e)
            where
              not-alloc : ∀ r k → x ≡ instr-alloc-heap r k → ⊥
              not-alloc r k refl = len (cong Data.List.length eq)
                where len : 8 ≡ 1 → ⊥
                      len ()
              not-free : ∀ k → x ≡ instr-free-heap k → ⊥
              not-free k refl = len (cong Data.List.length eq)
                where len : 6 ≡ 1 → ⊥
                      len ()
              not-chain : ∀ k f l → x ≡ instr-free-chain k f l → ⊥
              not-chain k f l refl = len (cong Data.List.length eq)
                where len : 2 ≡ 1 → ⊥
                      len ()
          one (there ())
      up : InExp (suc s) P i → InExp s (x ∷ P) i
      up (in-kept m′ na nf nc) = in-kept (there m′) na nf nc
      up (in-alloc b n r k f m′) = in-alloc b (suc n) r k f (subst (λ z → i ∈ alloc-codeB C b z r k) (Data.Nat.Properties.+-suc n s) m′)
      up (in-free k m′) = in-free k m′
      up (in-chain k f l m′) = in-chain k f l m′
      up (in-list o m′) = in-list o m′
      up (in-setup m′) = in-setup m′
      by : (i ∈ expand-at C s x) ⊎ (i ∈ expand-from C (suc s) P) → InExp s (x ∷ P) i
      by (inj₁ m′) = at (exp-view C s x) m′
      by (inj₂ m′) = up (in-exp (suc s) P m′)

  -- …and an alloc's code is in it, whole
  alloc-in : ∀ s P n b r k → fetch P n ≡ just (allocI b r k) → ∀ {i} → i ∈ alloc-codeB C b (n + s) r k → i ∈ expand-from C s P
  alloc-in s []      n       b     r k () m
  alloc-in s (x ∷ P) zero    false r k refl m = ∈-++⁺ˡ m
  alloc-in s (x ∷ P) zero    true  r k refl m = ∈-++⁺ˡ m
  alloc-in s (x ∷ P) (suc n) b     r k f {i} m =
    ∈-++⁺ʳ (expand-at C s x) (alloc-in (suc s) P n b r k f (subst (λ z → i ∈ alloc-codeB C b z r k) (sym (Data.Nat.Properties.+-suc n s)) m))

  -- …and so is every kept instruction
  kept-in : ∀ s P {i} → i ∈ P → (∀ r k → i ≡ instr-alloc-heap r k → ⊥) → (∀ k → i ≡ instr-free-heap k → ⊥)
          → (∀ k f l → i ≡ instr-free-chain k f l → ⊥) → (∀ o → i ≡ instr-list o → ⊥) → i ∈ expand-from C s P
  kept-in s (x ∷ P) (here refl) na nf nc nl = ∈-++⁺ˡ (head-in (exp-view C s x))
    where
      head-in : ExpView C s x → x ∈ expand-at C s x
      head-in (ev-alloc r k) = ⊥-elim (na r k refl)
      head-in (ev-free k)  = ⊥-elim (nf k refl)
      head-in (ev-chain k f l) = ⊥-elim (nc k f l refl)
      head-in (ev-allocT r k) = ⊥-elim (nl _ refl)
      head-in (ev-list o e) = ⊥-elim (nl o refl)
      head-in (ev-start b _) = here refl
      head-in (ev-same eq) = subst (x ∈_) (sym eq) (here refl)
  kept-in s (x ∷ P) (there m) na nf nc nl = ∈-++⁺ʳ (expand-at C s x) (kept-in (suc s) P m na nf nc nl)

  ------------------------------------------------------------------------
  -- ★ Its labels: the image's, and a later site's two
  ------------------------------------------------------------------------

  open FlatMachine {FS} using (label-of?-sound)
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (site-of)

  lab-mem : ∀ t {m} → m ∈ Labs t → instr-ctrl (c-label m) ∈ t
  lab-mem (x ∷ t) {m} p = go (label-of? x) refl p
    where
      go : ∀ mo → label-of? x ≡ mo → m ∈ LabsC.lab {FS} mo (Labs t) → instr-ctrl (c-label m) ∈ (x ∷ t)
      go (just l) e (here refl) = here (sym (label-of?-sound x m e))
      go (just l) e (there q)   = there (lab-mem t q)
      go nothing  e q           = there (lab-mem t q)

  mem-lab : ∀ t {m} → instr-ctrl (c-label m) ∈ t → m ∈ Labs t
  mem-lab (x ∷ t) (here refl) = here refl
  mem-lab (x ∷ t) {m} (there p) = go (label-of? x) (mem-lab t p)
    where go : ∀ mo → m ∈ Labs t → m ∈ LabsC.lab {FS} mo (Labs t)
          go (just _) q = there q
          go nothing  q = q

  private
    -- a code's labels, by a property of each of its instructions
    LabQ : (LabelId → Set) → AbstractInstr → Set
    LabQ Q i = ∀ m → i ≡ instr-ctrl (c-label m) → Q m

    no : ∀ {Q} {i} → (∀ m → i ≡ instr-ctrl (c-label m) → ⊥) → LabQ Q i
    no f m e = ⊥-elim (f m e)

    heads-q : ∀ {Q} c → All (LabQ Q) (heads C c)
    heads-q zero    = []
    heads-q (suc c) = no (λ _ ()) ∷ heads-q c

    setup-q : ∀ {Q} → All (LabQ Q) (setup C)
    setup-q = no (λ _ ()) ∷ no (λ _ ()) ∷ Data.List.Relation.Unary.All.Properties.++⁺ (heads-q (count C)) (no (λ _ ()) ∷ [])

    list-q : ∀ {Q} o → All (LabQ Q) (list-code C o)
    list-q (l-take d k)  = no (λ _ ()) ∷ []
    list-q (l-give d k)  = no (λ _ ()) ∷ []
    list-q (l-bump d k)  = no (λ _ ()) ∷ []
    list-q (l-bumpt d k) = no (λ _ ()) ∷ []
    list-q l-fits        = no (λ _ ()) ∷ []
    list-q (l-room n)    = no (λ _ ()) ∷ []
    list-q (l-link r h)  = no (λ _ ()) ∷ []
    list-q (l-next r h)  = no (λ _ ()) ∷ []

    free-q : ∀ {Q} k → All (LabQ Q) (free-code C k)
    free-q k = no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ []

    chain-q : ∀ {Q} k f l → All (LabQ Q) (chain-code C k f l)
    chain-q k f l = no (λ _ ()) ∷ no (λ _ ()) ∷ []

    bump-q : ∀ {Q} b r n → LabQ Q (bumpI b r n)
    bump-q false r n = no (λ _ ())
    bump-q true  r n = no (λ _ ())

    alloc-q : ∀ b site r k → All (LabQ (λ m → SiteL m site)) (alloc-codeB C b site r k)
    alloc-q b site r k =
      no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ no (λ _ ()) ∷ (λ { .(lb-bump site) refl → 0 , z≤n , refl })
      ∷ bump-q b r (bsz C k) ∷ (λ { .(lb-done site) refl → 1 , s≤s z≤n , refl }) ∷ []

    no-lab-setup : ∀ {m} → instr-ctrl (c-label m) ∈ setup C → ⊥
    no-lab-setup {m} p = Data.List.Relation.Unary.All.lookup (setup-q {λ _ → ⊥}) p m refl

    no-lab-free : ∀ k {m} → instr-ctrl (c-label m) ∈ free-code C k → ⊥
    no-lab-free k {m} p = Data.List.Relation.Unary.All.lookup (free-q {λ _ → ⊥} k) p m refl

    no-lab-chain : ∀ k f l {m} → instr-ctrl (c-label m) ∈ chain-code C k f l → ⊥
    no-lab-chain k f l {m} p = Data.List.Relation.Unary.All.lookup (chain-q {λ _ → ⊥} k f l) p m refl

    no-lab-list : ∀ o {m} → instr-ctrl (c-label m) ∈ list-code C o → ⊥
    no-lab-list o {m} p = Data.List.Relation.Unary.All.lookup (list-q {λ _ → ⊥} o) p m refl

    -- an alloc's code defines its site's two labels
    alloc-labs : ∀ b site r k {m} → instr-ctrl (c-label m) ∈ alloc-codeB C b site r k → SiteL m site
    alloc-labs b site r k {m} p = Data.List.Relation.Unary.All.lookup (alloc-q b site r k) p m refl

  labs-in : ∀ s P {m} → m ∈ Labs (expand-from C s P) → (m ∈ Labs P) ⊎ (Σ ℕ λ s′ → (s ≤ s′) × SiteL m s′)
  labs-in s P {m} p = by (in-exp s P (lab-mem (expand-from C s P) p))
    where
      by : InExp s P (instr-ctrl (c-label m)) → (m ∈ Labs P) ⊎ (Σ ℕ λ s′ → (s ≤ s′) × SiteL m s′)
      by (in-kept q _ _ _) = inj₁ (mem-lab P q)
      by (in-alloc b n r k f q) = inj₂ (n + s , Data.Nat.Properties.m≤n+m s n , alloc-labs b (n + s) r k q)
      by (in-free k q) = ⊥-elim (no-lab-free k q)
      by (in-chain k f l q) = ⊥-elim (no-lab-chain k f l q)
      by (in-list o q) = ⊥-elim (no-lab-list o q)
      by (in-setup q) = ⊥-elim (no-lab-setup q)

  ------------------------------------------------------------------------
  -- ★ …each once, and its entries the image's
  ------------------------------------------------------------------------

  private
    labs-empty : ∀ t → (∀ {m} → instr-ctrl (c-label m) ∈ t → ⊥) → Labs t ≡ []
    labs-empty t f = go (Labs t) refl
      where go : ∀ l → Labs t ≡ l → l ≡ []
            go []      _ = refl
            go (m ∷ _) e = ⊥-elim (f (lab-mem t (subst (m ∈_) (sym e) (here refl))))

    owner≢ : ∀ {m} s b → ImgL m → m ≢ alloc-label s b
    owner≢ s b img e = img (cong LabelId.owner e)

    bump≢done : ∀ s → lb-bump s ≢ lb-done s
    bump≢done s e = Data.Nat.Properties.<-irrefl (cong LabelId.idx e) (Data.Nat.Properties.n<1+n (s + s))

  labs-dst : ∀ s P → AllPairs _≢_ (Labs P) → (∀ {m} → m ∈ Labs P → ImgL m) → AllPairs _≢_ (Labs (expand-from C s P))
  labs-dst s []      _  _   = []
  labs-dst s (x ∷ P) ap img =
    subst (AllPairs _≢_) (sym (Labs-++ (expand-at C s x) rest)) (by (exp-view C s x) (label-of? x) refl ap img)
    where
      rest = expand-from C (suc s) P
      -- a site's label is none of a later one's, nor an image label
      later-fork : ∀ b → b ≤ 1 → (∀ {m} → m ∈ Labs P → ImgL m) → ∀ m′
                 → (m′ ∈ Labs P) ⊎ (Σ ℕ λ s′ → (suc s ≤ s′) × SiteL m′ s′) → alloc-label s b ≡ m′ → ⊥
      later-fork b bb imgP m′ (inj₁ q) e = imgP q (cong LabelId.owner (sym e))
      later-fork b bb imgP .(alloc-label s′ b′) (inj₂ (s′ , le , (b′ , bb′ , refl))) e =
        Data.Nat.Properties.<-irrefl (site-of C s s′ b b′ bb bb′ (cong LabelId.idx e)) le
      later : ∀ b → b ≤ 1 → (∀ {m} → m ∈ Labs P → ImgL m) → All (alloc-label s b ≢_) (Labs rest)
      later b bb imgP = Data.List.Relation.Unary.All.tabulate λ {m′} p e → later-fork b bb imgP m′ (labs-in (suc s) P p) e
      by : ExpView C s x → ∀ mo → label-of? x ≡ mo → AllPairs _≢_ (LabsC.lab {FS} mo (Labs P))
         → (∀ {m} → m ∈ LabsC.lab {FS} mo (Labs P) → ImgL m)
         → AllPairs _≢_ (Labs (expand-at C s x) ++ Labs rest)
      by v (just l) e (hd ∷ apP) imgM = by′ v
        where
          imgP : ∀ {m} → m ∈ Labs P → ImgL m
          imgP q = imgM (there q)
          IH = labs-dst (suc s) P apP imgP
          by′ : ExpView C s x → AllPairs _≢_ (Labs (expand-at C s x) ++ Labs rest)
          by′ (ev-alloc r k) = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-free k)  = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-chain k _ _) = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-allocT r k) = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-list o _) = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-start b _) = ⊥-elim (lbl≢ (label-of?-sound x l e)) where lbl≢ : x ≡ instr-ctrl (c-label l) → ⊥ ; lbl≢ ()
          by′ (ev-same eq) = subst (λ z → AllPairs _≢_ (Labs z ++ Labs rest)) (sym eq) (subst (λ mo → AllPairs _≢_ (LabsC.lab {FS} mo [] ++ Labs rest)) (sym e) (cross ∷ IH))
            where
              kept-fork : ∀ m′ → (m′ ∈ Labs P) ⊎ (Σ ℕ λ s′ → (suc s ≤ s′) × SiteL m′ s′) → l ≡ m′ → ⊥
              kept-fork m′ (inj₁ q) e″ = Data.List.Relation.Unary.All.lookup hd q e″
              kept-fork .(alloc-label s′ b′) (inj₂ (s′ , _ , (b′ , _ , refl))) e″ = owner≢ s′ b′ (imgM (here refl)) e″
              cross : All (l ≢_) (Labs rest)
              cross = Data.List.Relation.Unary.All.tabulate λ {m′} p e′ → kept-fork m′ (labs-in (suc s) P p) e′
      by v nothing e apP imgM = by′ v
        where
          IH = labs-dst (suc s) P apP imgM
          by′ : ExpView C s x → AllPairs _≢_ (Labs (expand-at C s x) ++ Labs rest)
          by′ (ev-alloc r k) = (bump≢done s ∷ later 0 z≤n imgM) ∷ (later 1 (s≤s z≤n) imgM ∷ IH)
          by′ (ev-free k)  = IH
          by′ (ev-chain k f l) = IH
          by′ (ev-allocT r k) = (bump≢done s ∷ later 0 z≤n imgM) ∷ (later 1 (s≤s z≤n) imgM ∷ IH)
          by′ (ev-list o eq) = subst (λ z → AllPairs _≢_ (Labs z ++ Labs rest)) (sym eq)
                                 (subst (λ z → AllPairs _≢_ (z ++ Labs rest)) (sym (labs-empty (list-code C o) (no-lab-list o))) IH)
          by′ (ev-start b _) = subst (λ z → AllPairs _≢_ (z ++ Labs rest)) (sym (labs-empty (setup C) no-lab-setup)) IH
          by′ (ev-same eq) = subst (λ z → AllPairs _≢_ (Labs z ++ Labs rest)) (sym eq) (subst (λ mo → AllPairs _≢_ (LabsC.lab {FS} mo [] ++ Labs rest)) (sym e) IH)

  -- an instruction list with no entry has none
  private
    ents-none : ∀ (t : AbstractTrace) → All (λ i → entry-of? i ≡ nothing) t → Ents t ≡ []
    ents-none []      []       = refl
    ents-none (x ∷ t) (e ∷ es) = trans (cong (λ mo → LabsC.ent {FS} mo (Ents t)) e) (ents-none t es)

    heads-ne : ∀ c → All (λ i → entry-of? i ≡ nothing) (heads C c)
    heads-ne zero    = []
    heads-ne (suc c) = refl ∷ heads-ne c

    setup-ne : All (λ i → entry-of? i ≡ nothing) (setup C)
    setup-ne = refl ∷ refl ∷ Data.List.Relation.Unary.All.Properties.++⁺ (heads-ne (count C)) (refl ∷ [])

    list-ne : ∀ o → All (λ i → entry-of? i ≡ nothing) (list-code C o)
    list-ne (l-take d k)  = refl ∷ []
    list-ne (l-give d k)  = refl ∷ []
    list-ne (l-bump d k)  = refl ∷ []
    list-ne (l-bumpt d k) = refl ∷ []
    list-ne l-fits        = refl ∷ []
    list-ne (l-room n)    = refl ∷ []
    list-ne (l-link r h)  = refl ∷ []
    list-ne (l-next r h)  = refl ∷ []

  -- ★ its entries are the image's
  ents-exp : ∀ s P → Ents (expand-from C s P) ≡ Ents P
  ents-exp s []      = refl
  ents-exp s (x ∷ P) = trans (Ents-++ (expand-at C s x) (expand-from C (suc s) P)) (by (exp-view C s x))
    where
      IH = ents-exp (suc s) P
      by : ExpView C s x → Ents (expand-at C s x) ++ Ents (expand-from C (suc s) P) ≡ Ents (x ∷ P)
      by (ev-alloc r k) = trans (cong (_++ Ents (expand-from C (suc s) P))
                                (ents-none (alloc-code C s r k) (refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []))) IH
      by (ev-free k)  = trans (cong (_++ Ents (expand-from C (suc s) P)) (ents-none (free-code C k) (refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []))) IH
      by (ev-chain k f l) = trans (cong (_++ Ents (expand-from C (suc s) P)) (ents-none (chain-code C k f l) (refl ∷ refl ∷ []))) IH
      by (ev-allocT r k) = trans (cong (_++ Ents (expand-from C (suc s) P))
                                (ents-none (alloc-codeB C true s r k) (refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []))) IH
      by (ev-list o eq) = trans (cong (λ z → Ents z ++ Ents (expand-from C (suc s) P)) eq)
                            (trans (cong (_++ Ents (expand-from C (suc s) P)) (ents-none (list-code C o) (list-ne o))) IH)
      by (ev-start b rsv) = trans (cong (_++ Ents (expand-from C (suc s) P)) (ents-none (instr-ctrl (c-start b rsv) ∷ setup C) (refl ∷ setup-ne))) IH
      by (ev-same eq) = trans (cong (λ z → Ents z ++ Ents (expand-from C (suc s) P)) eq) (go (entry-of? x))
        where go : ∀ mo → LabsC.ent {FS} mo [] ++ Ents (expand-from C (suc s) P) ≡ LabsC.ent {FS} mo (Ents P)
              go (just e) = cong (e ∷_) IH
              go nothing  = IH
