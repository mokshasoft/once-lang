-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepIn — plan 0.159 R2b (D730): ★ A NODE BUILT IN A TAGGED
-- CELL (`lIn`, `lay-cell`) on the machine and in the base relation. The
-- lowering allocates the counter's block (`valloc`) and stores the layer's
-- words into it (`stN`). The image's node takes the fresh id `j = (szμ F, n)`,
-- held by nothing yet (`InvH.i-above`); the placement grows by `j ↦ next`
-- (`ext`). Every held value keeps its place (`VOff.all-held`) and lies below
-- the counter (`VFresh.fresh-held`), so it keeps its words across the grown
-- allocator (`VGrow`) and the store into the new block (`VFrame`), and the
-- grown placement stays one-to-one on what is held after.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
open import Function using (case_of_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VStepIn
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; Tm; μt; LF∙; lid; _∘l_; _⊗l_; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; lswap; dup; drop; linl; linr; lcase; lzero; ldist; lIn; lOutμ; lcata; lclo; lapp; lend; blift; bfst; bsnd; bcaseE; bout; bcopy; bapp; llam; llamω; lev; bev; llamωᶜ; levω; lunf; lout; lconst; lop; liter)
open import Once.LinCore.StepOp fmt ans bw using (ioEvent)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.ImageSim fmt ans bw using (done)
open import Once.LinCore.HeldI fmt ans bw using (InvI; module InvI; inv-stepH)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mmu; mone; wsz; Id; _≟ᵢ_; szμ)
open import Once.LinCore.Events fmt ans bw using (cnt; δ; δ-same; δ-≢; Run; gives; r-leaf; r-tmp; r-move; lf-In; ios; ios-weave)
open import Once.LinCore.HeldI fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; valloc; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.LinCore.VBaseR fmt ans bw using (inj-less; invH-unique)
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR
import Once.LinCore.VOff
import Once.LinCore.VGrow
import Once.LinCore.VFresh
import Once.LinCore.VBaseR

-- the placement grown at `j`
private
  extD : (Id → ℕ) → ℕ → (i : Id) → ∀ {j} → Dec (i ≡ j) → ℕ
  extD θ x i (yes _) = x
  extD θ x i (no _)  = θ i

ext : (Id → ℕ) → Id → ℕ → Id → ℕ
ext θ j x i = extD θ x i (i ≟ᵢ j)

private
  ext-yesD : ∀ θ x j (d : Dec (j ≡ j)) → extD θ x j d ≡ x
  ext-yesD θ x j (yes _) = refl
  ext-yesD θ x j (no ne) = ⊥-elim (ne refl)

  ext-noD : ∀ θ x i {j} → ¬ i ≡ j → (d : Dec (i ≡ j)) → extD θ x i d ≡ θ i
  ext-noD θ x i ne (yes e) = ⊥-elim (ne e)
  ext-noD θ x i ne (no _)  = refl

ext-yes : ∀ θ j x → ext θ j x j ≡ x
ext-yes θ j x = ext-yesD θ x j (j ≟ᵢ j)

ext-no : ∀ θ j x i → ¬ i ≡ j → ext θ j x i ≡ θ i
ext-no θ j x i ne = ext-noD θ x i ne (i ≟ᵢ j)

-- ★ the grown placement one-to-one on the held ids and `j`, when the held ids lie below `x`
ext-inj : ∀ {θ : Id → ℕ} {h} j x → Inj θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < x)
        → Inj (ext θ j x) (λ i → h i + δ j i)
ext-inj {θ} {h} j x inj fr a b ha hb pa e = go (a ≟ᵢ j) (b ≟ᵢ j)
  where
    held : ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → 1 ≤ h c
    held c ne p = subst (1 ≤_) (trans (cong (h c +_) (δ-≢ (λ q → ne (sym q)))) (Data.Nat.Properties.+-identityʳ (h c))) p
    below : ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → ext θ j x c ≡ x → 1 ≤ x → ⊥
    below c ne p q px =
      let θc = trans (sym (ext-no θ j x c ne)) q
      in Data.Nat.Properties.<-irrefl θc (fr c (held c ne p) (subst (1 ≤_) (sym θc) px))
    atj : ∀ c → c ≡ j → ext θ j x c ≡ x
    atj c q = subst (λ y → ext θ j x y ≡ x) (sym q) (ext-yes θ j x)
    go : Dec (a ≡ j) → Dec (b ≡ j) → a ≡ b
    go (yes p) (yes q) = trans p (sym q)
    go (yes p) (no q)  = ⊥-elim (below b q hb (trans (sym e) (atj a p)) (subst (1 ≤_) (atj a p) pa))
    go (no p)  (yes q) = ⊥-elim (below a p ha (trans e (atj b q)) (subst (1 ≤_) (trans e (atj b q)) pa))
    go (no p)  (no q)  = inj a b (held a p ha) (held b q hb) (subst (1 ≤_) (ext-no θ j x a p) pa)
                             (trans (sym (ext-no θ j x a p)) (trans e (ext-no θ j x b q)))

private
  size-selfD : ∀ n {q₀} szs (d : Dec (q₀ ≡ q₀)) → size-with-aux n {q₀} {q₀} szs d ≡ n
  size-selfD n szs (yes _) = refl
  size-selfD n szs (no ne) = ⊥-elim (ne refl)

  size-missD : ∀ n {r q₀} szs → ¬ r ≡ q₀ → (d : Dec (r ≡ q₀)) → size-with-aux n {r} {q₀} szs d ≡ szs r
  size-missD n szs ne (yes e) = ⊥-elim (ne e)
  size-missD n szs ne (no _)  = refl

-- the allocator's sizes: the new block's, every other's kept
size-self : ∀ n q₀ szs → size-with n q₀ szs q₀ ≡ n
size-self n q₀ szs = size-selfD n szs (q₀ Data.Nat.≟ q₀)

size-miss : ∀ n q₀ szs r → ¬ r ≡ q₀ → size-with n q₀ szs r ≡ szs r
size-miss n q₀ szs r ne = size-missD n szs ne (r Data.Nat.≟ q₀)

-- ★ (D730) a node built in a tagged cell: the prims the cell step answers
data CellIn {Γ} : ∀ {E A B} → Tm Γ E A B → Set where
  cell-in : ∀ {F₁ E} → muLay F₁ ≡ lay-cell → CellIn (lIn {F = F₁} {E})

private
  null≢cell : lay-null ≡ lay-cell → ⊥
  null≢cell ()

  inD : ∀ {Γ F₁ E} (l : MuLay) → muLay F₁ ≡ l → Dec (CellIn {Γ} (lIn {F = F₁} {E}))
  inD lay-cell q = yes (cell-in q)
  inD lay-null q = no (λ { (cell-in p) → null≢cell (trans (sym q) p) })

cellIn? : ∀ {Γ E A B} (g : Tm Γ E A B) → Dec (CellIn g)
cellIn? (lIn {F = F₁}) = inD (muLay F₁) refl
cellIn? lid = no λ ()
cellIn? (_ ∘l _) = no λ ()
cellIn? (_ ⊗l _) = no λ ()
cellIn? ρl = no λ ()
cellIn? ρl⁻ = no λ ()
cellIn? lul = no λ ()
cellIn? lul⁻ = no λ ()
cellIn? lassoc = no λ ()
cellIn? lassoc⁻ = no λ ()
cellIn? lswap = no λ ()
cellIn? dup = no λ ()
cellIn? drop = no λ ()
cellIn? linl = no λ ()
cellIn? linr = no λ ()
cellIn? (lcase _ _) = no λ ()
cellIn? lzero = no λ ()
cellIn? ldist = no λ ()
cellIn? lOutμ = no λ ()
cellIn? (lcata _ _ _) = no λ ()
cellIn? (lclo _ _) = no λ ()
cellIn? (lapp _) = no λ ()
cellIn? (lend _) = no λ ()
cellIn? (blift _) = no λ ()
cellIn? (bfst _) = no λ ()
cellIn? (bsnd _) = no λ ()
cellIn? (bcaseE _ _) = no λ ()
cellIn? (bout _) = no λ ()
cellIn? bcopy = no λ ()
cellIn? (bapp _) = no λ ()
cellIn? (llam _ _) = no λ ()
cellIn? (llamω _ _) = no λ ()
cellIn? lev = no λ ()
cellIn? bev = no λ ()
cellIn? (llamωᶜ _ _) = no λ ()
cellIn? levω = no λ ()
cellIn? lunf = no λ ()
cellIn? lout = no λ ()
cellIn? (lconst _) = no λ ()
cellIn? (lop _) = no λ ()
cellIn? (liter _ _) = no λ ()

module SI {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vmuC; vv-len; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (Below; gets-len; set-hit; gets-sets-below; freshV-below; gets-sets-fresh)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (stN-run; alloc-step; allocM)
  open Once.LinCore.VFrame.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VFrame.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; allE-map; allS-map)
  open Once.LinCore.VFrameKR.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; allR-map)
  open Once.LinCore.VOff.O fmt ans bw {FS} ds f ldConst fr wordOf using (all-held; module Wi)
  open Once.LinCore.VGrow.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VGrow.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VFresh.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  nextOf : VState → ℕ
  nextOf σ = AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))

  -- ★ the step: the counter's block allocated and filled, the placement grown at the fresh id
  step-in-cell : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {v : MV (LF∙ F₁ (μt F₁))} {n σ h}
               → muLay F₁ ≡ lay-cell → (V : VRelated (prim ds′ (lIn {F = F₁}) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
               → InvH (es ∥ (v ∷ˢ os)) r n h → FrameOK σ
               → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                   × Σ (VRelated k r (es ∥ mmu (szμ F₁ , n) v ∷ˢ os) (suc n) σ′)
                       (λ W → VRelated.v-θ W ≡ ext (VRelated.v-θ V) (szμ F₁ , n) (nextOf σ))
                   × Fresh (VRelated.v-θ V) (nextOf σ) h
                   × logOf σ′ ≡ logOf σ × FrameOK σ′
  step-in-cell {F₁ = F₁} {k = k} {r} {es} {os} {v} {n} {σ} {h} lc
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } inv fok =
    suc (length na) , σ′ , EQ , (rel′ , refl) , FH , proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2))))) , FO
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      K   = cellW lay-cell NW
      j   = (szμ F₁ , n)
      Nx  = nextAt F L lc
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      H   = LocState.heapMem (Mem.loc m)
      al  = Mem.alloc m
      nx  = AllocState.next-heap-ref al
      θ′  = ext θ j nx
      ptr = cellPtr (0 , nx)
      wsa = proj₁ pv
      ga  = proj₁ (proj₂ pv)
      pw  = proj₂ (proj₂ pv)
      m₁  = allocM m K
      al₁ = Mem.alloc m₁
      e₁  = set e c ptr
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (valloc c K ∷ stN c 0 na) cK) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (Next.at Nx))
      A1  = alloc-step (VState.frame σ) (VState.blocks σ) (seqI (stN c 0 na) cK) (VState.stack σ) c K e m ru
      lna : length na ≡ NW
      lna = trans (sym (gets-len e na ga)) (vv-len pw)
      R2  = stN-run (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c (0 , nx) 0 na wsa e₁ m₁
                    (set-hit e c ptr)
                    (trans (gets-sets-below e c (c ∷ []) (ptr ∷ []) na bv (Data.Nat.Properties.≤-refl ∷ [])) ga)
                    (proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl)
                    (subst (length na ≤_) (sym (size-self K nx (AllocState.block-size al)))
                           (subst (_≤ K) (sym lna) (Data.Nat.Properties.m≤n⊔m 1 NW)))
                    ru
      m₂  = proj₁ R2
      ALL : Mem.alloc m₂ ≡ al₁
      ALL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
      H₂  = LocState.heapMem (Mem.loc m₂)
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ m₂ (VState.stack σ)
      EQ : stepsS P (suc (length na)) σ ≡ σ′
      EQ = trans (cong (stepsS P (suc (length na))) eqσ) (trans (cong (stepsS P (length na)) A1) (proj₁ (proj₂ R2)))
      -- the allocator grown; the heap written at the new block only
      gr : Grow al al₁
      gr = record { g-next = Data.Nat.Properties.n≤1+n nx
                  ; g-size = λ x lt → size-miss K nx (AllocState.block-size al) x (Data.Nat.Properties.<⇒≢ lt)
                  ; g-free = λ x _ → refl }
      fm : Frm H H₂ al₁ (Mem.alloc m₂) (nx ∷ [])
      fm = record
        { h-miss = λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R2))) hl (inj₁ (Data.List.Relation.Unary.All.head q))
        ; a-size = λ x → cong (λ a → AllocState.block-size a x) ALL
        ; a-next = cong AllocState.next-heap-ref ALL
        ; a-free = λ x _ → cong (λ a → AllocState.freed a x) ALL }
      -- every value held, below the counter, off the fresh id
      HD  = all-held es (v ∷ˢ os) r inv
      FH : Fresh θ nx h
      FH  = fresh-held {nm = en ∥ₙ (na ∷ ns₀)} (pe , (pv , po)) kr inv
      hj : h j ≡ 0
      hj  = InvH.i-above inv j Data.Nat.Properties.≤-refl
      nj : ∀ i → 1 ≤ h i → ¬ i ≡ j
      nj i p q = Data.Nat.Properties.<⇒≢ (subst (1 ≤_) (cong h q) p) (sym hj)
      ag : ∀ i → 1 ≤ h i → θ′ i ≡ θ i
      ag i p = ext-no θ j nx i (nj i p)
      AGw : ∀ {A} (w : MV A) → Wi.WithinV h w → Agree θ θ′ w
      AGw w wi i p = ag i (wi i p)
      OFw : ∀ {A} (w : MV A) → Wi.WithinV h w → Off θ′ w (nx ∷ [])
      OFw w wi i p pos =
        (λ q → Data.Nat.Properties.<-irrefl (trans (sym (ag i (wi i p))) q) (FH i (wi i p) (subst (1 ≤_) (ag i (wi i p)) pos))) ∷ []
      HE  = proj₁ HD
      Wv  = proj₁ (proj₁ (proj₂ HD))
      HS  = proj₂ (proj₁ (proj₂ HD))
      HR  = proj₂ (proj₂ HD)
      ge  : All (c ≤_) (c ∷ [])
      ge  = Data.Nat.Properties.≤-refl ∷ []
      up  : c ≤ suc c
      up  = Data.Nat.Properties.n≤1+n c
      θ′j = ext-yes θ j nx
      -- the new node: its layer's words in the new block, live
      pv₂ : VV (θ′ , H₂ , Mem.alloc m₂) v wsa
      pv₂ = vv-frame fm (OFw v Wv) (vv-grow gr (AGw v Wv) pw)
      at₂ : At H₂ (place θ′ j) 0 wsa
      at₂ = subst (λ y → At H₂ (0 , y) 0 wsa) (sym θ′j) (proj₁ (proj₂ (proj₂ R2)))
      lb₁ : LiveB al₁ nx K
      lb₁ = proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl , size-self K nx (AllocState.block-size al)
          , Data.Nat.Properties.n<1+n nx , proj₁ (proj₁ fok)
      lb₂ : LiveB (Mem.alloc m₂) (θ′ j) K
      lb₂ = subst (λ y → LiveB (Mem.alloc m₂) y K) (sym θ′j) (subst (λ a → LiveB a nx K) (sym ALL) lb₁)
      top : ValN (θ′ , H₂ , Mem.alloc m₂) e₁ (c ∷ []) (mmu j v)
      top = cellPtr (place θ′ j) ∷ []
          , subst (λ y → gets e₁ (c ∷ []) ≡ just (cellPtr (0 , y) ∷ [])) (sym θ′j) (gets-sets-fresh e 1 c (ptr ∷ []) refl)
          , vmuC lc pv₂ at₂ lb₂
      cfgR : CfgN (θ′ , H₂ , Mem.alloc m₂) e₁ (VLow.nm L′) (es ∥ mmu j v ∷ˢ os)
      cfgR = envN-sets c (c ∷ []) (ptr ∷ []) en es be ge
               (envN-frame fm en es (allE-map OFw es HE) (envN-grow gr en es (allE-map AGw es HE) pe))
           , ( top
             , stkN-sets c (c ∷ []) (ptr ∷ []) ns₀ os bo ge
                 (stkN-frame fm ns₀ os (allS-map OFw os HS) (stkN-grow gr ns₀ os (allS-map AGw os HS) po)))
      rel′ : VRelated k r (es ∥ mmu j v ∷ˢ os) (suc n) σ′
      rel′ = record
        { v-θ    = θ′
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR , belowA-up en be up , (freshV-below 1 c , belowA-up ns₀ bo up)
        ; v-kr   = kr-frame fm (allR-map OFw r HR) (kr-grow gr (allR-map AGw r HR) kr)
        ; v-run  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R2)))) }
      FO : FrameOK σ′
      FO = subst (λ a → Ctr a × AllocState.frame-slots a ≡ VState.frame σ × SavedOK (AllocState.saved-frames a) (VState.stack σ)) (sym ALL)
             ( (s≤s z≤n , λ x le → proj₂ (proj₁ fok) x (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le))
             , proj₁ (proj₂ fok) , proj₂ (proj₂ fok))

  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)

  -- a prim's landing holds for a run with the same shown events
  relog : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
            {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t t′ σ k₀}
            {R : Run ds′ g mone v n (gives w n′) t} {R′ : Run ds′ g mone v n (gives w n′) t′}
        → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → ios t′ ≡ ios t
        → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R′) σ k₀
  relog {σ = σ} (land N k′ path nio b cred lg bd) e =
    land N k′ path nio b cred (trans lg (cong (λ z → logOf σ ++ Data.List.map ioEvent z) (sym e))) bd

  -- ★ step₀'s case: a node built in a tagged cell
  land-in-cell : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {v : MV (LF∙ F₁ (μt F₁))} {w n n′ t σ h k₀}
               → muLay F₁ ≡ lay-cell → (R : Run ds′ (lIn {F = F₁}) mone v n (gives w n′) t)
               → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ (lIn {F = F₁}) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
               → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-in-cell {k = k} {r} {es} {os} {σ = σ} {k₀ = k₀} lc R@(r-leaf lf-In) inv (base V (_ , hfk) inj hfr fok) =
    case step-in-cell lc V (InvI.i-h inv) fok of λ where
      (N , σ′ , Eq , (W , θW) , FH , LOG , FO) → case moved Eq W of λ where
        (W′ , θW′) →
          land N k₀ done refl
            (base W′ hfk
               (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (trans θW′ θW))
                  (inj-less (ext-inj _ _ (inj (InvI.i-h inv)) FH)
                     (λ i → Data.Nat.Properties.≤-reflexive
                              (invH-unique inv′ (proj₂ (inv-stepH (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (InvI.i-h inv))) i))))
               hfr (subst FrameOK (sym Eq) FO))
            refl (trans (cong logOf Eq) (trans LOG (sym (Data.List.Properties.++-identityʳ _)))) (Data.Nat.Properties.m≤n+m k₀ _)
  land-in-cell lc (r-tmp R wv _) inv b = relog (land-in-cell lc R inv b) (ios-weave wv)
  land-in-cell lc (r-move ()) inv b

  -- ★ step₀'s case at a prim the cell step answers
  land-in : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀}
          → CellIn g → (R : Run ds′ g mone v n (gives w n′) t)
          → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
          → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-in (cell-in q) R inv b = land-in-cell q R inv b
