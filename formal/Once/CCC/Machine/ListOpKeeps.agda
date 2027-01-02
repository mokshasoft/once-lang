-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.ListOpKeeps — plan 0.159 P1: WHAT A FREE-LIST INSTRUCTION LEAVES ALONE. A loop that holds its
-- free list's head (`SMCore.ListOp`) takes it, gives it back, or takes the next fresh block: of the state only the
-- registers change, of the allocator only the next block's number and the blocks' sizes. Stated once, over any reading
-- of the state (of the allocator) that those do not touch.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.ListOpKeeps {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
open AbstractExec {FS} using (exec-abstract; reg-guard; reg-rd; linkVal; linkRec; nextVal; nextAt; nextRec)
open MemOps {FS} using (writeLoc; writeLocToHeap; readLoc)
open ExecFinal {FS} using (exec-store-in-block; exec-store-at-resolved; heap-gate; in-block?; live-size; rec-gate; rec-at)
open import Once.Memory.HeapAddress using (HeapLocation; offsetHL)
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack)

-- ★ D814: `l-link` writes one heap cell, or faults (`AbstractExec.linkRec`): a reading kept by a heap write and by a
-- fault is kept by it
module Link {X : Set} (F : LocState FS → X) (fw : ∀ s hl v → F (writeLocToHeap s hl v) ≡ F s)
            (ff : ∀ s → F (record s { halted = true ; faulted = true }) ≡ F s) where
  wl : ∀ s hl v → F (writeLoc s (AtDynamic hl) v) ≡ F s
  wl s hl (SV-Ptr (AtStack f k)) = fw s hl _
  wl s hl (SV-Ptr (AtDynamic x)) = fw s hl _
  wl s hl (SV-Tag t)             = fw s hl _
  wl s hl (SV-Lit p v)           = fw s hl _
  wl s hl (SV-Code c)            = fw s hl _

  inb : ∀ b hl v s → F (exec-store-in-block b (AtDynamic hl) v s) ≡ F s
  inb true  hl v s = wl s hl v
  inb false hl v s = ff s

  st : ∀ bs k x v s → F (exec-store-at-resolved bs k (heap-gate x) v s) ≡ F s
  st bs k (just (AtDynamic hl)) v s = inb (in-block? bs (AtDynamic (offsetHL hl k))) (offsetHL hl k) v s
  st bs k (just (AtStack _ _))  v s = ff s
  st bs k nothing               v s = ff s

  rg : ∀ b s x → F x ≡ F s → F (reg-guard b s x) ≡ F s
  rg true  s x e = e
  rg false s x e = ff s

  lv : ∀ r m s bs → F (linkVal r m s bs) ≡ F s
  lv r (just v) s bs = rg (reg-rd s r) s _ (st bs free-link (sv-as-loc (readReg (LocState.regs s) r)) v s)
  lv r nothing  s bs = ff s

  lr : ∀ r h g s bs → F (linkRec r h g s bs) ≡ F s
  lr r h (just loc) s bs = lv r (readLoc s loc) s bs
  lr r h nothing    s bs = ff s

  link-keeps : ∀ r h s al → F (proj₁ (exec-abstract (instr-list (l-link r h)) s al)) ≡ F s
  link-keeps r h s al = lr r h (rec-gate al h) s (live-size al)

  -- (`l-next`, the same: one heap cell written, the record's, or a fault)
  nv : ∀ n h m s → F (nextVal (rec-at n h) m s) ≡ F s
  nv zero    h (just v) s = ff s
  nv (suc n) h (just v) s = wl s _ v
  nv zero    h nothing  s = ff s
  nv (suc n) h nothing  s = ff s

  na : ∀ n h x s → F (nextAt (rec-at n h) x s) ≡ F s
  na n h (just loc) s = nv n h (readLoc s (offsetLoc loc free-link)) s
  na n h nothing    s = ff s

  next-keeps : ∀ r h s al → F (proj₁ (exec-abstract (instr-list (l-next r h)) s al)) ≡ F s
  next-keeps r h s al =
    rg (reg-rd s r) s _ (na (AllocState.next-heap-ref al) h (heap-gate (sv-as-loc (readReg (LocState.regs s) r))) s)

-- a reading of the state that does not read the registers
-- (D814: and, for `l-link`, by a heap write and a fault)
list-keeps : ∀ {X : Set} (F : LocState FS → X) → (∀ s r → F (record s { regs = r }) ≡ F s)
           → (∀ s hl v → F (writeLocToHeap s hl v) ≡ F s) → (∀ s → F (record s { halted = true ; faulted = true }) ≡ F s)
           → ∀ k s al → F (proj₁ (exec-abstract (instr-list k) s al)) ≡ F s
list-keeps F fr fw ff (l-link r h) s al = Link.link-keeps F fw ff r h s al
list-keeps F fr fw ff (l-next r h) s al = Link.next-keeps F fw ff r h s al
list-keeps F fr fw ff (l-take d n)  s al = fr s _
list-keeps F fr fw ff (l-give r n)  s al = refl
list-keeps F fr fw ff (l-bump r n)  s al = fr s _
list-keeps F fr fw ff (l-bumpt r n) s al = fr s _
list-keeps F fr fw ff l-fits        s al = refl
list-keeps F fr fw ff (l-room n)    s al = refl

-- ★ D814: …or, for a reading a fault changes: `l-link` faults (its flag `G`, `halted` or `faulted`: a fault sets both), or keeps it
module LinkOr (G : LocState FS → Bool) (gf : ∀ s → G (record s { halted = true ; faulted = true }) ≡ true)
              {X : Set} (F : LocState FS → X) (fw : ∀ s hl v → F (writeLocToHeap s hl v) ≡ F s) where
  private
    H : LocState FS → LocState FS → Set
    H s x = (G x ≡ true) ⊎ (F x ≡ F s)

    wl : ∀ s hl v → H s (writeLoc s (AtDynamic hl) v)
    wl s hl (SV-Ptr (AtStack f k)) = inj₂ (fw s hl _)
    wl s hl (SV-Ptr (AtDynamic x)) = inj₂ (fw s hl _)
    wl s hl (SV-Tag t)             = inj₂ (fw s hl _)
    wl s hl (SV-Lit p v)           = inj₂ (fw s hl _)
    wl s hl (SV-Code c)            = inj₂ (fw s hl _)

    inb : ∀ b hl v s → H s (exec-store-in-block b (AtDynamic hl) v s)
    inb true  hl v s = wl s hl v
    inb false hl v s = inj₁ (gf s)

    st : ∀ bs k x v s → H s (exec-store-at-resolved bs k (heap-gate x) v s)
    st bs k (just (AtDynamic hl)) v s = inb (in-block? bs (AtDynamic (offsetHL hl k))) (offsetHL hl k) v s
    st bs k (just (AtStack _ _))  v s = inj₁ (gf s)
    st bs k nothing               v s = inj₁ (gf s)

    rg : ∀ b s x → H s x → H s (reg-guard b s x)
    rg true  s x e = e
    rg false s x e = inj₁ (gf s)

    lv : ∀ r m s bs → H s (linkVal r m s bs)
    lv r (just v) s bs = rg (reg-rd s r) s _ (st bs free-link (sv-as-loc (readReg (LocState.regs s) r)) v s)
    lv r nothing  s bs = inj₁ (gf s)

    lr : ∀ r h g s bs → H s (linkRec r h g s bs)
    lr r h (just loc) s bs = lv r (readLoc s loc) s bs
    lr r h nothing    s bs = inj₁ (gf s)

  link-or : ∀ r h s al → H s (proj₁ (exec-abstract (instr-list (l-link r h)) s al))
  link-or r h s al = lr r h (rec-gate al h) s (live-size al)

  private
    nv : ∀ n h m s → H s (nextVal (rec-at n h) m s)
    nv zero    h (just v) s = inj₁ (gf s)
    nv (suc n) h (just v) s = wl s _ v
    nv zero    h nothing  s = inj₁ (gf s)
    nv (suc n) h nothing  s = inj₁ (gf s)

    na : ∀ n h x s → H s (nextAt (rec-at n h) x s)
    na n h (just loc) s = nv n h (readLoc s (offsetLoc loc free-link)) s
    na n h nothing    s = inj₁ (gf s)

  next-or : ∀ r h s al → H s (proj₁ (exec-abstract (instr-list (l-next r h)) s al))
  next-or r h s al =
    rg (reg-rd s r) s _ (na (AllocState.next-heap-ref al) h (heap-gate (sv-as-loc (readReg (LocState.regs s) r))) s)

-- a reading of the allocator that reads neither the next block's number nor the blocks' sizes
list-keepsᵃ : ∀ {X : Set} (G : AllocState {FS} → X)
            → (∀ a n b → G (record a { next-heap-ref = n ; block-size = b }) ≡ G a)
            → ∀ k s al → G (proj₂ (exec-abstract (instr-list k) s al)) ≡ G al
list-keepsᵃ G gr (l-take d n)  s al = refl
list-keepsᵃ G gr (l-give r n)  s al = refl
list-keepsᵃ G gr (l-bump r n)  s al = gr al _ _
list-keepsᵃ G gr (l-bumpt r n) s al = gr al _ _
list-keepsᵃ G gr l-fits        s al = refl
list-keepsᵃ G gr (l-room n)    s al = refl
list-keepsᵃ G gr (l-link r h)  s al = refl
list-keepsᵃ G gr (l-next r h)  s al = refl

-- nor does one read the slot frontier: run from another, it gives the same state, and the allocator with that frontier
list-slot : ∀ k s (al : AllocState {FS}) n
          → exec-abstract (instr-list k) s (record al { next-slot = n })
            ≡ (proj₁ (exec-abstract (instr-list k) s al) , record (proj₂ (exec-abstract (instr-list k) s al)) { next-slot = n })
list-slot (l-take d m)  s al n = refl
list-slot (l-give r m)  s al n = refl
list-slot (l-bump r m)  s al n = refl
list-slot (l-bumpt r m) s al n = refl
list-slot l-fits        s al n = refl
list-slot (l-room m)    s al n = refl
list-slot (l-link r h)  s al n = refl
list-slot (l-next r h)  s al n = refl
