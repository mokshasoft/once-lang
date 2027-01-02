-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.RegsKept — plan 0.159 C12.4: ★ CODE THAT WRITES BELOW A BOUND LEAVES THE REGISTERS ABOVE IT.
--
-- A name live across a call sits in a register above all the callee writes (`Compile.High`). What an instruction writes is
-- read off the instruction alone (`Below h`), so a run of such instructions leaves every register from `h` up, its word and
-- its bit (`runS-above`), whatever the state: the registers' counterpart of `Emit.Frames`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.LinCore.VCode.Emit.RegsKept {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _≡ᵇ_; _≤ᵇ_; _<ᵇ_; _⊓_)
import Data.Nat.Properties as NP
import Once.CCC.Codegen.AllocExpandFree
import Once.LinCore.VCode.Compile.Bounds
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; T)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Name using (CanonicalName)
import Once.CCC.Machine.ListOpKeeps
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open AbstractExec {FS} using (exec-abstract; reg-guard; load-ok?; store-ok?; load-src; store-place; chain-keeps)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; exec-load-via-resolved; exec-addr-at-resolved; exec-addr-in-block)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-ok)
open FlatState using (floc; falloc)
open LocState using (regs)

-- ★ the registers from `h` up: word and bit the same
Above : ℕ → Registers FS → Registers FS → Set
Above h r r′ = ∀ c → h ≤ c → (Registers.gp r′ c ≡ Registers.gp r c) × (Registers.gp-ok r′ c ≡ Registers.gp-ok r c)

above-refl : ∀ h r → Above h r r
above-refl h r c le = refl , refl

above-trans : ∀ {h} r₀ r₁ r₂ → Above h r₀ r₁ → Above h r₁ r₂ → Above h r₀ r₂
above-trans r₀ r₁ r₂ p q c le = trans (proj₁ (q c le)) (proj₁ (p c le)) , trans (proj₂ (q c le)) (proj₂ (p c le))

-- a higher bound leaves fewer
above-up : ∀ {h h′ r r′} → h ≤ h′ → Above h r r′ → Above h′ r r′
above-up le p c q = p c (NP.≤-trans le q)

-- a register below the bound, or one of the two roles
RBelow : ℕ → AbstractReg → Set
RBelow h Input1 = ⊤
RBelow h Output = ⊤
RBelow h (Gp i) = i < h

-- ★ the instruction writes below the bound
Below : ℕ → AbstractInstr → Set
Below h (instr-load _ r)             = RBelow h r
Below h (instr-sigop _)              = FrameSemantics.fs-sclob FS ≤ h
Below h (instr-alloc-heap r _)       = RBelow h r
Below h (instr-reg-op (r-bit d))     = RBelow h d
Below h (instr-reg-op (r-sigop _ _ d)) = RBelow h d
Below h (instr-list (l-take d _))    = RBelow h d
Below h (instr-list (l-bump d _))    = RBelow h d
Below h (instr-list (l-bumpt d _))   = RBelow h d
-- (plan 0.159 arm 2) a pop writes its register
Below h (instr-ctrl (c-pop d))       = RBelow h d
{-# CATCHALL #-}
Below h _                            = ⊤

private
  upd-off : ∀ {A : Set} i (v : A) f c → i < c → gp-upd i v f c ≡ f c
  upd-off i v f c lt = go (c ≡ᵇ i) refl
    where
      go : ∀ b → (c ≡ᵇ i) ≡ b → (if b then v else f c) ≡ f c
      go true  e = ⊥-elim (NP.<-irrefl (sym (NP.≡ᵇ⇒≡ c i (subst T (sym e) tt))) lt)
      go false e = refl

above-write : ∀ {h} r d v → RBelow h d → Above h r (writeReg r d v)
above-write r Input1 v b c le = refl , refl
above-write r Output v b c le = refl , refl
above-write r (Gp i) v b c le = upd-off i v (Registers.gp r) c (NP.<-≤-trans b le) , upd-off i true (Registers.gp-ok r) c (NP.<-≤-trans b le)

above-move : ∀ {h} r a d → RBelow h d → Above h r (mv-reg r a d)
above-move r Input1 Output b c le = refl , refl
above-move r Output Input1 b c le = refl , refl
above-move r Input1 Input1 b = above-write r Input1 (Registers.input1 r) b
above-move r Input1 (Gp i) b = above-write r (Gp i) _ b
above-move r Output Output b = above-write r Output (Registers.output r) b
above-move r Output (Gp i) b = above-write r (Gp i) _ b
above-move r (Gp j) d      b = above-write r d _ b

above-unset : ∀ {h} r d → RBelow h d → Above h r (drop-bit r d)
above-unset r Input1 b c le = refl , refl
above-unset r Output b c le = refl , refl
above-unset r (Gp i) b c le = refl , upd-off i false (Registers.gp-ok r) c (NP.<-≤-trans b le)

private
  above-drop : ∀ {h} d r → Above h r (dropScratch d r)
  above-drop Input1 r c le = refl , refl
  above-drop Output r c le = refl , refl
  above-drop (Gp i) r c le = refl , refl

  -- an allocation: the scratch registers dropped, the block's address written
  above-fresh : ∀ {h} r d v → RBelow h d → Above h r (writeReg (dropScratch d r) d v)
  above-fresh r d v b = above-trans r (dropScratch d r) (writeReg (dropScratch d r) d v) (above-drop d r) (above-write (dropScratch d r) d v b)

  -- a load writes its register, or nothing
  RW : ℕ → LocState FS → LocState FS → Set
  RW h s x = Above h (regs s) (regs x)

  with-value : ∀ {h} r mv s → RBelow h r → RW h s (exec-load-with-value r mv s)
  with-value r (just v) s b = above-write (regs s) r v b
  with-value r nothing  s b = above-refl _ (regs s)

  at-resolved : ∀ {h} k r ml s → RBelow h r → RW h s (exec-load-at-resolved k r ml s)
  at-resolved k r (just loc) s b = with-value r (MemOps.readLoc {FS} s (offsetLoc loc k)) s b
  at-resolved k r nothing    s b = above-refl _ (regs s)

  rec-value : ∀ {h} r mv d s → RBelow h r → RW h s (ExecFinal.rec-load-value {FS} r mv d s)
  rec-value r (just v) d     s b = above-write (regs s) r v b
  rec-value r nothing  true  s b = above-unset (regs s) r b
  rec-value r nothing  false s b = above-refl _ (regs s)

  rec-loaded : ∀ {h} r k ml s → RBelow h r → RW h s (ExecFinal.rec-load {FS} r k ml s)
  rec-loaded r k (just loc) s b = rec-value r (MemOps.readLoc {FS} s loc) (LocState.rdead s k) s b
  rec-loaded r k nothing    s b = above-refl _ (regs s)

  addr-block : ∀ {h} r c loc s → RBelow h r → RW h s (exec-addr-in-block r c loc s)
  addr-block r true  loc s b = above-write (regs s) r _ b
  addr-block r false loc s b = above-refl _ (regs s)

  addr-resolved : ∀ {h} r bs k ml s → RBelow h r → RW h s (exec-addr-at-resolved r bs k ml s)
  addr-resolved r bs k (just loc) s b = addr-block r (ExecFinal.in-block? {FS} bs (offsetLoc loc k)) (offsetLoc loc k) s b
  addr-resolved r bs k nothing    s b = above-refl _ (regs s)

  load-above : ∀ {h} src r s al → RBelow h r → RW h s (load-src src r s al)
  load-above (s-reg r′)           r s al b = above-move (regs s) r′ r b
  load-above (s-word (p-slot k))  r s al b = with-value r (MemOps.readLoc {FS} s (AtStack (AllocState.current-frame al) k)) s b
  load-above (s-word (p-at r′ k)) r s al b = at-resolved k r (ExecFinal.frame-gate {FS} al k (sv-as-loc (readReg (regs s) r′))) s b
  load-above (s-word (p-rec k))   r s al b = rec-loaded r k (ExecFinal.rec-at {FS} (AllocState.next-heap-ref al) k) s b
  load-above (s-addr-slot k)      r s al b = above-write (regs s) r _ b
  load-above (s-addr-at r′ k)     r s al b = addr-resolved r (AllocState.block-size al) k (ExecFinal.heap-gate {FS} (sv-as-loc (readReg (regs s) r′))) s b
  load-above (s-tag n)            r s al b = above-write (regs s) r _ b
  load-above (s-const p v)        r s al b = above-write (regs s) r _ b
  load-above (s-code ℓ)           r s al b = above-write (regs s) r _ b

  by-eq : ∀ {h} {r r′ : Registers FS} → r′ ≡ r → Above h r r′
  by-eq {h} {r} refl = above-refl h r

  guard-above : ∀ {h} t s x → RW h s x → RW h s (reg-guard t s x)
  guard-above true  s x p = p
  guard-above false s x p = above-refl _ (regs s)

  -- a store writes no register
  SameR : LocState FS → LocState FS → Set
  SameR s x = regs x ≡ regs s

  write-regs : ∀ s loc v → SameR s (MemOps.writeLoc {FS} s loc v)
  write-regs s (AtStack f k)  v                  = refl
  write-regs s (AtDynamic hl) v = Once.CCC.Codegen.AllocExpandFree.dyn-regs {FS} s hl v

  store-regs : ∀ r p s al → SameR s (store-place r p s al)
  store-regs r (p-slot k)  s al = write-regs s (AtStack (AllocState.current-frame al) k) (readReg (regs s) r)
  store-regs r (p-at r′ k) s al = at (ExecFinal.frame-gate {FS} al k (sv-as-loc (readReg (regs s) r′)))
    where
      blk : ∀ t loc v → SameR s (ExecFinal.exec-store-in-block {FS} t loc v s)
      blk true  loc v = write-regs s loc v
      blk false loc v = refl
      at : ∀ ml → SameR s (ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} al) k ml (readReg (regs s) r) s)
      at (just loc) = blk (ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} al) (offsetLoc loc k)) (offsetLoc loc k) (readReg (regs s) r)
      at nothing    = refl
  store-regs r (p-rec k)   s al = at (ExecFinal.rec-at {FS} (AllocState.next-heap-ref al) k) (reg-ok (regs s) r)
    where
      at : ∀ ml t → SameR s (ExecFinal.rec-store {FS} k ml t (readReg (regs s) r) s)
      at (just loc)            true  = write-regs s loc (readReg (regs s) r)
      at nothing               true  = refl
      at (just (AtDynamic hl)) false = refl
      at (just (AtStack _ _))  false = refl
      at nothing               false = refl

  sclob-above : ∀ {h} (r : Registers FS) c → FrameSemantics.fs-sclob FS ≤ h → h ≤ c
              → sclob-ok {FS} (Registers.gp-ok r) c ≡ Registers.gp-ok r c
  sclob-above r c b le = cong (_∧ Registers.gp-ok r c) (tb (NP.≤⇒≤ᵇ (NP.≤-trans b le)))
    where
      tb : ∀ {t} → T t → t ≡ true
      tb {true} _ = refl

-- ★ an instruction writing below the bound
exec-above : ∀ {h} i s al → Below h i → Above h (regs s) (regs (proj₁ (exec-abstract i s al)))
exec-above (instr-load src r)     s al b = guard-above (load-ok? src r s) s (load-src src r s al) (load-above src r s al b)
exec-above (instr-store r p)      s al b = guard-above (store-ok? r p s) s (store-place r p s al) (by-eq (store-regs r p s al))
exec-above instr-call-closure     s al b = above-refl _ (regs s)
exec-above (instr-sigop si)       s al b c le = refl , sclob-above (regs s) c b le
exec-above instr-save-closure-reg s al b = above-refl _ (regs s)
exec-above (instr-alloc-heap r n) s al b = above-fresh (regs s) r _ b
exec-above (instr-reg-op out-nz)  s al b c le = refl , refl
exec-above (instr-reg-op out-z)   s al b c le = refl , refl
exec-above (instr-reg-op (r-dead d)) s al b = above-drop d (regs s)
exec-above (instr-reg-op (r-bit d))  s al b = above-write (regs s) d _ b
exec-above (instr-reg-op (r-sigop si as d)) s al b = above-write (rkill _ (regs s)) d _ b
exec-above (instr-ctrl c)         s al b = above-refl _ (regs s)
exec-above (instr-free-heap n)    s al b = above-refl _ (regs s)
exec-above (instr-free-chain n cf cl)   s al b =
  by-eq (chain-keeps regs (λ _ _ → refl) (λ _ → refl) n (suc (AllocState.next-heap-ref al)) (readReg (regs s) cf) (readReg (regs s) cl) s al)
exec-above (instr-room k)         s al b = above-refl _ (regs s)
exec-above (instr-list (l-take d n))  s al b = above-write (regs s) d _ b
exec-above (instr-list (l-give r n))  s al b = above-refl _ (regs s)
exec-above (instr-list (l-bump r n))  s al b = above-fresh (regs s) r _ b
exec-above (instr-list (l-bumpt r n)) s al b = above-fresh (regs s) r _ b
exec-above (instr-list l-fits)        s al b = above-refl _ (regs s)
exec-above (instr-list (l-room n))    s al b = above-refl _ (regs s)
exec-above (instr-list (l-link r h))  s al b = by-eq (Once.CCC.Machine.ListOpKeeps.Link.link-keeps {FS} regs (λ _ _ _ → refl) (λ _ → refl) r h s al)
exec-above (instr-list (l-next r h))  s al b = by-eq (Once.CCC.Machine.ListOpKeeps.Link.next-keeps {FS} regs (λ _ _ _ → refl) (λ _ → refl) r h s al)

-- … a flat straight step, on its fault as well
step-above : ∀ {h} i fs → Below h i → Above h (regs (floc fs)) (regs (floc (flat-step-straight i fs)))
step-above {h} i fs b = go (gate-ok i (floc fs) (falloc fs))
  where
    go : ∀ t → Above h (regs (floc fs)) (regs (floc (straight-at t i fs)))
    go true  = exec-above i (floc fs) (falloc fs) b
    go false = above-refl h (regs (floc fs))

-- ★ a run of them
runS-above : ∀ {h} t fs → All (Below h) t → Above h (regs (floc fs)) (regs (floc (runS t fs)))
runS-above     []      fs []       = above-refl _ (regs (floc fs))
runS-above {h} (i ∷ t) fs (b ∷ bs) = go (LocState.halted (floc fs))
  where
    go : ∀ x → Above h (regs (floc fs)) (regs (floc (if x then fs else runS t (flat-step-straight i fs))))
    go true  = above-refl h (regs (floc fs))
    go false = above-trans (regs (floc fs)) (regs (floc (flat-step-straight i fs))) (regs (floc (runS t (flat-step-straight i fs)))) (step-above i fs b) (runS-above t (flat-step-straight i fs) bs)

------------------------------------------------------------------------
-- ★ A FUNCTION'S CODE: what it writes and whom it calls
------------------------------------------------------------------------

-- ★ names have the first `k` registers (the slots past them), so a bound `h` of `k` or more says nothing: the
-- registers from `h` up, kept when it is less. (The program's bounds not found, a closure, main: `k`.)
Kept : ℕ → ℕ → Registers FS → Registers FS → Set
Kept k h r r′ = h < k → Above h r r′

kept-refl : ∀ {k} h r → Kept k h r r
kept-refl h r _ = above-refl h r

kept-trans : ∀ {k h} r₀ r₁ r₂ → Kept k h r₀ r₁ → Kept k h r₁ r₂ → Kept k h r₀ r₂
kept-trans r₀ r₁ r₂ p q lt = above-trans r₀ r₁ r₂ (p lt) (q lt)

-- a bound no larger than another's, where the other says something
Within : ℕ → ℕ → ℕ → Set
Within k h h′ = h′ < k → h ≤ h′

kept-up : ∀ {k h h′} r r′ → Within k h h′ → Kept k h r r′ → Kept k h′ r r′
kept-up r r′ w p lt = above-up {r = r} {r′} (w lt) (p (NP.≤-<-trans (w lt) lt))

-- `H`: the bound of a function called by name (`Compile.High`); a closure's callee may write any of the `k` registers
module Bounded (H : CanonicalName → ℕ) (k : ℕ) where
  -- whom the instruction calls is within the bound
  CallsIn : ℕ → AbstractInstr → Set
  CallsIn h (instr-ctrl (c-call-fn g)) = H g ≤ h
  CallsIn h (instr-ctrl (c-call-top g)) = H g ≤ h
  CallsIn h instr-call-closure         = k ≤ h
  {-# CATCHALL #-}
  CallsIn h _                          = ⊤

  Bl : ℕ → AbstractInstr → Set
  Bl h i = h < k → Below h i × CallsIn h i

  -- (D813) …and at a frame of 0 — a bare function — no slot reached (`SuspendedCallers.FunP.Bl`)
  Fl : ℕ → ℕ → AbstractInstr → Set
  Fl h FR i = Bl h i × (FR ≡ 0 → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true)

  bl-below : ∀ {h} t → h < k → All (Bl h) t → All (Below h) t
  bl-below []      lt []       = []
  bl-below (i ∷ t) lt (b ∷ bs) = proj₁ (b lt) ∷ bl-below t lt bs

  fl-bl : ∀ {h FR} t → All (Fl h FR) t → All (Bl h) t
  fl-bl []      []       = []
  fl-bl (i ∷ t) (b ∷ bs) = proj₁ b ∷ fl-bl t bs

  -- …from the bound and, at a frame of 0, code that reaches no frame
  fl-zip : ∀ {h FR} t → All (Bl h) t → (FR ≡ 0 → All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) t) → All (Fl h FR) t
  fl-zip []      []       z = []
  fl-zip (i ∷ t) (b ∷ bs) z = (b , λ e → Data.List.Relation.Unary.All.head (z e)) ∷ fl-zip t bs (λ e → Data.List.Relation.Unary.All.tail (z e))

  -- ★ the function's code keeps the registers from its bound up
  kept-run : ∀ {h FR} t fs → All (Fl h FR) t → Kept k h (regs (floc fs)) (regs (floc (runS t fs)))
  kept-run t fs b lt = runS-above t fs (bl-below t lt (fl-bl t b))

-- ★ a colour above what is written (`h ⊓ k ≤ c`, the allocator's check), when a register: one kept
reg-kept : ∀ {k h c} r r′ → h ⊓ k ≤ c → (c <ᵇ k) ≡ true → Kept k h r r′
         → (Registers.gp r′ c ≡ Registers.gp r c) × (Registers.gp-ok r′ c ≡ Registers.gp-ok r c)
reg-kept {k} {h} {c} r r′ le lt K = go (NP.≤-total k h)
  where
    c<k : c < k
    c<k = NP.<ᵇ⇒< c k (subst T (sym lt) tt)
    go : (k ≤ h) ⊎ (h ≤ k) → _
    go (inj₁ a) = ⊥-elim (NP.<⇒≱ c<k (subst (_≤ c) (NP.m≥n⇒m⊓n≡n a) le))
    go (inj₂ b) = let h≤c = subst (_≤ c) (NP.m≤n⇒m⊓n≡m b) le in K (NP.≤-<-trans h≤c c<k) c h≤c
