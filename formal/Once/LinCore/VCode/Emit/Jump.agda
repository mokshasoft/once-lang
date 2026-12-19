{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Jump (was `EmitJump`, T4b):
-- Plan 0.159 R4 (g) (D566): a jump's arguments onto the target's
-- parameters — the parallel move through the buffer.
--
-- `VCode.Compile.Emit.jumpTo` moves only the pairs whose locations differ (`differ`):
-- their arguments' words into the buffer (`toBuf`), then the buffer into
-- their parameters (`fromBuf`); a coalesced pair (argument and parameter at
-- one location) costs nothing. The VCode machine binds every parameter
-- (`sets e (params b) ws`). `JumpStep.par`: the two agree on every name
-- live at the target's head, when the parameters are distinct and each is
-- of another colour than every other name live there (the block head's
-- conflicts, `VCode.Compile.Alloc.blkG`'s `pairs (params b) (LI l)`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (_∧_; Bool; true; false; if_then_else_; _∨_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (does; yes; no)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-inj)

module Once.LinCore.VCode.Emit.Jump (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep; Holds)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module Sets; mem-minus; minus-mem; ≢⇒≡ᵇ; ≡ᵇ⇒≡′; refl-ᵇ; ∨-l; mem-unionˡ; mem-unionʳ; ∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.ParallelMove fmt {FS} using (module PMove)
import Data.List.Properties
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; none; module Walk)
open import Data.Maybe.Properties using (just-injective)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump)
import Data.Maybe
open FlatState using (floc; falloc; fpc)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; module VBlock; jmp)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd; subN)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; mem-union)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++; At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; [];  _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

module JumpStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Rel ldConst using (module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (differ; locN)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; setE; keep-step)
  open Sets {FlatState} {StoredValue FS} rdC col using (Chain; setsE)
  open BufStep ldConst k ro B owner fb col us using (Rd)

  W = StoredValue FS

  ----------------------------------------------------------------------
  -- a coalesced pair: one location, so one colour
  ----------------------------------------------------------------------

  same : ℕ → ℕ → Bool
  same a p = locN a ≡ᵇ locN p

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    loc-is : ∀ n b → (col n <ᵇ k) ≡ b → locN n ≡ (if b then col n else k + slot k B (col n))
    loc-is n b e = cong (λ z → if z then col n else k + slot k B (col n)) e

    -- a register's colour is below `k`, a slot's location past it
    reg-slot : ∀ x y → (x <ᵇ k) ≡ true → x ≡ k + slot k B y → ⊥
    reg-slot x y lt eq =
      Data.Nat.Properties.<⇒≱ (Data.Nat.Properties.<ᵇ⇒< x k (subst Data.Bool.T (sym lt) tt))
        (subst (k Data.Nat.≤_) (sym eq) (Data.Nat.Properties.m≤m+n k (slot k B y)))

  same-col : ∀ a p → same a p ≡ true → col a ≡ col p
  same-col a p q = go (col a <ᵇ k) (col p <ᵇ k) refl refl
    where
      eq : locN a ≡ locN p
      eq = ≡ᵇ⇒≡′ q
      go : ∀ x y → (col a <ᵇ k) ≡ x → (col p <ᵇ k) ≡ y → col a ≡ col p
      go true  true  ea ep = trans (sym (loc-is a true ea)) (trans eq (loc-is p true ep))
      go false false ea ep =
        slot-inj k B ea ep
          (Data.Nat.Properties.+-cancelˡ-≡ k (slot k B (col a)) (slot k B (col p))
            (trans (sym (loc-is a false ea)) (trans eq (loc-is p false ep))))
      go true  false ea ep = ⊥-elim (reg-slot (col a) (col p) ea (trans (sym (loc-is a true ea)) (trans eq (loc-is p false ep))))
      go false true  ea ep = ⊥-elim (reg-slot (col p) (col a) ep (trans (sym (loc-is p true ep)) (trans (sym eq) (loc-is a false ea))))

  ----------------------------------------------------------------------
  -- the moved pairs' words
  ----------------------------------------------------------------------

  dwords : List ℕ → List ℕ → List W → List W
  dwords (a ∷ as) (p ∷ ps) (w ∷ ws) = if same a p then dwords as ps ws else w ∷ dwords as ps ws
  dwords []       ps       ws       = []
  dwords (a ∷ as) []       ws       = []
  dwords (a ∷ as) (p ∷ ps) []       = []

  differ-t : ∀ a as p ps → same a p ≡ true → differ (a ∷ as) (p ∷ ps) ≡ differ as ps
  differ-t a as p ps q = cong (λ b → if b then differ as ps else (a ∷ proj₁ (differ as ps) , p ∷ proj₂ (differ as ps))) q

  differ-f : ∀ a as p ps → same a p ≡ false → differ (a ∷ as) (p ∷ ps) ≡ (a ∷ proj₁ (differ as ps) , p ∷ proj₂ (differ as ps))
  differ-f a as p ps q = cong (λ b → if b then differ as ps else (a ∷ proj₁ (differ as ps) , p ∷ proj₂ (differ as ps))) q

  dwords-t : ∀ a as p ps w ws → same a p ≡ true → dwords (a ∷ as) (p ∷ ps) (w ∷ ws) ≡ dwords as ps ws
  dwords-t a as p ps w ws q = cong (λ b → if b then dwords as ps ws else w ∷ dwords as ps ws) q

  dwords-f : ∀ a as p ps w ws → same a p ≡ false → dwords (a ∷ as) (p ∷ ps) (w ∷ ws) ≡ w ∷ dwords as ps ws
  dwords-f a as p ps w ws q = cong (λ b → if b then dwords as ps ws else w ∷ dwords as ps ws) q

  -- the moved arguments' words read
  rd-differ : ∀ {s} as ps ws → length as ≡ length ps → Rd s as ws → Rd s (proj₁ (differ as ps)) (dwords as ps ws)
  rd-differ []       []       []       la r = tt
  rd-differ []       (_ ∷ _)  _        () r
  rd-differ (_ ∷ _)  []       _        () r
  rd-differ (a ∷ as) (p ∷ ps) []       la ()
  rd-differ {s} (a ∷ as) (p ∷ ps) (w ∷ ws) la (ra , r) = go (same a p) refl
    where
      IH = rd-differ as ps ws (Data.Nat.Properties.suc-injective la) r
      go : ∀ b → same a p ≡ b → Rd s (proj₁ (differ (a ∷ as) (p ∷ ps))) (dwords (a ∷ as) (p ∷ ps) (w ∷ ws))
      go true  q = subst (λ z → Rd s (proj₁ z) (dwords (a ∷ as) (p ∷ ps) (w ∷ ws))) (sym (differ-t a as p ps q))
                     (subst (Rd s (proj₁ (differ as ps))) (sym (dwords-t a as p ps w ws q)) IH)
      go false q = subst (λ z → Rd s (proj₁ z) (dwords (a ∷ as) (p ∷ ps) (w ∷ ws))) (sym (differ-f a as p ps q))
                     (subst (Rd s (a ∷ proj₁ (differ as ps))) (sym (dwords-f a as p ps w ws q)) (ra , IH))

  -- the moves' lengths
  len-differ : ∀ as ps ws → length as ≡ length ps → length ps ≡ length ws
             → (length (proj₁ (differ as ps)) ≡ length (dwords as ps ws)) × (length (proj₂ (differ as ps)) ≡ length (dwords as ps ws))
               × (length (proj₁ (differ as ps)) ≤ length as)
  len-differ []       []       []       la lw = refl , refl , Data.Nat.z≤n
  len-differ []       (_ ∷ _)  _        () lw
  len-differ (_ ∷ _)  []       _        () lw
  len-differ []       []       (_ ∷ _)  la ()
  len-differ (a ∷ as) (p ∷ ps) []       la ()
  len-differ (a ∷ as) (p ∷ ps) (w ∷ ws) la lw = go (same a p) refl
    where
      IH = len-differ as ps ws (Data.Nat.Properties.suc-injective la) (Data.Nat.Properties.suc-injective lw)
      L : ℕ → Set
      L _ = ⊤
      go : ∀ b → same a p ≡ b
         → (length (proj₁ (differ (a ∷ as) (p ∷ ps))) ≡ length (dwords (a ∷ as) (p ∷ ps) (w ∷ ws)))
           × (length (proj₂ (differ (a ∷ as) (p ∷ ps))) ≡ length (dwords (a ∷ as) (p ∷ ps) (w ∷ ws)))
           × (length (proj₁ (differ (a ∷ as) (p ∷ ps))) ≤ suc (length as))
      go true q =
        trans (cong (λ z → length (proj₁ z)) (differ-t a as p ps q)) (trans (proj₁ IH) (cong length (sym (dwords-t a as p ps w ws q))))
        , trans (cong (λ z → length (proj₂ z)) (differ-t a as p ps q)) (trans (proj₁ (proj₂ IH)) (cong length (sym (dwords-t a as p ps w ws q))))
        , subst (λ z → length (proj₁ z) ≤ suc (length as)) (sym (differ-t a as p ps q)) (Data.Nat.Properties.m≤n⇒m≤1+n (proj₂ (proj₂ IH)))
      go false q =
        trans (cong (λ z → length (proj₁ z)) (differ-f a as p ps q)) (trans (cong suc (proj₁ IH)) (cong length (sym (dwords-f a as p ps w ws q))))
        , trans (cong (λ z → length (proj₂ z)) (differ-f a as p ps q)) (trans (cong suc (proj₁ (proj₂ IH))) (cong length (sym (dwords-f a as p ps w ws q))))
        , subst (λ z → length (proj₁ z) ≤ suc (length as)) (sym (differ-f a as p ps q)) (Data.Nat.s≤s (proj₂ (proj₂ IH)))

  ----------------------------------------------------------------------
  -- ★★ THE PARALLEL MOVE
  ----------------------------------------------------------------------

  -- the parameters distinct
  Uniq : List ℕ → Set
  Uniq []       = ⊤
  Uniq (p ∷ ps) = memN p ps ≡ false × Uniq ps

  -- each parameter of another colour than every other name live at the head
  Head : List ℕ → List ℕ → Set
  Head out ps = ∀ p n → memN p ps ≡ true → memN n out ≡ true → p ≢ n → col p ≢ col n

  -- a coalesced pair's parameter, live at the head, holds its argument's word
  CoRd : List ℕ → FlatState → List ℕ → List ℕ → List W → Set
  CoRd out s (a ∷ as) (p ∷ ps) (w ∷ ws) = (same a p ≡ true → memN p out ≡ true → rdC s (col p) ≡ just w) × CoRd out s as ps ws
  CoRd out s []       ps       ws       = ⊤
  CoRd out s (a ∷ as) []       ws       = ⊤
  CoRd out s (a ∷ as) (p ∷ ps) []       = ⊤

  co-init : ∀ out {s} as ps ws → Rd s as ws → CoRd out s as ps ws
  co-init out []       ps       ws       r = tt
  co-init out (a ∷ as) []       ws       r = tt
  co-init out (a ∷ as) (p ∷ ps) []       ()
  co-init out {s} (a ∷ as) (p ∷ ps) (w ∷ ws) (ra , r) =
    (λ q _ → subst (λ c → rdC s c ≡ just w) (same-col a p q) ra) , co-init out {s} as ps ws r

  co-map : ∀ out {s s₁} as ps ws → (∀ p′ → memN p′ ps ≡ true → memN p′ out ≡ true → rdC s₁ (col p′) ≡ rdC s (col p′))
         → CoRd out s as ps ws → CoRd out s₁ as ps ws
  co-map out []       ps       ws       f c = tt
  co-map out (a ∷ as) []       ws       f c = tt
  co-map out (a ∷ as) (p ∷ ps) []       f c = tt
  co-map out (a ∷ as) (p ∷ ps) (w ∷ ws) f (c₀ , c) =
    (λ q mo → trans (f p (cong (_∨ memN p ps) (refl-ᵇ p)) mo) (c₀ q mo))
    , co-map out as ps ws (λ p′ mp mo → f p′ (∨-l (p′ ≡ᵇ p) mp) mo) c

  private
    -- the head parameter's binding, the others' as they were
    bind : ∀ out p ps w {e : ℕ → Maybe W} {s₀ s₁ : FlatState}
         → (memN p out ≡ true → rdC s₁ (col p) ≡ just w)
         → (∀ n → memN n out ≡ true → n ≢ p → rdC s₁ (col n) ≡ rdC s₀ (col n))
         → NamesAt e s₀ (minusN out (p ∷ ps)) → NamesAt (setE e p w) s₁ (minusN out ps)
    bind out p ps w {e} {s₀} {s₁} hp keep nm n m w′ en = go (n Data.Nat.≟ p) en
      where
        mm = minus-mem n out ps m
        go : (d : Relation.Nullary.Dec (n ≡ p)) → (if does d then just w else e n) ≡ just w′ → rdC s₁ (col n) ≡ just w′
        go (yes refl) e′ = trans (hp (proj₁ mm)) (cong just (just-injective e′))
        go (no ne)    e′ = trans (keep n (proj₁ mm) ne)
                                 (nm n (mem-minus n out (p ∷ ps) (proj₁ mm) (subst (λ b → b ∨ memN n ps ≡ false) (sym (≢⇒≡ᵇ ne)) (proj₂ mm))) w′ e′)

  par : ∀ (out : List ℕ) as ps ws {e : ℕ → Maybe W} {s s′ : FlatState} → length as ≡ length ps → length ps ≡ length ws
      → CoRd out s as ps ws → Chain s (proj₂ (differ as ps)) (dwords as ps ws) s′
      → NamesAt e s (minusN out ps) → Uniq ps → Head out ps
      → NamesAt (setsE e ps ws) s′ out
  par out []       []       []       {e} {s} {s′} la lw co ch nm u hd = keep-step {e} {s} {s′} {Lin = minusN out []} {out} nm ch (λ n m → mem-minus n out [] m refl)
  par out []       (_ ∷ _)  _        () lw co ch nm u hd
  par out (_ ∷ _)  []       _        () lw co ch nm u hd
  par out []       []       (_ ∷ _)  la () co ch nm u hd
  par out (a ∷ as) (p ∷ ps) []       la () co ch nm u hd
  par out (a ∷ as) (p ∷ ps) (w ∷ ws) {e} {s} {s′} la lw (c₀ , co) ch nm (np , u) hd = go (same a p) refl
    where
      la′ = Data.Nat.Properties.suc-injective la
      lw′ = Data.Nat.Properties.suc-injective lw
      hp : memN p (p ∷ ps) ≡ true
      hp = cong (_∨ memN p ps) (refl-ᵇ p)
      hd′ : Head out ps
      hd′ q n mq mn ne = hd q n (∨-l (q ≡ᵇ p) mq) mn ne
      -- `p` is of another colour than every other name live at the head
      sep : ∀ n → memN n out ≡ true → n ≢ p → col n ≢ col p
      sep n mn ne eq = hd p n hp mn (λ e′ → ne (sym e′)) (sym eq)
      go : ∀ b → same a p ≡ b → NamesAt (setsE e (p ∷ ps) (w ∷ ws)) s′ out
      go true  q = par out as ps ws {setE e p w} {s} {s′} la′ lw′ co ch′ (bind out p ps w {e} {s} {s} (c₀ q) (λ _ _ _ → refl) nm) u hd′
        where
          ch′ : Chain s (proj₂ (differ as ps)) (dwords as ps ws) s′
          ch′ = subst (λ z → Chain s (proj₂ z) (dwords as ps ws) s′) (differ-t a as p ps q)
                  (subst (λ z → Chain s (proj₂ (differ (a ∷ as) (p ∷ ps))) z s′) (dwords-t a as p ps w ws q) ch)
      go false q = par out as ps ws {setE e p w} {s₁} {s′} la′ lw′ co₁ ch₁ (bind out p ps w {e} {s} {s₁} (λ _ → wr) keep nm) u hd′
        where
          ch″ : Chain s (p ∷ proj₂ (differ as ps)) (w ∷ dwords as ps ws) s′
          ch″ = subst (λ z → Chain s (proj₂ z) (w ∷ dwords as ps ws) s′) (differ-f a as p ps q)
                  (subst (λ z → Chain s (proj₂ (differ (a ∷ as) (p ∷ ps))) z s′) (dwords-f a as p ps w ws q) ch)
          s₁ = proj₁ ch″
          wr : rdC s₁ (col p) ≡ just w
          wr = proj₁ (proj₁ (proj₂ ch″))
          keep : ∀ n → memN n out ≡ true → n ≢ p → rdC s₁ (col n) ≡ rdC s (col n)
          keep n mn ne = proj₂ (proj₁ (proj₂ ch″)) (col n) (sep n mn ne)
          ch₁ : Chain s₁ (proj₂ (differ as ps)) (dwords as ps ws) s′
          ch₁ = proj₂ (proj₂ ch″)
          co₁ : CoRd out s₁ as ps ws
          co₁ = co-map out as ps ws (λ p′ mp mo → keep p′ mo (λ e′ → t≢f (trans (sym (subst (λ x → memN x ps ≡ true) e′ mp)) np))) co

  ----------------------------------------------------------------------
  -- ★ (D648) the parameters bound one by one, each holding its word where it lies
  ----------------------------------------------------------------------

  PVal : List ℕ → FlatState → List ℕ → List W → Set
  PVal out s (p ∷ ps) (w ∷ ws) = (memN p out ≡ true → rdC s (col p) ≡ just w) × PVal out s ps ws
  PVal out s []       ws       = ⊤
  PVal out s (p ∷ ps) []       = ⊤

  bindAll : ∀ out ps ws {e : ℕ → Maybe W} {s : FlatState} → length ps ≡ length ws → PVal out s ps ws
          → NamesAt e s (minusN out ps) → NamesAt (setsE e ps ws) s out
  bindAll out []       []       {e} {s} lw v nm n m w′ en = nm n (mem-minus n out [] m refl) w′ en
  bindAll out []       (_ ∷ _)  lw v nm = ⊥-elim (Data.Nat.Properties.0≢1+n lw)
  bindAll out (p ∷ ps) []       lw v nm = ⊥-elim (Data.Nat.Properties.0≢1+n (sym lw))
  bindAll out (p ∷ ps) (w ∷ ws) {e} {s} lw (v , vs) nm =
    bindAll out ps ws {setE e p w} {s} (Data.Nat.Properties.suc-injective lw) vs (bind out p ps w {e} {s} {s} v (λ _ _ _ → refl) nm)

  -- a name in a list
  rd-mem : ∀ {s} as ws a → Rd s as ws → memN a as ≡ true → Σ W λ w → rdC s (col a) ≡ just w
  rd-mem []       []       a r ()
  rd-mem []       (_ ∷ _)  a () m
  rd-mem (_ ∷ _)  []       a () m
  rd-mem {s} (x ∷ as) (w ∷ ws) a (rx , r) m = go (a ≡ᵇ x) refl
    where
      go : ∀ b → (a ≡ᵇ x) ≡ b → Σ W λ w′ → rdC s (col a) ≡ just w′
      go true  q = w , subst (λ z → rdC s (col z) ≡ just w) (sym (≡ᵇ⇒≡′ q)) rx
      go false q = rd-mem as ws a r (subst (λ b → b ∨ memN a as ≡ true) q m)

  -- a name's word read where it lies, kept where nothing changed
  rd-keep : ∀ {s s′} ns ws → (∀ c → rdC s′ c ≡ rdC s c) → Rd s ns ws → Rd s′ ns ws
  rd-keep []       []       f r        = tt
  rd-keep []       (_ ∷ _)  f ()
  rd-keep (_ ∷ _)  []       f ()
  rd-keep (n ∷ ns) (w ∷ ws) f (rn , r) = trans (f _) rn , rd-keep ns ws f r

subN-mem : ∀ x xs ys → subN xs ys ≡ true → memN x xs ≡ true → memN x ys ≡ true
subN-mem x []       ys s ()
subN-mem x (z ∷ zs) ys s m = go (x ≡ᵇ z) refl (memN z ys) refl
  where
    t≢f : true ≡ false → ⊥
    t≢f ()
    go : ∀ b → (x ≡ᵇ z) ≡ b → ∀ c → memN z ys ≡ c → memN x ys ≡ true
    go true  q true  mz = subst (λ v → memN v ys ≡ true) (sym (≡ᵇ⇒≡′ {x} {z} q)) mz
    go true  q false mz = ⊥-elim (t≢f (trans (sym s) (subst (λ c → c Data.Bool.∧ subN zs ys ≡ false) (sym mz) refl)))
    go false q c     mz = subN-mem x zs ys (∧-r (memN z ys) s) (subst (λ b → b ∨ memN x zs ≡ true) q m)

------------------------------------------------------------------------
-- ★★★ (D566) `jmp` IN THE JOINT
------------------------------------------------------------------------

-- the moved arguments: no more than the arguments
module Differ (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (differ; locN)

  differ-len : ∀ as ps → length (proj₁ (differ as ps)) ≤ length as
  differ-len []       ps       = Data.Nat.z≤n
  differ-len (a ∷ as) []       = Data.Nat.z≤n
  differ-len (a ∷ as) (p ∷ ps) = go (locN a Data.Nat.≡ᵇ locN p)
    where
      r = differ as ps
      go : ∀ b → length (proj₁ (if b then r else (a ∷ proj₁ r , p ∷ proj₂ r))) ≤ suc (length as)
      go true  = Data.Nat.Properties.m≤n⇒m≤1+n (differ-len as ps)
      go false = Data.Nat.s≤s (differ-len as ps)

-- ★ (D598) the target block, as the layout and the checker leave it — over the layout alone (no program, no
-- frames), so a function's record (EmitCall's FunP) can carry it for each of its blocks
module JumpBlock (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ)
                 (LI Pm ps : ℕ → List ℕ) (nb : ℕ) (image : AbstractTrace) (Bl : AbstractInstr → Set) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; lab)
  open JumpStep ldConst k ro B owner fb col us using (Uniq; Head)
  open Defd LI Pm using (codeD)
  open Walk none LI Pm using (walk)

  record BlockAt (l : ℕ) (b : VBlock ℕ) : Set where
    field
      ps-eq  : ps l ≡ VBlock.params b
      pm-eq  : Pm l ≡ VBlock.params b
      sub    : ∀ n → memN n (proj₁ (walk (VBlock.body b))) ≡ true → memN n (LI l) ≡ true
      apartB : apart col (proj₂ (walk (VBlock.body b))) ≡ true
      head   : Head (LI l) (VBlock.params b)
      uniq   : Uniq (VBlock.params b)
      defdB  : codeD (unionN (VBlock.params b) (LI l)) (VBlock.body b) ≡ true
      labB   : ℕ
      pcB    : ℕ
      found  : find-label image (lab l) ≡ just pcB
      -- (D627) the block laid out after it is `suc l`
      atB    : At image pcB (instr-ctrl (c-label (lab l)) ∷ proj₁ (codeC ps (suc l) labB (VBlock.body b)))
      -- plan 0.159 C12.4: what its code writes and calls is within the function's bound
      belB   : All Bl (proj₁ (codeC ps (suc l) labB (VBlock.body b)))
      -- (D627) a block of the function; its label at one place; the next block's label after its code
      ltB    : l < nb
      onlyB  : ∀ p → fetch image p ≡ just (instr-ctrl (c-label (lab l))) → p ≡ pcB
      fallB  : suc l < nb → fetch image (suc pcB + length (proj₁ (codeC ps (suc l) labB (VBlock.body b))))
                            ≡ just (instr-ctrl (c-label (lab (suc l))))

module JointJmp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; blockAt; jumpS; faultS)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends; Defined; FallAt)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; movesL; pmSeq; pmOK; backL; tgtOf; srcOf; tmpL; eqLoc; allM; inMs; rdOK; loOK; isLo; ls)
  open InFun owner B fb col us using (differ; toBuf; fromBuf; jumpTo; codeC; lab; movesTo; bufMoves; goto; pairsA; pairsL; locOf)
  private
    module PM = PMove ldConst k ro B
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core; toBuf-bf)
  open OpStep ldConst k ro B owner fb col us using (LSQ; toBuf-all; fromBuf-all; fromBuf-core; fromBuf-bf; gets-rd; gets-len; sets-eq; sets-def; sets-other; sets-ns)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open JumpStep ldConst k ro B owner fb col us using (Uniq; Head; dwords; rd-differ; len-differ; co-init; par; rd-keep; PVal; bindAll; rd-mem)
  open Sets {FlatState} {StoredValue FS} rdC col using (setsE)
  open Defd LI Pm using (codeD; jumpD)
  open Walk none LI Pm using (walk; jlive)
  open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (HeapNS)

  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image Bl using (BlockAt; module BlockAt)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- ★ the flat machine at a jump's code (`jmp`'s own, or a branch's arm)
  record JumpSt (e : Env) (m : Mem) (fs : FlatState) (l : ℕ) (as : List ℕ) : Set where
    field
      rel   : MemRel B m fs
      runs  : LocState.halted (floc fs) ≡ false
      slots : AllocState.frame-slots (falloc fs) ≡ FR
      names : NamesAt e fs (jlive l as)
      D     : List ℕ
      jd    : jumpD D l as ≡ true
      dfn   : Defined e D
      ns    : ∀ n w → e n ≡ just w → NS w
      hns   : HeapNS (Mem.loc m)

  -- ★ … at a jump's code; (D627) the block laid out next: a jump to it falls into it
  record JumpAt (e : Env) (m : Mem) (fs : FlatState) (l : ℕ) (as : List ℕ) : Set where
    field
      js    : JumpSt e m fs l as
      nx    : ℕ
      at    : At image (fpc fs) (jumpTo ps nx l as)
      fall  : l ≡ nx → FallAt (fpc fs) nx (jumpTo ps nx l as)
      -- (D812) what its code is checked for: where it reaches the frame, the frame is there
      bel   : All Bl (jumpTo ps nx l as)

  -- ★ the moves run: the relation kept, the parameters bound at the target's head
  record Moved (e : Env) (m : Mem) (fs : FlatState) (l : ℕ) (ws : List (StoredValue FS)) (t : AbstractTrace) : Set where
    field
      fs₂    : FlatState
      F      : Flat fs fs₂ (length t)
      rel₂   : MemRel B m fs₂
      runs₂  : LocState.halted (floc fs₂) ≡ false
      slots₂ : AllocState.frame-slots (falloc fs₂) ≡ FR
      NP     : NamesAt (setsE e (ps l) ws) fs₂ (LI l)
      eq     : fs₂ ≡ runS t fs

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

    -- an argument of a pair
    srcA : ∀ z as ps′ → srcOf z (pairsA as ps′) ≡ true → Σ ℕ λ a → memN a as ≡ true × z ≡ locOf a
    srcA z []       ps′      ()
    srcA z (a ∷ as) []       ()
    srcA z (a ∷ as) (p ∷ ps′) e = go (eqLoc z (locOf a)) refl
      where
        go : ∀ c → eqLoc z (locOf a) ≡ c → Σ ℕ λ a′ → memN a′ (a ∷ as) ≡ true × z ≡ locOf a′
        go true  q = a , cong (_∨ memN a as) (refl-ᵇ a) , PM.eqLoc-eq z (locOf a) q
        go false q = let r = srcA z as ps′ (subst (λ c → c ∨ srcOf z (pairsA as ps′) ≡ true) q e)
                     in proj₁ r , ∨-l (proj₁ r ≡ᵇ a) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

    -- a parameter of a pair
    tgtA : ∀ z as ps′ → tgtOf z (pairsA as ps′) ≡ true → Σ ℕ λ p → memN p ps′ ≡ true × z ≡ locOf p
    tgtA z []       ps′      ()
    tgtA z (a ∷ as) []       ()
    tgtA z (a ∷ as) (p ∷ ps′) e = go (eqLoc z (locOf p)) refl
      where
        go : ∀ c → eqLoc z (locOf p) ≡ c → Σ ℕ λ p′ → memN p′ (p ∷ ps′) ≡ true × z ≡ locOf p′
        go true  q = p , cong (_∨ memN p ps′) (refl-ᵇ p) , PM.eqLoc-eq z (locOf p) q
        go false q = let r = tgtA z as ps′ (subst (λ c → c ∨ tgtOf z (pairsA as ps′) ≡ true) q e)
                     in proj₁ r , ∨-l (proj₁ r ≡ᵇ p) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  -- ★ (D648) a checked sequence writes no slot `B`: its targets the parameters' locations, or the breaker
  seq-notB : 0 < B → ∀ l as q → pmOK (pairsA as (ps l)) q ≡ true → PM.AllT (λ d → d ≢ ls B) q
  seq-notB bp l as q ok = PM.tgt-notB bp al q c₂ nb′
    where
      al = pairsA as (ps l)
      A₁ = allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) al
      A₂ = allM (λ m′ → eqLoc (proj₂ m′) (tmpL al) ∨ tgtOf (proj₂ m′) al) q
      c₂ : A₂ ≡ true
      c₂ = ∧-l A₂ (∧-r A₁ ok)
      nb′ : ∀ z → tgtOf z al ≡ true → z ≢ ls B
      nb′ z tz e′ = PM.locC-notB (col (proj₁ r)) (trans (sym (proj₂ (proj₂ r))) e′)
        where r = tgtA z as (ps l) tz

  -- ★ (D648) the checked sequence
  seq-moves : ∀ l as e m fs {b ws} q → gets e as ≡ just ws → BlockAt l b → JumpSt e m fs l as
            → length as ≡ length (VBlock.params b)
            → pmOK (pairsA as (ps l)) q ≡ true → At image (fpc fs) (movesL q) → Moved e m fs l ws (movesL q)
  seq-moves l as e m fs {b} {ws} q g BA Rn lp ok at₀ = record
    { fs₂ = fs₂ ; F = F ; rel₂ = PM.PostS.rel PS ; runs₂ = PM.PostS.runs PS
    ; slots₂ = trans (cong AllocState.frame-slots (PM.PostS.alloc PS)) (JumpSt.slots Rn)
    ; NP = bindAll (LI l) P₀ ws lW (pv as P₀ ws rd₀ c₁) nmA ; eq = refl }
    where
      open BlockAt BA
      P₀ = ps l
      al = pairsA as P₀
      -- the check's five facts
      A₁ = allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) al
      A₂ = allM (λ m′ → eqLoc (proj₂ m′) (tmpL al) ∨ tgtOf (proj₂ m′) al) q
      A₃ = rdOK (λ y → y) q al
      c₁ : A₁ ≡ true
      c₁ = ∧-l A₁ ok
      c₂ : A₂ ≡ true
      c₂ = ∧-l A₂ (∧-r A₁ ok)
      c₃ : A₃ ≡ true
      c₃ = ∧-l A₃ (∧-r A₂ (∧-r A₁ ok))
      A₄ = allM (λ m′ → inMs al (proj₁ m′) ∧ inMs al (proj₂ m′)) q
      c₄ : A₄ ≡ true
      c₄ = ∧-l A₄ (∧-r A₃ (∧-r A₂ (∧-r A₁ ok)))
      c₅ = ∧-r A₄ (∧-r A₃ (∧-r A₂ (∧-r A₁ ok)))
      ln : length as ≡ length ws
      ln = gets-len e as g
      lW : length P₀ ≡ length ws
      lW = trans (sym (trans lp (cong length (sym ps-eq)))) ln
      uI : ∀ n → memN n as ≡ true → memN n (jlive l as) ≡ true
      uI n mn = mem-unionˡ n as (minusN (LI l) (Pm l)) mn
      rd₀ : Rd fs as ws
      rd₀ = gets-rd e as {ws} {fs} {jlive l as} g uI (JumpSt.names Rn)
      fs₂ = runS (movesL q) fs
      F : Flat fs fs₂ (length (movesL q))
      F = straight-flat (movesL q) fs (λ _ → at₀) (PM.movesL-all st-load st-store q) (PM.movesL-all kp-load kp-store q)
      -- every location of the sequence fits the frame
      Fr = fits fs (JumpSt.slots Rn)
      fitN : ∀ n → PM.FitsL (locOf n) (falloc fs)
      fitN n = PM.fitC (col n) (falloc fs) (proj₁ (Fr n)) (proj₂ (Fr n))
      fitS : ∀ z → srcOf z al ≡ true → PM.FitsL z (falloc fs)
      fitS z s = let r = srcA z as P₀ s in subst (λ y → PM.FitsL y (falloc fs)) (sym (proj₂ (proj₂ r))) (fitN (proj₁ r))
      fitL : ∀ z → inMs al z ≡ true → PM.FitsL z (falloc fs)
      fitL z c = go (eqLoc z (tmpL al)) refl (srcOf z al) refl
        where
          go : ∀ b₁ → eqLoc z (tmpL al) ≡ b₁ → ∀ b₂ → srcOf z al ≡ b₂ → PM.FitsL z (falloc fs)
          go true  e₁ b₂ e₂ = subst (λ y → PM.FitsL y (falloc fs)) (sym (PM.eqLoc-eq z (tmpL al) e₁)) (PM.brk-src al (falloc fs) fitS)
          go false e₁ true  e₂ = fitS z e₂
          go false e₁ false e₂ = let r = tgtA z as P₀ (subst (λ c′ → false ∨ (c′ ∨ tgtOf z al) ≡ true) e₂ (subst (λ c′ → c′ ∨ (srcOf z al ∨ tgtOf z al) ≡ true) e₁ c))
                                 in subst (λ y → PM.FitsL y (falloc fs)) (sym (proj₂ (proj₂ r))) (fitN (proj₁ r))
      -- each source holds its argument's word
      Dd : PM.Defd (PM.rdL fs) al
      Dd z sz = proj₁ w′ , subst (λ y → PM.rdL fs y ≡ just (proj₁ w′)) (sym (proj₂ (proj₂ r))) (trans (sym (PM.rdC-L fs (col (proj₁ r)))) (proj₂ w′))
        where
          r = srcA z as P₀ sz
          w′ = rd-mem as ws (proj₁ r) rd₀ (proj₁ (proj₂ r))
      PS = PM.mvSeq (isLo (tmpL al)) q al m fs (PM.rdL fs) (λ y → y) (JumpSt.rel Rn) (JumpSt.runs Rn) (PM.allF al q (falloc fs) fitL c₄) (λ y _ → refl) Dd c₃ c₅
      val : ∀ y → PM.NL y → PM.rdL fs₂ y ≡ PM.rdL fs (backL q y)
      val = PM.PostS.val PS
      -- (a) each parameter: its argument's word (the check's first fact)
      pv : ∀ as′ ps′ ws′ → Rd fs as′ ws′ → allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) (pairsA as′ ps′) ≡ true
         → PVal (LI l) fs₂ ps′ ws′
      pv []        []        []        r c = tt
      pv []        (p ∷ ps′) []        r c = tt
      pv []        ps′       (w ∷ ws′) () c
      pv (a ∷ as′) []        ws′       r c = tt
      pv (a ∷ as′) (p ∷ ps′) []        () c
      pv (a ∷ as′) (p ∷ ps′) (w ∷ ws′) (ra , r) c = (λ _ → v) , pv as′ ps′ ws′ r (∧-r (eqLoc (backL q (locOf p)) (locOf a)) c)
        where
          v : rdC fs₂ (col p) ≡ just w
          v = trans (PM.rdC-L fs₂ (col p))
                (trans (val (locOf p) (PM.locC-nl (col p)))
                  (trans (cong (PM.rdL fs) (PM.eqLoc-eq (backL q (locOf p)) (locOf a) (∧-l (eqLoc (backL q (locOf p)) (locOf a)) c)))
                    (trans (sym (PM.rdC-L fs (col a))) ra)))
      -- (b) every other name live at the head: left where it lies
      not-tgt : ∀ n → memN n (LI l) ≡ true → memN n P₀ ≡ false → tgtOf (locOf n) al ≡ false
      not-tgt n mL mP = go (tgtOf (locOf n) al) refl
        where
          go : ∀ c → tgtOf (locOf n) al ≡ c → tgtOf (locOf n) al ≡ false
          go false t = t
          go true  t = ⊥-elim (head p n (subst (λ z → memN p z ≡ true) ps-eq mp) mL ne ce)
            where
              r = tgtA (locOf n) as P₀ t
              p = proj₁ r
              mp = proj₁ (proj₂ r)
              ne : p ≢ n
              ne e′ = t≢f (trans (sym (subst (λ z → memN z P₀ ≡ true) e′ mp)) mP)
              ce : col p ≡ col n
              ce = sym (PM.locC-inj (col n) (col p) (proj₂ (proj₂ r)))
      nmA : NamesAt e fs₂ (minusN (LI l) P₀)
      nmA n mn w en =
        trans (PM.rdC-L fs₂ (col n))
          (trans (val (locOf n) (PM.locC-nl (col n)))
            (trans (cong (PM.rdL fs) (PM.back-unw al q (locOf n) c₂ (PM.locC-tmp al (col n)) (not-tgt n (proj₁ mm) (proj₂ mm))))
              (trans (sym (PM.rdC-L fs (col n))) (JumpSt.names Rn n inJ w en))))
        where
          mm = minus-mem n (LI l) P₀ mn
          inJ : memN n (jlive l as) ≡ true
          inJ = mem-unionʳ n as (minusN (LI l) (Pm l)) (subst (λ z → memN n (minusN (LI l) z) ≡ true) (trans ps-eq (sym pm-eq)) mn)

  -- ★ through the buffer (D566), when the sequence fails its check
  buf-moves : ∀ l as e m fs {b ws} → gets e as ≡ just ws → BlockAt l b → JumpSt e m fs l as
            → length as ≡ length (VBlock.params b) → length as ≤ suc B
            → At image (fpc fs) (bufMoves as (ps l)) → All Bl (bufMoves as (ps l)) → Moved e m fs l ws (bufMoves as (ps l))
  buf-moves l as e m fs {b} {ws} g BA Rn lp lb at₀ blm = record
    { fs₂ = fs₂ ; F = subst (Flat fs fs₂) (sym (Data.List.Properties.length-++ t₁)) F₁₂
    ; rel₂ = proj₁ (proj₂ FB) ; runs₂ = h₂
    ; slots₂ = trans (cong AllocState.frame-slots (proj₂ (proj₂ (proj₂ FB)))) sl₁
    ; NP = NP ; eq = sym (runS-++ t₁ t₂ fs) }
    where
      open BlockAt BA
      P₀ = ps l
      as′ = proj₁ (differ as P₀)
      ps′ = proj₂ (differ as P₀)
      dws = dwords as P₀ ws
      t₁ = toBuf 0 as′
      t₂ = fromBuf 0 ps′
      R = JumpSt.rel Rn
      h = JumpSt.runs Rn
      ln : length as ≡ length ws
      ln = gets-len e as g
      lP : length as ≡ length P₀
      lP = trans lp (cong length (sym ps-eq))
      lW : length P₀ ≡ length ws
      lW = trans (sym lP) ln
      LD = len-differ as P₀ ws lP lW
      a₂ : At image (fpc fs + length t₁) t₂
      a₂ = At-++ʳ image (fpc fs) t₁ t₂ at₀
      fs₁ = runS t₁ fs
      fs₂ = runS t₂ fs₁
      F₁ : Flat fs fs₁ (length t₁)
      F₁ = straight-flat t₁ fs (λ _ → At-++ˡ image (fpc fs) t₁ t₂ at₀) (toBuf-all LS 0 as′) (toBuf-all LK 0 as′)
      -- (D812) a word through the buffer: its code reaches the frame
      bf₀ : ∀ j′ → j′ < 0 + length as′ → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      bf₀ = toBuf-bf fs as′ (λ fr j′ lt → subst (λ z → (j′ <ᵇ z) ≡ true) (sym (JumpSt.slots Rn))
                                            (Once.LinCore.VCode.Compile.Bounds.framed-in bufit (t₁ ++ t₂) blm (Once.LinCore.VCode.Compile.Bounds.fr-++ˡ t₁ t₂ fr) j′ lt)) (Data.Nat.Properties.≤-trans (proj₂ (proj₂ LD)) lb)
      uI : ∀ n → memN n as ≡ true → memN n (jlive l as) ≡ true
      uI n mn = mem-unionˡ n as (minusN (LI l) (Pm l)) mn
      rd₀ : Rd fs as ws
      rd₀ = gets-rd e as {ws} {fs} {jlive l as} g uI (JumpSt.names Rn)
      le₁ : length as′ ≤ suc B
      le₁ = Data.Nat.Properties.≤-trans (proj₂ (proj₂ LD)) lb
      BW : BufW m fs fs₁ 0 dws
      BW = toBuf-core 0 as′ dws m fs R h (fits fs (JumpSt.slots Rn)) bf₀ le₁ (rd-differ as P₀ ws lP rd₀)
      al₁ : falloc fs₁ ≡ falloc fs
      al₁ = BufW.alloc BW
      sl₁ : AllocState.frame-slots (falloc fs₁) ≡ FR
      sl₁ = trans (cong AllocState.frame-slots al₁) (JumpSt.slots Rn)
      bf₁ : ∀ j′ → j′ < 0 + length dws → (j′ <ᵇ AllocState.frame-slots (falloc fs₁)) ≡ true
      bf₁ = fromBuf-bf fs₁ ps′ dws (proj₁ (proj₂ LD)) (λ fr j′ lt → subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₁)
                                                          (Once.LinCore.VCode.Compile.Bounds.framed-in bufit (t₁ ++ t₂) blm (Once.LinCore.VCode.Compile.Bounds.fr-++ʳ t₁ t₂ fr) j′ lt)) (subst (_≤ suc B) (proj₁ LD) le₁)
      H₁ : Holds (floc fs₁) (cur (falloc fs₁)) 0 dws
      H₁ = subst (λ q → Holds (floc fs₁) (cur q) 0 dws) (sym al₁) (BufW.holds BW)
      ldw : length dws ≤ suc B
      ldw = subst (_≤ suc B) (proj₁ LD) le₁
      FB = fromBuf-core ps′ dws 0 m fs₁ (proj₁ (proj₂ LD)) (BufW.rel BW) (BufW.runs BW) (fits fs₁ sl₁) bf₁ ldw H₁
      h₂ : LocState.halted (floc fs₂) ≡ false
      h₂ = proj₁ (proj₂ (proj₂ FB))
      F₂ : Flat fs₁ fs₂ (length t₂)
      F₂ = straight-flat t₂ fs₁ (λ h₁ → subst (λ p → At image p t₂) (sym (Flat.e-pc F₁ h₁)) a₂)
                         (fromBuf-all LS 0 ps′) (fromBuf-all LK 0 ps′)
      F₁₂ = flat-++ F₁ F₂
      nm₁ : NamesAt e fs₁ (minusN (LI l) P₀)
      nm₁ = keep-step {e} {fs} {fs₁} {Lin = jlive l as} {out = minusN (LI l) P₀} (JumpSt.names Rn) (BufW.others BW)
              (λ n mn → mem-unionʳ n as (minusN (LI l) (Pm l)) (subst (λ q → memN n (minusN (LI l) q) ≡ true) (trans ps-eq (sym pm-eq)) mn))
      NP : NamesAt (setsE e P₀ ws) fs₂ (LI l)
      NP = par (LI l) as P₀ ws {e} {fs₁} {fs₂} lP lW (co-init (LI l) {fs₁} as P₀ ws (rd-keep as ws (BufW.others BW) rd₀))
               (proj₁ FB) nm₁ (subst Uniq (sym ps-eq) uniq) (subst (Head (LI l)) (sym ps-eq) head)

  -- ★ the moves: the checked sequence, else the buffer's
  moves : ∀ l as e m fs {b ws} → gets e as ≡ just ws → BlockAt l b → JumpSt e m fs l as
        → length as ≡ length (VBlock.params b) → length as ≤ suc B
        → At image (fpc fs) (movesTo ps l as) → All Bl (movesTo ps l as) → Moved e m fs l ws (movesTo ps l as)
  moves l as e m fs {b} {ws} g BA Rn lp lb at blm = go (pmOK (pairsA as (ps l)) q) refl at blm
    where
      q = pmSeq (pairsL as (ps l))
      go : ∀ c → pmOK (pairsA as (ps l)) q ≡ c → At image (fpc fs) (if c then movesL q else bufMoves as (ps l))
         → All Bl (if c then movesL q else bufMoves as (ps l)) → Moved e m fs l ws (if c then movesL q else bufMoves as (ps l))
      go true  ok a _ = seq-moves l as e m fs {b} {ws} q g BA Rn lp ok a
      go false _  a b′ = buf-moves l as e m fs {b} {ws} g BA Rn lp lb a b′

  -- ★ landing on a block: the moves run, then control steps onto the instruction after its label;
  -- the target block's `Run`
  land : ∀ l as frm bl e m st fs {b ws t} → gets e as ≡ just ws → (BA : BlockAt l b) → JumpSt e m fs l as
       → length as ≡ length (VBlock.params b) → (MV : Moved e m fs l ws t)
       → ∀ M (ch : FlatSteps image M (Moved.fs₂ MV) (record (Moved.fs₂ MV) { fpc = suc (BlockAt.pcB BA) })) → 1 ≤ chain-ctrls ch
       → Σ ℕ λ M′ → Σ FlatState λ fs′ → Σ (FlatSteps image M′ fs fs′) λ ch′
         → Run (vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st) fs′ × 1 ≤ chain-ctrls ch′
           × fs′ ≡ record (runS t fs) { fpc = suc (BlockAt.pcB BA) }
  land l as frm bl e m st fs {b} {ws} {t} g BA JS lp′ MV M ch c₁ =
    Flat.e-M F + M , fs₃ , FlatSteps-++ ch₀ ch , run′ , ctl , cong (λ z → record z { fpc = suc pcB }) (Moved.eq MV)
    where
      open BlockAt BA
      P₀ = ps l
      pb = VBlock.params b
      fs₂ = Moved.fs₂ MV
      F = Moved.F MV
      h₂ = Moved.runs₂ MV
      fs₃ = record fs₂ { fpc = suc pcB }
      ch₀ = Flat.e-chain F
      ctl : 1 ≤ chain-ctrls (FlatSteps-++ ch₀ ch)
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ ch₀ ch))
                  (Data.Nat.Properties.≤-trans c₁ (Data.Nat.Properties.m≤n+m (chain-ctrls ch) (chain-ctrls ch₀)))
      ln : length as ≡ length ws
      ln = gets-len e as g
      lp : length as ≡ length pb
      lp = lp′
      e′ = sets e pb ws
      σ′ = vstate frm bl (VBlock.body b) e′ m st
      -- ★ the names at the target's head
      NE : NamesAt e′ fs₃ (proj₁ (walk (VBlock.body b)))
      NE n mn w en = Moved.NP MV n (sub n mn) w (trans (sym (cong (λ z → z n) (sets-eq e P₀ ws))) (subst (λ q → sets e q ws n ≡ just w) (sym ps-eq) en))
      -- ★ the names defined there
      lpw : length pb ≤ length ws
      lpw = Data.Nat.Properties.≤-reflexive (trans (sym lp) ln)
      dfn : Defined e′ (unionN pb (LI l))
      dfn n mn = by (mem-union n pb (LI l) mn)
        where
          by : (memN n pb ≡ true) ⊎ (memN n (LI l) ≡ true) → Σ (StoredValue FS) λ w → e′ n ≡ just w
          by (inj₁ p) = sets-def e pb ws n lpw p
          by (inj₂ q) = go (memN n pb) refl
            where
              go : ∀ x → memN n pb ≡ x → Σ (StoredValue FS) λ w → e′ n ≡ just w
              go true  p = sets-def e pb ws n lpw p
              go false f =
                let nD = subN-mem n (minusN (LI l) (Pm l)) (JumpSt.D JS) (∧-r (subN as (JumpSt.D JS)) (JumpSt.jd JS))
                                  (mem-minus n (LI l) (Pm l) q (subst (λ z → memN n z ≡ false) (sym pm-eq) f))
                    wd = JumpSt.dfn JS n nD
                in proj₁ wd , trans (sets-other e pb ws n f) (proj₂ wd)
      -- the relation reads no pc
      rel-pc : MemRel B m fs₂ → MemRel B m fs₃
      rel-pc R₂ = record { al-eq = MemRel.al-eq R₂ ; hlt-eq = MemRel.hlt-eq R₂ ; flt-eq = MemRel.flt-eq R₂
                         ; lft-eq = MemRel.lft-eq R₂ ; log-eq = MemRel.log-eq R₂ ; pub = MemRel.pub R₂ }
      run′ : Run σ′ fs₃
      run′ = record
        { rel    = rel-pc (Moved.rel₂ MV)
        ; runs   = h₂
        ; slots  = Moved.slots₂ MV
        ; names  = NE
        ; apartC = apartB
        ; D      = unionN pb (LI l)
        ; defd   = defdB
        ; dfn    = dfn
        ; ns     = sets-ns e pb ws (JumpSt.ns JS) (gets-ns e as g (JumpSt.ns JS))
        ; hns    = JumpSt.hns JS
        ; nx     = suc l
        ; lab    = labB
        ; at     = At-∷ image pcB _ _ atB
        ; bel    = belB
        ; fall   = fallB }

  -- ★★ THE JUMP: the moves, the jump (none into the next block) and the label, the target block's `Run`
  jump-tail : ∀ l as frm bl e m st fs {b ws} → gets e as ≡ just ws → (BA : BlockAt l b) → JumpAt e m fs l as
            → length as ≡ length (VBlock.params b) → length as ≤ suc B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Run (vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st) fs′ × 1 ≤ chain-ctrls ch
                × fs′ ≡ record (runS (movesTo ps l as) fs) { fpc = suc (BlockAt.pcB BA) }
  jump-tail l as frm bl e m st fs {b} {ws} g BA Rn lp′ lb =
    land l as frm bl e m st fs {b} {ws} g BA JS lp′ MV (proj₁ CT) (proj₁ (proj₂ CT)) (proj₂ (proj₂ CT))
    where
      open BlockAt BA
      JS = JumpAt.js Rn
      nx = JumpAt.nx Rn
      tm = movesTo ps l as
      tg = goto nx l
      at₀ : At image (fpc fs) (tm ++ tg)
      at₀ = JumpAt.at Rn
      MV : Moved e m fs l ws tm
      MV = moves l as e m fs {b} {ws} g BA JS lp′ lb (At-++ˡ image (fpc fs) tm tg at₀) (Data.List.Relation.Unary.All.Properties.++⁻ˡ tm (JumpAt.bel Rn))
      fs₂ = Moved.fs₂ MV
      F = Moved.F MV
      h₂ = Moved.runs₂ MV
      pc₂ : fpc fs₂ ≡ fpc fs + length tm
      pc₂ = Flat.e-pc F h₂
      fs₃ = record fs₂ { fpc = suc pcB }
      fetch-lab : fetch image pcB ≡ just (instr-ctrl (c-label (lab l)))
      fetch-lab = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab l)))) (Data.Nat.Properties.+-identityʳ pcB) (atB 0 _ refl)
      -- the label at the pc: one step past it
      past : ∀ p → fpc fs₂ ≡ p → fetch image (fpc fs₂) ≡ just (instr-ctrl (c-label (lab l)))
           → Σ (FlatSteps image 1 fs₂ (record fs₂ { fpc = suc p })) λ ch → 1 ≤ chain-ctrls ch
      past p refl f = (h₂ , f) ∷ [] , Data.Nat.s≤s Data.Nat.z≤n
      at-tg : At image (fpc fs + length tm) tg
      at-tg = At-++ʳ image (fpc fs) tm tg at₀
      -- the control: none into the next block, else a jump; then the label
      ctrl : ∀ c → (l ≡ᵇ nx) ≡ c → Σ ℕ λ M → Σ (FlatSteps image M fs₂ fs₃) λ ch → 1 ≤ chain-ctrls ch
      ctrl true q = 1 , past pcB (onlyB (fpc fs₂) lab₂) lab₂
        where
          le : l ≡ nx
          le = ≡ᵇ⇒≡′ q
          tg-nil : tg ≡ []
          tg-nil = cong (λ c → if c then [] else instr-ctrl (c-jmp (lab l)) ∷ []) q
          pc-eq : fpc fs + length (tm ++ tg) ≡ fpc fs₂
          pc-eq = trans (cong (λ t → fpc fs + length (tm ++ t)) tg-nil)
                        (trans (cong (λ t → fpc fs + length t) (Data.List.Properties.++-identityʳ tm)) (sym pc₂))
          lab₂ : fetch image (fpc fs₂) ≡ just (instr-ctrl (c-label (lab l)))
          lab₂ = subst₂ (λ p L → fetch image p ≡ just (instr-ctrl (c-label (lab L)))) pc-eq (sym le)
                        (JumpAt.fall Rn le (subst (_< nb) le ltB))
      ctrl false q = 2 , (h₂ , fetch-jmp) ∷ subst (λ z → FlatSteps image 1 (do-jump z fs₂) fs₃) (sym found) ((h₂ , fetch-lab) ∷ [])
                       , Data.Nat.s≤s Data.Nat.z≤n
        where
          tg-j : tg ≡ instr-ctrl (c-jmp (lab l)) ∷ []
          tg-j = cong (λ c → if c then [] else instr-ctrl (c-jmp (lab l)) ∷ []) q
          fetch-jmp : fetch image (fpc fs₂) ≡ just (instr-ctrl (c-jmp (lab l)))
          fetch-jmp = subst (λ p → fetch image p ≡ just (instr-ctrl (c-jmp (lab l))))
                            (trans (Data.Nat.Properties.+-identityʳ _) (sym pc₂))
                            (subst (At image (fpc fs + length tm)) tg-j at-tg 0 (instr-ctrl (c-jmp (lab l))) refl)
      CT = ctrl (l ≡ᵇ nx) refl

  -- the VCode machine's jump
  jump-eq : ∀ (σ : VState) l as {b ws} → blockAt (VState.blocks σ) l ≡ just b → gets (VState.env σ) as ≡ just ws
          → jumpS σ l as ≡ record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }
  jump-eq σ l as {b} {ws} bq g =
    trans (cong (Data.Maybe.maybe′ (λ b′ → Data.Maybe.maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ })
                                                     (faultS σ) (gets (VState.env σ) as)) (faultS σ)) bq)
          (cong (Data.Maybe.maybe′ (λ ws′ → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws′ }) (faultS σ)) g)

  -- ★★★ `jmp`
  joint-jmp : ∀ l as frm bl e m st fs {b ws} → blockAt bl l ≡ just b → gets e as ≡ just ws → (BA : BlockAt l b)
            → Run (vstate frm bl (jmp l as) e m st) fs
            → length as ≡ length (VBlock.params b) → length as ≤ suc B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Ends (stepS VP (vstate frm bl (jmp l as) e m st)) fs′ × 1 ≤ chain-ctrls ch
                × fs′ ≡ record (runS (movesTo ps l as) fs) { fpc = suc (BlockAt.pcB BA) }
  joint-jmp l as frm bl e m st fs {b} {ws} bq g BA Rn lp lb =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T))
    , inj₁ (subst (λ σ₀ → Run σ₀ (proj₁ (proj₂ T))) (sym s-eq) (proj₁ (proj₂ (proj₂ (proj₂ T))))) , proj₂ (proj₂ (proj₂ (proj₂ T)))
    where
      σ = vstate frm bl (jmp l as) e m st
      s-eq : stepS VP σ ≡ vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st
      s-eq = trans (step-eq {σ} {jumpS σ l as} refl (vm-runs Rn)) (jump-eq σ l as bq g)
      JA : JumpAt e m fs l as
      JA = record { js = record { rel = Run.rel Rn ; runs = Run.runs Rn ; slots = Run.slots Rn ; names = Run.names Rn ; D = Run.D Rn
                                ; jd = Run.defd Rn ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn }
                  ; nx = Run.nx Rn ; at = Run.at Rn ; fall = λ _ → Run.fall Rn ; bel = Run.bel Rn }
      T = jump-tail l as frm bl e m st fs {b} {ws} g BA JA lp lb
