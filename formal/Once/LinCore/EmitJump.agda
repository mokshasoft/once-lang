{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Plan 0.159 R4 (g) (D566): a jump's arguments onto the target's
-- parameters — the parallel move through the buffer.
--
-- `VEmit.jumpTo` moves only the pairs whose locations differ (`differ`):
-- their arguments' words into the buffer (`toBuf`), then the buffer into
-- their parameters (`fromBuf`); a coalesced pair (argument and parameter at
-- one location) costs nothing. The VCode machine binds every parameter
-- (`sets e (params b) ws`). `JumpStep.par`: the two agree on every name
-- live at the target's head, when the parameters are distinct and each is
-- of another colour than every other name live there (the block head's
-- conflicts, `VAlloc.blkG`'s `pairs (params b) (LI l)`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; not)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (does; yes; no)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitJump (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VEmit
open import Once.LinCore.EmitLit fmt {FS} using (module Rel)
open import Once.LinCore.EmitBuf fmt {FS} using (module BufStep; Holds)
open import Once.LinCore.EmitNames fmt using (module Def; module Sets; module OnWalk; mem-minus; minus-mem; ≢⇒≡ᵇ; ≡ᵇ⇒≡′; refl-ᵇ; ∨-l; mem-unionˡ; mem-unionʳ; ∧-r)
open import Once.LinCore.VAlloc fmt using (memN; minusN; unionN; module Walk)
open import Data.Maybe.Properties using (just-injective)
open FlatMachine {FS} using (FlatState; module FlatState; find-label; fetch; flat-exec-instr; do-jump)
import Data.Maybe
open FlatState using (floc; falloc; fpc)
open import Once.LinCore.VCode fmt using (module Step; module Machine; VFun; VBlock; module VBlock; VCode; jmp)
open import Once.LinCore.VCheck fmt using (apart; module Defd; subN)
open import Once.LinCore.EmitJoint fmt {FS} using (module Joint; mem-union)
open import Once.LinCore.EmitFlat {FS} using (runS; runS-++; At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.EmitJoint fmt {FS} using (Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.EmitOp fmt {FS} using (module OpStep)
open import Once.LinCore.EmitVop fmt {FS} using (module VopStep)
open import Once.LinCore.EmitStop fmt {FS} using (NS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; [];  _∷_)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open import Once.CCC.Label using (LabelId)
open import Data.Sum using (_⊎_; inj₁; inj₂)

module JumpStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Rel ldConst using (module Names)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (module InFun)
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

    loc-is : ∀ n b → (col n <ᵇ k) ≡ b → locN n ≡ (if b then col n else k + suc (B + col n))
    loc-is n b e = cong (λ z → if z then col n else k + suc (B + col n)) e

    -- a register's colour is below `k`, a slot's location past it
    reg-slot : ∀ x y → (x <ᵇ k) ≡ true → x ≡ k + suc (B + y) → ⊥
    reg-slot x y lt eq =
      Data.Nat.Properties.<⇒≱ (Data.Nat.Properties.<ᵇ⇒< x k (subst Data.Bool.T (sym lt) tt))
        (subst (k Data.Nat.≤_) (sym eq) (Data.Nat.Properties.m≤m+n k (suc (B + y))))

  same-col : ∀ a p → same a p ≡ true → col a ≡ col p
  same-col a p q = go (col a <ᵇ k) (col p <ᵇ k) refl refl
    where
      eq : locN a ≡ locN p
      eq = ≡ᵇ⇒≡′ q
      go : ∀ x y → (col a <ᵇ k) ≡ x → (col p <ᵇ k) ≡ y → col a ≡ col p
      go true  true  ea ep = trans (sym (loc-is a true ea)) (trans eq (loc-is p true ep))
      go false false ea ep =
        Data.Nat.Properties.+-cancelˡ-≡ B (col a) (col p)
          (Data.Nat.Properties.suc-injective
            (Data.Nat.Properties.+-cancelˡ-≡ k (suc (B + col a)) (suc (B + col p))
              (trans (sym (loc-is a false ea)) (trans eq (loc-is p false ep)))))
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
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (module InFun)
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
                 (LI Pm ps : ℕ → List ℕ) (nb : ℕ) (image : AbstractTrace) where
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; lab)
  open JumpStep ldConst k ro B owner fb col us using (Uniq; Head)
  open Defd LI Pm using (codeD)
  open Walk LI Pm using (walk)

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
      atB    : At image pcB (instr-ctrl (c-label (lab l)) ∷ proj₁ (codeC ps labB (VBlock.body b)))

module JointJmp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (suc (B + col n) <ᵇ FR) ≡ true)
                (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; blockAt; jumpS; faultS)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; Ends; Defined)
  open Rel ldConst using (MemRel; module MemRel; module Names; cur)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (differ; toBuf; fromBuf; jumpTo; codeC; lab)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core)
  open OpStep ldConst k ro B owner fb col us using (LSQ; toBuf-all; fromBuf-all; fromBuf-core; gets-rd; gets-len; sets-eq; sets-def; sets-other; sets-ns)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open JumpStep ldConst k ro B owner fb col us using (Uniq; Head; dwords; rd-differ; len-differ; co-init; par; rd-keep)
  open Sets {FlatState} {StoredValue FS} rdC col using (setsE)
  open Defd LI Pm using (codeD; jumpD)
  open Walk LI Pm using (walk; jlive)
  open import Once.LinCore.EmitStop fmt {FS} using (HeapNS)

  open JumpBlock ldConst k ro B owner fb col us LI Pm ps nb image using (BlockAt; module BlockAt)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- ★ the flat machine at a jump's code (`jmp`'s own, or a branch's arm)
  record JumpAt (e : Env) (m : Mem) (fs : FlatState) (l : ℕ) (as : List ℕ) : Set where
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
      at    : At image (fpc fs) (jumpTo ps l as)

  -- ★★ THE JUMP: the parallel move, the jump and its label, the target block's `Run`
  jump-tail : ∀ l as frm bl e m st fs {b ws} → gets e as ≡ just ws → BlockAt l b → JumpAt e m fs l as
            → length as ≡ length (VBlock.params b) → length as ≤ suc B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Run (vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st) fs′ × 1 ≤ chain-ctrls ch
  jump-tail l as frm bl e m st fs {b} {ws} g BA Rn lp lb =
    Flat.e-M F₁₂ + 2 , fs₃ , FlatSteps-++ ch₁ ch₂ , run′ , ctl
    where
      open BlockAt BA
      P₀ = ps l
      pb = VBlock.params b
      as′ = proj₁ (differ as P₀)
      ps′ = proj₂ (differ as P₀)
      dws = dwords as P₀ ws
      t₁ = toBuf 0 as′
      t₂ = fromBuf 0 ps′
      tj = instr-ctrl (c-jmp (lab l)) ∷ []
      R = JumpAt.rel Rn
      h = JumpAt.runs Rn
      ln : length as ≡ length ws
      ln = gets-len e as g
      lP : length as ≡ length P₀
      lP = trans lp (cong length (sym ps-eq))
      lW : length P₀ ≡ length ws
      lW = trans (sym lP) ln
      LD = len-differ as P₀ ws lP lW
      e′ = sets e pb ws
      σ′ = vstate frm bl (VBlock.body b) e′ m st
      -- ★ the flat run: the arguments into the buffer, the buffer into the parameters
      at₀ : At image (fpc fs) (t₁ ++ t₂ ++ tj)
      at₀ = JumpAt.at Rn
      a₂₃ : At image (fpc fs + length t₁) (t₂ ++ tj)
      a₂₃ = At-++ʳ image (fpc fs) t₁ (t₂ ++ tj) at₀
      fs₁ = runS t₁ fs
      fs₂ = runS t₂ fs₁
      F₁ : Flat fs fs₁ (length t₁)
      F₁ = straight-flat t₁ fs (λ _ → At-++ˡ image (fpc fs) t₁ (t₂ ++ tj) at₀) (toBuf-all LS 0 as′) (toBuf-all LK 0 as′)
      bf₀ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      bf₀ j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym (JumpAt.slots Rn)) (bufit j′ lt)
      us : ∀ n → memN n as ≡ true → memN n (jlive l as) ≡ true
      us n mn = mem-unionˡ n as (minusN (LI l) (Pm l)) mn
      rd₀ : Rd fs as ws
      rd₀ = gets-rd e as {ws} {fs} {jlive l as} g us (JumpAt.names Rn)
      le₁ : length as′ ≤ suc B
      le₁ = Data.Nat.Properties.≤-trans (proj₂ (proj₂ LD)) lb
      BW : BufW m fs fs₁ 0 dws
      BW = toBuf-core 0 as′ dws m fs R h (fits fs (JumpAt.slots Rn)) bf₀ le₁ (rd-differ as P₀ ws lP rd₀)
      al₁ : falloc fs₁ ≡ falloc fs
      al₁ = BufW.alloc BW
      sl₁ : AllocState.frame-slots (falloc fs₁) ≡ FR
      sl₁ = trans (cong AllocState.frame-slots al₁) (JumpAt.slots Rn)
      bf₁ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs₁)) ≡ true
      bf₁ j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₁) (bufit j′ lt)
      H₁ : Holds (floc fs₁) (cur (falloc fs₁)) 0 dws
      H₁ = subst (λ q → Holds (floc fs₁) (cur q) 0 dws) (sym al₁) (BufW.holds BW)
      ldw : length dws ≤ suc B
      ldw = subst (_≤ suc B) (proj₁ LD) le₁
      FB = fromBuf-core ps′ dws 0 m fs₁ (proj₁ (proj₂ LD)) (BufW.rel BW) (BufW.runs BW) (fits fs₁ sl₁) bf₁ ldw H₁
      h₂ : LocState.halted (floc fs₂) ≡ false
      h₂ = proj₁ (proj₂ (proj₂ FB))
      F₂ : Flat fs₁ fs₂ (length t₂)
      F₂ = straight-flat t₂ fs₁ (λ h₁ → subst (λ p → At image p t₂) (sym (Flat.e-pc F₁ h₁)) (At-++ˡ image (fpc fs + length t₁) t₂ tj a₂₃))
                         (fromBuf-all LS 0 ps′) (fromBuf-all LK 0 ps′)
      F₁₂ = flat-++ F₁ F₂
      ch₁ = Flat.e-chain F₁₂
      -- ★ the jump and its label
      fetch-jmp : fetch image (fpc fs₂) ≡ just (instr-ctrl (c-jmp (lab l)))
      fetch-jmp = subst (λ p → fetch image p ≡ just (instr-ctrl (c-jmp (lab l))))
                        (trans (Data.Nat.Properties.+-identityʳ _) (trans (Data.Nat.Properties.+-assoc (fpc fs) (length t₁) (length t₂)) (sym (Flat.e-pc F₁₂ h₂))))
                        (At-++ʳ image (fpc fs + length t₁) t₂ tj a₂₃ 0 (instr-ctrl (c-jmp (lab l))) refl)
      fetch-lab : fetch image pcB ≡ just (instr-ctrl (c-label (lab l)))
      fetch-lab = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab l)))) (Data.Nat.Properties.+-identityʳ pcB) (atB 0 _ refl)
      fs₃ = record fs₂ { fpc = suc pcB }
      ch₂ : FlatSteps image 2 fs₂ fs₃
      ch₂ = (h₂ , fetch-jmp) ∷ subst (λ z → FlatSteps image 1 (do-jump z fs₂) fs₃) (sym found) ((h₂ , fetch-lab) ∷ [])
      ctl : 1 ≤ chain-ctrls (FlatSteps-++ ch₁ ch₂)
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ ch₁ ch₂))
                  (Data.Nat.Properties.≤-trans (Data.Nat.s≤s Data.Nat.z≤n) (Data.Nat.Properties.m≤n+m (chain-ctrls ch₂) (chain-ctrls ch₁)))
      -- ★ the names at the target's head
      nm₁ : NamesAt e fs₁ (minusN (LI l) P₀)
      nm₁ = keep-step {e} {fs} {fs₁} {Lin = jlive l as} {out = minusN (LI l) P₀} (JumpAt.names Rn) (BufW.others BW)
              (λ n mn → mem-unionʳ n as (minusN (LI l) (Pm l)) (subst (λ q → memN n (minusN (LI l) q) ≡ true) (trans ps-eq (sym pm-eq)) mn))
      NP : NamesAt (setsE e P₀ ws) fs₂ (LI l)
      NP = par (LI l) as P₀ ws {e} {fs₁} {fs₂} lP lW (co-init (LI l) {fs₁} as P₀ ws (rd-keep as ws (BufW.others BW) rd₀))
               (proj₁ FB) nm₁ (subst Uniq (sym ps-eq) uniq) (subst (Head (LI l)) (sym ps-eq) head)
      NE : NamesAt e′ fs₃ (proj₁ (walk (VBlock.body b)))
      NE n mn w en = NP n (sub n mn) w (trans (sym (cong (λ z → z n) (sets-eq e P₀ ws))) (subst (λ q → sets e q ws n ≡ just w) (sym ps-eq) en))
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
                let nD = subN-mem n (minusN (LI l) (Pm l)) (JumpAt.D Rn) (∧-r (subN as (JumpAt.D Rn)) (JumpAt.jd Rn))
                                  (mem-minus n (LI l) (Pm l) q (subst (λ z → memN n z ≡ false) (sym pm-eq) f))
                    wd = JumpAt.dfn Rn n nD
                in proj₁ wd , trans (sets-other e pb ws n f) (proj₂ wd)
      -- the relation reads no pc
      rel-pc : MemRel B m fs₂ → MemRel B m fs₃
      rel-pc R₂ = record { al-eq = MemRel.al-eq R₂ ; hlt-eq = MemRel.hlt-eq R₂ ; flt-eq = MemRel.flt-eq R₂
                         ; lft-eq = MemRel.lft-eq R₂ ; log-eq = MemRel.log-eq R₂ ; pub = MemRel.pub R₂ }
      run′ : Run σ′ fs₃
      run′ = record
        { rel    = rel-pc (proj₁ (proj₂ FB))
        ; runs   = h₂
        ; slots  = trans (cong AllocState.frame-slots (proj₂ (proj₂ (proj₂ FB)))) sl₁
        ; names  = NE
        ; apartC = apartB
        ; D      = unionN pb (LI l)
        ; defd   = defdB
        ; dfn    = dfn
        ; ns     = sets-ns e pb ws (JumpAt.ns Rn) (gets-ns e as g (JumpAt.ns Rn))
        ; hns    = JumpAt.hns Rn
        ; lab    = labB
        ; at     = At-∷ image pcB _ _ atB }

  -- the VCode machine's jump
  jump-eq : ∀ (σ : VState) l as {b ws} → blockAt (VState.blocks σ) l ≡ just b → gets (VState.env σ) as ≡ just ws
          → jumpS σ l as ≡ record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }
  jump-eq σ l as {b} {ws} bq g =
    trans (cong (Data.Maybe.maybe′ (λ b′ → Data.Maybe.maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ })
                                                     (faultS σ) (gets (VState.env σ) as)) (faultS σ)) bq)
          (cong (Data.Maybe.maybe′ (λ ws′ → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws′ }) (faultS σ)) g)

  -- ★★★ `jmp`
  joint-jmp : ∀ l as frm bl e m st fs {b ws} → blockAt bl l ≡ just b → gets e as ≡ just ws → BlockAt l b
            → Run (vstate frm bl (jmp l as) e m st) fs
            → length as ≡ length (VBlock.params b) → length as ≤ suc B
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Ends (stepS VP (vstate frm bl (jmp l as) e m st)) fs′ × 1 ≤ chain-ctrls ch
  joint-jmp l as frm bl e m st fs {b} {ws} bq g BA Rn lp lb =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T))
    , inj₁ (subst (λ σ₀ → Run σ₀ (proj₁ (proj₂ T))) (sym s-eq) (proj₁ (proj₂ (proj₂ (proj₂ T))))) , proj₂ (proj₂ (proj₂ (proj₂ T)))
    where
      σ = vstate frm bl (jmp l as) e m st
      s-eq : stepS VP σ ≡ vstate frm bl (VBlock.body b) (sets e (VBlock.params b) ws) m st
      s-eq = trans (step-eq {σ} {jumpS σ l as} refl (vm-runs Rn)) (jump-eq σ l as bq g)
      JA : JumpAt e m fs l as
      JA = record { rel = Run.rel Rn ; runs = Run.runs Rn ; slots = Run.slots Rn ; names = Run.names Rn ; D = Run.D Rn
                  ; jd = Run.defd Rn ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn ; at = Run.at Rn }
      T = jump-tail l as frm bl e m st fs {b} {ws} g BA JA lp lb
