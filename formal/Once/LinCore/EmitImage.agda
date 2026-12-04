-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Plan 0.159 R4 (g) D591: THE IMAGE'S FACTS, part 1 — a function's emitted
-- code has no entry instruction but its first: every instruction of its
-- parameters' copy-in and its body is not a `c-entry` (`entry-of? ≡ nothing`),
-- so the call's scan (`ft-go`) runs past every body to the entry it seeks.
-- By the emission helpers' generic `All Q` lemmas (`Forms.synQ`, `OpStep`'s
-- `toBuf-all`…), at `Q` = no entry.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.EmitImage (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool using (Bool; true; false; if_then_else_)
import Data.Bool
open import Data.Unit using (tt)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.VCode fmt using (module Machine; VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vcall; vcallc)
import Once.LinCore.VEmit
import Once.LinCore.VAlloc
import Once.LinCore.EmitAssemble
import Once.LinCore.EmitOp
import Once.SigOp.Info
import Once.LinCore.Core
import Data.List

open FlatMachine {FS} using (entry-of?)

-- an instruction no entry
NE : AbstractInstr → Set
NE x = entry-of? x ≡ nothing

ite : ∀ (b : Bool) {xs ys : AbstractTrace} → All NE xs → All NE ys → All NE (if b then xs else ys)
ite true  p q = p
ite false p q = q

module Body (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ldNE : ∀ {b} (v : Lit b) → NE (ldConst v))
            (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col
  module F = Once.LinCore.EmitAssemble.Forms fmt {FS} ldConst k B owner fb col
  module O = Once.LinCore.EmitOp.OpStep fmt {FS} ldConst k B owner fb col

  LN : O.LSQ NE
  LN = record { q-ld = λ _ _ → refl ; q-st = λ _ _ → refl ; q-sig = λ _ → refl }

  private
    syn : ∀ {i} → F.SynI i → All NE (insC i)
    syn = F.synQ {NE} (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) refl ldNE

    toB = O.toBuf-all LN
    fromB = O.fromBuf-all LN

    jumpNE : ∀ ps l as → All NE (jumpTo ps l as)
    jumpNE ps l as = ++⁺ (toB 0 (proj₁ (differ as (ps l)))) (++⁺ (fromB 0 (proj₂ (differ as (ps l)))) (refl ∷ []))

    retNE : ∀ j xs → All NE (retOut j xs)
    retNE j []       = []
    retNE j (n ∷ ns) = ++⁺ (ite (inReg n) (refl ∷ []) (refl ∷ refl ∷ [])) (retNE (suc j) ns)

  -- ★ an instruction's code
  insNE : ∀ i → All NE (insC i)
  insNE (vmov d s)         = syn (F.s-mov d s)
  insNE (vld d p j)        = syn (F.s-ld d p j)
  insNE (vaddr d p j)      = syn (F.s-addr d p j)
  insNE (valloc d j)       = syn (F.s-alloc d j)
  insNE (vfree p j)        = syn (F.s-free p j)
  insNE (vlit d v)         = syn (F.s-lit d v)
  insNE (vtag d t)         = syn (F.s-tag d t)
  insNE (vcode d ℓ)        = syn (F.s-code d ℓ)
  insNE (vnz d s)          = syn (F.s-nz d s)
  insNE (vst p j s)        = ++⁺ (F.base-Q {NE} (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) refl ldNE p)
                                 (ite (inReg s) (refl ∷ []) (refl ∷ refl ∷ []))
  insNE (vop s as rs)      =
    let kA = Once.LinCore.VEmit.Emit.kind fmt ldConst k (Once.SigOp.Info.SigOpInfo.baseA (Once.LinCore.Core.Sig.info s))
        kB = Once.LinCore.VEmit.Emit.kind fmt ldConst k (Once.SigOp.Info.SigOpInfo.conB (Once.LinCore.Core.Sig.info s))
        a  = Data.List.length as
    in ++⁺ (toB 0 as) (++⁺ (O.argC-all LN kA as) (++⁺ (O.ansC-all LN kB a) (refl ∷ O.outC-all LN kB a rs)))
  insNE (vcall f as rs)    = ++⁺ (++⁺ (toB 0 as) (refl ∷ refl ∷ [])) (refl ∷ fromB 0 rs)
  insNE (vcallc c w as rs) =
    F.get-Q {NE} (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) refl ldNE Input1 c
    ∷ refl ∷ refl ∷ refl ∷ ++⁺ (++⁺ (toB 0 as) (refl ∷ refl ∷ [])) (refl ∷ fromB 0 rs)

  -- ★ a code's
  codeNE : ∀ ps m c → All NE (proj₁ (codeC ps m c))
  codeNE ps m (i ⨾ c)             = ++⁺ (insNE i) (codeNE ps m c)
  codeNE ps m (jmp l as)          = jumpNE ps l as
  codeNE ps m (brt t l₀ a₀ l₁ a₁) =
    ++⁺ (ite (inReg t) (refl ∷ refl ∷ []) (refl ∷ [])) (refl ∷ refl ∷ ++⁺ (jumpNE ps l₁ a₁) (refl ∷ jumpNE ps l₀ a₀))
  codeNE ps m (ret xs)            = refl ∷ ++⁺ (retNE 0 xs) (refl ∷ [])
  codeNE ps m leave               = refl ∷ []

  -- ★ the blocks', the parameters' copy-in, a body's
  blocksNE : ∀ ps l m bs → All NE (blocksC ps l m bs)
  blocksNE ps l m []       = []
  blocksNE ps l m (b ∷ bs) = refl ∷ ++⁺ (codeNE ps m (VBlock.body b)) (blocksNE ps (suc l) _ bs)

  paramsNE : ∀ j ns → All NE (paramsIn j ns)
  paramsNE j []       = []
  paramsNE j (n ∷ ns) = ++⁺ (F.into-Q {NE} (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) refl ldNE n _) (paramsNE (suc j) ns)

  bodyNE : ∀ f → All NE (bodyC f)
  bodyNE f = ++⁺ (codeNE _ _ (VFun.entry f)) (blocksNE _ 0 _ (VFun.blocks f))

----------------------------------------------------------------------
-- ★★ (D592) THE ENTRIES: the call's scan finds a function where `findFn` does, its code there
----------------------------------------------------------------------

open FlatMachine {FS} using (ft-go; ft-at; ft-match; find-entry; ft-go-++-miss)
open import Once.LinCore.EmitFlat {FS} using (At; At-++ˡ; At-++ʳ; At-∷)
open import Once.CCC.Label using (_≟ᴱ_; _≡ᵇᴱ_)
open import Relation.Nullary using (does)
open import Data.Maybe using (Maybe; just)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂; subst)
import Data.Nat.Properties
import Once.LinCore.VCheckSound
import Data.Nat

-- a trace with no entry: the scan misses
ne-go : ∀ {q} xs i → All NE xs → ft-go xs q i ≡ nothing
ne-go []       i []       = refl
ne-go {q} (x ∷ xs) i (p ∷ ps) = trans (cong (λ mo → ft-at mo xs q i) p) (ne-go xs (suc i) ps)

module Entries (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ldNE : ∀ {b} (v : Lit b) → NE (ldConst v))
               (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (funC; funsC; progC; bufOf; frOf; colOf; module InFun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  -- a function's code but its entry: no entry
  restNE : ∀ f → All NE (Data.List.drop 1 (funC f))
  restNE f = refl ∷ refl ∷ ++⁺ (B.paramsNE 0 (VFun.params f)) (B.bodyNE f)
    where module B = Body ldConst k ldNE (VFun.name f) (bufOf f) (frOf f) (colOf f)

  private
    len-funC : ∀ f → Data.List.length (funC f) ≡ suc (Data.List.length (Data.List.drop 1 (funC f)))
    len-funC f = refl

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
        bm  = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) mainF
        L   = Data.List.length bm
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        at₁ = subst (λ p → At img p (funsC VP)) (Data.Nat.Properties.+-comm 1 L) (At-++ʳ img 1 bm (funsC VP) at₀)
        r   = entry-go {img} q VP (L + 1) e at₁
        mB  = Body.bodyNE ldConst k ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) mainF
    in proj₁ r , trans (ft-go-++-miss bm (funsC VP) q 1 (ne-go bm 1 mB)) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

----------------------------------------------------------------------
-- ★★ (D593) THE LABELS, part 1: a code's output has no label but its branches' stubs (`lab m′`, `m′` at least
-- the counter it starts from), and its counter only grows
----------------------------------------------------------------------

open FlatMachine {FS} using (label-of?)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_)
open import Data.Nat using (_≤_)

-- an instruction not label `L`
record NL (L : LabelId) (x : AbstractInstr) : Set where
  constructor nl
  field nl-f : ∀ m → label-of? x ≡ just m → (m ≡ᵇᴵ L) ≡ false

iteL : ∀ {L} (b : Bool) {xs ys : AbstractTrace} → All (NL L) xs → All (NL L) ys → All (NL L) (if b then xs else ys)
iteL true  p q = p
iteL false p q = q

module Labels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ)
              (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (L : LabelId) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col
  module F = Once.LinCore.EmitAssemble.Forms fmt {FS} ldConst k B owner fb col
  module O = Once.LinCore.EmitOp.OpStep fmt {FS} ldConst k B owner fb col

  private
    no : ∀ {x} → label-of? x ≡ nothing → NL L x
    no e = nl (λ m q → absurd m (trans (sym e) q))
      where
        absurd : ∀ m → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
        absurd m ()

    LL : O.LSQ (NL L)
    LL = record { q-ld = λ _ _ → no refl ; q-st = λ _ _ → no refl ; q-sig = λ _ → no refl }

    syn : ∀ {i} → F.SynI i → All (NL L) (insC i)
    syn = F.synQ {NL L} (λ _ _ → no refl) (λ _ _ → no refl) (λ _ → no refl) (λ _ → no refl) (no refl) (λ v → no (ldNL v))

    toB = O.toBuf-all LL
    fromB = O.fromBuf-all LL

  retNL : ∀ j xs → All (NL L) (retOut j xs)
  retNL j []       = []
  retNL j (n ∷ ns) = ++⁺ (iteL (inReg n) (no refl ∷ []) (no refl ∷ no refl ∷ [])) (retNL (suc j) ns)

  jumpNL : ∀ ps l as → All (NL L) (jumpTo ps l as)
  jumpNL ps l as = ++⁺ (toB 0 (proj₁ (differ as (ps l)))) (++⁺ (fromB 0 (proj₂ (differ as (ps l)))) (no refl ∷ []))

  insNL : ∀ i → All (NL L) (insC i)
  insNL (vmov d s)         = syn (F.s-mov d s)
  insNL (vld d p j)        = syn (F.s-ld d p j)
  insNL (vaddr d p j)      = syn (F.s-addr d p j)
  insNL (valloc d j)       = syn (F.s-alloc d j)
  insNL (vfree p j)        = syn (F.s-free p j)
  insNL (vlit d v)         = syn (F.s-lit d v)
  insNL (vtag d t)         = syn (F.s-tag d t)
  insNL (vcode d ℓ)        = syn (F.s-code d ℓ)
  insNL (vnz d s)          = syn (F.s-nz d s)
  insNL (vst p j s)        = ++⁺ (F.base-Q {NL L} (λ _ _ → no refl) (λ _ _ → no refl) (λ _ → no refl) (λ _ → no refl) (no refl) (λ v → no (ldNL v)) p)
                                 (iteL (inReg s) (no refl ∷ []) (no refl ∷ no refl ∷ []))
  insNL (vop s as rs)      =
    let kA = Once.LinCore.VEmit.Emit.kind fmt ldConst k (Once.SigOp.Info.SigOpInfo.baseA (Once.LinCore.Core.Sig.info s))
        kB = Once.LinCore.VEmit.Emit.kind fmt ldConst k (Once.SigOp.Info.SigOpInfo.conB (Once.LinCore.Core.Sig.info s))
        a  = Data.List.length as
    in ++⁺ (toB 0 as) (++⁺ (O.argC-all LL kA as) (++⁺ (O.ansC-all LL kB a) (no refl ∷ O.outC-all LL kB a rs)))
  insNL (vcall f as rs)    = ++⁺ (++⁺ (toB 0 as) (no refl ∷ no refl ∷ [])) (no refl ∷ fromB 0 rs)
  insNL (vcallc c w as rs) =
    F.get-Q {NL L} (λ _ _ → no refl) (λ _ _ → no refl) (λ _ → no refl) (λ _ → no refl) (no refl) (λ v → no (ldNL v)) Input1 c
    ∷ no refl ∷ no refl ∷ no refl ∷ ++⁺ (++⁺ (toB 0 as) (no refl ∷ no refl ∷ [])) (no refl ∷ fromB 0 rs)

  -- ★ a code from counter `m`: no label `L`, when `L` is no stub from `m` on; its counter past `m`
  codeNL : ∀ ps m c → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false) → All (NL L) (proj₁ (codeC ps m c))
  codeNL ps m (i ⨾ c)             h = ++⁺ (insNL i) (codeNL ps m c h)
  codeNL ps m (jmp l as)          h = jumpNL ps l as
  codeNL ps m (brt t l₀ a₀ l₁ a₁) h =
    ++⁺ (iteL (inReg t) (no refl ∷ no refl ∷ []) (no refl ∷ []))
        (no refl ∷ no refl ∷ ++⁺ (jumpNL ps l₁ a₁) (nl stub ∷ jumpNL ps l₀ a₀))
    where
      stub : ∀ m′ → just (lab m) ≡ just m′ → (m′ ≡ᵇᴵ L) ≡ false
      stub m′ refl = h m Data.Nat.Properties.≤-refl
  codeNL ps m (ret xs)            h = no refl ∷ ++⁺ (retNL 0 xs) (no refl ∷ [])
  codeNL ps m leave               h = no refl ∷ []

  code-m : ∀ ps m c → m ≤ proj₂ (codeC ps m c)
  code-m ps m (i ⨾ c)             = code-m ps m c
  code-m ps m (jmp l as)          = Data.Nat.Properties.≤-refl
  code-m ps m (brt t l₀ a₀ l₁ a₁) = Data.Nat.Properties.n≤1+n m
  code-m ps m (ret xs)            = Data.Nat.Properties.≤-refl
  code-m ps m leave               = Data.Nat.Properties.≤-refl

----------------------------------------------------------------------
-- ★ (D594) the labels apart: `labOf` is injective (an owner's path keeps a function's labels off a closure's)
----------------------------------------------------------------------

open import Once.CCC.Label using (mkLabelId; module LabelId; e-fn; e-thunk; ≡ᵇᴵ-true)
open Once.LinCore.VEmit fmt using (labOf)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.List.Properties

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

open FlatMachine {FS} using (fl-go; fl-at; fl-label-match; find-label; fl-go-++-miss)
open import Once.CCC.Label using (≡ᵇᴵ-refl)

-- a trace with no label `L`: the scan misses
nl-go : ∀ {L} xs i → All (NL L) xs → fl-go xs L i ≡ nothing
nl-go []       i []       = refl
nl-go {L} (x ∷ xs) i (p ∷ ps) = go (label-of? x) refl
  where
    go : ∀ mo → label-of? x ≡ mo → fl-at mo xs L i ≡ nothing
    go nothing  e = nl-go xs (suc i) ps
    go (just m) e = trans (cong (λ b → fl-label-match b xs L i) (NL.nl-f p m e)) (nl-go xs (suc i) ps)

module BlockLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ)
                   (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
                   (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col

  -- the blocks from label `l`, counter `m`: no label `L`, when no block label and no stub from `m` is `L`
  blocksNL : ∀ L ps l m bs → (∀ l′ → l ≤ l′ → (lab l′ ≡ᵇᴵ L) ≡ false) → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false)
           → All (NL L) (blocksC ps l m bs)
  blocksNL L ps l m []       hl hm = []
  blocksNL L ps l m (b ∷ bs) hl hm =
    nl (λ m′ e → hd m′ e) ∷ ++⁺ (Labels.codeNL ldConst k ldNL owner B fb col L ps m (VBlock.body b) hm)
                             (blocksNL L ps (suc l) _ bs (λ l′ q → hl l′ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n l) q))
                                (λ m′ q → hm m′ (Data.Nat.Properties.≤-trans (Labels.code-m ldConst k ldNL owner B fb col L ps m (VBlock.body b)) q)))
    where
      hd : ∀ m′ → just (lab l) ≡ just m′ → (m′ ≡ᵇᴵ L) ≡ false
      hd m′ refl = hl l Data.Nat.Properties.≤-refl

  -- ★ block `j` from label `l`: the scan for its label `t = l + j` lands on it, its code after
  blocks-go : ∀ {img} ps l m bs j t {b} pc → Once.LinCore.VAlloc.blockAt fmt bs j ≡ just b → l + j ≡ t
            → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false)
            → At img pc (blocksC ps l m bs)
            → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m bs) (lab t) pc ≡ just pcB
                × At img pcB (instr-ctrl (c-label (lab t)) ∷ proj₁ (codeC ps labB (VBlock.body b)))
  blocks-go {img} ps l m (b ∷ bs) zero t pc refl e hm at =
    let tl : t ≡ l
        tl = trans (sym e) (Data.Nat.Properties.+-identityʳ l)
        r  = codeC ps m (VBlock.body b)
    in pc , m
       , cong (λ x → fl-label-match x (proj₁ r ++ blocksC ps (suc l) (proj₂ r) bs) (lab t) pc)
              (subst (λ z → (lab z ≡ᵇᴵ lab t) ≡ true) tl (≡ᵇᴵ-refl (lab t)))
       , subst (λ z → At img pc (instr-ctrl (c-label (lab z)) ∷ proj₁ r)) (sym tl)
               (At-++ˡ img pc (instr-ctrl (c-label (lab l)) ∷ proj₁ r) (blocksC ps (suc l) (proj₂ r) bs) at)
  blocks-go {img} ps l m (b′ ∷ bs) (suc j) t pc e q hm at =
    let r   = codeC ps m (VBlock.body b′)
        R   = proj₁ r
        lt  : l Data.Nat.< t
        lt  = subst (l Data.Nat.<_) q (Data.Nat.Properties.m<m+n l (Data.Nat.s≤s Data.Nat.z≤n))
        ne  : (lab l ≡ᵇᴵ lab t) ≡ false
        ne  = labOf-apart owner owner l t (inj₂ (Data.Nat.Properties.<⇒≢ lt))
        miss = nl-go R (suc pc) (Labels.codeNL ldConst k ldNL owner B fb col (lab t) ps m (VBlock.body b′) hm)
        q′  : suc l + j ≡ t
        q′  = trans (sym (Data.Nat.Properties.+-suc l j)) q
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (Labels.code-m ldConst k ldNL owner B fb col (lab t) ps m (VBlock.body b′)) le)
        at₁ : At img (suc pc) (R ++ blocksC ps (suc l) (proj₂ r) bs)
        at₁ = At-∷ img pc _ (R ++ blocksC ps (suc l) (proj₂ r) bs) at
        at₂ = subst (λ p → At img p (blocksC ps (suc l) (proj₂ r) bs)) (Data.Nat.Properties.+-comm (suc pc) (Data.List.length R))
                    (At-++ʳ img (suc pc) R (blocksC ps (suc l) (proj₂ r) bs) at₁)
        IH  = blocks-go {img} ps (suc l) (proj₂ r) bs j t (Data.List.length R + suc pc) e q′ hm′ at₂
    in proj₁ IH , proj₁ (proj₂ IH)
       , trans (cong (λ x → fl-label-match x (R ++ blocksC ps (suc l) (proj₂ r) bs) (lab t) pc) ne)
           (trans (fl-go-++-miss R (blocksC ps (suc l) (proj₂ r) bs) (lab t) (suc pc) miss) (proj₁ (proj₂ (proj₂ IH))))
       , proj₂ (proj₂ (proj₂ IH))

  -- the parameters' copy-in: no label
  paramsNL : ∀ L j ns → All (NL L) (paramsIn j ns)
  paramsNL L j []       = []
  paramsNL L j (n ∷ ns) =
    ++⁺ (Labels.F.into-Q ldConst k ldNL owner B fb col L {NL L} (λ _ _ → nl (λ m ())) (λ _ _ → nl (λ m ())) (λ _ → nl (λ m ()))
           (λ _ → nl (λ m ())) (nl (λ m ())) (λ v → nl (λ m q → absurd (trans (sym (ldNL v)) q))) n _)
        (paramsNL L (suc j) ns)
    where
      absurd : ∀ {m} → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
      absurd ()

-- a block found: its index below the blocks' count
blockAt-< : ∀ bs t {b} → Once.LinCore.VAlloc.blockAt fmt bs t ≡ just b → t Data.Nat.< Data.List.length bs
blockAt-< (b ∷ bs) zero    e = Data.Nat.s≤s Data.Nat.z≤n
blockAt-< (b ∷ bs) (suc t) e = Data.Nat.s≤s (blockAt-< bs t e)

----------------------------------------------------------------------
-- ★★ (D596) the block labels over the image: main's body and the earlier functions hold none of the running
-- function's labels (other owners); in its own code the entry's stubs are past its blocks
----------------------------------------------------------------------

open import Once.CCC.Label using (≡ᵇᴱ-true; ≡ᵇᴱ-refl)

module FunLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ)
                 (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing) (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (funC; funsC; progC; bufOf; frOf; colOf; module InFun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  module IF (f : VFun ℕ) = InFun (VFun.name f) (bufOf f) (frOf f) (colOf f)
  module BL (f : VFun ℕ) = BlockLabels ldConst k ldNL (VFun.name f) (bufOf f) (frOf f) (colOf f)
  module LB (f : VFun ℕ) (L : LabelId) = Labels ldConst k ldNL (VFun.name f) (bufOf f) (frOf f) (colOf f) L

  psOf : VFun ℕ → ℕ → List ℕ
  psOf f = IF.paramsAt f (VFun.blocks f)

  -- ★ a function of another owner: none of `o`'s labels
  bodyNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (IF.bodyC g g)
  bodyNL-other g o t ne =
    ++⁺ (LB.codeNL g (labOf o t) (psOf g) (Data.List.length (VFun.blocks g)) (VFun.entry g) (λ m′ _ → ap m′))
        (BL.blocksNL g (labOf o t) (psOf g) 0 _ (VFun.blocks g) (λ l′ _ → ap l′) (λ m′ _ → ap m′))
    where
      ap : ∀ x → (labOf (VFun.name g) x ≡ᵇᴵ labOf o t) ≡ false
      ap x = labOf-apart (VFun.name g) o x t (inj₁ ne)

  funNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (funC g)
  funNL-other g o t ne =
    nl (λ m ()) ∷ nl (λ m ()) ∷ nl (λ m ()) ∷ ++⁺ (BL.paramsNL g (labOf o t) 0 (VFun.params g)) (bodyNL-other g o t ne)

  -- ★ the running function's own body: the scan for block `t` lands on it
  body-go : ∀ {img} f t {b} pc → Once.LinCore.VAlloc.blockAt fmt (VFun.blocks f) t ≡ just b → At img pc (IF.bodyC f f)
          → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (IF.bodyC f f) (labOf (VFun.name f) t) pc ≡ just pcB
              × At img pcB (instr-ctrl (c-label (labOf (VFun.name f) t)) ∷ proj₁ (IF.codeC f (psOf f) labB (VBlock.body b)))
  body-go {img} f t {b} pc e at =
    let bs  = VFun.blocks f
        n   = Data.List.length bs
        L   = labOf (VFun.name f) t
        r   = IF.codeC f (psOf f) n (VFun.entry f)
        E   = proj₁ r
        tn  = blockAt-< bs t e
        hm  : ∀ m′ → n ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm m′ le = labOf-apart (VFun.name f) (VFun.name f) m′ t
                     (inj₂ (λ q → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans tn le) (sym q)))
        miss = nl-go E pc (LB.codeNL f L (psOf f) n (VFun.entry f) hm)
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (LB.code-m f L (psOf f) n (VFun.entry f)) le)
        at₁ = subst (λ p → At img p (IF.blocksC f (psOf f) 0 (proj₂ r) bs)) (Data.Nat.Properties.+-comm pc (Data.List.length E))
                    (At-++ʳ img pc E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) at)
        G   = BL.blocks-go f {img} (psOf f) 0 (proj₂ r) bs t t (Data.List.length E + pc) e refl hm′ at₁
    in proj₁ G , proj₁ (proj₂ G)
       , trans (fl-go-++-miss E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) L pc miss) (proj₁ (proj₂ (proj₂ G)))
       , proj₂ (proj₂ (proj₂ G))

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
  label-go : ∀ {img} o fs pc {F} t {b} → findFn fs o ≡ just F → Once.LinCore.VAlloc.blockAt fmt (VFun.blocks F) t ≡ just b
           → At img pc (funsC fs)
           → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC fs) (labOf o t) pc ≡ just pcB
               × At img pcB (instr-ctrl (c-label (labOf o t)) ∷ proj₁ (IF.codeC F (psOf F) labB (VBlock.body b)))
  label-go {img} o (f ∷ fs) pc {F} t {b} e eb at = go (does (VFun.name f ≟ᴱ o)) refl e
    where
      L = labOf o t
      go : ∀ x → does (VFun.name f ≟ᴱ o) ≡ x → (if x then just f else findFn fs o) ≡ just F
         → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC (f ∷ fs)) L pc ≡ just pcB
             × At img pcB (instr-ctrl (c-label L) ∷ proj₁ (IF.codeC F (psOf F) labB (VBlock.body b)))
      go true d refl =
        let no  : VFun.name f ≡ o
            no  = ≡ᵇᴱ-true (VFun.name f) o d
            P   = IF.paramsIn f 0 (VFun.params f)
            Bd  = IF.bodyC f f
            R   = funsC fs
            at₁ : At img (suc (suc (suc pc))) (P ++ Bd)
            at₁ = At-∷ img (suc (suc pc)) _ (P ++ Bd) (At-∷ img (suc pc) _ _ (At-∷ img pc _ _ (At-++ˡ img pc (funC f) R at)))
            at₂ = subst (λ p → At img p Bd) (Data.Nat.Properties.+-comm (suc (suc (suc pc))) (Data.List.length P))
                        (At-++ʳ img (suc (suc (suc pc))) P Bd at₁)
            G   = body-go {img} f t (Data.List.length P + suc (suc (suc pc))) eb at₂
            sc  : fl-go (funsC (f ∷ fs)) (labOf (VFun.name f) t) pc ≡ just (proj₁ G)
            sc  = trans (cong (λ z → fl-go z (labOf (VFun.name f) t) (suc (suc (suc pc)))) (Data.List.Properties.++-assoc P Bd R))
                    (trans (fl-go-++-miss P (Bd ++ R) (labOf (VFun.name f) t) (suc (suc (suc pc)))
                              (nl-go P (suc (suc (suc pc))) (BL.paramsNL f (labOf (VFun.name f) t) 0 (VFun.params f))))
                           (fl-go-++-hit Bd R (labOf (VFun.name f) t) _ _ (proj₁ (proj₂ (proj₂ G)))))
        in proj₁ G , proj₁ (proj₂ G)
           , subst (λ z → fl-go (funsC (f ∷ fs)) (labOf z t) pc ≡ just (proj₁ G)) no sc
           , subst (λ z → At img (proj₁ G) (instr-ctrl (c-label (labOf z t)) ∷ _)) no (proj₂ (proj₂ (proj₂ G)))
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
          → Once.LinCore.VAlloc.blockAt fmt (VFun.blocks F) t ≡ just b
          → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf o t) ≡ just pcB
              × At (progC mainF VP) pcB (instr-ctrl (c-label (labOf o t)) ∷ proj₁ (IF.codeC F (psOf F) labB (VBlock.body b)))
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
  labelAt-main : ∀ mainF VP t {b} → Once.LinCore.VAlloc.blockAt fmt (VFun.blocks mainF) t ≡ just b
               → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf (VFun.name mainF) t) ≡ just pcB
                   × At (progC mainF VP) pcB (instr-ctrl (c-label (labOf (VFun.name mainF) t)) ∷ proj₁ (IF.codeC mainF (psOf mainF) labB (VBlock.body b)))
  labelAt-main mainF VP t eb =
    let img = progC mainF VP
        bm  = IF.bodyC mainF mainF
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        G   = body-go {img} mainF t 1 eb (At-++ˡ img 1 bm (funsC VP) at₀)
    in proj₁ G , proj₁ (proj₂ G)
       , fl-go-++-hit bm (funsC VP) (labOf (VFun.name mainF) t) 1 _ (proj₁ (proj₂ (proj₂ G)))
       , proj₂ (proj₂ (proj₂ G))

----------------------------------------------------------------------
-- ★★ (D601) LABELS COUNTED: a label occurring once is where the scan lands
----------------------------------------------------------------------

open FlatMachine {FS} using (fetch)

bit : Bool → ℕ
bit true  = 1
bit false = 0

labN : Maybe LabelId → LabelId → ℕ
labN nothing  L = 0
labN (just m) L = bit (m ≡ᵇᴵ L)

-- how often label `L` stands in a trace
cnt : LabelId → AbstractTrace → ℕ
cnt L []       = 0
cnt L (x ∷ xs) = labN (label-of? x) L + cnt L xs

cnt-++ : ∀ L xs ys → cnt L (xs ++ ys) ≡ cnt L xs + cnt L ys
cnt-++ L []       ys = refl
cnt-++ L (x ∷ xs) ys = trans (cong (labN (label-of? x) L +_) (cnt-++ L xs ys))
                             (sym (Data.Nat.Properties.+-assoc (labN (label-of? x) L) (cnt L xs) (cnt L ys)))

-- a trace with no label `L`: none counted
cnt-NL : ∀ L xs → All (NL L) xs → cnt L xs ≡ 0
cnt-NL L []       []       = refl
cnt-NL L (x ∷ xs) (p ∷ ps) = trans (cong (_+ cnt L xs) (go (label-of? x) refl)) (cnt-NL L xs ps)
  where
    go : ∀ mo → label-of? x ≡ mo → labN mo L ≡ 0
    go nothing  e = refl
    go (just m) e = cong bit (NL.nl-f p m e)

private
  lab-x : ∀ {x L} → x ≡ instr-ctrl (c-label L) → labN (label-of? x) L ≡ 1
  lab-x {L = L} refl = cong bit (≡ᵇᴵ-refl L)

  le-+ : ∀ a b → 1 ≤ b → 1 Data.Nat.≤ a + b
  le-+ a b le = Data.Nat.Properties.≤-trans le (Data.Nat.Properties.m≤n+m b a)

-- a label standing there: counted
cnt-at : ∀ L xs p → fetch xs p ≡ just (instr-ctrl (c-label L)) → 1 ≤ cnt L xs
cnt-at L (x ∷ xs) zero    e = subst (λ n → 1 ≤ n + cnt L xs) (sym (lab-x (just-inj e))) (Data.Nat.s≤s Data.Nat.z≤n)
  where
    just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
    just-inj refl = refl
cnt-at L (x ∷ xs) (suc p) e = le-+ (labN (label-of? x) L) (cnt L xs) (cnt-at L xs p e)

-- ★ a label standing once: the scan from `i` lands where it stands
cnt-find : ∀ L xs i p → cnt L xs ≤ 1 → fetch xs p ≡ just (instr-ctrl (c-label L)) → fl-go xs L i ≡ just (i + p)
cnt-find L (x ∷ xs) i zero e₁ e = trans (go (label-of? x) refl (cong label-of? (just-inj e))) (cong just (sym (Data.Nat.Properties.+-identityʳ i)))
  where
    just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
    just-inj refl = refl
    go : ∀ mo → label-of? x ≡ mo → mo ≡ just L → fl-at mo xs L i ≡ just i
    go (just m) _ refl = cong (λ b → fl-label-match b xs L i) (≡ᵇᴵ-refl L)
cnt-find L (x ∷ xs) i (suc p) c e = go (label-of? x) refl
  where
    rest : fl-go xs L (suc i) ≡ just (i + suc p)
    rest = trans (cnt-find L xs (suc i) p (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt L xs) (labN (label-of? x) L)) c) e)
                 (cong just (sym (Data.Nat.Properties.+-suc i p)))
    one : 1 ≤ cnt L xs
    one = cnt-at L xs p e
    go : ∀ mo → label-of? x ≡ mo → fl-at mo xs L i ≡ just (i + suc p)
    go nothing  _ = rest
    go (just m) q = match (m ≡ᵇᴵ L) refl
      where
        match : ∀ b → (m ≡ᵇᴵ L) ≡ b → fl-label-match b xs L i ≡ just (i + suc p)
        match false _ = rest
        match true  d = ⊥-elim′ (Data.Nat.Properties.<-irrefl refl
                          (Data.Nat.Properties.≤-trans (Data.Nat.s≤s one)
                            (subst (λ n → n + cnt L xs ≤ 1) (trans (cong (λ mo → labN mo L) q) (cong bit d)) c)))
          where
            ⊥-elim′ : ⊥ → fl-label-match true xs L i ≡ just (i + suc p)
            ⊥-elim′ ()

-- how often `t` stands among `a, a+1, …, a+n-1`
cntI : ℕ → ℕ → ℕ → ℕ
cntI t a zero    = 0
cntI t a (suc n) = bit (a Data.Nat.≡ᵇ t) + cntI t (suc a) n

cntI-split : ∀ t a n₁ n₂ → cntI t a (n₁ + n₂) ≡ cntI t a n₁ + cntI t (a + n₁) n₂
cntI-split t a zero     n₂ = cong (λ x → cntI t x n₂) (sym (Data.Nat.Properties.+-identityʳ a))
cntI-split t a (suc n₁) n₂ =
  trans (cong (bit (a Data.Nat.≡ᵇ t) +_) (trans (cntI-split t (suc a) n₁ n₂) (cong (λ x → cntI t (suc a) n₁ + cntI t x n₂) (sym (Data.Nat.Properties.+-suc a n₁)))))
        (sym (Data.Nat.Properties.+-assoc (bit (a Data.Nat.≡ᵇ t)) (cntI t (suc a) n₁) (cntI t (a + suc n₁) n₂)))

private
  bit-≡ᵇ-past : ∀ t a → t Data.Nat.< a → bit (a Data.Nat.≡ᵇ t) ≡ 0
  bit-≡ᵇ-past t a lt = cong bit (Once.LinCore.VCheckSound.neb fmt (λ q → Data.Nat.Properties.<-irrefl (sym q) lt))

cntI-past : ∀ t a n → t Data.Nat.< a → cntI t a n ≡ 0
cntI-past t a zero    lt = refl
cntI-past t a (suc n) lt = trans (cong (_+ cntI t (suc a) n) (bit-≡ᵇ-past t a lt)) (cntI-past t (suc a) n (Data.Nat.Properties.m<n⇒m<1+n lt))

-- ★ `t` once at most
cntI-≤1 : ∀ t a n → cntI t a n ≤ 1
cntI-≤1 t a zero    = Data.Nat.z≤n
cntI-≤1 t a (suc n) = go (a Data.Nat.≡ᵇ t) refl
  where
    go : ∀ b → (a Data.Nat.≡ᵇ t) ≡ b → bit (a Data.Nat.≡ᵇ t) + cntI t (suc a) n ≤ 1
    go true  e = subst (λ x → bit x + cntI t (suc a) n ≤ 1) (sym e)
                   (subst (λ x → 1 + x ≤ 1) (sym (cntI-past t (suc a) n (Data.Nat.s≤s (Data.Nat.Properties.≤-reflexive
                      (sym (Data.Nat.Properties.≡ᵇ⇒≡ a t (subst Data.Bool.T (sym e) tt))))))) Data.Nat.Properties.≤-refl)
    go false e = subst (λ x → bit x + cntI t (suc a) n ≤ 1) (sym e) (cntI-≤1 t (suc a) n)

module Counts (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ)
              (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (t : ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col
  module LB = Labels ldConst k ldNL owner B fb col (lab t)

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

  private
    pre0 : ∀ b (A₁ A₂ : AbstractTrace) → cnt L A₁ ≡ 0 → cnt L A₂ ≡ 0 → cnt L (if b then A₁ else A₂) ≡ 0
    pre0 true  A₁ A₂ p q = p
    pre0 false A₁ A₂ p q = q

  -- ★ a code from counter `m`: its out-counter `m + d`, and `L` counted at most as `t` among `m … m+d-1`
  codeCnt : ∀ ps m c → Σ ℕ λ d → proj₂ (codeC ps m c) ≡ m + d × cnt L (proj₁ (codeC ps m c)) ≤ cntI t m d
  codeCnt ps m (i ⨾ c) =
    let r = codeCnt ps m c
    in proj₁ r , proj₁ (proj₂ r)
       , subst (_≤ cntI t m (proj₁ r))
           (sym (trans (cnt-++ L (insC i) (proj₁ (codeC ps m c))) (cong (_+ cnt L (proj₁ (codeC ps m c))) (cnt-NL L (insC i) (LB.insNL i)))))
           (proj₂ (proj₂ r))
  codeCnt ps m (jmp l as) = 0 , sym (Data.Nat.Properties.+-identityʳ m)
                            , Data.Nat.Properties.≤-reflexive (cnt-NL L (jumpTo ps l as) (LB.jumpNL ps l as))
  codeCnt ps m (brt x l₀ a₀ l₁ a₁) =
    1 , sym (Data.Nat.Properties.+-comm m 1)
    , subst (_≤ bit (m Data.Nat.≡ᵇ t) + 0) (sym e) (Data.Nat.Properties.+-monoˡ-≤ 0 (lab-bit m))
    where
      Pre = if inReg x then instr-store (gp x) (p-slot 0) ∷ lea-slot 0 ∷ [] else lea-slot (sl x) ∷ []
      J₁ = jumpTo ps l₁ a₁
      J₀ = jumpTo ps l₀ a₀
      S  = instr-ctrl (c-label (lab m))
      e : cnt L (Pre ++ mov-to-input ∷ instr-ctrl (c-branch-tag-zero (lab m)) ∷ J₁ ++ S ∷ J₀) ≡ bit (lab m ≡ᵇᴵ L) + 0
      e = trans (cnt-++ L Pre (mov-to-input ∷ instr-ctrl (c-branch-tag-zero (lab m)) ∷ J₁ ++ S ∷ J₀))
            (cong₂ _+_ (pre0 (inReg x) _ _ refl refl)
              (trans (cnt-++ L J₁ (S ∷ J₀))
                (cong₂ _+_ (cnt-NL L J₁ (LB.jumpNL ps l₁ a₁)) (cong (bit (lab m ≡ᵇᴵ L) +_) (cnt-NL L J₀ (LB.jumpNL ps l₀ a₀))))))
  codeCnt ps m (ret xs) = 0 , sym (Data.Nat.Properties.+-identityʳ m)
                          , Data.Nat.Properties.≤-reflexive (cnt-NL L (restore-input B ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ []) (nl (λ m′ ()) ∷ ++⁺ (LB.retNL 0 xs) (nl (λ m′ ()) ∷ [])))
  codeCnt ps m leave = 0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.z≤n

  private
    swap4 : ∀ a b c d → a + (b + (c + d)) ≡ (a + c) + (b + d)
    swap4 a b c d = trans (cong (a +_) (trans (sym (Data.Nat.Properties.+-assoc b c d))
                                         (trans (cong (_+ d) (Data.Nat.Properties.+-comm b c)) (Data.Nat.Properties.+-assoc c b d))))
                          (sym (Data.Nat.Properties.+-assoc a c (b + d)))

  -- ★ the blocks from label `l`, counter `m`: `L` counted at most as `t` among the labels `l …` and the stubs `m …`
  blocksCnt : ∀ ps l m bs → Σ ℕ λ d → cnt L (blocksC ps l m bs) ≤ cntI t l (Data.List.length bs) + cntI t m d
  blocksCnt ps l m []       = 0 , Data.Nat.z≤n
  blocksCnt ps l m (b ∷ bs) =
    let r   = codeC ps m (VBlock.body b)
        C   = codeCnt ps m (VBlock.body b)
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
        e   = codeC ps n (VFun.entry f)
        E   = codeCnt ps n (VFun.entry f)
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
