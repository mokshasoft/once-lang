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
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)
import Data.Nat.Properties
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
