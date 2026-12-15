-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.SymbolsAny (was `VImgSymF`, T4b) — plan 0.159 (D743 item 7, D535's `SymInv` for
-- the --vcode image): ★ THE EMISSION'S SYMBOL FACTS, for ANY main and
-- functions (no program evaluated, D700). Over the image
-- `c-start (frOf mainF) … ∷ tailOf mainF VP` (`ImageSyms.Inv.image`'s
-- spelling at `frOf mainF`/`tailOf mainF VP`):
--
--   * labels: a function's labels are its own (`labOf` its name: its
--     blocks' and its one branch stub's, `VCode.Emit.ImageFacts.CodeQ.codeQ` at the
--     stub), so `jl` where it is named `e-fn (nameOf j)`; a function whose
--     code has no blocks and no branch (`NB`, a trampoline's) has none;
--   * labels apart: each label of the image counted once at most
--     (`VCode.Emit.ImageFacts.ImageCnt.imageCnt`, names unique), so distinct (`dst-of`);
--   * entries: one per function, its name (`VCode.Emit.ImageFacts.Entries.restNE`),
--     main none (`Body.bodyNE`);
--   * jumps: every jump of a function names a label it defines: a block's
--     (`targetsF`: the block is there, so its label) or the branch's stub,
--     defined in the same code (`CovP`); the instructions' own code jumps
--     nowhere (`insJ`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.VCode.Image.SymbolsAny (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_; s≤s; z≤n; _≡ᵇ_)
open import Data.Nat.Properties using (≤-trans; m≤n+m; +-identityʳ; +-suc)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; _≡ᵇᴵ_; ≡ᵇᴵ-refl)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)
open import Once.LinCore.VCode.Check.Soundness fmt using (tgtOK; tgt-at; codeT; targetsF)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (LdC; module E)
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Once.LinCore.Lower fmt bw using (nameOf; jl)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.Jumps fmt ans bw using (jump-of; Jmps; Jmps-++; NoJ; Jmps-nj; module Closed)
open import Once.LinCore.Machine.LabelCount {FS} using (cnt; labN; bit)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.Op
import Once.LinCore.VCode.Emit.ParallelMove

open FlatMachine {FS} using (label-of?; entry-of?)
open LabsC {FS} using (Labs; Labs-++; Ents; Ents-++)
open Closed {FS} using (Cov; cov-++; in-pre; in-suf)

------------------------------------------------------------------------
-- ★ the predicates
------------------------------------------------------------------------

-- no label; no jump
NL0 : AbstractInstr → Set
NL0 x = label-of? x ≡ nothing

NJ : AbstractInstr → Set
NJ x = jump-of x ≡ nothing

-- a label of a block's (`jl`), an instruction's label one
JLs : LabelId → Set
JLs l = Σ ℕ λ j → Σ ℕ λ k → l ≡ jl j k

JL : AbstractInstr → Set
JL x = ∀ l → label-of? x ≡ just l → JLs l

-- a label of owner `o`'s
-- (a record: its instruction is found by unification, D700)
record OwnL (o : EntryId) (x : AbstractInstr) : Set where
  constructor own
  field own-f : ∀ l → label-of? x ≡ just l → Σ ℕ λ t → l ≡ labOf o t

-- a code with no branch (a trampoline's)
NB : VCode ℕ → Set
NB (i ⨾ c)             = NB c
NB (jmp l as)          = ⊤
NB (brt t l₀ a₀ l₁ a₁) = ⊥
NB (ret xs)            = ⊤
NB leave               = ⊤

private
  nj≢ : ∀ {A : Set} {a : A} → nothing ≢ just a
  nj≢ ()

  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  allB : ∀ (p : VBlock ℕ → Bool) bs → all p bs ≡ true → All (λ b → p b ≡ true) bs
  allB p []       e = []
  allB p (b ∷ bs) e = ∧-l {p b} e ∷ allB p bs (∧-r {p b} e)

noneO : ∀ {o x} → NL0 x → OwnL o x
noneO e = own (λ l q → ⊥-elim (nj≢ (trans (sym e) q)))

nl-jl : ∀ {x} → NL0 x → JL x
nl-jl e l q = ⊥-elim (nj≢ (trans (sym e) q))

-- an owner `e-fn (nameOf j)`'s label is `jl j _`
ownJL : ∀ {o j} → o ≡ e-fn (nameOf j) → ∀ {x} → OwnL o x → JL x
ownJL {o} {j} e h l q =
  j , proj₁ (OwnL.own-f h l q) , trans (proj₂ (OwnL.own-f h l q)) (cong (λ o′ → labOf o′ (proj₁ (OwnL.own-f h l q))) e)

------------------------------------------------------------------------
-- ★ a trace's labels: their shape, apart when each counted once
------------------------------------------------------------------------

labs-of : ∀ xs → All JL xs → All JLs (Labs xs)
labs-of []       []       = []
labs-of (x ∷ xs) (p ∷ ps) = go (label-of? x) p (labs-of xs ps)
  where
    go : ∀ mo → (∀ l → mo ≡ just l → JLs l) → All JLs (Labs xs) → All JLs (LabsC.lab {FS} mo (Labs xs))
    go (just l) h a = h l refl ∷ a
    go nothing  h a = a

mem-cnt : ∀ xs {L} → L ∈ Labs xs → 1 ≤ cnt L xs
mem-cnt (x ∷ xs) {L} p = go (label-of? x) p
  where
    go : ∀ mo → L ∈ LabsC.lab {FS} mo (Labs xs) → 1 ≤ labN mo L + cnt L xs
    go (just m) (here refl) = subst (λ b → 1 ≤ bit b + cnt L xs) (sym (≡ᵇᴵ-refl L)) (s≤s z≤n)
    go (just m) (there q)   = ≤-trans (mem-cnt xs q) (m≤n+m (cnt L xs) (bit (m ≡ᵇᴵ L)))
    go nothing  q           = mem-cnt xs q

-- ★ each label counted once at most: the labels apart
dst-of : ∀ xs → All (λ L → cnt L xs ≤ 1) (Labs xs) → AllPairs _≢_ (Labs xs)
dst-of []       _ = []
dst-of (x ∷ xs) c = go (label-of? x) c
  where
    apart : ∀ l L → L ∈ Labs xs → l ≡ L → labN (just l) l + cnt l xs ≤ 1 → ⊥
    apart l .l m refl q = one≰0 (≤-trans (mem-cnt xs m) (pred≤ (subst (λ b → bit b + cnt l xs ≤ 1) (≡ᵇᴵ-refl l) q)))
      where
        pred≤ : ∀ {n} → suc n ≤ 1 → n ≤ 0
        pred≤ (s≤s le) = le
        one≰0 : 1 ≤ 0 → ⊥
        one≰0 ()
    go : ∀ mo → All (λ L → labN mo L + cnt L xs ≤ 1) (LabsC.lab {FS} mo (Labs xs)) → AllPairs _≢_ (LabsC.lab {FS} mo (Labs xs))
    go nothing  a       = dst-of xs a
    go (just l) (q ∷ a) =
      Data.List.Relation.Unary.All.tabulate (λ {L} m e → apart l L m e q)
      ∷ dst-of xs (Data.List.Relation.Unary.All.map (λ {L} r → ≤-trans (m≤n+m (cnt L xs) (bit (l ≡ᵇᴵ L))) r) a)

-- a trace with no entry: none
ents-ne : ∀ xs → All (λ x → entry-of? x ≡ nothing) xs → Ents xs ≡ []
ents-ne []       []       = refl
ents-ne (x ∷ xs) (p ∷ ps) = go (entry-of? x) p
  where
    go : ∀ mo → mo ≡ nothing → LabsC.ent {FS} mo (Ents xs) ≡ []
    go nothing refl = ents-ne xs ps

------------------------------------------------------------------------
-- ★ jumps covered: by a label of the trace, or a block's (`BL`)
------------------------------------------------------------------------

module CovB (BL : LabelId → Set) where
  CovP : AbstractTrace → Set
  CovP xs = All (λ L → L ∈ Labs xs ⊎ BL L) (Jmps xs)

  widen : ∀ {A B : List LabelId} → (∀ {l} → l ∈ A → l ∈ B) → ∀ {ls} → All (λ L → L ∈ A ⊎ BL L) ls → All (λ L → L ∈ B ⊎ BL L) ls
  widen sub = Data.List.Relation.Unary.All.map (λ { (inj₁ p) → inj₁ (sub p) ; (inj₂ q) → inj₂ q })

  cov-nj : ∀ {xs} → NoJ xs → CovP xs
  cov-nj {xs} p = subst (All (λ L → L ∈ Labs xs ⊎ BL L)) (sym (Jmps-nj p)) []

  cov++ : ∀ xs ys → CovP xs → CovP ys → CovP (xs ++ ys)
  cov++ xs ys cx cy =
    subst (All (λ L → L ∈ Labs (xs ++ ys) ⊎ BL L)) (sym (Jmps-++ xs ys)) (++⁺ (widen (in-pre xs ys) cx) (widen (in-suf xs ys) cy))

  cov-lab : ∀ L xs → CovP xs → CovP (instr-ctrl (c-label L) ∷ xs)
  cov-lab L xs c = widen there c

------------------------------------------------------------------------
-- ★★ AT THE EMISSION
------------------------------------------------------------------------

module F (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; colOf; usesF; regSig; kind; pmOK; pmSeq; movesL; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  open Once.LinCore.VCode.Image.EveryInstruction.Forms fmt {FS} ldConst k ro free using (tailOf; progC-tail)
  open E ldConst ld k ro free using (litQ; ldNE)

  ldNL : ∀ {b} (v : Lit b) → NL0 (ldConst v)
  ldNL = litQ {NL0} (λ p x → refl)

  ldNJ : ∀ {b} (v : Lit b) → NJ (ldConst v)
  ldNJ = litQ {NJ} (λ p x → refl)

  -- the image, as `ImageSyms.Inv.image` spells it at main's frame and the program past its start
  img : VFun ℕ → List (VFun ℕ) → AbstractTrace
  img mainF VP = instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ tailOf mainF VP

  ----------------------------------------------------------------------
  -- ★ a code of an owner
  ----------------------------------------------------------------------

  module C (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
    open InFun owner B fb col us
    module CQ = Once.LinCore.VCode.Emit.ImageFacts.CodeQ fmt {FS} ldConst k ro owner B fb col us
                  using (codeQ; codeV; CodeV; insQ; iteQ; jumpQ; LQ; opRegsQ; QI; retOutQ; module RS; v-reg; v-jmp; v-brk; EndsBr; eb-brt; eb-seq; ArmOf; arm; ends-T; arm-T; brI; vopRegQ; v-seq)
    module FF = Once.LinCore.VCode.Emit.Assemble.Forms fmt {FS} ldConst k ro B owner fb col us
                  using (base-Q; get-Q; into-Q; s-addr; s-alloc; s-code; s-free; s-ld; s-lit; s-mov; s-nz; s-z; s-tag; SynI; synQ)
    -- (D788) only the names used: a module application copies what it names, at every `IF f`/`PF f`
    module O  = Once.LinCore.VCode.Emit.Op.OpStep fmt {FS} ldConst k ro B owner fb col us
                  using (LSQ; toBuf-all; fromBuf-all; argC-all; ansC-all; outC-all)
    module PM = Once.LinCore.VCode.Emit.ParallelMove.PMove fmt {FS} ldConst k ro B using (movesL-all)

    -- (labels) the owner's own
    own-lab : ∀ t → OwnL owner (instr-ctrl (c-label (lab t)))
    own-lab t = own (λ { l refl → t , refl })

    QO : CQ.QI (OwnL owner)
    QO = record { q-ld = λ _ _ → noneO refl ; q-st = λ _ _ → noneO refl ; q-alloc = λ _ _ → noneO refl ; q-free = λ _ → noneO refl
                ; q-chain = λ _ → noneO refl ; q-op = λ _ → noneO refl ; q-sig = λ _ → noneO refl ; q-lit = λ v → noneO (ldNL v)
                ; q-call = λ _ → noneO refl ; q-cc = noneO refl ; q-sv = noneO refl ; q-jmp = λ _ → noneO refl
                ; q-br = λ _ _ _ → noneO refl ; q-ret = noneO refl ; q-lv = noneO refl }

    codeOwn : ∀ ps nx m c → All (OwnL owner) (proj₁ (codeC ps nx m c))
    codeOwn ps nx m c = CQ.codeQ QO ps nx m c (own-lab m)

    blocksOwn : ∀ ps l m bs → All (OwnL owner) (blocksC ps l m bs)
    blocksOwn ps l m []       = []
    blocksOwn ps l m (b ∷ bs) = own-lab l ∷ ++⁺ (codeOwn ps (suc l) m (VBlock.body b)) (blocksOwn ps (suc l) _ bs)

    paramsOwn : ∀ j ns → All (OwnL owner) (paramsIn j ns)
    paramsOwn j []       = []
    paramsOwn j (n ∷ ns) =
      ++⁺ (FF.into-Q {OwnL owner} (λ _ _ → noneO refl) (λ _ _ → noneO refl) (λ _ _ → noneO refl) (λ _ → noneO refl) (λ _ → noneO refl)
                     (λ v → noneO (ldNL v)) n _)
          (paramsOwn (suc j) ns)

    entryOwn : ∀ prs → All (OwnL owner) (if inRegsN (length prs) then regsToNames prs else paramsIn 0 prs)
    entryOwn prs = CQ.iteQ QO (inRegsN (length prs)) (CQ.RS.fromRegs-all (CQ.LQ QO) prs) (paramsOwn 0 prs)

    bodyOwn : ∀ f → All (OwnL owner) (bodyC f)
    bodyOwn f = ++⁺ (codeOwn _ 0 _ (VFun.entry f)) (blocksOwn _ 0 _ (VFun.blocks f))

    -- (labels) none, in a code with no branch
    QN : CQ.QI NL0
    QN = record { q-ld = λ _ _ → refl ; q-st = λ _ _ → refl ; q-alloc = λ _ _ → refl ; q-free = λ _ → refl
                ; q-chain = λ _ → refl ; q-op = λ _ → refl ; q-sig = λ _ → refl ; q-lit = ldNL
                ; q-call = λ _ → refl ; q-cc = refl ; q-sv = refl ; q-jmp = λ _ → refl
                ; q-br = λ _ _ _ → refl ; q-ret = refl ; q-lv = refl }

    -- a fused segment ends in a branch, so no branch-free code is one
    nb-ends : ∀ {c l₀ a₀ l₁ a₁} → NB c → CQ.EndsBr c l₀ a₀ l₁ a₁ → ⊥
    nb-ends nb (CQ.eb-brt t l₀ a₀ l₁ a₁) = nb
    nb-ends nb (CQ.eb-seq i eb)          = nb-ends nb eb

    codeNL : ∀ ps nx m c → NB c → All NL0 (proj₁ (codeC ps nx m c))
    viewNL : ∀ ps nx m c → NB c → CQ.CodeV ps nx m c → All NL0 (proj₁ (codeC ps nx m c))
    codeNL ps nx m (i ⨾ c)             nb = viewNL ps nx m (i ⨾ c) nb (CQ.codeV ps nx m i c)
    codeNL ps nx m (jmp l as)          nb = CQ.jumpQ QN ps nx l as
    codeNL ps nx m (brt t l₀ a₀ l₁ a₁) ()
    codeNL ps nx m (ret xs)            nb = ++⁺ (CQ.iteQ QN (inRegsN (length xs)) (CQ.RS.toRegs-all (CQ.LQ QN) xs) (refl ∷ CQ.retOutQ QN 0 xs)) (refl ∷ [])
    codeNL ps nx m leave               nb = refl ∷ []
    viewNL ps nx m .(i ⨾ c) nb (CQ.v-seq i c e) =
      subst (λ r → All NL0 (proj₁ r)) (sym e) (++⁺ (CQ.insQ QN i) (codeNL ps nx m c nb))
    viewNL ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) nb (CQ.v-reg i s as r c mf cc ars eo e) =
      subst (λ r′ → All NL0 (proj₁ r′)) (sym e)
            (++⁺ (CQ.vopRegQ QN s as (r ∷ []) (just (cc , ars)) (λ { refl → CQ.opRegsQ QN _ _ as eo })) (codeNL ps nx m c nb))
    viewNL ps nx m .(i ⨾ c) nb (CQ.v-jmp i c b l a (CQ.arm t eb) e)                  = ⊥-elim (nb-ends nb eb)
    viewNL ps nx m .(i ⨾ c) nb (CQ.v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) = ⊥-elim (nb-ends nb eb)

    paramsNL : ∀ j ns → All NL0 (paramsIn j ns)
    paramsNL j []       = []
    paramsNL j (n ∷ ns) = ++⁺ (FF.into-Q {NL0} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNL n _) (paramsNL (suc j) ns)

    entryNL : ∀ prs → All NL0 (if inRegsN (length prs) then regsToNames prs else paramsIn 0 prs)
    entryNL prs = CQ.iteQ QN (inRegsN (length prs)) (CQ.RS.fromRegs-all (CQ.LQ QN) prs) (paramsNL 0 prs)

    -- (jumps) the instructions' code jumps nowhere
    LQJ : O.LSQ NJ
    LQJ = record { q-ld = λ _ _ → refl ; q-st = λ _ _ → refl ; q-sig = λ _ → refl }

    iteJ : ∀ (b : Bool) {xs ys : AbstractTrace} → NoJ xs → NoJ ys → NoJ (if b then xs else ys)
    iteJ true  p q = p
    iteJ false p q = q

    getJ : ∀ r n → NJ (get r n)
    getJ = FF.get-Q {NJ} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNJ

    -- (D778) a call's words: in the registers when they fit, else through the buffer
    areaJ : ∀ r → NoJ (areaIf r)
    areaJ true  = []
    areaJ false = refl ∷ refl ∷ []

    passJ : ∀ as rs → NoJ (callPass as rs)
    passJ as rs = iteJ (inRegsN (length as)) (++⁺ (CQ.RS.toRegs-all LQJ as) (areaJ (inRegsN (length rs)))) (++⁺ (O.toBuf-all LQJ 0 as) (refl ∷ refl ∷ []))

    backJ : ∀ rs → NoJ (callBack rs)
    backJ rs = iteJ (inRegsN (length rs)) (CQ.RS.fromRegs-all LQJ rs) (O.fromBuf-all LQJ 0 rs)

    synJ : ∀ {i} → FF.SynI i → NoJ (insC i)
    synJ = FF.synQ {NJ} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNJ

    vopBufJ : ∀ s as rs → NoJ (vopBuf s as rs)
    vopBufJ s as rs =
      ++⁺ (O.toBuf-all LQJ 0 as)
          (++⁺ (O.argC-all LQJ (kind (SigOpInfo.baseA (Sig.info s))) as)
               (++⁺ (O.ansC-all LQJ (kind (SigOpInfo.conB (Sig.info s))) (length as))
                    (refl ∷ O.outC-all LQJ (kind (SigOpInfo.conB (Sig.info s))) (length as) rs)))

    consRJ : ∀ r t mx {c ars} → NoJ t → (∀ {c′ ars′} → mx ≡ just (c′ , ars′) → NoJ c′) → consR r t mx ≡ just (c , ars) → NoJ c
    consRJ r t (just (c′ , rs′)) qt kq refl = ++⁺ qt (kq refl)
    consRJ r t nothing           qt kq ()

    opRegsJ : ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → NoJ c
    opAtJ   : ∀ mf mo a free as {c ars} → opAt mf mo a free as ≡ just (c , ars) → NoJ c
    opKnJ   : ∀ mf b o free as {c ars} → opKn mf b o free as ≡ just (c , ars) → NoJ c
    opLdJ   : ∀ mf src free as {c ars} → opLd mf src free as ≡ just (c , ars) → NoJ c
    opRegsJ mf free []       refl = []
    opRegsJ mf free (a ∷ as) e    = opAtJ mf (mf a) a free as e
    opAtJ mf (just o)        a free as e = opKnJ mf (okO o) o free as e
    opAtJ mf nothing         a free as e = go (inReg a) e
      where
        go : ∀ b {c ars} → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
           → NoJ c
        go true  e′ = consRJ (ro-reg (gp a)) [] (opRegs mf free as) [] (opRegsJ mf free as) e′
        go false e′ = opLdJ mf (s-word (p-slot (sl a))) free as e′
    opKnJ mf true  o free as e = consRJ o [] (opRegs mf free as) [] (opRegsJ mf free as) e
    opKnJ mf false o free as e = opLdJ mf (srcO o) free as e
    opLdJ mf src []       as ()
    opLdJ mf src (f ∷ fs) as e = consRJ (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as) (refl ∷ []) (opRegsJ mf fs as) e

    vopRegJ : ∀ s as rs mx → (∀ {c ars} → mx ≡ just (c , ars) → NoJ c) → NoJ (vopReg s as rs mx)
    vopRegJ s as []            mx               kq = vopBufJ s as []
    vopRegJ s as (r ∷ [])      nothing          kq = vopBufJ s as (r ∷ [])
    vopRegJ s as (r ∷ [])      (just (c , ars)) kq = ++⁺ (kq refl) (iteJ (inReg r) (refl ∷ []) (refl ∷ refl ∷ []))
    vopRegJ s as (r ∷ r′ ∷ rs) mx               kq = vopBufJ s as (r ∷ r′ ∷ rs)

    insJ : ∀ i → NoJ (insC i)
    insJ (vmov d s)         = synJ (FF.s-mov d s)
    insJ (vld d p j)        = synJ (FF.s-ld d p j)
    insJ (vaddr d p j)      = synJ (FF.s-addr d p j)
    insJ (valloc d j)       = synJ (FF.s-alloc d j)
    insJ (vfree p j)        = synJ (FF.s-free p j)
    insJ (vlit d v)         = synJ (FF.s-lit d v)
    insJ (vtag d t)         = synJ (FF.s-tag d t)
    insJ (vcode d ℓ)        = synJ (FF.s-code d ℓ)
    insJ (vnz d s)          = synJ (FF.s-nz d s)
    insJ (vz d s)           = synJ (FF.s-z d s)
    insJ (vst p j s)        = ++⁺ (FF.base-Q {NJ} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNJ p)
                                  (iteJ (inReg s) (refl ∷ []) (refl ∷ refl ∷ []))
    insJ (vfreec f l j)     = getJ Output f ∷ getJ Input1 l ∷ refl ∷ []
    insJ (vop s as rs)      = iteJ (regSig s) (vopRegJ s as rs _ (opRegsJ noMem (spillFor s (litsM noMem as)) as)) (vopBufJ s as rs)
    insJ (vcall f as rs)    = ++⁺ (passJ as rs) (refl ∷ backJ rs)
    insJ (vcallc c w as rs) = getJ Input1 c ∷ refl ∷ refl ∷ refl ∷ ++⁺ (passJ as rs) (refl ∷ backJ rs)

    movesJ : ∀ ps l as → NoJ (movesTo ps l as)
    movesJ ps l as = go (pmOK (pairsA as (ps l)) (pmSeq (pairsL as (ps l))))
      where
        go : ∀ b → NoJ (if b then movesL (pmSeq (pairsL as (ps l))) else bufMoves as (ps l))
        go true  = PM.movesL-all (λ _ _ → refl) (λ _ _ → refl) (pmSeq (pairsL as (ps l)))
        go false = ++⁺ (O.toBuf-all LQJ 0 (proj₁ (differ as (ps l)))) (O.fromBuf-all LQJ 0 (proj₂ (differ as (ps l))))

    retOutJ : ∀ j xs → NoJ (retOut j xs)
    retOutJ j []       = []
    retOutJ j (n ∷ ns) = ++⁺ (iteJ (inReg n) (refl ∷ []) (refl ∷ refl ∷ [])) (retOutJ (suc j) ns)

    testJ : ∀ t → NoJ (testC t)
    testJ t = iteJ (inReg t) [] (refl ∷ [])

    paramsJ : ∀ j ns → NoJ (paramsIn j ns)
    paramsJ j []       = []
    paramsJ j (n ∷ ns) = ++⁺ (FF.into-Q {NJ} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNJ n _) (paramsJ (suc j) ns)

    entryJ : ∀ prs → NoJ (if inRegsN (length prs) then regsToNames prs else paramsIn 0 prs)
    entryJ prs = iteJ (inRegsN (length prs)) (CQ.RS.fromRegs-all LQJ prs) (paramsJ 0 prs)

    -- (jumps) a block's label: the block there
    BL : ℕ → LabelId → Set
    BL nb L = Σ ℕ λ t → t < nb × L ≡ lab t

    module J (bs : List (VBlock ℕ)) where
      open CovB (BL (length bs))

      bl : ∀ {t} → t < length bs → BL (length bs) (lab t)
      bl {t} lt = t , lt , refl

      tgt< : ∀ l as → tgtOK bs l as ≡ true → l < length bs
      tgt< l as q = Once.LinCore.VCode.Emit.ImageFacts.blockAt-< fmt {FS} bs l (proj₁ (proj₂ (tgt-at bs l as q)))

      gotoC : ∀ nx l → l < length bs → CovP (goto nx l)
      gotoC nx l lt = go (l ≡ᵇ nx)
        where
          go : ∀ b → CovP (if b then [] else instr-ctrl (c-jmp (lab l)) ∷ [])
          go true  = []
          go false = inj₂ (bl lt) ∷ []

      jumpC : ∀ ps nx l as → l < length bs → CovP (jumpTo ps nx l as)
      jumpC ps nx l as lt = cov++ (movesTo ps l as) (goto nx l) (cov-nj {movesTo ps l as} (movesJ ps l as)) (gotoC nx l lt)

      -- a branch on a condition (a tag's or a comparison's) after its setup `pre`
      brtKCv : ∀ nx m pre cd l₀ l₁ J₀ J₁ → NoJ pre → NoJ J₀ → NoJ J₁ → l₀ < length bs → l₁ < length bs
             → CovP (proj₁ (brtK nx m pre (CQ.brI cd) l₀ l₁ J₀ J₁))
      brtKCv nx m pre cd l₀ l₁ [] [] qp N₀ N₁ b₀ b₁ =
        cov++ pre (if l₀ ≡ᵇ nx then CQ.brI cd false (lab l₁) ∷ [] else CQ.brI cd true (lab l₀) ∷ goto nx l₁) (cov-nj {pre} qp) (go (l₀ ≡ᵇ nx))
        where
          go : ∀ b → CovP (if b then CQ.brI cd false (lab l₁) ∷ [] else CQ.brI cd true (lab l₀) ∷ goto nx l₁)
          go true  = inj₂ (bl b₁) ∷ []
          go false = inj₂ (bl b₀) ∷ gotoC nx l₁ b₁
      brtKCv nx m pre cd l₀ l₁ [] (j ∷ js) qp N₀ N₁ b₀ b₁ =
        cov++ pre (CQ.brI cd true (lab l₀) ∷ (j ∷ js) ++ goto nx l₁) (cov-nj {pre} qp)
          (inj₂ (bl b₀) ∷ cov++ (j ∷ js) (goto nx l₁) (cov-nj {j ∷ js} N₁) (gotoC nx l₁ b₁))
      brtKCv nx m pre cd l₀ l₁ (i ∷ is) [] qp N₀ N₁ b₀ b₁ =
        cov++ pre (CQ.brI cd false (lab l₁) ∷ (i ∷ is) ++ goto nx l₀) (cov-nj {pre} qp)
          (inj₂ (bl b₁) ∷ cov++ (i ∷ is) (goto nx l₀) (cov-nj {i ∷ is} N₀) (gotoC nx l₀ b₀))
      brtKCv nx m pre cd l₀ l₁ (i ∷ is) (j ∷ js) qp N₀ N₁ b₀ b₁ =
        cov++ pre (CQ.brI cd true (lab m) ∷ Sw) (cov-nj {pre} qp) (inj₁ inS ∷ covS)
        where
          Uw : AbstractTrace
          Uw = (i ∷ is) ++ goto nx l₀
          Sw : AbstractTrace
          Sw = (j ∷ js) ++ instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw
          covU : CovP Uw
          covU = cov++ (i ∷ is) (goto nx l₀) (cov-nj {i ∷ is} N₀) (gotoC nx l₀ b₀)
          covS : CovP Sw
          covS = cov++ (j ∷ js) (instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw) (cov-nj {j ∷ js} N₁)
                   (inj₂ (bl b₁) ∷ cov-lab (lab m) Uw covU)
          -- the stub's label, defined after the arm
          inS : lab m ∈ Labs Sw
          inS = in-suf (j ∷ js) (instr-ctrl (c-jmp (lab l₁)) ∷ instr-ctrl (c-label (lab m)) ∷ Uw) (here refl)

      brtCv : ∀ nx m t l₀ l₁ J₀ J₁ → NoJ J₀ → NoJ J₁ → l₀ < length bs → l₁ < length bs → CovP (proj₁ (brtC nx m t l₀ l₁ J₀ J₁))
      brtCv nx m t l₀ l₁ J₀ J₁ = brtKCv nx m (testC t) (cd-tag (if inReg t then gp t else Output)) l₀ l₁ J₀ J₁ (testJ t)


      -- ★ a code whose targets check: its jumps to its own labels or a block's
      codeCv : ∀ ps nx m c → codeT bs c ≡ true → CovP (proj₁ (codeC ps nx m c))
      viewCv : ∀ ps nx m c → codeT bs c ≡ true → CQ.CodeV ps nx m c → CovP (proj₁ (codeC ps nx m c))
      codeCv ps nx m (i ⨾ c)             q = viewCv ps nx m (i ⨾ c) q (CQ.codeV ps nx m i c)
      codeCv ps nx m (jmp l as)          q = jumpC ps nx l as (tgt< l as q)
      codeCv ps nx m (brt t l₀ a₀ l₁ a₁) q =
        brtCv nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (movesJ ps l₀ a₀) (movesJ ps l₁ a₁)
              (tgt< l₀ a₀ (∧-l {tgtOK bs l₀ a₀} q)) (tgt< l₁ a₁ (∧-r {tgtOK bs l₀ a₀} q))
      codeCv ps nx m (ret xs)            q = cov-nj {proj₁ (codeC ps nx m (ret xs))} (++⁺ (iteJ (inRegsN (length xs)) (CQ.RS.toRegs-all LQJ xs) (refl ∷ retOutJ 0 xs)) (refl ∷ []))
      codeCv ps nx m leave               q = cov-nj {instr-ctrl c-leave ∷ []} (refl ∷ [])
      viewCv ps nx m .(i ⨾ c) q (CQ.v-seq i c e) =
        subst (λ r → CovP (proj₁ r)) (sym e) (cov++ (insC i) (proj₁ (codeC ps nx m c)) (cov-nj {insC i} (insJ i)) (codeCv ps nx m c q))
      viewCv ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) q (CQ.v-reg i s as r c mf cc ars eo e) =
        subst (λ r′ → CovP (proj₁ r′)) (sym e)
              (cov++ (vopReg s as (r ∷ []) (just (cc , ars))) (proj₁ (codeC ps nx m c))
                     (cov-nj {vopReg s as (r ∷ []) (just (cc , ars))} (vopRegJ s as (r ∷ []) (just (cc , ars)) (λ { refl → opRegsJ _ _ as eo })))
                     (codeCv ps nx m c q))
      viewCv ps nx m .(i ⨾ c) q (CQ.v-jmp i c b l a ar e) =
        subst (λ r′ → CovP (proj₁ r′)) (sym e)
              (cov++ (if b then [] else insC i) (jumpTo ps nx l a) (cov-nj {if b then [] else insC i} (iteJ b [] (insJ i)))
                     (jumpC ps nx l a (tgt< l a (CQ.arm-T bs ar q))))
      viewCv ps nx m .(i ⨾ c) q (CQ.v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) =
        subst (λ r′ → CovP (proj₁ r′)) (sym e)
              (brtKCv nx m pre (cd-cmp o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (opRegsJ mf spillRegs as eo) (movesJ ps l₀ a₀) (movesJ ps l₁ a₁)
                      (tgt< l₀ a₀ (∧-l {tgtOK bs l₀ a₀} (CQ.ends-T bs eb q))) (tgt< l₁ a₁ (∧-r {tgtOK bs l₀ a₀} (CQ.ends-T bs eb q))))

      blocksCv : ∀ ps l m bs′ → All (λ b → codeT bs (VBlock.body b) ≡ true) bs′ → CovP (blocksC ps l m bs′)
      blocksCv ps l m []        []       = []
      blocksCv ps l m (b ∷ bs′) (q ∷ qs) =
        cov-lab (lab l) (proj₁ (codeC ps (suc l) m (VBlock.body b)) ++ blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
          (cov++ (proj₁ (codeC ps (suc l) m (VBlock.body b))) (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
                 (codeCv ps (suc l) m (VBlock.body b) q) (blocksCv ps (suc l) _ bs′ qs))

      -- a block's label stands among the blocks'
      blockLab : ∀ ps l m bs′ t → t < length bs′ → lab (l + t) ∈ Labs (blocksC ps l m bs′)
      blockLab ps l m (b ∷ bs′) zero    lt       = here (cong lab (+-identityʳ l))
      blockLab ps l m (b ∷ bs′) (suc t) (s≤s lt) =
        there (in-suf (proj₁ (codeC ps (suc l) m (VBlock.body b))) (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)
                 (subst (λ z → lab z ∈ Labs (blocksC ps (suc l) (proj₂ (codeC ps (suc l) m (VBlock.body b))) bs′)) (sym (+-suc l t))
                        (blockLab ps (suc l) _ bs′ t lt)))

      -- ★ a body over these blocks: every jump to a label it defines
      bodyJ : ∀ ps e → codeT bs e ≡ true → All (λ b → codeT bs (VBlock.body b) ≡ true) bs
            → All (λ L → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs))
                  (Jmps (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs))
      bodyJ ps e qe qs =
        Data.List.Relation.Unary.All.map close
          (cov++ (proj₁ (codeC ps 0 (length bs) e)) (blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
                 (codeCv ps 0 (length bs) e qe) (blocksCv ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs qs))
        where
          close : ∀ {L} → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs) ⊎ BL (length bs) L
                → L ∈ Labs (proj₁ (codeC ps 0 (length bs) e) ++ blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
          close (inj₁ p)              = p
          close (inj₂ (t , lt , refl)) =
            in-suf (proj₁ (codeC ps 0 (length bs) e)) (blocksC ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs)
                   (blockLab ps 0 (proj₂ (codeC ps 0 (length bs) e)) bs t lt)

    bodyCl : ∀ f → targetsF f ≡ true → All (λ L → L ∈ Labs (bodyC f)) (Jmps (bodyC f))
    bodyCl f tg =
      J.bodyJ (VFun.blocks f) (paramsAt (VFun.blocks f)) (VFun.entry f) (∧-l {codeT (VFun.blocks f) (VFun.entry f)} tg)
        (allB (λ b → codeT (VFun.blocks f) (VBlock.body b)) (VFun.blocks f) (∧-r {codeT (VFun.blocks f) (VFun.entry f)} tg))

  ----------------------------------------------------------------------
  -- ★ a function
  ----------------------------------------------------------------------

  module IF (f : VFun ℕ) = C (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
  module PF (f : VFun ℕ) = C (VFun.name f) (bufOf f) (frOf f) (colOf f) []
  module EN = Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst k ro free ldNE VFun.frame

  -- a function's parameters' copy-in, its body
  paramsF : VFun ℕ → AbstractTrace
  paramsF f = if inRegsN (length (VFun.params f))
              then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (VFun.params f)
              else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f)

  bodyF : VFun ℕ → AbstractTrace
  bodyF f = InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

  -- (D778 stage B) the entry's keep of the area's address
  saveF : VFun ℕ → AbstractTrace
  saveF f = saveIf (inRegsN (retsF f)) (bufOf f)

  saveOwn : ∀ o b B′ → All (OwnL o) (saveIf b B′)
  saveOwn o true  B′ = []
  saveOwn o false B′ = noneO refl ∷ noneO refl ∷ []

  saveNL0 : ∀ b B′ → All NL0 (saveIf b B′)
  saveNL0 true  B′ = []
  saveNL0 false B′ = refl ∷ refl ∷ []

  saveJ : ∀ b B′ → NoJ (saveIf b B′)
  saveJ true  B′ = []
  saveJ false B′ = refl ∷ refl ∷ []

  funOwn : ∀ f → All (OwnL (VFun.name f)) (funC f)
  funOwn f = noneO refl ∷ ++⁺ (saveOwn (VFun.name f) (inRegsN (retsF f)) (bufOf f)) (++⁺ (PF.entryOwn f (VFun.params f)) (IF.bodyOwn f f))

  -- a function with no blocks and no branch: no label
  funNoLab : ∀ g → VFun.blocks g ≡ [] → NB (VFun.entry g) → All NL0 (funC g)
  funNoLab (vfun x fr ps e bs w) refl nb =
    refl ∷ ++⁺ (saveNL0 (inRegsN (retsF (vfun x fr ps e [] w))) (bufOf (vfun x fr ps e [] w)))
                (++⁺ (PF.entryNL (vfun x fr ps e [] w) ps) (++⁺ (IF.codeNL (vfun x fr ps e [] w) _ 0 0 e nb) []))

  funEnts : ∀ f → Ents (funC f) ≡ VFun.name f ∷ []
  funEnts f = cong (VFun.name f ∷_) (ents-ne (Data.List.drop 1 (funC f)) (EN.restNE f))

  -- (D788, the module's time) a function's jumps are its body's, stated at the three pieces' names so the
  -- chain's implicit endpoints stay small
  jmpsF : ∀ f → Jmps (saveF f ++ (paramsF f ++ bodyF f)) ≡ Jmps (bodyF f)
  jmpsF f = trans (Jmps-++ (saveF f) (paramsF f ++ bodyF f))
              (trans (cong (_++ Jmps (paramsF f ++ bodyF f)) (Jmps-nj (saveJ (inRegsN (retsF f)) (bufOf f))))
                (trans (Jmps-++ (paramsF f) (bodyF f))
                   (cong (_++ Jmps (bodyF f)) (Jmps-nj (PF.entryJ f (VFun.params f))))))

  funCl : ∀ f → targetsF f ≡ true → All (λ L → L ∈ Labs (funC f)) (Jmps (funC f))
  funCl f tg =
    subst (All (λ L → L ∈ Labs (saveF f ++ (paramsF f ++ bodyF f)))) (sym (jmpsF f))
          (Data.List.Relation.Unary.All.map (λ {L} x → in-suf (saveF f) (paramsF f ++ bodyF f) {L} (in-suf (paramsF f) (bodyF f) {L} x)) (IF.bodyCl f f tg))

  ----------------------------------------------------------------------
  -- ★★ the image
  ----------------------------------------------------------------------

  -- a function of the program: named a block's, or with no label (a trampoline)
  FunOK : VFun ℕ → Set
  FunOK g = (Σ ℕ λ j → VFun.name g ≡ e-fn (nameOf j)) ⊎ All NL0 (funC g)

  private
    okJL : ∀ g → FunOK g → All JL (funC g)
    okJL g (inj₁ (j , e)) = Data.List.Relation.Unary.All.map (ownJL e) (funOwn g)
    okJL g (inj₂ n)       = Data.List.Relation.Unary.All.map nl-jl n

    funsJL : ∀ VP → All FunOK VP → All JL (funsC VP)
    funsJL []       []       = []
    funsJL (g ∷ gs) (o ∷ os) = ++⁺ (okJL g o) (funsJL gs os)

  -- ★ the labels: blocks' (`jl`)
  labsShape : ∀ mainF VP n → VFun.name mainF ≡ e-fn (nameOf n) → All FunOK VP → All JLs (Labs (img mainF VP))
  labsShape mainF VP n e oks =
    labs-of (img mainF VP) ((λ l ()) ∷ ++⁺ (Data.List.Relation.Unary.All.map (ownJL e) (IF.bodyOwn mainF mainF)) (funsJL VP oks))

  module IC = Once.LinCore.VCode.Emit.ImageFacts.ImageCnt fmt {FS} ldConst k ro free ldNL VFun.frame

  -- ★ apart (names unique)
  labsDst : ∀ mainF VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP) → All JLs (Labs (img mainF VP))
          → AllPairs _≢_ (Labs (img mainF VP))
  labsDst mainF VP nu sh =
    dst-of (img mainF VP)
      (Data.List.Relation.Unary.All.map
        (λ { {L} (j , t , refl) → subst (λ im → cnt (jl j t) im ≤ 1) (progC-tail mainF VP) (IC.imageCnt mainF VP (e-fn (nameOf j)) t nu) }) sh)

  -- ★ the entries: the functions' names
  private
    entsFuns : ∀ VP → Ents (funsC VP) ≡ map VFun.name VP
    entsFuns []       = refl
    entsFuns (g ∷ gs) = trans (Ents-++ (funC g) (funsC gs)) (cong₂ _++_ (funEnts g) (entsFuns gs))

  entsImg : ∀ mainF VP → Ents (img mainF VP) ≡ map VFun.name VP
  entsImg mainF VP =
    trans (Ents-++ (bodyF mainF) (funsC VP))
          (cong₂ _++_ (ents-ne (bodyF mainF)
                               (Once.LinCore.VCode.Emit.ImageFacts.Body.bodyNE fmt {FS} ldConst k ro ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF))
                      (entsFuns VP))

  entsShape : ∀ {P : EntryId → Set} mainF VP → All (λ g → P (VFun.name g)) VP → All P (Ents (img mainF VP))
  entsShape {P} mainF VP a = subst (All P) (sym (entsImg mainF VP)) (Data.List.Relation.Unary.All.Properties.map⁺ a)

  private
    nuAP : ∀ VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} VP → AllPairs _≢_ (map VFun.name VP)
    nuAP []       _        = []
    nuAP (g ∷ gs) (a , nu) = Data.List.Relation.Unary.All.Properties.map⁺ a ∷ nuAP gs nu

  entsDst : ∀ mainF VP → Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} VP → AllPairs _≢_ (Ents (img mainF VP))
  entsDst mainF VP nu = subst (AllPairs _≢_) (sym (entsImg mainF VP)) (nuAP VP nu)

  -- ★ the jumps: to labels the image defines
  private
    toCov : ∀ {xs} → All (λ L → L ∈ Labs xs) (Jmps xs) → Cov (Labs xs) [] xs
    toCov = Data.List.Relation.Unary.All.map inj₁

    funsCov : ∀ VP → All (λ f → targetsF f ≡ true) VP → Cov (Labs (funsC VP)) [] (funsC VP)
    funsCov []       []       = []
    funsCov (g ∷ gs) (t ∷ ts) = cov-++ (funC g) (funsC gs) (toCov {funC g} (funCl g t)) (funsCov gs ts)

  jumpsIn : ∀ mainF VP → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) VP
          → All (λ L → L ∈ Labs (img mainF VP)) (Jmps (img mainF VP))
  jumpsIn mainF VP tm ts =
    Data.List.Relation.Unary.All.map (λ { (inj₁ p) → p ; (inj₂ ()) })
      (cov-++ (bodyF mainF) (funsC VP) (toCov {bodyF mainF} (IF.bodyCl mainF mainF tm)) (funsCov VP ts))
