-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Emit (was `VEmit`, T4b) — plan 0.159 R2/R4 (D525, D538): `VCode ℕ`
-- on the flat ISA, each name at its colour's location (`VCode.Compile.Check.allocV k`: the allocator's, checked): a
-- colour `< k` the register `Gp` of it (the arch's `arch-gp`; a name live
-- across a call never has one), the others a frame slot each. Proved: its
-- simulation is `VCode.Layers.EmitSim` (R4), under `Adequacy.VCodeCorrect`
-- (D755).
--
-- A function's frame: the buffer (slots 0…: a sigop's argument and answer,
-- a call's arguments and results, a jump's parallel move), the area save
-- slot, then a slot per slot colour (none for a register colour, D793). A
-- call passes, in `Input1`, the caller's buffer, which holds the arguments
-- and receives the results; a jump moves its arguments through the buffer
-- (a parallel move).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length; foldr)
open import Data.Bool.ListAction using (all; any)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (LabelId; mkLabelId; EntryId; e-fn; e-thunk)
import Once.Spec.Type as ST
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure; SigOpSem; blockV)
open import Once.Arith.Machine.IR using (MArithIR; acmp; ainput)
open import Once.Arith.Machine.Shape using (go-fst; go-snd; here-int)
open import Once.Arith.CmpOp using (CmpOp; c-not)
open import Once.Arith.SigOp.Compare using (int-c; cmp-block-info)
import Data.Integer
open import Once.Type using (fits-int)
import Once.LinCore.VCode.Compile.FrameSize
import Once.LinCore.VCode.Compile.SkipRegister
open import Once.LinCore.VCode.Compile.Slot using (slot)
open import Once.LinCore.VCode.Compile.Bounds using (frameless)
open import Once.CCC.Machine.SMCore
  using ( AbstractInstr; AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; cd-tag; cd-cmp; cd-mem; c-entry; c-ret; c-call-fn
        ; c-start; c-leave; c-push; c-pop; c-push-at; c-keep; c-call-top; load-from-slot; store-at-slot; lea-slot; restore-input; mov-to-input; mov-to-output; load-at; store-at
        ; addr-at; instr-alloc-heap; instr-free-heap; instr-free-chain; instr-list; l-take; l-give; l-bump; l-bumpt; l-fits; l-room; instr-load-tag-lit; instr-load-code-addr; instr-save-closure-reg
        ; instr-call-closure; instr-sigop; instr-reg-op; out-nz; out-z; r-bit; r-sigop; start-stack-words; RegOps; ROpnd; ro-reg; ro-at; ro-lit
        ; AbstractReg; Gp; Input1; Output; Src; s-const; s-reg; s-word; s-addr-at; s-addr-slot; s-tag; s-code; p-slot; p-at; instr-load; instr-store )
open import Once.LinCore.Core.FlatTypes using (Lit; int)

module Once.LinCore.VCode.Compile.Emit (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Check fmt using (allocV)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; memN; Writes; argBase)

-- `k`: the target's registers (`Target.Arch.arch-gp`; D538: colours `< k` in `Gp`, 0 every name in a slot)
-- ★ D553: a function's block and stub labels, unique in the image: a function `f`'s under `f`, a thunk
-- `ℓ`'s under `ℓ`'s own path and index (a trampoline shares its block's owner name: `Lower.tl`)
labOf : EntryId → ℕ → LabelId
labOf (e-fn f)    l = mkLabelId f [] (suc l)
labOf (e-thunk ℓ) l = mkLabelId (LabelId.owner ℓ) (LabelId.path ℓ ++ LabelId.idx ℓ ∷ []) (suc l)

-- `ro`: the arch's register SigOps (`Target.Backend.reg-ops`): those it computes inline on register
-- words (D629), and whether an operand may be a word in memory (D636)
-- What is here does not depend on where the names lie: a colouring is an argument of it. `EmitAt` below chooses one.
module Emit (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where

  inlOp : ∀ {A B} → SigOpInfo A B → Bool
  inlOp si = RegOps.inline ro si

  -- what a base's words are to a sigop (`VCode.Syntax.Step.kind`)
  data Kind : Set where
    k-reg k-mem k-none : Kind

  kind : ∀ {A} → ST.Base ST.∅ₖ A → Kind
  kind (ST.b-var {i = ()} _)
  kind ST.b-Unit    = k-none
  kind ST.b-Void    = k-none
  kind ST.b-Int     = k-reg
  kind ST.b-Float   = k-reg
  kind (ST.b-* _ _) = k-mem
  kind (ST.b-+ _ _) = k-mem

  -- ★ D629: a sigop computed on register words (`SMCore.r-sigop`): one the arch computes inline
  -- (`inlOp`), pure, whose argument is words (scalars and pairs of them) and whose answer is one word
  wordsB : ∀ {A} → ST.Base ST.∅ₖ A → Bool
  wordsB ST.b-Unit     = true
  wordsB ST.b-Int      = true
  wordsB ST.b-Float    = true
  wordsB (ST.b-* l r)  = wordsB l ∧ wordsB r
  {-# CATCHALL #-}
  wordsB _             = false

  pureE : ∀ {B} → EffectShape B → Bool
  pureE Pure = true
  {-# CATCHALL #-}
  pureE _    = false

  regK : Kind → Bool
  regK k-reg = true
  {-# CATCHALL #-}
  regK _     = false

  -- (D817) a WORD SigOp: pure, its argument words, its answer a register's (`VCode.Syntax.Step.pureW`, `Emit.Op.Kinds.shape-eq`)
  wordS : Sig → Bool
  wordS s = pureE (effect (Sig.info s)) ∧ wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regK (kind (SigOpInfo.conB (Sig.info s)))

  regSig : Sig → Bool
  regSig s = inlOp (Sig.info s) ∧ wordS s

  -- (plan 0.159 route 1) every SigOp of a code a word SigOp: such code steps with no frame (`Machine.FrameOf`)
  wordC : VCode ℕ → Bool
  wordC (vop s as rs ⨾ c) = wordS s ∧ wordC c
  {-# CATCHALL #-}
  wordC (i ⨾ c)           = wordC c
  wordC (jmp l as)        = true
  wordC (brt t l₀ a₀ l₁ a₁) = true
  wordC (ret xs)          = true
  wordC leave             = true

  wordB : List (VBlock ℕ) → Bool
  wordB []       = true
  wordB (b ∷ bs) = wordC (VBlock.body b) ∧ wordB bs

  -- (prototype, plan 0.165 step 3) at the operands known to be literals (by input word): a divide by one is inline
  regSigL : Sig → (ℕ → Maybe ℕ) → Bool
  regSigL s ls = (inlOp (Sig.info s) Data.Bool.∨ RegOps.inlineL ro (Sig.info s) ls) ∧ pureE (effect (Sig.info s))
                 ∧ wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regK (kind (SigOpInfo.conB (Sig.info s)))

  ----------------------------------------------------------------------
  -- ★ D628: a jump's parallel move, location to location (no buffer round trip)
  ----------------------------------------------------------------------

  -- a location: register `Gp i`, frame slot `j`, or `Output`, no name's (plan 0.159 C11)
  data Loc : Set where
    lr ls : ℕ → Loc
    lo    : Loc

  eqLoc : Loc → Loc → Bool
  eqLoc (lr i) (lr j) = i ≡ᵇ j
  eqLoc (ls i) (ls j) = i ≡ᵇ j
  eqLoc (lr i) (ls j) = false
  eqLoc (ls i) (lr j) = false
  eqLoc lo     lo     = true
  eqLoc lo     (lr j) = false
  eqLoc lo     (ls j) = false
  eqLoc (lr i) lo     = false
  eqLoc (ls i) lo     = false

  -- the cycle breaker: `Output`, or where a pending move goes from a slot to another slot (which `Output` carries)
  -- the buffer's first slot (never a name's: they lie past the buffer)
  tmpL : List (Loc × Loc) → Loc
  tmpL []                   = lo
  tmpL ((ls i , ls j) ∷ ms) = if i ≡ᵇ j then tmpL ms else ls 0
  {-# CATCHALL #-}
  tmpL (m ∷ ms)             = tmpL ms

  pairStep : Loc → Loc → List (Loc × Loc) → List (Loc × Loc)
  pairStep s d r = if eqLoc s d then r else (s , d) ∷ r

  -- one move (a slot to a slot through `Output`)
  moveL : Loc × Loc → AbstractTrace
  moveL (lr i , lr j) = instr-load (s-reg (Gp i)) (Gp j) ∷ []
  moveL (lr i , ls j) = instr-store (Gp i) (p-slot j) ∷ []
  moveL (ls i , lr j) = instr-load (s-word (p-slot i)) (Gp j) ∷ []
  moveL (ls i , ls j) = load-from-slot i ∷ store-at-slot j ∷ []
  moveL (lr i , lo)   = instr-load (s-reg (Gp i)) Output ∷ []
  moveL (ls i , lo)   = load-from-slot i ∷ []
  moveL (lo , lr j)   = instr-load (s-reg Output) (Gp j) ∷ []
  moveL (lo , ls j)   = store-at-slot j ∷ []
  moveL (lo , lo)     = []

  -- is location `d` still to be read by a pending move
  readBy : Loc → List (Loc × Loc) → Bool
  readBy d []             = false
  readBy d ((s , _) ∷ ms) = eqLoc s d Data.Bool.∨ readBy d ms

  -- a pending move whose target no pending move reads (`pre` the ones passed), with the rest
  pick : List (Loc × Loc) → List (Loc × Loc) → List (Loc × Loc) → Maybe ((Loc × Loc) × List (Loc × Loc))
  pick all pre []       = nothing
  pick all pre (m ∷ ms) = if readBy (proj₂ m) all then pick all (m ∷ pre) ms else just (m , pre ++ ms)

  -- a source `d` now read from the cycle breaker
  redirect : Loc → Loc → Loc × Loc → Loc × Loc
  redirect b d (s , t) = (if eqLoc s d then b else s) , t

  -- the moves in an order that reads each source before it is overwritten: a free move first; when
  -- every pending move is on a cycle, its first target saved to the breaker and read from there
  -- (the targets distinct: a block's parameters conflict pairwise, `VCode.Compile.Alloc.blkG`); fuel two per move
  pmGo : Loc → ℕ → List (Loc × Loc) → List (Loc × Loc)
  pmStep : Loc → ℕ → List (Loc × Loc) → Maybe ((Loc × Loc) × List (Loc × Loc)) → List (Loc × Loc)
  pmGo b zero    ms = []
  pmGo b (suc n) ms = pmStep b n ms (pick ms [] ms)
  pmStep b n ms              (just (m , rest)) = m ∷ pmGo b n rest
  pmStep b n []              nothing = []
  pmStep b n ((s , d) ∷ ms)  nothing = (d , b) ∷ pmGo b n ((s , d) ∷ Data.List.map (redirect b d) ms)

  -- the sequence of single moves
  pmSeq : List (Loc × Loc) → List (Loc × Loc)
  pmSeq ms = pmGo (tmpL ms) (suc (length ms + length ms)) ms

  -- their code
  movesL : List (Loc × Loc) → AbstractTrace
  movesL []      = []
  movesL (m ∷ q) = moveL m ++ movesL q

  -- ★ D649: the sequence checked, as D540 checks the colouring. `backL q x`: the location whose word `x`
  -- holds after `q`. The sequence is right when each target ends with its source's word and it writes
  -- only targets and the breaker
  stepB : Loc → Loc → Loc → Loc
  stepB s d y = if eqLoc y d then s else y

  backL : List (Loc × Loc) → Loc → Loc
  backL []            x = x
  backL ((s , d) ∷ q) x = stepB s d (backL q x)

  tgtOf : Loc → List (Loc × Loc) → Bool
  tgtOf x []             = false
  tgtOf x ((_ , d) ∷ ms) = eqLoc x d Data.Bool.∨ tgtOf x ms

  allM : (Loc × Loc → Bool) → List (Loc × Loc) → Bool
  allM p []       = true
  allM p (m ∷ ms) = p m ∧ allM p ms

  srcOf : Loc → List (Loc × Loc) → Bool
  srcOf x []             = false
  srcOf x ((s , _) ∷ ms) = eqLoc x s Data.Bool.∨ srcOf x ms

  -- each move reads a word that was, before the sequence, at a source of `ms` (`f`: back through
  -- the moves before it)
  rdOK : (Loc → Loc) → List (Loc × Loc) → List (Loc × Loc) → Bool
  rdOK f []            ms = true
  rdOK f ((s , d) ∷ q) ms = srcOf (f s) ms ∧ rdOK (λ y → f (stepB s d y)) q ms

  -- a location of `al`, or the breaker
  inMs : List (Loc × Loc) → Loc → Bool
  inMs al z = eqLoc z (tmpL al) Data.Bool.∨ (srcOf z al Data.Bool.∨ tgtOf z al)

  -- (plan 0.159 P1) a move from a slot to a slot goes through `Output`: where `Output` is the breaker the sequence has
  -- none (`true`); where it is not, nothing is read from it or written to it
  isLo : Loc → Bool
  isLo lo     = true
  isLo (lr _) = false
  isLo (ls _) = false

  loOK : Bool → Loc × Loc → Bool
  loOK true  (ls _ , ls _) = false
  {-# CATCHALL #-}
  loOK true  _             = true
  loOK false (s , d)       = Data.Bool.not (isLo s) ∧ Data.Bool.not (isLo d)

  -- (`al`: every argument/parameter pair, the coalesced ones too, so each parameter is checked)
  pmOK : List (Loc × Loc) → List (Loc × Loc) → Bool
  pmOK al q = allM (λ m → eqLoc (backL q (proj₂ m)) (proj₁ m)) al
              ∧ allM (λ m → eqLoc (proj₂ m) (tmpL al) Data.Bool.∨ tgtOf (proj₂ m) al) q
              ∧ rdOK (λ y → y) q al
              ∧ allM (λ m → inMs al (proj₁ m) ∧ inMs al (proj₂ m)) q
              ∧ allM (loOK (isLo (tmpL al))) q

  ----------------------------------------------------------------------
  -- the frame: the buffer's size, then the save slot, then the names
  ----------------------------------------------------------------------

  maxN : List ℕ → ℕ
  maxN []       = 0
  maxN (n ∷ ns) = suc n ⊔ maxN ns

  -- the names an instruction mentions; the buffer it needs
  namesI : VIns ℕ → List ℕ
  namesI (vmov d s)         = d ∷ s ∷ []
  namesI (vld d p k)        = d ∷ p ∷ []
  namesI (vst p k s)        = p ∷ s ∷ []
  namesI (vaddr d p k)      = d ∷ p ∷ []
  namesI (valloc d k)       = d ∷ []
  namesI (vfree p k)        = p ∷ []
  namesI (vfreec f l k)     = f ∷ l ∷ []
  namesI (vpush s)          = s ∷ []
  namesI (vpop d)           = d ∷ []
  namesI (vpushz p k)       = p ∷ []
  namesI (vtake d k)        = d ∷ []
  namesI (vgive s k)        = s ∷ []
  namesI (vbump d k)        = d ∷ []
  namesI (vbumpt d k)       = d ∷ []
  namesI vfits              = []
  namesI (vroom n)          = []
  namesI (vkeep s)          = s ∷ []
  namesI (vcallt f as rs)   = as ++ rs
  namesI (vlit d v)         = d ∷ []
  namesI (vtag d t)         = d ∷ []
  namesI (vcode d ℓ)        = d ∷ []
  namesI (vop s as rs)      = as ++ rs
  namesI (vnz d s)          = d ∷ s ∷ []
  namesI (vz d s)           = d ∷ s ∷ []
  namesI (vcall f as rs)    = as ++ rs
  namesI (vcallc c w as rs) = c ∷ as ++ rs

  bufI : VIns ℕ → ℕ
  bufI (vop s as rs)      = length as + length rs
  bufI (vcall f as rs)    = length as ⊔ length rs
  bufI (vcallt f as rs)   = length as ⊔ length rs
  bufI (vcallc c w as rs) = length as ⊔ length rs
  {-# CATCHALL #-}
  bufI i                  = 0

  -- over a code: the largest name plus one, the buffer
  sizeC : VCode ℕ → ℕ × ℕ
  sizeC (i ⨾ c)              = let r = sizeC c in maxN (namesI i) ⊔ proj₁ r , bufI i ⊔ proj₂ r
  sizeC (jmp l as)           = maxN as , length as
  sizeC (brt t l₀ a₀ l₁ a₁)  = maxN (t ∷ a₀ ++ a₁) , length a₀ ⊔ length a₁
  sizeC (ret xs)             = maxN xs , length xs
  sizeC leave                = 0 , 0

  -- over the blocks, from the entry's
  sizeBs : List (VBlock ℕ) → ℕ × ℕ → ℕ × ℕ
  sizeBs []       acc = acc
  sizeBs (b ∷ bs) acc = let r = sizeC (VBlock.body b) in sizeBs bs (maxN (VBlock.params b) ⊔ proj₁ r ⊔ proj₁ acc , length (VBlock.params b) ⊔ proj₂ r ⊔ proj₂ acc)

  sizeF : VFun ℕ → ℕ × ℕ
  sizeF f = sizeBs (VFun.blocks f) (let r = sizeC (VFun.entry f) in maxN (VFun.params f) ⊔ proj₁ r , length (VFun.params f) ⊔ proj₂ r)

  ----------------------------------------------------------------------
  -- ★ the code, in a function's frame `B` (the buffer's size; the save slot `B`, a slot colour's name past it)
  ----------------------------------------------------------------------

  -- ★ D636: the names a code uses, a name once per use
  usesC : VCode ℕ → List ℕ
  usesC (i ⨾ c)             = useI i ++ usesC c
  usesC (jmp l as)          = as
  usesC (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
  usesC (ret xs)            = xs
  usesC leave               = []

  usesF : VFun ℕ → List ℕ
  usesF f = foldr (λ b acc → usesC (VBlock.body b) ++ acc) (usesC (VFun.entry f)) (VFun.blocks f)

  countN : ℕ → List ℕ → ℕ
  countN x []       = 0
  countN x (y ∷ ys) = (if x ≡ᵇ y then 1 else 0) + countN x ys

  -- ★ D779: a call passes `a` words in registers when they fit in the `k` allocatable ones
  inRegsN : ℕ → Bool
  inRegsN a = a ≤ᵇ k

  -- D815: a call's `a` arguments fit from `Gp argBase`
  argsInRegs : ℕ → Bool
  argsInRegs a = inRegsN (argBase + a)

  -- (D779 stage B) the most words any `ret` of a code returns, and of a function (its entry, its blocks):
  -- a callee keeps the area's address only when this does not fit, the only case a return goes through it
  retsC : VCode ℕ → ℕ
  retsC (i ⨾ c)             = retsC c
  retsC (jmp l as)          = 0
  retsC (brt t l₀ a₀ l₁ a₁) = 0
  retsC (ret xs)            = length xs
  retsC leave               = 0

  retsF : VFun ℕ → ℕ
  retsF f = foldr (λ b acc → retsC (VBlock.body b) ⊔ acc) (retsC (VFun.entry f)) (VFun.blocks f)

  -- (`us`: the function's uses, `usesF`)
  module InFun (owner : EntryId) (B : ℕ) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
    -- a name's slot: its colour's (`VCode.Compile.Check.allocV`), past the buffer and the save slot, the
    -- slot colours from `k` on (`Compile.Slot`, D793)
    sl : ℕ → ℕ
    sl n = slot k B (col n)

    -- ★ D538: a colour `< k` is a register, `Gp` of it
    inReg : ℕ → Bool
    inReg n = col n <ᵇ k

    gp : ℕ → AbstractReg
    gp n = Gp (col n)

    -- a name's location, as a number (registers first, then slots): equal iff the same location
    locN : ℕ → ℕ
    locN n = if inReg n then col n else k + sl n

    -- a name's word into a role register; a role register's word into a name
    get : AbstractReg → ℕ → AbstractInstr
    get r n = if inReg n then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r

    -- D814 (PROTOTYPE): a name as an operand register: its own, or the role register `r` it is loaded into
    regOr : AbstractReg → ℕ → AbstractReg
    regOr r n = if inReg n then gp n else r

    ldOr : AbstractReg → ℕ → AbstractTrace
    ldOr r n = if inReg n then [] else get r n ∷ []

    put : ℕ → AbstractTrace
    put n = if inReg n then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ []

    -- a source's word into a name (into its register directly)
    into : ℕ → Src → AbstractTrace
    into n s = if inReg n then instr-load s (gp n) ∷ [] else instr-load s Output ∷ store-at-slot (sl n) ∷ []

    -- a load of `Output` as a load of a name (plan 0.159 C11: a literal straight into its register)
    litInto : ℕ → AbstractInstr → AbstractTrace
    litInto n (instr-load s Output) = into n s
    {-# CATCHALL #-}
    litInto n i                     = i ∷ put n

    -- a name's word into a slot; a slot's word into a name
    toSlot : ℕ → ℕ → AbstractTrace
    toSlot n j = if inReg n then instr-store (gp n) (p-slot j) ∷ [] else load-from-slot (sl n) ∷ store-at-slot j ∷ []

    fromSlot : ℕ → ℕ → AbstractTrace
    fromSlot j n = into n (s-word (p-slot j))

    -- a name's word, as a pointer base: its register, or `Input1` loaded from its slot
    base : ℕ → AbstractTrace × AbstractReg
    base n = if inReg n then [] , gp n else restore-input (sl n) ∷ [] , Input1

    -- a block's label, a branch stub's
    lab : ℕ → LabelId
    lab l = labOf owner l

    -- names into the buffer from slot `k`; the buffer into names
    toBuf : ℕ → List ℕ → AbstractTrace
    toBuf j []       = []
    toBuf j (n ∷ ns) = toSlot n j ++ toBuf (suc j) ns

    fromBuf : ℕ → List ℕ → AbstractTrace
    fromBuf j []       = []
    fromBuf j (n ∷ ns) = fromSlot j n ++ fromBuf (suc j) ns

    -- ★ D628: a name's location
    locOf : ℕ → Loc
    locOf n = if inReg n then lr (col n) else ls (sl n)

    -- the argument/parameter pairs whose locations differ (a coalesced move costs nothing)
    pairsL : List ℕ → List ℕ → List (Loc × Loc)
    pairsL (a ∷ as) (p ∷ ps) = pairStep (locOf a) (locOf p) (pairsL as ps)
    pairsL []       ps       = []
    pairsL (a ∷ as) []       = []

    -- every argument/parameter pair
    pairsA : List ℕ → List ℕ → List (Loc × Loc)
    pairsA (a ∷ as) (p ∷ ps) = (locOf a , locOf p) ∷ pairsA as ps
    pairsA []       ps       = []
    pairsA (a ∷ as) []       = []

    -- the argument/parameter pairs whose locations differ (D567's)
    differ : List ℕ → List ℕ → List ℕ × List ℕ
    differ (a ∷ as) (p ∷ ps) = let r = differ as ps in if locN a ≡ᵇ locN p then r else (a ∷ proj₁ r , p ∷ proj₂ r)
    differ []       ps       = [] , []
    differ (a ∷ as) []       = [] , []

    -- through the buffer (D567): the fallback when the sequence fails its check
    bufMoves : List ℕ → List ℕ → AbstractTrace
    bufMoves as ps′ = toBuf 0 (proj₁ (differ as ps′)) ++ fromBuf 0 (proj₂ (differ as ps′))

    -- ★ D649: the parallel move's sequence when it passes its check, else the buffer's
    movesChk : List ℕ → List ℕ → List (Loc × Loc) → AbstractTrace
    movesChk as ps′ q = if pmOK (pairsA as ps′) q then movesL q else bufMoves as ps′

    -- a jump's moves: its arguments onto the target's parameters, location to location
    movesTo : (ℕ → List ℕ) → ℕ → List ℕ → AbstractTrace
    movesTo ps l as = movesChk as (ps l) (pmSeq (pairsL as (ps l)))

    -- a jump to block `l`, none when `l` is the next block `nx` (the code falls into it)
    goto : ℕ → ℕ → AbstractTrace
    goto nx l = if l ≡ᵇ nx then [] else instr-ctrl (c-jmp (lab l)) ∷ []

    jumpTo : (ℕ → List ℕ) → ℕ → ℕ → List ℕ → AbstractTrace
    jumpTo ps nx l as = movesTo ps l as ++ goto nx l

    -- the sigop's code (`VCode.Syntax.Step.opRun`)
    argC : Kind → List ℕ → AbstractTrace
    argC k-reg  (a ∷ _) = get Input1 a ∷ []
    argC k-reg  []      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-mem  as      = lea-slot 0 ∷ mov-to-input ∷ []
    argC k-none as      = lea-slot 0 ∷ mov-to-input ∷ []

    ansC : Kind → ℕ → AbstractTrace
    ansC k-mem  a = lea-slot a ∷ []
    ansC k-reg  a = []
    ansC k-none a = []

    outC : Kind → ℕ → List ℕ → AbstractTrace
    outC k-reg  a (r ∷ _) = put r
    outC k-reg  a []      = []
    outC k-mem  a rs      = fromBuf a rs
    outC k-none a rs      = []

    -- a call through `Input1`: the buffer
    -- (D779 stage B) the area's address into `Input1`, unless the results come back in registers
    areaIf : Bool → AbstractTrace
    areaIf true  = []
    areaIf false = lea-slot 0 ∷ mov-to-input ∷ []

    callArea : List ℕ → AbstractTrace
    callArea as = toBuf 0 as ++ lea-slot 0 ∷ mov-to-input ∷ []

    -- ★ D779: words that fit go in registers: names onto `Gp j, Gp (j+1), …` and back, as a parallel
    -- move checked like a jump's (D649); when the check fails, through the buffer
    toRegsP : ℕ → List ℕ → List (Loc × Loc)
    toRegsP j []       = []
    toRegsP j (n ∷ ns) = (locOf n , lr j) ∷ toRegsP (suc j) ns

    fromRegsP : ℕ → List ℕ → List (Loc × Loc)
    fromRegsP j []       = []
    fromRegsP j (n ∷ ns) = (lr j , locOf n) ∷ fromRegsP (suc j) ns

    dropSame : List (Loc × Loc) → List (Loc × Loc)
    dropSame []             = []
    dropSame ((s , d) ∷ ms) = pairStep s d (dropSame ms)

    -- (the buffer's slot `j` and `Gp j`, pairwise: the fallback's moves, which `movesL` runs one by one)
    -- (D815: `Gp (o + j)` with the buffer's slot `j`, `o` the registers' base)
    regPairs : ℕ → ℕ → ℕ → List (Loc × Loc)
    regPairs o j zero    = []
    regPairs o j (suc n) = (lr (o + j) , ls j) ∷ regPairs o (suc j) n

    bufPairs : ℕ → ℕ → ℕ → List (Loc × Loc)
    bufPairs o j zero    = []
    bufPairs o j (suc n) = (ls j , lr (o + j)) ∷ bufPairs o (suc j) n

    regsToBuf : ℕ → ℕ → AbstractTrace
    regsToBuf o n = movesL (regPairs o 0 n)

    bufToRegs : ℕ → ℕ → AbstractTrace
    bufToRegs o n = movesL (bufPairs o 0 n)

    viaQ : List (Loc × Loc) → List (Loc × Loc) → AbstractTrace → AbstractTrace
    viaQ al q fb = if pmOK al q then movesL q else fb

    -- names into `Gp 0 …` (a call's arguments, a return's results)
    -- (D815: from `Gp o`: `argBase` for a call's arguments, 0 for a return's results)
    namesToRegs : ℕ → List ℕ → AbstractTrace
    namesToRegs o ns = viaQ (toRegsP o ns) (pmSeq (dropSame (toRegsP o ns))) (toBuf 0 ns ++ bufToRegs o (length ns))

    -- `Gp 0 …` into names (a call's results, a function's parameters)
    regsToNames : ℕ → List ℕ → AbstractTrace
    regsToNames o ns = viaQ (fromRegsP o ns) (pmSeq (dropSame (fromRegsP o ns))) (regsToBuf o (length ns) ++ fromBuf 0 ns)

    -- a call's code before its control transfer: the arguments in registers or the area, `Input1` at the area
    -- (stage B: the area's address only when the results go through it)
    callPass : List ℕ → List ℕ → AbstractTrace
    callPass as rs = if argsInRegs (length as) then namesToRegs argBase as ++ areaIf (inRegsN (length rs)) else callArea as

    callBack : List ℕ → AbstractTrace
    callBack rs = if inRegsN (length rs) then regsToNames 0 rs else fromBuf 0 rs

    -- a sigop through the buffer: its argument's words stored, `Input1` at them (a scalar in it), the call
    vopBuf : Sig → List ℕ → List ℕ → AbstractTrace
    vopBuf s as rs =
      let kA = kind (SigOpInfo.baseA (Sig.info s)) ; kB = kind (SigOpInfo.conB (Sig.info s)) ; a = length as
      in toBuf 0 as ++ argC kA as ++ ansC kB a ++ instr-sigop (Sig.info s) ∷ outC kB a rs

    -- ★ D629: a sigop on registers (`r-sigop`): each operand's register, a slot's loaded into `Output`,
    -- then `Input1` (more than two in slots: the buffer); the answer into its name's register, or
    -- `Output` stored to its slot
    spillRegs : List AbstractReg
    spillRegs = Output ∷ Input1 ∷ []

    -- (plan 0.159, the x86 divide) the registers an r-sigop's spilled operands may load into: none where the
    -- target's code for it writes `Output`/`Input1` (`RegOps.rkill`, the machine's kill), so such a sigop with a
    -- spilled operand is called, never inline with an operand in a register its code overwrites
    spillFor : Sig → (ℕ → Maybe ℕ) → List AbstractReg
    spillFor s lm = if RegOps.rkill ro (Sig.info s) lm then [] else spillRegs

    consR : ROpnd → AbstractTrace → Maybe (AbstractTrace × List ROpnd) → Maybe (AbstractTrace × List ROpnd)
    consR r t (just (c , rs)) = just (t ++ c , r ∷ rs)
    consR r t nothing         = nothing

    -- (`mf`: an operand whose word is in memory, at word `k` of the block register `r` points at:
    -- D636/D638's fused load. On an arch whose operands may be in memory the operand itself, else
    -- loaded into a free register, as a name in a slot is)
    -- (prototype: a KNOWN operand, a word in memory or a literal (`ro-lit`), the arch's flag saying whether
    -- it may stand as the operand itself)
    Mem′ : Set
    Mem′ = Maybe ROpnd

    -- the operands known to be literals, by position
    litO : Mem′ → Maybe ℕ
    litO (just (ro-lit n)) = just n
    {-# CATCHALL #-}
    litO o                 = nothing

    litsM : (ℕ → Mem′) → List ℕ → ℕ → Maybe ℕ
    litsM mf []       i       = nothing
    litsM mf (a ∷ as) zero    = litO (mf a)
    litsM mf (a ∷ as) (suc i) = litsM mf as i

    okO : ROpnd → Bool
    okO (ro-reg _)  = true
    okO (ro-at _ _) = RegOps.mem-opnd ro
    okO (ro-lit _)  = RegOps.imm-opnd ro

    srcO : ROpnd → Src
    srcO (ro-reg r)  = s-reg r
    srcO (ro-at r k) = s-word (p-at r k)
    srcO (ro-lit n)  = s-const fits-int (Data.Integer.+ n)

    opRegs : (ℕ → Mem′) → List AbstractReg → List ℕ → Maybe (AbstractTrace × List ROpnd)
    opAt   : (ℕ → Mem′) → Mem′ → ℕ → List AbstractReg → List ℕ → Maybe (AbstractTrace × List ROpnd)
    opKn   : (ℕ → Mem′) → Bool → ROpnd → List AbstractReg → List ℕ → Maybe (AbstractTrace × List ROpnd)
    opLd   : (ℕ → Mem′) → Src → List AbstractReg → List ℕ → Maybe (AbstractTrace × List ROpnd)
    opRegs mf free []       = just ([] , [])
    opRegs mf free (a ∷ as) = opAt mf (mf a) a free as
    opAt mf (just o) a free as = opKn mf (okO o) o free as
    opAt mf nothing        a free as =
      if inReg a then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as
    opKn mf true  o free as = consR o [] (opRegs mf free as)
    opKn mf false o free as = opLd mf (srcO o) free as
    opLd mf src []       as = nothing
    opLd mf src (f ∷ fs) as = consR (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as)

    noMem : ℕ → Mem′
    noMem _ = nothing

    vopReg : Sig → List ℕ → List ℕ → Maybe (AbstractTrace × List ROpnd) → AbstractTrace
    vopReg s as (r ∷ []) (just (c , ars)) =
      c ++ (if inReg r then instr-reg-op (r-sigop (Sig.info s) ars (gp r)) ∷ []
            else instr-reg-op (r-sigop (Sig.info s) ars Output) ∷ store-at-slot (sl r) ∷ [])
    {-# CATCHALL #-}
    vopReg s as rs _ = vopBuf s as rs

    insC : VIns ℕ → AbstractTrace
    insC (vmov d s)     = if locN s ≡ᵇ locN d then [] else
                            (if inReg s then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                             else into d (s-word (p-slot (sl s))))
    insC (vld d p j)    = let b = base p in proj₁ b ++ into d (s-word (p-at (proj₂ b) j))
    insC (vst p j s)    = let b = base p in
                          proj₁ b ++ (if inReg s then instr-store (gp s) (p-at (proj₂ b) j) ∷ []
                                      else load-from-slot (sl s) ∷ instr-store Output (p-at (proj₂ b) j) ∷ [])
    insC (vaddr d p j)  = let b = base p in proj₁ b ++ into d (s-addr-at (proj₂ b) j)
    insC (valloc d j)   = if RegOps.alloc-any ro ∧ inReg d then instr-alloc-heap (gp d) j ∷ [] else instr-alloc-heap Output j ∷ put d
    -- (plan 0.159: a block freed is a chain of one, its first and its last the same — the hand's FREE2, two moves: its
    -- link := the head, the head := it; no scratch word saved, no move into a fixed register)
    insC (vfree p j)    = ldOr Input1 p ++ instr-free-chain j (regOr Input1 p) (regOr Input1 p) ∷ []
    insC (vfreec f l j) = ldOr Output f ++ ldOr Input1 l ++ instr-free-chain j (regOr Output f) (regOr Input1 l) ∷ []
    insC (vpush s)      = if inReg s then instr-ctrl (c-push (gp s)) ∷ [] else load-from-slot (sl s) ∷ instr-ctrl (c-push Output) ∷ []
    insC (vpushz p j)   = let b = base p in proj₁ b ++ instr-ctrl (c-push-at (proj₂ b) j) ∷ []
    insC (vtake d j)    = if inReg d then instr-list (l-take (gp d) j) ∷ [] else instr-list (l-take Output j) ∷ store-at-slot (sl d) ∷ []
    insC (vgive s j)    = if inReg s then instr-list (l-give (gp s) j) ∷ [] else load-from-slot (sl s) ∷ instr-list (l-give Output j) ∷ []
    insC (vbump d j)    = if inReg d then instr-list (l-bump (gp d) j) ∷ [] else instr-list (l-bump Output j) ∷ store-at-slot (sl d) ∷ []
    insC (vbumpt d j)   = if inReg d then instr-list (l-bumpt (gp d) j) ∷ [] else instr-list (l-bumpt Output j) ∷ store-at-slot (sl d) ∷ []
    insC vfits          = instr-list l-fits ∷ []
    insC (vroom n)      = instr-list (l-room n) ∷ []
    insC (vkeep s)      = if inReg s then instr-ctrl (c-keep (gp s)) ∷ [] else load-from-slot (sl s) ∷ instr-ctrl (c-keep Output) ∷ []
    insC (vcallt f as rs) = callPass as rs ++ instr-ctrl (c-call-top f) ∷ callBack rs
    insC (vpop d)       = if inReg d then instr-ctrl (c-pop (gp d)) ∷ [] else instr-ctrl (c-pop Output) ∷ store-at-slot (sl d) ∷ []
    insC (vlit d v)     = litInto d (ldConst v)
    insC (vtag d t)     = into d (s-tag t)
    insC (vcode d ℓ)    = into d (s-code ℓ)
    insC (vop s as rs)  = if regSig s then vopReg s as rs (opRegs noMem (spillFor s (litsM noMem as)) as) else vopBuf s as rs
    insC (vnz d s)      = get Output s ∷ instr-reg-op out-nz ∷ put d
    insC (vz d s)       = get Output s ∷ instr-reg-op out-z ∷ put d
    insC (vcall f as rs) = callPass as rs ++ instr-ctrl (c-call-fn f) ∷ callBack rs
    -- (the closure register the address of the code word before it: the call goes through `+1`)
    insC (vcallc c w as rs) =
      get Input1 c ∷ addr-at (w ∸ 1) ∷ mov-to-input ∷ instr-save-closure-reg
      ∷ callPass as rs ++ instr-call-closure ∷ callBack rs

    -- (D572) the results out through the caller's area (`Input1`), word `j` on
    retOut : ℕ → List ℕ → AbstractTrace
    retOut j []       = []
    retOut j (n ∷ ns) = (if inReg n then instr-store (gp n) (p-at Input1 j) ∷ [] else load-from-slot (sl n) ∷ store-at j ∷ [])
                        ++ retOut (suc j) ns

    -- ★ D630: a branch on the tag's register (a tag in a slot loaded into `Output`), the jump when its
    -- test is `z`
    testC : ℕ → AbstractTrace
    testC t = if inReg t then [] else instr-load (s-word (p-slot (sl t))) Output ∷ []

    br : ℕ → Bool → LabelId → AbstractInstr
    br t z ℓ = instr-ctrl (c-branch-reg (cd-tag (if inReg t then gp t else Output)) z ℓ)

    -- a branch, its two sides' moves given: a side with no moves is the jump's (the polarity chosen so the
    -- other side's code follows, falling into the block laid out next); both with moves, the zero side's
    -- through a stub (`m`)
    -- (plan 0.165 C1: over the branch's setup `pre` and its jump `bj`, a tag's or a comparison's)
    brtK : ℕ → ℕ → AbstractTrace → (Bool → LabelId → AbstractInstr) → ℕ → ℕ → AbstractTrace → AbstractTrace → AbstractTrace × ℕ
    brtK nx m pre bj l₀ l₁ [] [] =
      pre ++ (if l₀ ≡ᵇ nx then bj false (lab l₁) ∷ [] else bj true (lab l₀) ∷ goto nx l₁) , m
    brtK nx m pre bj l₀ l₁ [] (j ∷ js) = pre ++ bj true (lab l₀) ∷ j ∷ js ++ goto nx l₁ , m
    brtK nx m pre bj l₀ l₁ (i ∷ is) [] = pre ++ bj false (lab l₁) ∷ i ∷ is ++ goto nx l₀ , m
    brtK nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) =
      pre ++ bj true (lab m) ∷ j ∷ js ++ instr-ctrl (c-jmp (lab l₁))
      ∷ instr-ctrl (c-label (lab m)) ∷ i ∷ is ++ goto nx l₀ , suc m

    brtC : ℕ → ℕ → ℕ → ℕ → ℕ → AbstractTrace → AbstractTrace → AbstractTrace × ℕ
    brtC nx m t = brtK nx m (testC t) (br t)

    -- ★ (plan 0.165 C1) a comparison whose `Bool` is cased at once: its block one comparison of the
    -- argument's two words (`cmpOfE`), the 0/1 word and its tag used by the flag and the branch alone
    -- (`once`) — one compare-and-branch on the operands (x86 `cmp; jcc`), no word, no tag
    cmpOfE : ∀ {A B} → SigOpSem A B → Maybe CmpOp
    cmpOfE (blockV (acmp o (ainput (go-fst here-int)) (ainput (go-snd here-int))) _ _) = just o
    {-# CATCHALL #-}
    cmpOfE _ = nothing

    brc : CmpOp → AbstractReg → ROpnd → Bool → LabelId → AbstractInstr
    brc o r x z ℓ = instr-ctrl (c-branch-reg (cd-cmp o r x) z ℓ)

    orC : Maybe (AbstractTrace × ℕ) → AbstractTrace × ℕ → AbstractTrace × ℕ
    orC (just r) d = r
    orC nothing  d = d

    consT : AbstractTrace → AbstractTrace × ℕ → AbstractTrace × ℕ
    consT t (r , m) = t ++ r , m

    -- ★ D636: a load whose word has its one use in the register sigop next (`once`), its block's
    -- pointer in a register: on an arch whose operands may be in memory the sigop's operand in memory,
    -- no load (x86 `addq 8(%r14), %r13`); D638: else loaded straight into the sigop's operand register,
    -- the name no location (riscv `ld a0, 8(s4); add s3, a0, s3`). Only when the sigop is a register
    -- sigop as it stands (its other operands placed, one answer); else the load, then the sigop
    once : ℕ → Bool
    once h = countN h us ≡ᵇ 1

    atH : ℕ → ROpnd → ℕ → Mem′
    atH h o a = if h ≡ᵇ a then just o else nothing

    fuse? : ℕ → ℕ → Sig → List ℕ → Bool
    fuse? h p s as = regSig s ∧ inReg p ∧ once h ∧ memN h as

    -- a register sigop's operands, at those known to be literals (`mf`)
    regO : (ℕ → Mem′) → Sig → List ℕ → Maybe (AbstractTrace × List ROpnd)
    regO mf s as = if regSigL s (litsM mf as) then opRegs mf (spillFor s (litsM mf as)) as else nothing

    orM : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
    orM (just x) d = just x
    orM nothing  d = d

    -- (plan 0.159 C11) the comparison whose answer `a` is read once, as the tag `t` (`z`: flipped, so the opposite
    -- one), `t` in a register
    flipS : Bool → Sig → CmpOp → Sig
    flipS true  s o = sig (cmp-block-info (int-c (c-not o)))
    flipS false s o = s
    viaS : Bool → Sig → Maybe CmpOp → Maybe Sig
    viaS z s (just o) = just (flipS z s o)
    viaS z s nothing  = nothing
    tagS : Bool → Sig → ℕ → ℕ → ℕ → Maybe Sig
    tagS z s a t a′ = if (a ≡ᵇ a′) ∧ once a ∧ inReg t then viaS z s (cmpOfE (SigOpInfo.sem (Sig.info s))) else nothing

    -- the arm a tag picks (`tag-test`: 0 the first, any other the second)
    pickL : ∀ {A : Set} → ℕ → A → A → A
    pickL zero    x y = x
    pickL (suc _) x y = y

    -- ★ a code; `ps` the blocks' parameters, `nx` the block laid out next, `m` the next stub label (past the blocks')
    codeC : (ℕ → List ℕ) → ℕ → ℕ → VCode ℕ → AbstractTrace × ℕ
    litC  : (ℕ → List ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → AbstractTrace × ℕ
    seqC  : (ℕ → List ℕ) → ℕ → ℕ → VIns ℕ → VCode ℕ → AbstractTrace × ℕ
    cmpM  : (ℕ → List ℕ) → ℕ → ℕ → (ℕ → Mem′) → Sig → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → Maybe (AbstractTrace × ℕ)
    cmpC  : (ℕ → List ℕ) → ℕ → ℕ → Maybe CmpOp → Maybe (AbstractTrace × List ROpnd)
          → ℕ → List ℕ → ℕ → List ℕ → Maybe (AbstractTrace × ℕ)
    casedM : (ℕ → List ℕ) → ℕ → ℕ → (ℕ → Mem′) → Sig → List ℕ → ℕ → ℕ → ℕ → VCode ℕ → Maybe (AbstractTrace × ℕ)
    tagM  : (ℕ → List ℕ) → ℕ → ℕ → (ℕ → Mem′) → List ℕ → ℕ → VCode ℕ → Maybe Sig → Maybe (AbstractTrace × ℕ)
    tagR  : (ℕ → List ℕ) → ℕ → ℕ → Sig → List ℕ → ℕ → VCode ℕ → Maybe (AbstractTrace × List ROpnd) → Maybe (AbstractTrace × ℕ)
    litM  : (ℕ → List ℕ) → ℕ → ℕ → (ℕ → Mem′) → Sig → List ℕ → List ℕ → VCode ℕ → Maybe (AbstractTrace × ℕ)
    regM  : (ℕ → List ℕ) → ℕ → ℕ → Sig → List ℕ → List ℕ → VCode ℕ → Maybe (AbstractTrace × List ROpnd) → Maybe (AbstractTrace × ℕ)
    fuseC : (ℕ → List ℕ) → ℕ → ℕ → VIns ℕ → Sig → List ℕ → List ℕ → VCode ℕ → VCode ℕ
          → Maybe (AbstractTrace × List ROpnd) → AbstractTrace × ℕ
    seqC ps nx m (vld h p j) c₀@(vop s as rs ⨾ c) =
      if fuse? h p s as then fuseC ps nx m (vld h p j) s as rs c c₀ (opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as)
      else consT (insC (vld h p j)) (codeC ps nx m c₀)
    -- (plan 0.159 C11) a word loaded for the branch on it alone: tested where it lies, on an arch whose instructions
    -- read memory
    seqC ps nx m (vld h p j) (brt t l₀ a₀ l₁ a₁) =
      if (h ≡ᵇ t) ∧ once h ∧ inReg p ∧ RegOps.mem-opnd ro
      then brtK nx m [] (λ z ℓ → instr-ctrl (c-branch-reg (cd-mem (gp p) j) z ℓ)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
      else consT (insC (vld h p j)) (codeC ps nx m (brt t l₀ a₀ l₁ a₁))
    -- ★ D803: a branch on the tag just written is a jump to the arm the tag picks (the machine's
    -- `tag-test`: 0 the first); the tag is not written when the branch is its only use (`once`: a jump
    -- keeps the environment, so a name the arm does not pass may still be read past it)
    seqC ps nx m (vtag t c) (brt t′ l₀ a₀ l₁ a₁) =
      if t ≡ᵇ t′ then litC ps nx m t c (pickL c l₀ l₁) (pickL c a₀ a₁)
      else consT (insC (vtag t c)) (codeC ps nx m (brt t′ l₀ a₀ l₁ a₁))
    -- ★ (plan 0.159 C11) a comparison whose `Bool` is cased at once (`casedM`), or kept: then its 0/1 word is the tag,
    -- where the comparison leaves it; flipped, the opposite comparison's
    seqC ps nx m (vop s as (a ∷ [])) c₀@(vnz t a′ ⨾ c) =
      orC (orM (casedM ps nx m noMem s as a t a′ c) (tagM ps nx m noMem as t c (tagS false s a t a′)))
          (consT (insC (vop s as (a ∷ []))) (codeC ps nx m c₀))
    seqC ps nx m (vop s as (a ∷ [])) c₀@(vz t a′ ⨾ c) =
      orC (tagM ps nx m noMem as t c (tagS true s a t a′)) (consT (insC (vop s as (a ∷ []))) (codeC ps nx m c₀))
    -- (prototype) a literal whose one use is the register sigop next: the sigop's immediate, no load
    seqC ps nx m (vlit {int} d (Data.Integer.+ n)) c₀@(vop s as rs ⨾ c) =
      orC (if once d ∧ memN d as ∧ (n <ᵇ 2147483648) then litM ps nx m (atH d (ro-lit n)) s as rs c else nothing)
          (consT (insC (vlit d (Data.Integer.+ n))) (codeC ps nx m c₀))
    {-# CATCHALL #-}
    seqC ps nx m i c = consT (insC i) (codeC ps nx m c)
    cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁ =
      cmpC ps nx m (if (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t then cmpOfE (SigOpInfo.sem (Sig.info s)) else nothing)
        (opRegs mf spillRegs as) l₀ a₀ l₁ a₁
    cmpC ps nx m (just o) (just (pre , ro-reg r ∷ x ∷ [])) l₀ a₀ l₁ a₁ =
      just (brtK nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))
    {-# CATCHALL #-}
    cmpC ps nx m _ _ l₀ a₀ l₁ a₁ = nothing
    litM ps nx m mf s as (a ∷ []) c₀@(vnz t a′ ⨾ c) =
      orM (casedM ps nx m mf s as a t a′ c)
          (orM (tagM ps nx m mf as t c (tagS false s a t a′)) (regM ps nx m s as (a ∷ []) c₀ (regO mf s as)))
    litM ps nx m mf s as (a ∷ []) c₀@(vz t a′ ⨾ c) =
      orM (tagM ps nx m mf as t c (tagS true s a t a′)) (regM ps nx m s as (a ∷ []) c₀ (regO mf s as))
    {-# CATCHALL #-}
    litM ps nx m mf s as rs c = regM ps nx m s as rs c (regO mf s as)
    casedM ps nx m mf s as a t a′ (brt t′ l₀ a₀ l₁ a₁) = cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁
    {-# CATCHALL #-}
    casedM ps nx m mf s as a t a′ c                    = nothing
    tagM ps nx m mf as t c (just s) = tagR ps nx m s as t c (regO mf s as)
    tagM ps nx m mf as t c nothing  = nothing
    tagR ps nx m s as t c (just oc) = just (consT (vopReg s as (t ∷ []) (just oc) ++ instr-reg-op (r-bit (gp t)) ∷ []) (codeC ps nx m c))
    tagR ps nx m s as t c nothing   = nothing
    regM ps nx m s as (r ∷ []) c (just oc) = just (consT (vopReg s as (r ∷ []) (just oc)) (codeC ps nx m c))
    {-# CATCHALL #-}
    regM ps nx m s as rs c _ = nothing
    fuseC ps nx m i s as (r ∷ []) c c₀ (just oc) = consT (vopReg s as (r ∷ []) (just oc)) (codeC ps nx m c)
    {-# CATCHALL #-}
    fuseC ps nx m i s as rs c c₀ _ = consT (insC i) (codeC ps nx m c₀)
    litC ps nx m t c l a = (if once t then [] else insC (vtag t c)) ++ jumpTo ps nx l a , m
    codeC ps nx m (i ⨾ c) = seqC ps nx m i c
    codeC ps nx m (jmp l as) = jumpTo ps nx l as , m
    codeC ps nx m (brt t l₀ a₀ l₁ a₁) = brtC nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
    -- the results through the saved area, then the return
    codeC ps nx m (ret xs) =
      (if inRegsN (length xs) then namesToRegs 0 xs else restore-input B ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ [] , m
    codeC ps nx m leave = instr-ctrl c-leave ∷ [] , m

    -- the parameters of block `l`
    paramsAt : List (VBlock ℕ) → ℕ → List ℕ
    paramsAt []       l       = []
    paramsAt (b ∷ bs) zero    = VBlock.params b
    paramsAt (b ∷ bs) (suc l) = paramsAt bs l

    -- the blocks from label `l` on, each under its label (`m` the next stub label)
    blocksC : (ℕ → List ℕ) → ℕ → ℕ → List (VBlock ℕ) → AbstractTrace
    blocksC ps l m []        = []
    blocksC ps l m (b ∷ bs′) = blockStep ps l bs′ (codeC ps (suc l) m (VBlock.body b))
      where
        blockStep : (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → AbstractTrace × ℕ → AbstractTrace
        blockStep ps l bs′ (r , m′) = instr-ctrl (c-label (lab l)) ∷ r ++ blocksC ps (suc l) m′ bs′

    -- ★ a function's body: its entry code (block 0 next), then each block under its label
    bodyC : VFun ℕ → AbstractTrace
    bodyC f = bodyB (VFun.blocks f) (paramsAt (VFun.blocks f)) (VFun.entry f)
      where
        bodyE : (ℕ → List ℕ) → List (VBlock ℕ) → AbstractTrace × ℕ → AbstractTrace
        bodyE ps bs (e , m) = e ++ blocksC ps 0 m bs

        bodyB : List (VBlock ℕ) → (ℕ → List ℕ) → VCode ℕ → AbstractTrace
        bodyB bs ps c = bodyE ps bs (codeC ps 0 (length bs) c)

    -- the parameters copied in from the area (`Input1`)
    paramsIn : ℕ → List ℕ → AbstractTrace
    paramsIn j []       = []
    paramsIn j (n ∷ ns) = into n (s-word (p-at Input1 j)) ++ paramsIn (suc j) ns


  bufOf : VFun ℕ → ℕ
  bufOf f = 1 ⊔ proj₂ (sizeF f)

  -- (D585) a name's colour: the allocation's, inside its colours (every name of the function is, by the
  -- checker or the fallback); `0` past them — a total layout, every name's slot inside the frame
  -- (the allocation an ARGUMENT: `colOf f` computes it once, not again per name looked up, which an
  -- Agda `let` — substituted — made MAlonzo do, three times per name)
  colA : (ℕ → ℕ) × ℕ → ℕ → ℕ
  colA a n = if proj₁ a n <ᵇ proj₂ a then proj₁ a n else 0

  -- ★ the ops the emitter computes in line whatever the path it takes (`quiet`), by the function's uses `us`
  -- and which names are in registers: a register sigop (`regSig`), or one that is at its literal (`regSigL`: the
  -- literal just before it, its one use: `seqC`'s immediate), its other operands placed. Where the target's code for
  -- it writes the roles (`RegOps.rkill`, x86's divide) no operand may be in a slot (`spillFor`), else up to two
  litAt : ℕ → ℕ → List ℕ → ℕ → Maybe ℕ
  litAt d n []       i       = nothing
  litAt d n (a ∷ as) zero    = if d ≡ᵇ a then just n else nothing
  litAt d n (a ∷ as) (suc i) = litAt d n as i

  slots : (ℕ → Bool) → List ℕ → ℕ
  slots reg []       = 0
  slots reg (a ∷ as) = (if reg a then 0 else 1) + slots reg as

  placed : (ℕ → Bool) → Sig → (ℕ → Maybe ℕ) → List ℕ → Bool
  placed reg s lm as = slots reg as ≤ᵇ (if RegOps.rkill ro (Sig.info s) lm then 0 else 2)

  -- (a compare that its branch takes over is in line as well, but by `regSig`)
  brNext : VCode ℕ → Bool
  brNext (vnz t a ⨾ brt t′ l₀ a₀ l₁ a₁) = true
  {-# CATCHALL #-}
  brNext c                              = false

  quietL : List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → Sig → List ℕ → VCode ℕ → Bool
  quietL us reg (just (vlit {int} d (Data.Integer.+ n))) s as c =
    (countN d us ≡ᵇ 1) ∧ memN d as ∧ (n <ᵇ 2147483648) ∧ Data.Bool.not (brNext c) ∧ RegOps.imm-opnd ro
    ∧ regSigL s (litAt d n as) ∧ placed (λ a → (a ≡ᵇ d) Data.Bool.∨ reg a) s (litAt d n as) as
  {-# CATCHALL #-}
  quietL us reg p s as c = false

  quiet : List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → VCode ℕ → Bool
  quiet us reg p (vop s as (r ∷ []) ⨾ c) =
    (regSig s ∧ placed reg s (λ _ → nothing) as) Data.Bool.∨ quietL us reg p s as c
  {-# CATCHALL #-}
  quiet us reg p c = false

  -- (`frameless`, an instruction that reaches no frame: `Compile.Bounds`)

  -- (a loop form that pushes nothing has its frame as any function has)
  pushesV : VCode ℕ → Bool
  pushesV (vpush s ⨾ c)    = true
  pushesV (vpushz p j ⨾ c) = true
  pushesV (vkeep s ⨾ c)    = true
  pushesV (vcallt f as rs ⨾ c) = true
  {-# CATCHALL #-}
  pushesV (i ⨾ c)          = pushesV c
  {-# CATCHALL #-}
  pushesV c                = false

  pushesF : VFun ℕ → Bool
  pushesF g = any pushesV (VFun.entry g ∷ Data.List.map VBlock.body (VFun.blocks g))

  -- (D779 stage B) a function keeps the area's address (in its slot `B`) only when a return of it goes through
  -- the area
  saveIf : Bool → ℕ → AbstractTrace
  saveIf true  B = []
  saveIf false B = mov-to-output ∷ store-at-slot B ∷ []

------------------------------------------------------------------------
-- ★ WHERE THE NAMES LIE, and the program emitted there
------------------------------------------------------------------------

-- `H`: how many registers, from the first, a function may write with those it calls (`High`; `λ _ → k`: every call
-- taken to write every register)
module EmitAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where
  open Emit ldConst k ro

  -- ★ what an instruction may write besides its results (`Alloc.Writes`): `q` says which ops are computed in line
  writesAt : (Maybe (VIns ℕ) → VCode ℕ → Bool) → Writes
  writesAt q p (vop s as rs ⨾ c)      = if q p (vop s as rs ⨾ c) then 0 else RegOps.sig-clob ro
  writesAt q p (vcall f as rs ⨾ c)    = H f
  writesAt q p (vcallt f as rs ⨾ c)   = H f
  writesAt q p (vcallc x w as rs ⨾ c) = k
  {-# CATCHALL #-}
  writesAt q p c                      = 0

  -- (the uses an argument: counted once; opaque: a proof compares two colourings by their functions, and the allocator
  -- run on an unknown function does not come to an end)
  opaque
    allocB : VFun ℕ → (ℕ → ℕ) × ℕ
    allocB f = allocU (usesF f) f
      where
        allocU : List ℕ → VFun ℕ → (ℕ → ℕ) × ℕ
        allocU us f = allocV k (writesAt (λ _ _ → false)) (λ reg → writesAt (quiet us reg)) f

  -- (a form: the function in the place of `f`, then those it calls; D810: every one taken, a function that pushes and
  -- reaches its frame reaching it through the frame register, `Prog.bodyR`)
  pickLoop : VFun ℕ → List (VFun ℕ) → List (VFun ℕ)
  pickLoop f []       = f ∷ []
  pickLoop f (g ∷ gs) = g ∷ gs

  -- ★ D810 (plan 0.159 THE CLEANUP step 3, design B): A FUNCTION THAT PUSHES AND REACHES ITS FRAME has a frame register,
  -- `Gp (k ∸ 1)`, the arch's last (a kept one: neither an arith block nor an external call writes it). While words are
  -- pushed the stack pointer is below the frame, so its slots are reached through the register, which holds slot 0's
  -- address (`SV-Ptr (AtStack f 0)`: the flat machine reads any live frame through it, `SMCore.frame-gate`). Its names
  -- are coloured in the others (`allocF`), the colours from `k ∸ 1` on one up (`SkipRegister.skip`), so no name is in the register
  -- and the calling convention (`inRegsN`, `k`'s) is unchanged. A function that pushes and reaches no slot has no
  -- frame (`bare`, plan 0.159 C9); one that pushes nothing is as it was.
  opaque
    allocF : VFun ℕ → (ℕ → ℕ) × ℕ
    allocF f = skipped (allocV (k ∸ 1) (writesAt (λ _ _ → false)) (λ reg → writesAt (quiet (usesF f) reg)) f)
      where
        skipped : (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ
        skipped a = (λ n → Once.LinCore.VCode.Compile.SkipRegister.skip k (proj₁ a n)) , Once.LinCore.VCode.Compile.SkipRegister.count k (proj₂ a)

  rF : AbstractReg
  rF = Gp (k ∸ 1)

  -- (plan 0.159 C9) a function that reaches no slot and calls nothing has no frame (D813, arm 1 list-sum A: every such
  -- function, the leaf's frame elided as the hand's `sumL`; C9 took only those that push)
  -- (D813 proofs: checked on the code as emitted — its buffer `bufOf f`, its frame 0 — and every colour a register, so a
  -- bare function's code is the one checked and no name of it has a slot; route 1: its SigOps word SigOps, so the VCode
  -- machine runs it at a frame of 0 too — implied by the emitted check, a buffered op reaching the frame)
  bareAt : VFun ℕ → Bool
  bareAt f = inRegsN (retsF f) ∧ argsInRegs (length (VFun.params f)) ∧ ((proj₂ (allocB f) ⊔ (1 ∸ k)) ≤ᵇ k)
             ∧ (wordC (VFun.entry f) ∧ wordB (VFun.blocks f))
             ∧ all frameless (InFun.regsToNames (VFun.name f) (bufOf f) 0 (colA (allocB f)) [] argBase (VFun.params f)
                              ++ InFun.bodyC (VFun.name f) (bufOf f) 0 (colA (allocB f)) (usesF f) f)

  regFramed : VFun ℕ → Bool
  regFramed f = pushesF f ∧ Data.Bool.not (bareAt f)

  -- ★ THE ALLOCATION USED (plan 0.159 step 4a (3d)): a function's with a frame register leaves it free
  opaque
    allocOf : VFun ℕ → (ℕ → ℕ) × ℕ
    allocOf f = if regFramed f then allocF f else allocB f

    allocOf-bare : ∀ f → bareAt f ≡ true → allocOf f ≡ allocB f
    allocOf-bare f q = bareB (pushesF f) q
      where
        bareB : ∀ p {b} → b ≡ true → (if p ∧ Data.Bool.not b then allocF f else allocB f) ≡ allocB f
        bareB true  refl = refl
        bareB false refl = refl

  colOf : VFun ℕ → ℕ → ℕ
  colOf f = colA (allocOf f)

  -- the frame's register set to slot 0's address, where a function has one
  setF : Bool → AbstractTrace
  setF true  = instr-load (s-addr-slot 0) rF ∷ []
  setF false = []

  -- an instruction of its body, through the register: a slot's word or address; a call that may write the register keeps
  -- it on the stack across (the callee's bound `H`; a closure's, any; an out-of-line SigOp's, the block it writes)
  keepF : ℕ → AbstractInstr → AbstractTrace
  keepF h i = if k ≤ᵇ h then instr-ctrl (c-push rF) ∷ i ∷ instr-ctrl (c-pop rF) ∷ [] else i ∷ []

  -- …and a call of itself (D930): its room asked right before (`Compile.CallRoom`: this word's, the return address's and
  -- the callee's frame's), so the register is kept without a check
  keepT : ℕ → AbstractInstr → AbstractTrace
  keepT h i = if k ≤ᵇ h then instr-ctrl (c-keep rF) ∷ i ∷ instr-ctrl (c-pop rF) ∷ [] else i ∷ []

  viaF : AbstractInstr → AbstractTrace
  viaF (instr-load (s-word (p-slot s)) r)  = instr-load (s-word (p-at rF s)) r ∷ []
  viaF (instr-store r (p-slot s))          = instr-store r (p-at rF s) ∷ []
  viaF (instr-load (s-addr-slot zero) r)   = instr-load (s-reg rF) r ∷ []
  viaF (instr-load (s-addr-slot (suc s)) r) = instr-load (s-addr-at rF (suc s)) r ∷ []
  viaF i@(instr-ctrl (c-call-fn g))        = keepF (H g) i
  viaF i@(instr-ctrl (c-call-top g))       = keepT (H g) i
  viaF i@instr-call-closure                = keepF k i
  viaF i@(instr-sigop si)                  = keepF (RegOps.sig-clob ro) i
  {-# CATCHALL #-}
  viaF i                                   = i ∷ []

  pickLoops : List (VFun ℕ) → List (List (VFun ℕ)) → List (VFun ℕ)
  pickLoops []       gs       = []
  pickLoops (f ∷ fs) []       = f ∷ fs
  pickLoops (f ∷ fs) (g ∷ gs) = pickLoop f g ++ pickLoops fs gs

  -- ★ THE PROGRAM, given which functions are FREE (plan 0.111): a free function reaches no external call
  -- (`Compile.FreeFunctions`), so its frame need not keep the stack pointer aligned for one
  module Prog (free : EntryId → Bool) where

    -- the words a function's frame holds: what it needs (D585: on a target with no registers, `k = 0`, at
    -- least one name slot, so the clamped colour below has one: a word, only in a function with no names;
    -- with registers the clamped colour is a register; the register colours take no word, D793), rounded
    -- unless it is free (plan 0.111 S2.4b), so that the stack pointer is aligned at an external call
    alignOf : VFun ℕ → ℕ
    alignOf f = if free (VFun.name f) then 0 else RegOps.align-1 ro

    -- (plan 0.159 C9, D813) a function that reaches no slot has no frame — when FREE (plan 0.111: it reaches no
    -- external call, so its frame need not keep the stack aligned; D818: a bare one that tail-calls one that is not
    -- would break the entry's alignment the rounding keeps)
    bare : VFun ℕ → Bool
    bare f = free (VFun.name f) ∧ bareAt f

    frOf : VFun ℕ → ℕ
    frOf f = if bare f then 0 else Once.LinCore.VCode.Compile.FrameSize.round (alignOf f) (VFun.retw f)
               (suc (bufOf f) + ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k))

    -- ★ a function: its entry (the area's address kept when a return needs it, the parameters in from registers
    -- or the area), its code
    funC : VFun ℕ → AbstractTrace
    funC f =
      instr-ctrl (c-entry (VFun.name f) (frOf f))
      ∷ saveIf (inRegsN (retsF f)) (bufOf f)
      ++ ((if argsInRegs (length (VFun.params f))
           then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
           else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f))
          ++ setF (regFramed f))
      ++ InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

    funsC : List (VFun ℕ) → AbstractTrace
    funsC []       = []
    funsC (f ∷ fs) = funC f ++ funsC fs

    -- ★ the program: main from the start, then every function
    progC : VFun ℕ → List (VFun ℕ) → AbstractTrace
    progC mainF fs =
      instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
      ++ funsC fs

    -- ★ D810: a function that pushes and reaches its frame (`regFramed`): as `funC`'s (its entry before any word is pushed:
    -- the slots where the stack pointer has them; the register set), its body through the register
    bodyR : Bool → AbstractTrace → AbstractTrace
    bodyR b t = if b then Data.List.concatMap viaF t else t

    funR : VFun ℕ → AbstractTrace
    funR f =
      instr-ctrl (c-entry (VFun.name f) (frOf f))
      ∷ saveIf (inRegsN (retsF f)) (bufOf f)
      ++ ((if argsInRegs (length (VFun.params f))
           then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
           else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f))
          ++ setF (regFramed f))
      ++ bodyR (regFramed f) (InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f)

    funsR : List (VFun ℕ) → AbstractTrace
    funsR []       = []
    funsR (f ∷ fs) = funR f ++ funsR fs

    -- ★ THE PROGRAM EMITTED (`Compile.High.progH`): `progC`'s where no function pushes and reaches its frame, so on
    -- every program the proofs cover (`VCode.Emit.NoPush.Covered.progR≡`)
    progR : VFun ℕ → List (VFun ℕ) → AbstractTrace
    progR mainF fs =
      instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
      ++ funsR fs
