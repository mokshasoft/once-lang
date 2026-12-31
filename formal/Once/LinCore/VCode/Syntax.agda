-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Syntax (was `VCode`, T4b) — plan 0.159 R1 (D524): ★ CODE OVER NAMED WORDS.
--
-- `VCode N`: every word of every value is a NAME (`N`). The image's
-- structural plumbing (pairs, swaps, views, tags) is a renaming of names at
-- compile time (`VCode.Compile.Lower`), so it is not here at all; what is here moves,
-- loads, stores and computes words. One syntax over its name type: the
-- lowering's names are numbers (`VCode ℕ`), the allocator's are locations
-- (`VCode Loc`: a register or a frame slot), and the semantics is generic
-- in `N` — an environment `N → word` beside the flat machine's own heap,
-- event log and allocator, each memory step defined by the flat machine's
-- `exec-abstract` of the instruction the emission uses for it. So a step
-- here and its emitted code agree by construction (`EmitSim`, R4).
--
-- Control: a function is a list of blocks with PARAMETERS (a join's, a
-- loop head's); a jump passes arguments, a branch on a tag word picks one
-- of two jumps; a call passes argument words and binds result words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; e-thunk; _≟ᴱ_)
import Once.Spec.Type as ST
open import Once.SigOp.Info using (module SigOpInfo; EffectShape; Pure; effect)
open import Once.Type using (fits-int; fits-in-reg?)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( StoredValue; LocState; AllocState; AbstractInstr; Input1; Output; readReg; writeReg
        ; load-at; store-at; addr-at; instr-alloc-heap; instr-free-heap; instr-free-chain; instr-list; l-take; l-give; l-bump; l-bumpt; l-fits; l-room; instr-load-tag-lit; instr-load-code-addr
        ; store-at-slot; load-from-slot; lea-slot; mov-to-input; instr-sigop; instr-reg-op; out-nz; out-z; SV-Lit; SV-Code
        ; atWord; ifRd; sv-as-loc; module ExecFinal; module AllocState; module AbstractExec; module MemOps; decodeWs; rSigopVal )
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Syntax (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)

------------------------------------------------------------------------
-- 1. SYNTAX
------------------------------------------------------------------------

-- ★ a straight-line instruction over names `N`
data VIns (N : Set) : Set where
  -- d := s
  vmov   : (d s : N) → VIns N
  -- d := the word at block `p`, offset `k`
  vld    : (d p : N) (k : ℕ) → VIns N
  -- the word at block `p`, offset `k` := s
  vst    : (p : N) (k : ℕ) (s : N) → VIns N
  -- d := the address of block `p`'s word `k` (a cell's contents, past its header)
  vaddr  : (d p : N) (k : ℕ) → VIns N
  -- d := a fresh block of `k` words
  valloc : (d : N) (k : ℕ) → VIns N
  -- block `p`, of `k` words, freed
  vfree  : (p : N) (k : ℕ) → VIns N
  -- d := a base constant, a sum's tag, a code address
  vlit   : ∀ {b} (d : N) → Lit b → VIns N
  vtag   : (d : N) (t : ℕ) → VIns N
  vcode  : (d : N) → LabelId → VIns N
  -- a sigop: its argument's words in, its answer's words out
  vop    : (s : Sig) (as rs : List N) → VIns N
  -- d := an `Int` word's truth as a tag (a compare's answer: the flat machine's `out-nz`)
  vnz    : (d s : N) → VIns N
  -- (plan 0.159 bool L1 PROTOTYPE) d := a tag flipped (`out-z`: the braiding of `Bool`)
  vz     : (d s : N) → VIns N
  -- a call of a block by name, or through a cell's code word `w`: argument words in, result words out
  vcall  : CanonicalName → (as rs : List N) → VIns N
  vcallc : (c : N) (w : ℕ) (as rs : List N) → VIns N
  -- ★ D633: a chain of `k`-word blocks, `f`'s first, each linked at its word `free-link`, to `l`'s,
  -- freed whole (a consumed list: the allocator splices it once)
  vfreec : (f l : N) (k : ℕ) → VIns N
  -- ★ plan 0.159 shape 1 (a tree freed): a word pushed on the stack, and the last one pushed popped — the subtrees
  -- a loop has still to visit. A function that pushes keeps every name in a register while anything is pushed (a
  -- slot is in the frame below the words pushed), and pops what it pushed before it returns
  vpush  : (s : N) → VIns N
  vpop   : (d : N) → VIns N
  -- the word at block `p`, offset `k`, pushed unless it is null (the tag 0)
  vpushz : (p : N) (k : ℕ) → VIns N
  -- ★ plan 0.159 C3 (a loop that holds its free list, `Compile.LoopHeads`): d := the head of the list of `k`-word
  -- blocks; the head given back; d := the next fresh block of `k` words, the list not asked
  vtake  : (d : N) (k : ℕ) → VIns N
  vgive  : (s : N) (k : ℕ) → VIns N
  vbump  : (d : N) (k : ℕ) → VIns N
  -- (plan 0.159 C4, a loop with words pushed) the same, its room asked of the stack pointer; the loop left
  vbumpt : (d : N) (k : ℕ) → VIns N
  vfits  : VIns N
  -- ★ plan 0.159 C9 (a tree's fold by recursion): the room for `n` words asked once, where the function is entered; a
  -- word pushed, and a function called while words are pushed, neither asking
  vroom  : (n : ℕ) → VIns N
  vkeep  : (s : N) → VIns N
  vcallt : CanonicalName → (as rs : List N) → VIns N

-- ★ a block's code: instructions, then a jump (to block `l` of the function, with arguments), a
-- branch on a tag word (0: the first jump, else the second), a return of result words, or the
-- program's leave
data VCode (N : Set) : Set where
  _⨾_   : VIns N → VCode N → VCode N
  jmp   : (l : ℕ) → List N → VCode N
  brt   : (t : N) → (l₀ : ℕ) → List N → (l₁ : ℕ) → List N → VCode N
  ret   : List N → VCode N
  leave : VCode N

infixr 5 _⨾_

-- a block: its parameters, its code
record VBlock (N : Set) : Set where
  constructor vblock
  field
    params : List N
    body   : VCode N

-- ★ a function: its entry's name, its frame's reservation in slots (a sigop's buffer, and what an
-- allocation spills), its parameters (the argument's words), its entry code, its blocks
-- (plan 0.159 B4) and the labels of its blocks the lowering sinks (`Compile.Lower.sinkFn`: a while's arm blocks; the
-- machine never reads them)
record VFun (N : Set) : Set where
  constructor vfun′
  field
    name   : EntryId
    frame  : ℕ
    params : List N
    entry  : VCode N
    blocks : List (VBlock N)
    retw   : ℕ              -- the words its entry finds below an aligned stack pointer: a call's return word (1), none for main (0)
    arms   : List ℕ

-- a function no block of which is sunk
pattern vfun x fr ps c bs w = vfun′ x fr ps c bs w []

------------------------------------------------------------------------
-- 2. ★ A STRAIGHT-LINE STEP, generic in the names: the environment gives the
-- instruction's operands to the flat machine's `Input1`/`Output`, the flat
-- machine's own `exec-abstract` steps the heap, and the result is named.
------------------------------------------------------------------------

module Step {FS : FrameSemantics} {N : Set} (_≟_ : DecidableEquality N)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open AbstractExec {FS} using (exec-abstract)
  open FlatMachine {FS} using (gate-ok; enter-frame; leave-frame; push-mem; pop-mem; tag-test; by-push; present)

  W : Set
  W = StoredValue FS

  -- an environment: a name's word, where it has one
  Env : Set
  Env = N → Maybe W

  -- a name bound to a word
  set : Env → N → W → Env
  set e n w m = if does (m ≟ n) then just w else e m

  -- names bound to words, pairwise (the shorter list decides)
  sets : Env → List N → List W → Env
  sets e (n ∷ ns) (w ∷ ws) = sets (set e n w) ns ws
  sets e []       _        = e
  sets e (n ∷ ns) []       = e

  -- the words of names, where each has one
  gets : Env → List N → Maybe (List W)
  gets e []       = just []
  gets e (n ∷ ns) = maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e ns)) nothing (e n)

  -- the machine beside the environment: the flat machine's state and its allocator
  record Mem : Set where
    constructor mem
    field
      loc   : LocState FS
      alloc : AllocState {FS}

  -- a fault: the machine halts, faulted (the flat machine's `flat-fault`)
  faultM : Mem → Mem
  faultM (mem s al) = mem (record s { halted = true ; faulted = true }) al

  -- ★ a flat instruction run on the machine as the flat machine steps it (`flat-step-straight`):
  -- under its gate (a slot inside the frame's reservation; a free of a live block's base), or a fault
  run : AbstractInstr → Mem → Mem
  run i (mem s al) =
    if gate-ok i s al then (let r = exec-abstract i s al in mem (proj₁ r) (proj₂ r)) else faultM (mem s al)

  -- `Input1` and `Output` set
  withI withO : W → Mem → Mem
  withI x (mem s al) = mem (record s { regs = writeReg (LocState.regs s) Input1 x }) al
  withO x (mem s al) = mem (record s { regs = writeReg (LocState.regs s) Output x }) al

  -- what a flat step leaves in `Output`
  outOf : Mem → W
  outOf (mem s _) = readReg (LocState.regs s) Output

  -- the step's result, its word named `d`
  named : N → Env → Mem → Env × Mem
  named d e m = set e d (outOf m) , m

  -- an operand's word, or a fault
  use : ∀ {A : Set} → Env → N → Mem → (W → A) → (Mem → A) → A
  use e n m k f = maybe′ k (f (faultM m)) (e n)

  -- ★ D447/D451: A SIGOP as the flat machine runs it, its argument's words in the frame's buffer
  -- (slots 0…): `Input1` its argument as the machine decodes it (a scalar its word, any other base
  -- its words' address, `Lower.argIn`), a structured answer's buffer after the argument's
  -- (`Output` its address, `Lower.ansDst`), the sigop, then the answer's words (a scalar
  -- `Output`, a structured one read back from its buffer, Unit none)
  bufIn : ℕ → List W → Mem → Mem
  bufIn k []       m = m
  bufIn k (w ∷ ws) m = bufIn (suc k) ws (run (store-at-slot k) (withO w m))

  bufOut : ℕ → ℕ → Mem → List W × Mem
  bufOut k zero    m = [] , m
  bufOut k (suc n) m =
    let m₁ = run (load-from-slot k) m
        r  = bufOut (suc k) n m₁
    in outOf m₁ ∷ proj₁ r , proj₂ r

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

  argM : Kind → List W → Mem → Mem
  argM k-reg  (w ∷ _) m = withI w m
  argM k-reg  []      m = faultM m
  argM k-mem  ws      m = run mov-to-input (run (lea-slot 0) m)
  argM k-none ws      m = run mov-to-input (run (lea-slot 0) m)

  ansM : Kind → ℕ → Mem → Mem
  ansM k-mem  a m = run (lea-slot a) m
  ansM k-reg  a m = m
  ansM k-none a m = m

  ansOut : Kind → ℕ → ℕ → Mem → List W × Mem
  ansOut k-reg  a r m = outOf m ∷ [] , m
  ansOut k-mem  a r m = bufOut a r m
  ansOut k-none a r m = [] , m

  opRun : Sig → List W → ℕ → Mem → List W × Mem
  opRun s ws r m =
    let a  = length ws
        kA = kind (SigOpInfo.baseA (Sig.info s))
        kB = kind (SigOpInfo.conB (Sig.info s))
        m₁ = ansM kB a (argM kA ws (bufIn 0 ws m))
    in ansOut kB a r (run (instr-sigop (Sig.info s)) m₁)

  -- ★ D816: a WORD SigOp — pure, its argument words, its answer a register's — is its value: the machine's register
  -- form's (`r-sigop`, `rSigopVal`) on the decoded argument, no buffer and no frame (the emission's `regSig` are
  -- among them; a frameless function's are all of them). An argument that does not decode faults (its word the
  -- register form's sentinel).
  pureS : ∀ {B} → EffectShape B → Bool
  pureS Pure = true
  {-# CATCHALL #-}
  pureS _    = false

  wordsA : ∀ {A} → ST.Base ST.∅ₖ A → Bool
  wordsA ST.b-Unit     = true
  wordsA ST.b-Int      = true
  wordsA ST.b-Float    = true
  wordsA (ST.b-* l r)  = wordsA l ∧ wordsA r
  {-# CATCHALL #-}
  wordsA _             = false

  regA : Kind → Bool
  regA k-reg = true
  {-# CATCHALL #-}
  regA _     = false

  pureW : Sig → Bool
  pureW s = pureS (effect (Sig.info s)) ∧ wordsA (SigOpInfo.baseA (Sig.info s)) ∧ regA (kind (SigOpInfo.conB (Sig.info s)))

  wAns : Sig → List W → W
  wAns s ws = rSigopVal (Sig.info s) (effect (Sig.info s)) (fits-in-reg? (Sig.sB s)) (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)

  wordRun : Sig → List W → Mem → List W × Mem
  wordRun s ws m = wAns s ws ∷ [] , (if present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) then m else faultM m)

  -- a vop's run: a word SigOp's value, any other through the buffer
  vopRun : Sig → List W → ℕ → Mem → List W × Mem
  vopRun s ws r m = if pureW s then wordRun s ws m else opRun s ws r m

  -- `out-nz` (the flat machine's `do-nz`): an `Int` word's truth, anything else a fault
  nzRun : W → Mem → Mem
  nzRun (SV-Lit fits-int n) m = run (instr-reg-op out-nz) (withO (SV-Lit fits-int n) m)
  {-# CATCHALL #-}
  nzRun w                   m = faultM m

  -- `out-z`: a tag flipped
  zRun : W → Mem → Mem
  zRun x m = run (instr-reg-op out-z) (withO x m)

  -- a word pushed; the last one popped into `Output` (the flat machine's `do-push`/`do-pop`)
  pushM : W → Mem → Mem
  pushM x (mem s al) = mem (push-mem x (enter-frame 1 al) s) (enter-frame 1 al)

  pushIf : Maybe Bool → Maybe W → Mem → Mem
  pushIf (just true)  w        m = m
  pushIf (just false) (just v) m = pushM v m
  pushIf (just false) nothing  m = faultM m
  pushIf nothing      w        m = faultM m

  -- (the other tree walks W5) the cell's word read as the flat `do-push-at`'s, a memory branch's: through a stack
  -- pointer only inside the live frames (`frame-gate`)
  pushzM : ℕ → W → Mem → Mem
  pushzM k x m = let w = atWord (Mem.loc m) k x
                 in pushIf (ifRd (present (ExecFinal.frame-gate {FS} (Mem.alloc m) k (sv-as-loc x))) (tag-test w)) w m

  popM : Mem → Mem
  popM (mem s al) =
    if (AllocState.frame-slots al ≡ᵇ 1) ∧ by-push (AllocState.saved-frames al) (AllocState.marks al)
    then mem (pop-mem Output (LocState.stackMem s (AllocState.current-frame al) 0) s) (leave-frame al)
    else faultM (mem s al)

  -- ★ ONE STRAIGHT-LINE INSTRUCTION (the calls are control: `Machine`, below): each the flat
  -- instructions the emission uses for it, on the operands' words
  stepI : VIns N → Env → Mem → Env × Mem
  stepI (vmov d s)     e m = use e s m (λ x → set e d x , m) (e ,_)
  stepI (vld d p k)    e m = use e p m (λ x → named d e (run (load-at k) (withI x m))) (e ,_)
  stepI (vst p k s)    e m = use e p m (λ x → use e s m (λ y → e , run (store-at k) (withO y (withI x m))) (e ,_)) (e ,_)
  stepI (vaddr d p k)  e m = use e p m (λ x → named d e (run (addr-at k) (withI x m))) (e ,_)
  stepI (valloc d k)   e m = named d e (run (instr-alloc-heap Output k) m)
  stepI (vfree p k)    e m = use e p m (λ x → e , run (instr-free-heap k) (withI x m)) (e ,_)
  stepI (vfreec f l k) e m = use e f m (λ x → use e l m (λ y → e , run (instr-free-chain k Output Input1) (withI y (withO x m))) (e ,_)) (e ,_)
  stepI (vpush s)      e m = use e s m (λ x → e , pushM x m) (e ,_)
  stepI (vpop d)       e m = named d e (popM m)
  stepI (vpushz p k)   e m = use e p m (λ x → e , pushzM k x m) (e ,_)
  stepI (vtake d k)    e m = named d e (run (instr-list (l-take Output k)) m)
  stepI (vgive s k)    e m = use e s m (λ x → e , run (instr-list (l-give Output k)) (withO x m)) (e ,_)
  stepI (vbump d k)    e m = named d e (run (instr-list (l-bump Output k)) m)
  stepI (vbumpt d k)   e m = named d e (run (instr-list (l-bumpt Output k)) m)
  stepI vfits          e m = e , run (instr-list l-fits) m
  stepI (vroom n)      e m = e , run (instr-list (l-room n)) m
  stepI (vkeep s)      e m = use e s m (λ x → e , pushM x m) (e ,_)
  stepI (vlit d v)     e m = named d e (run (ldConst v) m)
  stepI (vtag d t)     e m = named d e (run (instr-load-tag-lit t) m)
  stepI (vcode d ℓ)    e m = named d e (run (instr-load-code-addr ℓ) m)
  stepI (vop s as rs)  e m = maybe′ (λ ws → let r = vopRun s ws (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) (gets e as)
  stepI (vnz d s)      e m = use e s m (λ x → named d e (nzRun x m)) (e ,_)
  stepI (vz d s)       e m = use e s m (λ x → named d e (zRun x m)) (e ,_)
  -- (a call is a control step: here it only faults)
  stepI (vcall f as rs)    e m = e , faultM m
  stepI (vcallt f as rs)   e m = e , faultM m
  stepI (vcallc c w as rs) e m = e , faultM m

------------------------------------------------------------------------
-- 3. ★ THE MACHINE: a function's code runs block by block; a call enters
-- the callee's frame as the flat machine's call and entry do (`enter-call`,
-- then the reservation grown and cleared: `do-thunk`), a return leaves it
-- under the flat machine's return gate (the reservation in force).
------------------------------------------------------------------------

-- D541: `fr` each function's frame size. The machine is frame-polymorphic: a lowering states its
-- runs for every `fr` at least `VFun.frame` (frames are gated, never observed); the emission's
-- simulation takes its own layout's sizes (`VCode.Compile.Emit.Emit.frOf`)
module Machine {FS : FrameSemantics} {N : Set} (_≟_ : DecidableEquality N)
               (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun N → ℕ) where
  open Step {FS} {N} _≟_ ldConst
  open FlatMachine {FS} using (enter-call; grow-frame; leave-frame; tag-test; by-call)
  open MemOps {FS} using (clear-frame)

  -- a program: its functions
  VProg : Set
  VProg = List (VFun N)

  findFn : VProg → EntryId → Maybe (VFun N)
  findFn []       x = nothing
  findFn (f ∷ fs) x = if does (VFun.name f ≟ᴱ x) then just f else findFn fs x

  blockAt : List (VBlock N) → ℕ → Maybe (VBlock N)
  blockAt []       l       = nothing
  blockAt (b ∷ bs) zero    = just b
  blockAt (b ∷ bs) (suc l) = blockAt bs l

  -- a suspended caller: its frame's reservation, its blocks, its environment, the code after the
  -- call, the names its results bind
  record Susp : Set where
    constructor susp
    field
      sframe  : ℕ
      sblocks : List (VBlock N)
      senv    : Env
      scode   : VCode N
      sres    : List N

  record VState : Set where
    constructor vstate
    field
      frame  : ℕ
      blocks : List (VBlock N)
      code   : VCode N
      env    : Env
      vmem   : Mem
      stack  : List Susp

  -- an empty environment
  ∅ : Env
  ∅ _ = nothing

  -- the call's frame: entered as the flat call enters it, the body's reservation grown and cleared
  enterM : ℕ → Mem → Mem
  enterM b (mem s al) =
    let al₁ = enter-call al
    in mem (record s { stackMem = clear-frame (LocState.stackMem s) (FrameSemantics.shift-frame FS (AllocState.current-frame al₁) b) b })
           (grow-frame b al₁)

  -- the return's: the reservation in force released (the flat machine's gate), or a fault
  leaveM : ℕ → Mem → Mem
  leaveM b (mem s al) = if by-call (AllocState.marks al) ∧ (b ≡ᵇ AllocState.frame-slots al) then mem s (leave-frame al) else faultM (mem s al)

  faultS : VState → VState
  faultS σ = record σ { vmem = faultM (VState.vmem σ) }

  -- a call of function `f` on argument words, the caller suspended at `c` binding `rs`
  callS : VState → Maybe (VFun N) → List W → VCode N → List N → VState
  callS σ nothing  ws c rs = faultS σ
  callS σ (just f) ws c rs =
    vstate (fr f) (VFun.blocks f) (VFun.entry f) (sets ∅ (VFun.params f) ws) (enterM (fr f) (VState.vmem σ))
           (susp (VState.frame σ) (VState.blocks σ) (VState.env σ) c rs ∷ VState.stack σ)

  -- a jump: the block's parameters bound to the arguments' words (read first: a parallel move)
  jumpS : VState → ℕ → List N → VState
  jumpS σ l as = maybe′ (λ b → maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws })
                                       (faultS σ) (gets (VState.env σ) as))
                        (faultS σ) (blockAt (VState.blocks σ) l)

  -- a return: the results' words bound in the caller, its frame back
  retS : VState → List Susp → Maybe (List W) → VState
  retS σ []                       ws        = faultS σ
  retS σ (susp b bl e c rs ∷ st)  nothing   = faultS σ
  retS σ (susp b bl e c rs ∷ st)  (just ws) = vstate b bl c (sets e rs ws) (leaveM (VState.frame σ) (VState.vmem σ)) st

  -- a cell's code word: the entry it names
  codeEntry : Mem → Maybe EntryId
  codeEntry m = codeOf (outOf m)
    where
      codeOf : W → Maybe EntryId
      codeOf (SV-Code ℓ) = just (e-thunk ℓ)
      {-# CATCHALL #-}
      codeOf _           = nothing

  -- ★ ONE STEP (a halted machine stays)
  stepS : VProg → VState → VState
  stepS P σ = if LocState.halted (Mem.loc (VState.vmem σ)) then σ else go (VState.code σ)
    where
      e = VState.env σ
      m = VState.vmem σ
      go : VCode N → VState
      go (vcall f as rs ⨾ c)    = maybe′ (λ ws → callS σ (findFn P (e-fn f)) ws c rs) (faultS σ) (gets e as)
      go (vcallt f as rs ⨾ c)   = maybe′ (λ ws → callS σ (findFn P (e-fn f)) ws c rs) (faultS σ) (gets e as)
      go (vcallc x w as rs ⨾ c) =
        use e x m (λ p → let m₁ = run (load-at w) (withI p m)
                         in maybe′ (λ ws → maybe′ (λ q → callS (record σ { vmem = m₁ }) (findFn P q) ws c rs)
                                                  (faultS σ) (codeEntry m₁))
                                   (faultS σ) (gets e as))
                  (λ m′ → record σ { vmem = m′ })
      {-# CATCHALL #-}
      go (i ⨾ c)               = let r = stepI i e m in record σ { code = c ; env = proj₁ r ; vmem = proj₂ r }
      go (jmp l as)             = jumpS σ l as
      go (brt t l₀ a₀ l₁ a₁)    = use e t m (λ x → maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ) (tag-test (just x)))
                                            (λ m′ → record σ { vmem = m′ })
      go (ret xs)               = retS σ (VState.stack σ) (gets e xs)
      go leave                  = record σ { vmem = mem (record (Mem.loc m) { halted = true ; left = true }) (Mem.alloc m) }

  -- n steps
  stepsS : VProg → ℕ → VState → VState
  stepsS P zero    σ = σ
  stepsS P (suc n) σ = stepsS P n (stepS P σ)
