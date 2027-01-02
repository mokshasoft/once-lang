{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Vop (was `EmitVop`, T4b):
-- Plan 0.159 R4 (g) (D566): a `vop` step, end to end.
--
-- `VopStep.vop-step`: the VCode machine's `vop s as rs` against a flat run
-- of its code (`toBuf`, `argC`, `ansC`, the sigop, `outC`) — the phases of
-- `VCode.Emit.Op` in turn: the operands into the buffer and the argument set
-- (`arg-phase`), the answer register (`ans-phase`), the sigop and its answer
-- out (`out-phase`). The kinds of the emission and of the VCode machine
-- agree (`Kinds`). `vop-env`, `vop-dn`, `vop-hns`: the VCode machine's facts
-- alone (the other names kept, each defined name defined, the heap `NS`).
--
-- The vop's shape (`ArgOK`, `AnsOK`) and the answer's existence are
-- hypotheses: R2b's checker, and D563's review item.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
import Data.Nat
open import Data.Sum.Base using (_⊎_)
import Data.Nat.Properties
import Data.Maybe
import Data.Bool
import Data.Bool.Properties
import Data.Bool.ListAction
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; e-fn; _≡ᵇᴱ_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.Spec.Type as ST

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Vop (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VIns; vop; vpush; vpop; vpushz; vkeep; vcallt; vtake; vgive; vbump; vbumpt; vfits; vroom; valloc; vcall; vcallc; _⨾_)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FramedForms
import Once.LinCore.VCode.Check.Soundness
import Once.Spec.Name
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep; module Kinds)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; mem-unionˡ; mem-minus)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; none; module Walk)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint)
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; keeps-of; kp-load; kp-store)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; HeapNS)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc; fpc)
open AbstractExec {FS} using (tsize; sigop-answer)

-- ★ (D609) a vop's shape, checked: its arguments and answers as its kinds lay them out (no layout here — the
-- function's record carries the check, the buffer's bounds come from its size)
module VopShape (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  module V = Step {FS} {ℕ} Data.Nat._≟_ ldConst

  argOKb : ST.Ty 0 → V.Kind → List ℕ → Bool
  argOKb At V.k-reg  []      = false
  argOKb At V.k-reg  (_ ∷ _) = true
  argOKb At V.k-mem  as      = tsize At Data.Nat.≤ᵇ length as
  argOKb At V.k-none as      = tsize At Data.Nat.≤ᵇ length as

  ansOKb : ST.Ty 0 → V.Kind → List ℕ → Bool
  ansOKb Bt V.k-reg  []          = false
  ansOKb Bt V.k-reg  (_ ∷ [])    = true
  ansOKb Bt V.k-reg  (_ ∷ _ ∷ _) = false
  ansOKb Bt V.k-none []          = true
  ansOKb Bt V.k-none (_ ∷ _)     = false
  ansOKb Bt V.k-mem  rs          = length rs Data.Nat.≡ᵇ tsize Bt

  vopOK : Sig → List ℕ → List ℕ → Bool
  vopOK s as rs = argOKb (Sig.sA s) (V.kind (SigOpInfo.baseA (Sig.info s))) as
                  Data.Bool.∧ ansOKb (Sig.sB s) (V.kind (SigOpInfo.conB (Sig.info s))) rs

  -- ★ … and the instructions the function's simulation covers: a word pushed moves the stack pointer, and the code
  -- that pushes keeps no frame slots (plan 0.159: the walks' and the list loops' instructions, owed apart)
  vopI : VIns ℕ → Bool
  vopI (vop s as rs)     = vopOK s as rs
  vopI (vpush s)         = false
  vopI (vpop d)          = false
  vopI (vpushz p j)      = false
  vopI (vkeep s)         = false
  vopI (vcallt f as rs)  = false
  vopI (vtake d j)       = false
  vopI (vgive s j)       = false
  vopI (vbump d j)       = false
  vopI (vbumpt d j)      = false
  vopI vfits             = false
  vopI (vroom n)         = false
  {-# CATCHALL #-}
  vopI i             = true

  -- (plan 0.159 arm 2, the push mode) … and in a free function with every name in a register and no frame of its own
  -- (`Compile.Emit.EmitAt.Prog.bare`): a word kept and popped, the room asked (tree-general's recursion)
  vopS : VIns ℕ → Bool
  vopS (vkeep s) = true
  vopS (vpop d)  = true
  vopS (vroom n) = true
  -- (the other tree walks W5) …and a word pushed, from a name or a cell unless null (a walk's worklist)
  vopS (vpush s) = true
  vopS (vpushz p j) = true
  -- (plan 0.159 C2) …and called, its own recursion's top call (`c-call-top`: the callee asks its own room)
  vopS (vcallt f as rs) = true
  -- (D834 option a) …and its cells: popped from their list or bumped under the stack pointer, the limit read once
  -- where it is left
  vopS (vbumpt d j) = true
  vopS vfits = true
  {-# CATCHALL #-}
  vopS i         = false

  vopP : VIns ℕ → Bool
  vopP i = vopS i Data.Bool.∨ vopI i

  -- (D834, plan 0.159 C2) …and reading no limit: the push mode checks its room against the frontier (`top-room`), so
  -- its words may lie below the limit `L`; nothing it runs may read `L` meanwhile: no cell allocated (a cell's room
  -- check reads it), no call but its own top call (another function may allocate)
  pushOK : EntryId → VIns ℕ → Bool
  pushOK n (valloc d j)       = false
  pushOK n (vcall f as rs)    = false
  pushOK n (vcallc x w as rs) = false
  pushOK n (vcallt f as rs)   = e-fn f ≡ᵇᴱ n
  {-# CATCHALL #-}
  pushOK n i                  = true

  vopI⇒vopP : ∀ i → vopI i ≡ true → vopP i ≡ true
  vopI⇒vopP i e = trans (cong (vopS i Data.Bool.∨_) e) (Data.Bool.Properties.∨-zeroʳ (vopS i))

module VopStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  module V = Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; run; Env; sets; gets; stepI; bufIn; argM; ansM; ansOut; opRun; bufOut; faultM)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW; wordRun; vopRun; wAns; regA; pureS; wordsA)
  open Rel ldConst using (MemRel; module MemRel; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (toBuf; argC; ansC; outC; insC; put; fromBuf)
  open Kinds ldConst k ro using (toE; kinds)
  open import Once.LinCore.VCode.Machine.AnswerKind fmt {FS} ldConst using (kind-reg; kind-none; kind-mem)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro
  open BufStep ldConst k ro B owner fb col us using (Rd)
  open OpStep ldConst k ro B owner fb col us
    using (Frame; module Frame; frame-al; Mid; module Mid; Armed; module Armed; Ready; Done; Seps;
           armed-reg; armed-mem; ans-none; ans-mem; out-reg; out-none; out-mem; ns-reg; op-hns;
           gets-len; gets-cons; sets-other; sets-def; sets-ns; Alike; module Alike; done-alike)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)

  ----------------------------------------------------------------------
  -- the vop's shape: R2b's checker's facts (D565)
  ----------------------------------------------------------------------

  ArgOK : ST.Ty 0 → V.Kind → List ℕ → Set
  ArgOK At V.k-reg  []      = ⊥
  ArgOK At V.k-reg  (_ ∷ _) = ⊤
  ArgOK At V.k-mem  as      = tsize At ≤ length as
  ArgOK At V.k-none as      = tsize At ≤ length as

  AnsOK : ST.Ty 0 → V.Kind → ℕ → List ℕ → Set
  AnsOK Bt V.k-reg  a []          = ⊥
  AnsOK Bt V.k-reg  a (_ ∷ [])    = ⊤
  AnsOK Bt V.k-reg  a (_ ∷ _ ∷ _) = ⊥
  AnsOK Bt V.k-none a []          = ⊤
  AnsOK Bt V.k-none a (_ ∷ _)     = ⊥
  AnsOK Bt V.k-mem  a rs          = length rs ≡ tsize Bt × tsize Bt + a ≤ suc B × a < suc B

  -- (D609) the shape's check, sound: the buffer's bounds from the vop's size
  private
    tb : ∀ {b} → b ≡ true → Data.Bool.T b
    tb refl = tt

  argOK-of : ∀ At kd (as : List ℕ) → VopShape.argOKb ldConst At kd as ≡ true → ArgOK At kd as
  argOK-of At V.k-reg  (_ ∷ _) q = tt
  argOK-of At V.k-mem  as      q = Data.Nat.Properties.≤ᵇ⇒≤ (tsize At) (length as) (tb q)
  argOK-of At V.k-none as      q = Data.Nat.Properties.≤ᵇ⇒≤ (tsize At) (length as) (tb q)

  ansOK-of : ∀ Bt kd (as rs : List ℕ) → VopShape.ansOKb ldConst Bt kd rs ≡ true → length as + length rs ≤ B → AnsOK Bt kd (length as) rs
  ansOK-of Bt V.k-reg  as (_ ∷ []) q le = tt
  ansOK-of Bt V.k-none as []       q le = tt
  ansOK-of Bt V.k-mem  as rs       q le =
    let ts = Data.Nat.Properties.≡ᵇ⇒≡ (length rs) (tsize Bt) (tb q)
    in ts
       , Data.Nat.Properties.m≤n⇒m≤1+n (subst (_≤ B) (trans (Data.Nat.Properties.+-comm (length as) (length rs)) (cong (_+ length as) ts)) le)
       , Data.Nat.s≤s (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs)) le)

  ----------------------------------------------------------------------
  -- the VCode machine alone
  ----------------------------------------------------------------------

  gets-ns : ∀ (e : Env) ns {ws} → gets e ns ≡ just ws → (∀ n w → e n ≡ just w → NS w) → All NS ws
  gets-ns e []       refl nsE = []
  gets-ns e (n ∷ ns) g    nsE =
    let (w , ws′ , en , eg , ew) = gets-cons e n ns g in subst (All NS) (sym ew) (nsE n w en ∷ gets-ns e ns eg nsE)

  bufOut-len : ∀ j n m → length (proj₁ (bufOut j n m)) ≡ n
  bufOut-len j zero    m = refl
  bufOut-len j (suc n) m = cong suc (bufOut-len (suc j) n (run (load-from-slot j) m))

  out-len : ∀ {Bt} kd a rs m → AnsOK Bt kd a rs → length rs ≤ length (proj₁ (ansOut kd a (length rs) m))
  out-len V.k-reg  a (_ ∷ []) m ok = Data.Nat.s≤s Data.Nat.z≤n
  out-len V.k-none a []       m ok = Data.Nat.z≤n
  out-len V.k-mem  a rs       m ok = Data.Nat.Properties.≤-reflexive (sym (bufOut-len a (length rs) m))

  -- ★ (D817) a vop's run: a word SigOp's value (`wordRun`), any other the buffer's (`opRun`)
  vr-buf : ∀ s ws r m → pureW s ≡ false → vopRun s ws r m ≡ opRun s ws r m
  vr-buf s ws r m q = cong (λ b → if b then wordRun s ws m else opRun s ws r m) q

  vr-word : ∀ s ws r m → pureW s ≡ true → vopRun s ws r m ≡ wordRun s ws m
  vr-word s ws r m q = cong (λ b → if b then wordRun s ws m else opRun s ws r m) q

  -- a word SigOp's answer is a register's
  word-reg : ∀ s → pureW s ≡ true → V.kind (SigOpInfo.conB (Sig.info s)) ≡ V.k-reg
  word-reg s q = go (V.kind (SigOpInfo.conB (Sig.info s))) (∧-r (wordsA (SigOpInfo.baseA (Sig.info s))) (∧-r (pureS (effect (Sig.info s))) q))
    where
      ∧-r : ∀ a {b} → (a Data.Bool.∧ b) ≡ true → b ≡ true
      ∧-r true  q′ = q′
      ∧-r false ()
      go : ∀ kd → regA kd ≡ true → kd ≡ V.k-reg
      go V.k-reg  _  = refl
      go V.k-mem  ()
      go V.k-none ()

  one-len : ∀ {Bt a} kd rs → kd ≡ V.k-reg → AnsOK Bt kd a rs → length rs ≤ 1
  one-len V.k-reg (_ ∷ []) refl ok = Data.Nat.s≤s Data.Nat.z≤n

  one-eq : ∀ {Bt a} kd rs → kd ≡ V.k-reg → AnsOK Bt kd a rs → length rs ≡ 1
  one-eq V.k-reg (_ ∷ []) refl ok = refl

  vr-len : ∀ s ws rs m → AnsOK (Sig.sB s) (V.kind (SigOpInfo.conB (Sig.info s))) (length ws) rs
         → length rs ≤ length (proj₁ (vopRun s ws (length rs) m))
  vr-len s ws rs m ok = go (pureW s) refl
    where
      go : ∀ b → pureW s ≡ b → length rs ≤ length (proj₁ (vopRun s ws (length rs) m))
      go false q = subst (λ z → length rs ≤ length (proj₁ z)) (sym (vr-buf s ws (length rs) m q)) (out-len _ (length ws) rs _ ok)
      go true  q = subst (λ z → length rs ≤ length (proj₁ z)) (sym (vr-word s ws (length rs) m q))
                         (one-len (V.kind (SigOpInfo.conB (Sig.info s))) rs (word-reg s q) ok)

  wr-hns : ∀ s ws m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (wordRun s ws m)))
  wr-hns s ws m H = go (FlatMachine.present {FS} (decodeWs (SigOpInfo.baseA (Sig.info s)) ws))
    where
      go : ∀ b → HeapNS (Mem.loc (if b then m else faultM m))
      go true  = H
      go false = H

  vr-hns : ∀ s ws r m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (vopRun s ws r m)))
  vr-hns s ws r m H = go (pureW s) refl
    where
      go : ∀ b → pureW s ≡ b → HeapNS (Mem.loc (proj₂ (vopRun s ws r m)))
      go false q = subst (λ z → HeapNS (Mem.loc (proj₂ z))) (sym (vr-buf s ws r m q)) (op-hns s ws r m H)
      go true  q = subst (λ z → HeapNS (Mem.loc (proj₂ z))) (sym (vr-word s ws r m q)) (wr-hns s ws m H)

  st-eq : ∀ s as rs (e : Env) m {ws} → gets e as ≡ just ws
        → stepI (vop s as rs) e m ≡ (sets e rs (proj₁ (vopRun s ws (length rs) m)) , proj₂ (vopRun s ws (length rs) m))
  st-eq s as rs e m g = cong (Data.Maybe.maybe′ (λ ws → sets e rs (proj₁ (vopRun s ws (length rs) m)) , proj₂ (vopRun s ws (length rs) m)) (e , faultM m)) g

  -- ★ the names not defined keep their words
  vop-env : ∀ s as rs (e : Env) m {ws} → gets e as ≡ just ws → ∀ n → memN n rs ≡ false → proj₁ (stepI (vop s as rs) e m) n ≡ e n
  vop-env s as rs e m {ws} g n q = trans (cong (λ p → proj₁ p n) (st-eq s as rs e m g)) (sets-other e rs (proj₁ (vopRun s ws (length rs) m)) n q)

  -- ★ each defined name has a word
  vop-dn : ∀ s as rs (e : Env) m {ws} → gets e as ≡ just ws → AnsOK (Sig.sB s) (V.kind (SigOpInfo.conB (Sig.info s))) (length ws) rs
         → ∀ d → memN d rs ≡ true → Σ (StoredValue FS) λ w → proj₁ (stepI (vop s as rs) e m) d ≡ just w
  vop-dn s as rs e m {ws} g ok d q =
    subst (λ p → Σ (StoredValue FS) λ w → proj₁ p d ≡ just w) (sym (st-eq s as rs e m g))
          (sets-def e rs (proj₁ (vopRun s ws (length rs) m)) d (vr-len s ws rs m ok) q)

  -- ★ the heap stays NS
  vop-hns : ∀ s as rs (e : Env) m {ws} → gets e as ≡ just ws → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (stepI (vop s as rs) e m)))
  vop-hns s as rs e m {ws} g H =
    subst (λ p → HeapNS (Mem.loc (proj₂ p))) (sym (st-eq s as rs e m g)) (vr-hns s ws (length rs) m H)

  -- ★ (D817) a word SigOp run through the buffer: its words the value's, its memory alike to the value's (the
  -- register residue's facts, `RegisterSigop.RegAns.RegEx`, at a frame that holds the buffer)
  record WordOK (s : Sig) (ws : List (StoredValue FS)) (r : ℕ) (m : Mem) : Set where
    field
      w-words : proj₁ (opRun s ws r m) ≡ wAns s ws ∷ []
      w-dec   : FlatMachine.present {FS} (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
      w-alike : Alike (proj₂ (opRun s ws r m)) m

  ----------------------------------------------------------------------
  -- ★★ the phases
  ----------------------------------------------------------------------

  arg-phase : ∀ {At : ST.Ty 0} kd as ws m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs
            → length as ≡ length ws → length ws ≤ suc B → Rd fs as ws → All NS ws → ArgOK At kd as
            → Armed At fs (argM kd ws (bufIn 0 ws m)) (runS (argC (toE kd) as) (runS (toBuf 0 as) fs)) (length ws)
  arg-phase {At} V.k-reg  (a₀ ∷ rest) (w₀ ∷ ws′) m fs R h Fr ln le rd (ns ∷ _) ok =
    armed-reg {At} a₀ rest w₀ ws′ m fs R h Fr (Data.Nat.Properties.suc-injective ln) le rd ns
  arg-phase {At} V.k-reg  (a₀ ∷ rest) []         m fs R h Fr () le rd nsW ok
  arg-phase {At} V.k-reg  []          ws         m fs R h Fr ln le rd nsW ()
  arg-phase {At} V.k-mem  as          ws         m fs R h Fr ln le rd nsW ok =
    armed-mem {At} as ws m fs R h Fr ln le rd (subst (tsize At ≤_) ln ok)
  arg-phase {At} V.k-none as          ws         m fs R h Fr ln le rd nsW ok =
    armed-mem {At} as ws m fs R h Fr ln le rd (subst (tsize At ≤_) ln ok)

  ans-phase : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) kd → V.kind (SigOpInfo.conB si) ≡ kd → ∀ {fs mA fsA a} rs → AnsOK Bt kd a rs → Frame fs
            → Armed At fs mA fsA a → Ready si fs (ansM kd a mA) (runS (ansC (toE kd) a) fsA) a
  ans-phase si V.k-reg  eq rs ok Fr A = ans-none si (proj₁ (kind-reg (SigOpInfo.conB si) eq)) A
  ans-phase si V.k-none eq rs ok Fr A = ans-none si (kind-none (SigOpInfo.conB si) eq) A
  ans-phase si V.k-mem  eq {fs} {mA} {fsA} {a} rs (lr , le , lt) Fr A =
    ans-mem si le (Frame.bf (frame-al {fs} {fsA} (Mid.alloc (Armed.mid A)) Fr) a lt) A

  -- what the sigop and the answer out end in
  Out : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) → V.Kind → ℕ → Mem → Env → List ℕ → List ℕ → FlatState → Set
  Out si kd a mR e rs out fsE =
    Done (proj₂ (ansOut kd a (length rs) (run (instr-sigop si) mR))) fsE (sets e rs (proj₁ (ansOut kd a (length rs) (run (instr-sigop si) mR)))) out
    × (LocState.halted (Mem.loc (proj₂ (ansOut kd a (length rs) (run (instr-sigop si) mR)))) ≡ false
       → All NS (proj₁ (ansOut kd a (length rs) (run (instr-sigop si) mR))))

  out-phase : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) kd → V.kind (SigOpInfo.conB si) ≡ kd → ∀ {fs mR fsR a} → Ready si fs mR fsR a → Frame fs
            → ∀ (e : Env) rs {Lin out : List ℕ} → AnsOK Bt kd a rs
            → (in-memory? Bt ≡ true → Σ ⟦ Bt ⟧ λ v → sigop-answer si (Mem.loc mR) ≡ just v)
            → NamesAt e fs Lin → Seps rs Lin out
            → Out si kd a mR e rs out (runS (instr-sigop si ∷ outC (toE kd) a rs) fsR)
  out-phase si V.k-reg eq {fs} {mR} {fsR} {a} RD Fr e (r ∷ []) {Lin} {out} ok ex nm S =
    subst (Out si V.k-reg a mR e (r ∷ []) out) (sym (runS-++ (instr-sigop si ∷ []) (put r) fsR)) (out-reg si RD Fr nf e r {Lin} {out} nm S , λ _ → ns-reg si RD nf)
    where
      nf = proj₂ (kind-reg (SigOpInfo.conB si) eq)
  out-phase si V.k-none eq {fs} {mR} {fsR} {a} RD Fr e [] {Lin} {out} ok ex nm S = out-none si RD e {Lin} {out} nm S , λ _ → []
  out-phase si V.k-mem eq {fs} {mR} {fsR} {a} RD Fr e rs {Lin} {out} (lr , le , lt) ex nm S =
    subst (Out si V.k-mem a mR e rs out) (sym (runS-++ (instr-sigop si ∷ []) (fromBuf a rs) fsR)) (out-mem si RD Fr ib (proj₁ X) (proj₂ X) e rs {Lin} {out} lr nm S)
    where
      ib = kind-mem (SigOpInfo.conB si) eq
      X = ex ib

  ----------------------------------------------------------------------
  -- ★★ THE VOP, the kinds as values
  ----------------------------------------------------------------------

  vop-core : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) as rs kA kB → V.kind (SigOpInfo.conB si) ≡ kB
           → ∀ ws (e : Env) m fs {Lin out : List ℕ} → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs
           → length as ≡ length ws → length ws ≤ suc B → Rd fs as ws → All NS ws
           → ArgOK At kA as → AnsOK Bt kB (length ws) rs
           → (in-memory? Bt ≡ true → Σ ⟦ Bt ⟧ λ v → sigop-answer si (Mem.loc (ansM kB (length ws) (argM kA ws (bufIn 0 ws m)))) ≡ just v)
           → NamesAt e fs Lin → Seps rs Lin out
           → Out si kB (length ws) (ansM kB (length ws) (argM kA ws (bufIn 0 ws m))) e rs out
                 (runS (toBuf 0 as ++ argC (toE kA) as ++ ansC (toE kB) (length ws) ++ instr-sigop si ∷ outC (toE kB) (length ws) rs) fs)
  vop-core {At} {Bt} si as rs kA kB eB ws e m fs {Lin} {out} R h Fr ln le rd nsW aok nok ex nm S =
    subst (Out si kB a (ansM kB a (argM kA ws (bufIn 0 ws m))) e rs out) (sym fl) (out-phase si kB eB RD Fr e rs nok ex nm S)
    where
      a = length ws
      A = arg-phase {At} kA as ws m fs R h Fr ln le rd nsW aok
      RD = ans-phase si kB eB rs nok Fr A
      fs₁ = runS (toBuf 0 as) fs
      fsA = runS (argC (toE kA) as) fs₁
      tl = instr-sigop si ∷ outC (toE kB) a rs
      fl : runS (toBuf 0 as ++ argC (toE kA) as ++ ansC (toE kB) a ++ tl) fs ≡ runS tl (runS (ansC (toE kB) a) fsA)
      fl = trans (runS-++ (toBuf 0 as) (argC (toE kA) as ++ ansC (toE kB) a ++ tl) fs)
                 (trans (runS-++ (argC (toE kA) as) (ansC (toE kB) a ++ tl) fs₁) (runS-++ (ansC (toE kB) a) tl fsA))

  ----------------------------------------------------------------------
  -- ★★★ THE VOP STEP
  ----------------------------------------------------------------------

  -- the defining step's result, as `VCode.Emit.Joint.DefsFacts.h-step` and `h-ns` ask it
  Res : Sig → List ℕ → List ℕ → Env → Mem → FlatState → List ℕ → Set
  Res s as rs e m fsE out =
    Done (proj₂ (stepI (vop s as rs) e m)) fsE (proj₁ (stepI (vop s as rs) e m)) out
    × (LocState.halted (Mem.loc (proj₂ (stepI (vop s as rs) e m))) ≡ false
       → ∀ d w → memN d rs ≡ true → proj₁ (stepI (vop s as rs) e m) d ≡ just w → NS w)

  vop-step : ∀ (s : Sig) as rs (e : Env) m fs {ws} {Lin out : List ℕ} → insC (vop s as rs) ≡ E.InFun.vopBuf owner B fb col us s as rs → gets e as ≡ just ws
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs → (∀ n w → e n ≡ just w → NS w)
           → (∀ n → memN n as ≡ true → memN n Lin ≡ true) → length ws ≤ suc B
           → ArgOK (Sig.sA s) (V.kind (SigOpInfo.baseA (Sig.info s))) as
           → AnsOK (Sig.sB s) (V.kind (SigOpInfo.conB (Sig.info s))) (length ws) rs
           → (in-memory? (Sig.sB s) ≡ true → Σ ⟦ Sig.sB s ⟧ λ v → sigop-answer (Sig.info s)
                 (Mem.loc (ansM (V.kind (SigOpInfo.conB (Sig.info s))) (length ws) (argM (V.kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))) ≡ just v)
           → (pureW s ≡ true → WordOK s ws 1 m)
           → NamesAt e fs Lin → Seps rs Lin out
           → Res s as rs e m (runS (insC (vop s as rs)) fs) out
  vop-step s as rs e m fs {ws} {Lin} {out} rg g R h Fr nsE uz le aok nok ex wd nm S =
    subst (λ z → Res s as rs e m z out) (sym (cong (λ t → runS t fs) ins-eq)) (go (pureW s) refl)
    where
      si = Sig.info s
      kA = V.kind (SigOpInfo.baseA si)
      kB = V.kind (SigOpInfo.conB si)
      ln = gets-len e as g
      r = opRun s ws (length rs) m
      F : E.Kind → E.Kind → ℕ → List AbstractInstr
      F x y n = toBuf 0 as ++ argC x as ++ ansC y n ++ instr-sigop si ∷ outC y n rs
      ins-eq : insC (vop s as rs) ≡ F (toE kA) (toE kB) (length ws)
      ins-eq = trans rg (
               trans (cong (λ x → F x (E.kind (SigOpInfo.conB si)) (length as)) (kinds (SigOpInfo.baseA si)))
                     (trans (cong (λ y → F (toE kA) y (length as)) (kinds (SigOpInfo.conB si)))
                            (cong (F (toE kA) (toE kB)) ln)))
      fsE = runS (F (toE kA) (toE kB) (length ws)) fs
      C = vop-core si as rs kA kB refl ws e m fs {Lin} {out} R h Fr ln le (OpStep.gets-rd ldConst k ro B owner fb col us e as {ws} {fs} {Lin} g uz nm)
                   (gets-ns e as g nsE) aok nok ex nm S
      ResP : Env × Mem → Set
      ResP p = Done (proj₂ p) fsE (proj₁ p) out × (LocState.halted (Mem.loc (proj₂ p)) ≡ false → ∀ d w → memN d rs ≡ true → proj₁ p d ≡ just w → NS w)
      go : ∀ b → pureW s ≡ b → ResP (stepI (vop s as rs) e m)
      go false q = subst ResP (sym (trans (st-eq s as rs e m g) (cong (λ z → sets e rs (proj₁ z) , proj₂ z) (vr-buf s ws (length rs) m q))))
                     (proj₁ C , λ hv d w _ en → sets-ns e rs (proj₁ r) nsE (proj₂ C hv) d w en)
      go true  q = subst ResP (sym (trans (st-eq s as rs e m g) (cong (λ z → sets e rs (proj₁ z) , proj₂ z)
                                   (trans (vr-word s ws (length rs) m q)
                                          (cong (λ b → wAns s ws ∷ [] , (if b then m else faultM m)) (WordOK.w-dec W))))))
                     ( done-alike {out = out} (WordOK.w-alike W) (subst (λ z → Done (proj₂ r) fsE (sets e rs z) out) (WordOK.w-words W) (proj₁ C))
                     , λ hv d w _ en → sets-ns e rs (wAns s ws ∷ []) nsE
                                         (subst (All NS) (WordOK.w-words W) (proj₂ C (trans (Alike.a-hlt (WordOK.w-alike W)) hv))) d w en )
        where
          W = subst (λ n → WordOK s ws n m) (sym (one-eq (V.kind (SigOpInfo.conB (Sig.info s))) rs (word-reg s q) nok)) (wd q)

  -- the answer exists (D563's review item)
  AnsEx : Sig → List (StoredValue FS) → Mem → Set
  AnsEx s ws m = in-memory? (Sig.sB s) ≡ true → Σ ⟦ Sig.sB s ⟧ λ v → sigop-answer (Sig.info s)
                   (Mem.loc (ansM (V.kind (SigOpInfo.conB (Sig.info s))) (length ws) (argM (V.kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))) ≡ just v

------------------------------------------------------------------------
-- ★★★ (D566) `vop` IN THE JOINT
------------------------------------------------------------------------

module JointVop (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ {i} → Bl i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; steps-core; DefsFacts; straight-flat; step-eq; vm-runs; Ends; bel-hd; slots-ᵇ)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (seqI)
  open VopStep ldConst k ro B owner fb col us using (ArgOK; AnsOK; AnsEx; WordOK; vop-step; vop-env; vop-dn; vop-hns)
  private
    module VV = Step {FS} {ℕ} Data.Nat._≟_ ldConst using (kind; pureW)
  open OpStep ldConst k ro B owner fb col us using (Frame; LSQ; toBuf-all; argC-all; ansC-all; outC-all; KeptC)

  -- (D789) a name at a colour a buffer SigOp keeps
  KC : ℕ → Set
  KC n = KeptC (col n)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro
  open OnWalk LI Pm col using (defs-live; defs-sep)
  open Walk none LI Pm using (walk)

  -- a vop's code: loads, stores and the sigop
  vop-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ s as rs → insC (vop s as rs) ≡ E.InFun.vopBuf owner B fb col us s as rs → All Q (insC (vop s as rs))
  vop-all {Q} L s as rs rg = subst (All Q) (sym rg) (
    ++⁺ (toBuf-all L 0 as) (++⁺ (argC-all L kA as) (++⁺ (ansC-all L kB (length as)) (LSQ.q-sig L (Sig.info s) ∷ outC-all L kB (length as) rs))))
    where
      kA = E.kind (SigOpInfo.baseA (Sig.info s))
      kB = E.kind (SigOpInfo.conB (Sig.info s))

  -- (D813) a buffered vop's code reaches the frame (the SigOp's call), so its run's buffer is in it
  vop-fr : ∀ s as rs → insC (vop s as rs) ≡ E.InFun.vopBuf owner B fb col us s as rs
         → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (insC (vop s as rs)) ≡ false
  vop-fr s as rs rg = subst (λ t → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t ≡ false) (sym rg)
              (Once.LinCore.VCode.Compile.Bounds.fr-++ʳ (E.InFun.toBuf owner B fb col us 0 as) _
                (Once.LinCore.VCode.Compile.Bounds.fr-++ʳ (E.InFun.argC owner B fb col us kA as) _
                  (Once.LinCore.VCode.Compile.Bounds.fr-++ʳ (E.InFun.ansC owner B fb col us kB (length as))
                    (instr-sigop (Sig.info s) ∷ E.InFun.outC owner B fb col us kB (length as) rs) refl)))
    where
      kA = E.kind (SigOpInfo.baseA (Sig.info s))
      kB = E.kind (SigOpInfo.conB (Sig.info s))

  vop-bf : ∀ s as rs c frm bl e m st fs → insC (vop s as rs) ≡ E.InFun.vopBuf owner B fb col us s as rs
         → Run (vstate frm bl (vop s as rs ⨾ c) e m st) fs → seqI (vop s as rs) c ≡ true → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true
  vop-bf s as rs c frm bl e m st fs rg Rn sq =
    Once.LinCore.VCode.Compile.Bounds.framed-in bufit (insC (vop s as rs)) (bel-hd (Run.nx Rn) (Run.lab Rn) (vop s as rs) c sq (Run.bel Rn)) (vop-fr s as rs rg)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  joint-vop : ∀ s as rs c frm bl e m st fs {ws} → insC (vop s as rs) ≡ E.InFun.vopBuf owner B fb col us s as rs
            → gets e as ≡ just ws → Run (vstate frm bl (vop s as rs ⨾ c) e m st) fs → seqI (vop s as rs) c ≡ true
            → length ws ≤ suc B
            → ArgOK (Sig.sA s) (VV.kind (SigOpInfo.baseA (Sig.info s))) as
            → AnsOK (Sig.sB s) (VV.kind (SigOpInfo.conB (Sig.info s))) (length ws) rs
            → AnsEx s ws m
            → (VV.pureW s ≡ true → WordOK s ws 1 m)
            -- (plan 0.166, D789) the names live across, in registers, above the block the SigOp clears (`FunP.crossS`)
            → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → KC n)
            → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vop s as rs)) fs)) λ ch
              → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vop s as rs ⨾ c) e m st)) (runS (insC (vop s as rs)) fs)
  joint-vop s as rs c frm bl e m st fs {ws} rg g Rn sq le aok nok ex wd xk =
    steps-core (vop s as rs) rs {λ _ → ⊤} {KC} c frm bl e m st fs (runS (insC (vop s as rs)) fs) Rn sq
      (λ a → straight-flat (insC (vop s as rs)) fs (λ _ → a) (vop-all LS s as rs rg) (vop-all LK s as rs rg))
      facts ((λ n o nd _ d md → proj₁ D n o nd d md) , proj₁ (proj₂ D) , proj₂ (proj₂ D)) xc (step-eq refl (vm-runs Rn))
    where
      xc : ∀ n → memN n (proj₁ (walk c)) ≡ true → memN n rs ≡ false → KC n
      xc n m nd = xk n (mem-minus n (proj₁ (walk c)) rs m nd)
      i = vop s as rs
      D = defs-sep i c rs refl refl (Run.apartC Rn)
      Fr : Frame fs
      Fr = record { fit = fits fs (Run.slots Rn)
                  ; bf = λ j′ lt → slots-ᵇ (Run.slots Rn) j′
                                     (vop-bf s as rs c frm bl e m st fs rg Rn sq j′ lt) }
      uses : ∀ n → memN n as ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
      uses n mn = mem-unionˡ n as (minusN (proj₁ (walk c)) rs) mn
      facts : DefsFacts i rs (λ _ → ⊤) KC e m fs (runS (insC i) fs)
      facts = record
        { h-def  = refl
        ; h-step = λ {Lin} {out} nsE us nm live sep sepD kp →
                     proj₁ (vop-step s as rs e m fs {ws} {Lin} {out} rg g (Run.rel Rn) (Run.runs Rn) Fr nsE us le aok nok ex wd nm
                              (record { live = live ; sepO = λ n o nd d md → sep n o nd tt d md ; sepD = sepD ; kept = kp }))
        ; h-env  = vop-env s as rs e m g
        ; h-dn   = λ hv → vop-dn s as rs e m g nok
        ; h-ns   = λ nsE H hv →
                     proj₂ (vop-step s as rs e m fs {ws} {proj₁ (walk (i ⨾ c))} {proj₁ (walk c)} rg g (Run.rel Rn) (Run.runs Rn) Fr nsE uses le aok nok ex wd
                              (Run.names Rn) (record { live = defs-live i c rs refl ; sepO = proj₁ D ; sepD = proj₁ (proj₂ D) ; kept = xc })) hv
        ; h-hns  = λ nsE H → vop-hns s as rs e m g H }

-- ★ (plan 0.159 arm 2) what the emission's proofs read of a function the check covers: its instructions the push
-- mode's shape (`vopP`), and when one is a push instruction (`vopI` fails), the emission's bare function (no frame,
-- `EmitAt.Prog.frOf` 0): `Check.Program.P.cvPush`'s `free ∧ bareAt`
module PushCover (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : Data.Nat.ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → Data.Nat.ℕ)
                 (free : EntryId → Bool) where
  open VopShape ldConst using (vopI; vopP; pushOK)

  -- (plan 0.159 step 4a (3e)) …or a function with a frame register, its code the framed proof's, a register to spare
  FramedF : VFun Data.Nat.ℕ → Set
  FramedF f = Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ true
            × Once.LinCore.VCode.Compile.FramedForms.framedB fmt {FS} ldConst f ≡ true
            × 1 Data.Nat.< k

  -- (the top call) …and its top calls its own (`cvPush`'s `allIF pushOK`)
  CovF : VFun Data.Nat.ℕ → Set
  CovF f = Once.LinCore.VCode.Check.Soundness.allIF fmt vopP f ≡ true
         × (Once.LinCore.VCode.Check.Soundness.allIF fmt vopI f ≡ false → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ true ⊎ FramedF f)
         × (Once.LinCore.VCode.Check.Soundness.allIF fmt vopI f ≡ false → Once.LinCore.VCode.Check.Soundness.allIF fmt (pushOK (VFun.name f)) f ≡ true)
