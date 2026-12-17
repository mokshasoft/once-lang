-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.Residue (was `VRes`, T4b) — plan 0.159 R4 (D744): ★ THE RESIDUE A VCODE RUN
-- OWES THE EMISSION, AND ITS TRACE. VCode alone.
--
-- `VCode.Trace.Residue σ`, by the code's head: what the emission's `HypR` asks of a
-- running state that the VCode semantics does not make a fault —
--   * `vop s as rs`: the sigop's in-memory answer exists (`AnsExV`, the
--     emission's `CVS.AnsEx` definitionally), and a register-shaped sigop's
--     argument words decode (`RegInV`, `CRX.RegIn` definitionally);
--   * `vld h p j ⨾ vop …`: the load reads a word (`LoadOK`, `FzEx`'s load half);
--   * `vcallc x w as rs`: the cell's code word, its block, the thunk found,
--     its arity and return count (`CallOK`);
--   * anything else: nothing.
-- `Tr N σ`: each of the first `N` states from `σ`, if running, has its
-- residue. Every landing delivers the trace of its own run (D744 route (a)).
--
-- Combinators: `tr-0`, `tr-step`, `tr-+`, `tr-halted`, and `tr-straight`
-- (a stretch of plain instructions gives its trace from its code alone),
-- `tr-straight′` (the stretch's last instruction's residue given).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _∸_; z≤n; s≤s)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (LabelId; e-thunk)
open import Once.Memory.HeapAddress using (HeapLocation; offsetHL)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure)
open import Once.Semantics.Machine using (module Value)
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.Spec.Type as ST

module Once.LinCore.VCode.Trace.Residue (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; VCode; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallt; vcallc;
                                          vpush; vpop; vpushz; vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep)
open import Once.LinCore.VCode.Machine.Straight fmt using (Straight; module Straight; Headed; hd-call; hd-callt; hd-callc; hd-straight; headed)
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Stop
import Once.LinCore.VCode.Compile.Emit
open Value using (⟦_⟧)

------------------------------------------------------------------------
-- 1. ★ THE RESIDUE, BY THE CODE'S HEAD
------------------------------------------------------------------------

module VR {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; Kind; k-reg; k-mem; k-none; kind; ansM; argM; bufIn)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; findFn)
  open AbstractExec {FS} using (sigop-answer)
  open FlatMachine {FS} using (present)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ldOut; heapOf)

  W : Set
  W = StoredValue FS

  -- the machine has not stopped
  running : VState → Set
  running σ = LocState.halted (Mem.loc (VState.vmem σ)) ≡ false

  -- ★ a sigop's in-memory answer exists (EmitVop.VopStep.AnsEx's body)
  AnsExV : Sig → List W → Mem → Set
  AnsExV s ws m = in-memory? (Sig.sB s) ≡ true → Σ ⟦ Sig.sB s ⟧ λ v → sigop-answer (Sig.info s)
                    (Mem.loc (ansM (kind (SigOpInfo.conB (Sig.info s))) (length ws) (argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))) ≡ just v

  -- ★ a sigop's argument words decode (EmitRegEx.RegExOf.RegIn's body)
  RegInV : Sig → List W → Set
  RegInV s ws = present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true

  -- ★ the shape of a register sigop (VEmit.Emit.regSig without the arch's `inlOp`)
  pureS : ∀ {B} → EffectShape B → Bool
  pureS Pure = true
  {-# CATCHALL #-}
  pureS _    = false

  wordsS : ∀ {A} → ST.Base ST.∅ₖ A → Bool
  wordsS ST.b-Unit     = true
  wordsS ST.b-Int      = true
  wordsS ST.b-Float    = true
  wordsS (ST.b-* l r)  = wordsS l ∧ wordsS r
  {-# CATCHALL #-}
  wordsS _             = false

  regKS : Kind → Bool
  regKS k-reg = true
  {-# CATCHALL #-}
  regKS _     = false

  regShape : Sig → Bool
  regShape s = pureS (effect (Sig.info s)) ∧ wordsS (SigOpInfo.baseA (Sig.info s)) ∧ regKS (kind (SigOpInfo.conB (Sig.info s)))

  -- a sigop that is not pure has no register shape
  regShape-np : ∀ s → pureS (effect (Sig.info s)) ≡ false → regShape s ≡ false
  regShape-np s p = cong (λ b → b ∧ (wordsS (SigOpInfo.baseA (Sig.info s)) ∧ regKS (kind (SigOpInfo.conB (Sig.info s))))) p

  -- ★ a fused load reads a word (EmitFuse.JointFuse.FzEx's load half)
  LoadOK : Env → Mem → ℕ → ℕ → Set
  LoadOK e m p j = ∀ {x} → e p ≡ just x → Σ W λ w → ldOut j (heapOf x) (Mem.loc m) ≡ just w

  -- ★ a cell call's code word, its block, the thunk it names: found, its arity and return count
  CallOK : Env → Mem → ℕ → ℕ → List ℕ → List ℕ → Set
  CallOK e m x w as rs = Σ HeapLocation λ hl → Σ LabelId λ ℓ → Σ (VFun ℕ) λ F →
      e x ≡ just (SV-Ptr (AtDynamic hl)) × 1 ≤ w
    × LocState.heapMem (Mem.loc m) (offsetHL hl w) ≡ just (SV-Code ℓ)
    × ExecFinal.in-block? {FS} (AllocState.block-size (Mem.alloc m)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
    × findFn P (e-thunk ℓ) ≡ just F × length as ≡ length (VFun.params F)
    × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true

  -- a vop's residue
  ResOp : Sig → List ℕ → Env → Mem → Set
  ResOp s as e m = ∀ {ws} → gets e as ≡ just ws → AnsExV s ws m × (regShape s ≡ true → RegInV s ws)

  -- a load's: only before a vop
  ResL : ℕ → ℕ → VCode ℕ → Env → Mem → Set
  ResL p j (vop _ _ _ ⨾ _) e m = LoadOK e m p j
  {-# CATCHALL #-}
  ResL p j c e m = ⊤

  ResI : VIns ℕ → VCode ℕ → Env → Mem → Set
  ResI (vop s as rs)      c e m = ResOp s as e m
  ResI (vcallc x w as rs) c e m = CallOK e m x w as rs
  ResI (vld h p j)        c e m = ResL p j c e m
  {-# CATCHALL #-}
  ResI i c e m = ⊤

  ResC : VCode ℕ → Env → Mem → Set
  ResC (i ⨾ c) e m = ResI i c e m
  {-# CATCHALL #-}
  ResC c e m = ⊤

  -- ★ the residue at a state
  VRes : VState → Set
  VRes σ = ResC (VState.code σ) (VState.env σ) (VState.vmem σ)

  VResR : VState → Set
  VResR σ = running σ → VRes σ

  -- ★★ the trace: the first `N` states from `σ`, each running one with its residue
  Tr : ℕ → VState → Set
  Tr N σ = ∀ j → j < N → VResR (stepsS P j σ)

  ----------------------------------------------------------------------
  -- 2. ★ COMBINATORS
  ----------------------------------------------------------------------

  steps-+ : ∀ a b σ → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
  steps-+ zero    b σ = refl
  steps-+ (suc a) b σ = steps-+ a b (stepS P σ)

  tr-0 : ∀ {σ} → Tr 0 σ
  tr-0 j ()

  tr-step : ∀ {N σ} → VResR σ → Tr N (stepS P σ) → Tr (suc N) σ
  tr-step r t zero    _         = r
  tr-step r t (suc j) (s≤s lt)  = t j lt

  private
    split-lt : ∀ a b j → j < a + b → (j < a) ⊎ (Σ ℕ λ i → (j ≡ a + i) × (i < b))
    split-lt zero    b j       lt       = inj₂ (j , refl , lt)
    split-lt (suc a) b zero    _        = inj₁ (s≤s z≤n)
    split-lt (suc a) b (suc j) (s≤s lt) = Data.Sum.map s≤s (λ r → proj₁ r , cong suc (proj₁ (proj₂ r)) , proj₂ (proj₂ r)) (split-lt a b j lt)

  tr-+ : ∀ {a b σ} → Tr a σ → Tr b (stepsS P a σ) → Tr (a + b) σ
  tr-+ {a} {b} {σ} t₁ t₂ j lt = go (split-lt a b j lt)
    where
      go : (j < a) ⊎ (Σ ℕ λ i → (j ≡ a + i) × (i < b)) → VResR (stepsS P j σ)
      go (inj₁ l)            = t₁ j l
      go (inj₂ (i , refl , l)) = subst VResR (sym (steps-+ a i σ)) (t₂ i l)

  -- ★ a halted machine stays
  frozen : ∀ σ → LocState.halted (Mem.loc (VState.vmem σ)) ≡ true → stepS P σ ≡ σ
  frozen σ h = fr-if refl h
    where
      fr-if : ∀ {X : VState} → stepS P σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
            → LocState.halted (Mem.loc (VState.vmem σ)) ≡ true → stepS P σ ≡ σ
      fr-if {X} e h′ = trans e (cong (λ b → if b then σ else X) h′)

  frozens : ∀ j σ → LocState.halted (Mem.loc (VState.vmem σ)) ≡ true → stepsS P j σ ≡ σ
  frozens zero    σ h = refl
  frozens (suc j) σ h = trans (cong (stepsS P j) (frozen σ h)) (frozens j σ h)

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

  -- ★ from a halted state, any trace (nothing runs)
  tr-halted : ∀ {N σ} → LocState.halted (Mem.loc (VState.vmem σ)) ≡ true → Tr N σ
  tr-halted {σ = σ} h j _ r = ⊥-elim (t≢f (trans (sym h) (trans (cong (λ τ → LocState.halted (Mem.loc (VState.vmem τ))) (sym (frozens j σ h))) r)))

  ----------------------------------------------------------------------
  -- 3. ★ STRAIGHT CODE: a stretch of plain instructions owes nothing
  ----------------------------------------------------------------------

  -- the code `is` then `K`
  pre : List (VIns ℕ) → VCode ℕ → VCode ℕ
  pre []       K = K
  pre (i ∷ is) K = i ⨾ pre is K

  -- not a sigop
  NotVop : VCode ℕ → Set
  NotVop (vop _ _ _ ⨾ _) = ⊥
  {-# CATCHALL #-}
  NotVop _ = ⊤

  -- ★ a plain instruction before `c`: no sigop, no call, a load not fused into a sigop
  PlainI : VIns ℕ → VCode ℕ → Set
  PlainI (vop _ _ _)      c = ⊥
  PlainI (vcall _ _ _)    c = ⊥
  PlainI (vcallt _ _ _)   c = ⊥
  PlainI (vcallc _ _ _ _) c = ⊥
  PlainI (vld _ _ _)      c = NotVop c
  {-# CATCHALL #-}
  PlainI _ c = ⊤

  -- every instruction of the stretch plain
  Str : List (VIns ℕ) → VCode ℕ → Set
  Str []       K = ⊤
  Str (i ∷ is) K = PlainI i (pre is K) × Str is K

  private
    -- what an instruction owes: a sigop, a cell call, a load, or nothing (and nothing to a load before it)
    data Owes : VIns ℕ → Set₁ where
      ow-op   : ∀ {s as rs} → Owes (vop s as rs)
      ow-cell : ∀ {x w as rs} → Owes (vcallc x w as rs)
      ow-ld   : ∀ {h p j} → Owes (vld h p j)
      ow-no   : ∀ {i} → (∀ c e m → ResI i c e m) → (∀ c p j e m → ResL p j (i ⨾ c) e m) → Owes i

    owes : ∀ i → Owes i
    owes (vop _ _ _)      = ow-op
    owes (vcallc _ _ _ _) = ow-cell
    owes (vld _ _ _)      = ow-ld
    owes (vmov _ _)       = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vst _ _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vaddr _ _ _)    = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (valloc _ _)     = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vfree _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vfreec _ _ _)   = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vpush _)        = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vpop _)         = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vpushz _ _)     = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vtake _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vgive _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vbump _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vbumpt _ _)     = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes vfits            = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vroom _)        = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vkeep _)        = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vlit _ _)       = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vtag _ _)       = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vcode _ _)      = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vnz _ _)        = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vz _ _)         = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vcall _ _ _)    = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)
    owes (vcallt _ _ _)   = ow-no (λ _ _ _ → tt) (λ _ _ _ _ _ → tt)

    nv-ins : ∀ {i} p j c e m → Owes i → NotVop (i ⨾ c) → ResL p j (i ⨾ c) e m
    nv-ins p j c e m ow-op       ()
    nv-ins p j c e m ow-cell     _ = tt
    nv-ins p j c e m ow-ld       _ = tt
    nv-ins p j c e m (ow-no _ l) _ = l c p j e m

    nv-res : ∀ p j c e m → NotVop c → ResL p j c e m
    nv-res p j (i ⨾ c)         e m n = nv-ins p j c e m (owes i) n
    nv-res p j (jmp _ _)       e m _ = tt
    nv-res p j (brt _ _ _ _ _) e m _ = tt
    nv-res p j (ret _)         e m _ = tt
    nv-res p j leave           e m _ = tt

    plain-ins : ∀ {i} → Owes i → ∀ c → PlainI i c → ∀ e m → ResI i c e m
    plain-ins ow-op       c () e m
    plain-ins ow-cell     c () e m
    plain-ins (ow-ld {h} {p} {j}) c pl e m = nv-res p j c e m pl
    plain-ins (ow-no n _) c _  e m = n c e m

  -- ★ a plain instruction's residue: nothing
  plain-res : ∀ i c → PlainI i c → ∀ e m → ResI i c e m
  plain-res i = plain-ins (owes i)

  private
    step-if : ∀ {σ X : VState} → stepS P σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
            → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → stepS P σ ≡ X
    step-if {σ} {X} e h = trans e (cong (λ b → if b then σ else X) h)

    code-ins : ∀ {i c frm bl e m st} → Headed i → PlainI i c → LocState.halted (Mem.loc m) ≡ false
             → VState.code (stepS P (vstate frm bl (i ⨾ c) e m st)) ≡ c
    code-ins hd-call  ()
    code-ins hd-callt ()
    code-ins hd-callc ()
    code-ins {c = c} {frm} {bl} {e} {m} {st} (hd-straight S) _ h =
      cong VState.code (step-if (Straight.steps S Data.Nat._≟_ ldConst fr P frm bl c e m st) h)

  -- ★ a running plain step: the code is the rest
  plain-code : ∀ i c {frm bl e m st} → PlainI i c → LocState.halted (Mem.loc m) ≡ false
             → VState.code (stepS P (vstate frm bl (i ⨾ c) e m st)) ≡ c
  plain-code i c = code-ins (headed i)

  -- ★ the residue at a state, by an equation for its code (D700: the code named abstractly)
  res-code : ∀ σ {c} → VState.code σ ≡ c → ResC c (VState.env σ) (VState.vmem σ) → VRes σ
  res-code σ e r = subst (λ cd → ResC cd (VState.env σ) (VState.vmem σ)) (sym e) r

  -- one step's trace
  tr-1 : ∀ {σ} → VResR σ → Tr 1 σ
  tr-1 {σ} r = tr-step {0} {σ} r (tr-0 {stepS P σ})

  -- ★ the residue at a state whose code is known
  res-at : ∀ σ {i c} → VState.code σ ≡ i ⨾ c → ResI i c (VState.env σ) (VState.vmem σ) → VRes σ
  res-at σ {i} {c} e r = subst (λ cd → ResC cd (VState.env σ) (VState.vmem σ)) (sym e) r

  -- nothing is owed where the code is not an instruction, or a plain one
  res-ctrl : ∀ σ → (∀ i c → VState.code σ ≡ i ⨾ c → PlainI i c) → VRes σ
  res-ctrl (vstate frm bl (i ⨾ c) e m st) pl = plain-res i c (pl i c refl) e m
  res-ctrl (vstate frm bl (jmp _ _) e m st) _ = tt
  res-ctrl (vstate frm bl (brt _ _ _ _ _) e m st) _ = tt
  res-ctrl (vstate frm bl (ret _) e m st) _ = tt
  res-ctrl (vstate frm bl leave e m st) _ = tt

  private
    tr-str : ∀ is K frm bl e m st → Str is K → Tr (length is) (vstate frm bl (pre is K) e m st)
    tr-strB : ∀ i is K frm bl e m st → PlainI i (pre is K) → Str is K
            → (b : Bool) → LocState.halted (Mem.loc m) ≡ b → Tr (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st)
    tr-str []       K frm bl e m st _          = tr-0
    tr-str (i ∷ is) K frm bl e m st (pl , str) = tr-strB i is K frm bl e m st pl str _ refl

    tr-strB i is K frm bl e m st pl str true  h = tr-halted h
    tr-strB i is K frm bl e m st pl str false h =
      tr-step (λ _ → plain-res i (pre is K) pl e m)
              (subst (Tr (length is)) (sym σ′-eq)
                     (tr-str is K (VState.frame σ′) (VState.blocks σ′) (VState.env σ′) (VState.vmem σ′) (VState.stack σ′) str))
      where
        σ′ = stepS P (vstate frm bl (i ⨾ pre is K) e m st)
        σ′-eq : σ′ ≡ vstate (VState.frame σ′) (VState.blocks σ′) (pre is K) (VState.env σ′) (VState.vmem σ′) (VState.stack σ′)
        σ′-eq = cong (λ cd → vstate (VState.frame σ′) (VState.blocks σ′) cd (VState.env σ′) (VState.vmem σ′) (VState.stack σ′))
                     (plain-code i (pre is K) pl h)

  -- ★★ a straight stretch: its trace from its code alone
  tr-straight : ∀ is K σ → VState.code σ ≡ pre is K → Str is K → Tr (length is) σ
  tr-straight is K (vstate frm bl _ e m st) refl str = tr-str is K frm bl e m st str

  -- ★ a stretch then one instruction `i` whose residue at its own state is given (e.g. a load before a sigop)
  tr-straight′ : ∀ is i K σ → VState.code σ ≡ pre is (i ⨾ K) → Str is (i ⨾ K)
               → VResR (stepsS P (length is) σ) → Tr (length is + 1) σ
  tr-straight′ is i K σ e str r = tr-+ (tr-straight is (i ⨾ K) σ e str) (tr-step r tr-0)

------------------------------------------------------------------------
-- 4. ★ THE EMISSION'S REGISTER SIGOP HAS THE SHAPE (`regSig s ≡ true → regShape s ≡ true`)
------------------------------------------------------------------------

module RS {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ))
          (k : ℕ) (ro : RegOps) where
  open VR {FS} ldConst fr P using (pureS; wordsS; regKS; regShape)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (kind)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  _ = refl
    ∧-l false ()
    ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
    ∧-r true  e = e
    ∧-r false ()
    ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
    ∧-i refl refl = refl

    pure-eq : ∀ {B} (e : EffectShape B) → E.pureE e ≡ true → pureS e ≡ true
    pure-eq Pure _ = refl
    pure-eq (Once.SigOp.Info.Emits _) ()
    pure-eq (Once.SigOp.Info.Halts _) ()
    pure-eq Once.SigOp.Info.Answers ()

    words-eq : ∀ {A} (b : ST.Base ST.∅ₖ A) → E.wordsB b ≡ true → wordsS b ≡ true
    words-eq ST.b-Unit    _ = refl
    words-eq ST.b-Int     _ = refl
    words-eq ST.b-Float   _ = refl
    words-eq (ST.b-* l r) q = ∧-i (words-eq l (∧-l (E.wordsB l) q)) (words-eq r (∧-r (E.wordsB l) q))
    words-eq (ST.b-var {i = ()} _) _
    words-eq ST.b-Void    ()
    words-eq (ST.b-+ _ _) ()

    reg-eq : ∀ {B} (b : ST.Base ST.∅ₖ B) → E.regK (E.kind b) ≡ true → regKS (kind b) ≡ true
    reg-eq ST.b-Int     _ = refl
    reg-eq ST.b-Float   _ = refl
    reg-eq (ST.b-var {i = ()} _) _
    reg-eq ST.b-Unit    ()
    reg-eq ST.b-Void    ()
    reg-eq (ST.b-* _ _) ()
    reg-eq (ST.b-+ _ _) ()

  -- the register shape, the emission's spelling (pure, argument words, its answer a register's; no arch part)
  shape→regShape : ∀ s → (E.pureE (effect (Sig.info s)) ∧ E.wordsB (SigOpInfo.baseA (Sig.info s)) ∧ E.regK (E.kind (SigOpInfo.conB (Sig.info s)))) ≡ true
                 → regShape s ≡ true
  shape→regShape s q₁ =
    let q₂ = ∧-r (E.pureE (effect (Sig.info s))) q₁
        q₃ = ∧-r (E.wordsB (SigOpInfo.baseA (Sig.info s))) q₂
    in ∧-i (pure-eq (effect (Sig.info s)) (∧-l (E.pureE (effect (Sig.info s))) q₁))
           (∧-i (words-eq (SigOpInfo.baseA (Sig.info s)) (∧-l (E.wordsB (SigOpInfo.baseA (Sig.info s))) q₂))
                (reg-eq (SigOpInfo.conB (Sig.info s)) q₃))

  regSig→regShape : ∀ s → E.regSig s ≡ true → regShape s ≡ true
  regSig→regShape s q = shape→regShape s (∧-r (E.inlOp (Sig.info s)) q)
