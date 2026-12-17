{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CompareTag:
-- Plan 0.159: a comparison whose answer is kept as a tag, in the joint.
--
-- The emission's `v-tag` (`VCode.Emit.View`): `vop s as (a ∷ []) ⨾ vnz t a ⨾ c` (or `vz`, the answer flipped:
-- the opposite comparison), `a` read there alone and `t` in a register, is one register SigOp into `t`'s
-- register and `r-bit` there: no 0/1 word between. Two VCode steps against one flat stretch. The SigOp's
-- operands are read where `mf` says (`OpIn`: from the run at the SigOp, or at the literal folded into it).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _<_; _≤_; _<ᵇ_; _≡ᵇ_; _+_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ʳ)
open import Data.Integer using (+_)
import Data.Nat
import Data.Nat.Properties
import Data.Maybe
import Data.Bool.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (fits-int)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne; c-not; cmp-word; cmp-bit)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; mk-info')
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.CompareTag (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.View
import Once.Spec.Type
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VCode; VIns; VBlock; vlit; vop; vnz; vz; _⨾_)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd; subN; apart)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; none; module Walk; defI; useI; copyOf)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; ≡ᵇ⇒≡′; mem-unionˡ; minus-mem; mem-minus; not-one; refl-ᵇ; ∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of; runS-pc; runS-keeps)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RSigStep; module RegAns; st-rsig; kp-rsig)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf)
open import Once.LinCore.VCode.Emit.CmpShape fmt {FS} using (CmpS; cs; cmp-val; module CmpInv)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++; run-straight; At; At-++ˡ; At-++ʳ; Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-tag; ns-lit; HeapNS)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; present; bit-dom)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

private
  W = StoredValue FS
  bits = TargetNum.int-bits (fs-numerics FS)

  -- the opposite comparison's answer
  word-not : ∀ o n₁ n₂ → cmp-word bits (c-not o) n₁ n₂ ≡ not (cmp-word bits o n₁ n₂)
  word-not c-lt n₁ n₂ = refl
  word-not c-le n₁ n₂ = sym (Data.Bool.Properties.not-involutive _)
  word-not c-gt n₁ n₂ = refl
  word-not c-ge n₁ n₂ = sym (Data.Bool.Properties.not-involutive _)
  word-not c-eq n₁ n₂ = refl
  word-not c-ne n₁ n₂ = sym (Data.Bool.Properties.not-involutive _)

  bitW : Bool → W
  bitW b = SV-Lit fits-int (if b then 1 else 0)

  bit-dom-ok : ∀ b → bit-dom (bitW b) ≡ true
  bit-dom-ok true  = refl
  bit-dom-ok false = refl

  -- the words of a comparison decode at any comparison
  dec-any : ∀ {A Bt} (i : SigOpInfo A Bt) o → CmpS (SigOpInfo.sem i) o → ∀ n₁ n₂ rest
          → present (decodeWs {FS} (SigOpInfo.baseA i) (SV-Lit fits-int n₁ ∷ SV-Lit fits-int n₂ ∷ rest)) ≡ true
  dec-any (mk-info' n _ (Once.Spec.Type.b-* Once.Spec.Type.b-Int Once.Spec.Type.b-Int) cB) o (cs .o) n₁ n₂ rest = refl

st-bit : ∀ d → Straight (instr-reg-op (r-bit d))
st-bit d = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

module JointTagOp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                  (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                  (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                  (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                  (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; set; stepI; opRun; outOf; faultM; nzRun; zRun; withO)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; step-eq; vm-runs; FallAt; fall-++; Defined; set-same; set-other)
  open JointFuse ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (def-set; ns-set; Known; module Known; module KnownRd)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (Post; module Post; rel-regs; module At)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open RSigStep ldConst k ro B owner fb col us using (rsig-run; vopR-allM; tailR; st-reg; RdM; rd-noMem; rel-res)
  open RegAns ldConst using (RegEx; module RegEx; rAns)
  open OpStep ldConst k ro B owner fb col us using (gets-rd; op-hns)
  open CmpInv ldConst k ro owner B fb col us using (cmp-inv)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; once; inReg; gp; sl; Mem′; noMem; atH; opRegs; spillFor; litsM; cmpOfE; tagS; viaS; flipS; consT)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (TagI; t-nz; t-z; tagT)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open Defd LI Pm using (codeD)
  open Walk none LI Pm using (walk)
  open OnWalk LI Pm col using (def-live; def-sep)

  -- ★ what the tag's fold says: the answer's one reader, its register, the two comparisons
  TagOK : Bool → Sig → ℕ → ℕ → ℕ → Sig → Set
  TagOK z s a t a′ s′ = a ≡ a′ × once a ≡ true × inReg t ≡ true
            × Σ CmpOp λ o → CmpS (SigOpInfo.sem (Sig.info s)) o × CmpS (SigOpInfo.sem (Sig.info s′)) (if z then c-not o else o)

  tag-inv : ∀ z s a t a′ {s′} → tagS z s a t a′ ≡ just s′ → TagOK z s a t a′ s′
  tag-inv z s a t a′ {s′} q = go ((a ≡ᵇ a′) ∧ once a ∧ inReg t) refl (cmpOfE (SigOpInfo.sem (Sig.info s))) refl q
    where
      fl : ∀ z o → s′ ≡ flipS z s o → CmpS (SigOpInfo.sem (Sig.info s)) o → CmpS (SigOpInfo.sem (Sig.info s′)) (if z then c-not o else o)
      fl true  o refl c = cs (c-not o)
      fl false o refl c = c
      go : ∀ b → (a ≡ᵇ a′) ∧ once a ∧ inReg t ≡ b → ∀ M → cmpOfE (SigOpInfo.sem (Sig.info s)) ≡ M
         → (if b then viaS z s M else nothing) ≡ just s′ → TagOK z s a t a′ s′
      go true  bq (just o) co e = ≡ᵇ⇒≡′ {a} {a′} (∧-l (a ≡ᵇ a′) bq) , ∧-l (once a) (∧-r (a ≡ᵇ a′) bq) , ∧-r (once a) (∧-r (a ≡ᵇ a′) bq)
                                  , o , cmp-inv _ o co , fl z o (sym (just-injective e)) (cmp-inv _ o co)
      go true  bq nothing  co ()
      go false bq M        co ()

  -- the flag's instruction: what it defines and reads
  tagI-def : ∀ {t a′ z T} → TagI t a′ z T → defI T ≡ t ∷ []
  tagI-def t-nz = refl
  tagI-def t-z  = refl
  tagI-copy : ∀ {t a′ z T} → TagI t a′ z T → copyOf T ≡ []
  tagI-copy t-nz = refl
  tagI-copy t-z  = refl

  -- ★ what the segment reads of the state at the SigOp, its operands found by `mf`, `c₁` after it; `t₀` the
  -- flat code at the pc, `c`'s after that
  record OpIn (mf : ℕ → Mem′) (s : Sig) (as : List ℕ) (a : ℕ) (c₁ c : VCode ℕ) (e : Env) (m : Mem) (fs : FlatState) (ws : List W)
              (t₀ : AbstractTrace) : Set where
    field
      vruns : LocState.halted (Mem.loc m) ≡ false
      rel   : MemRel B m fs
      runs  : LocState.halted (floc fs) ≡ false
      slots : AllocState.frame-slots (falloc fs) ≡ FR
      rd    : RdM mf fs as ws
      names : ∀ n → memN n (proj₁ (walk c₁)) ≡ true → n ≢ a → ∀ w → e n ≡ just w → rdC fs (col n) ≡ just w
      apC   : apart col (proj₂ (walk c₁)) ≡ true
      D     : List ℕ
      defd  : codeD D (vop s as (a ∷ []) ⨾ c₁) ≡ true
      dfn   : Defined e D
      ns    : ∀ n w → e n ≡ just w → NS w
      hns   : HeapNS (Mem.loc m)
      nx lb : ℕ
      at    : At image (fpc fs) (t₀ ++ proj₁ (codeC ps nx lb c))
      bel   : All Bl (t₀ ++ proj₁ (codeC ps nx lb c))
      fall  : FallAt (fpc fs) nx (t₀ ++ proj₁ (codeC ps nx lb c))

  -- the emission folded `i` and the code after it into `t₀`, then `c`'s
  FoldT : VIns ℕ → VCode ℕ → AbstractTrace → VCode ℕ → Set
  FoldT i c₀ t₀ c = ∀ ps′ nx lb → codeC ps′ nx lb (i ⨾ c₀) ≡ consT t₀ (codeC ps′ nx lb c)

  -- ★ from the run at the SigOp: the operands at their locations
  ofRun : ∀ {s as a c₁ c t₀ frm bl e m st fs ws} → (Rn : Run (vstate frm bl (vop s as (a ∷ []) ⨾ c₁) e m st) fs)
        → FoldT (vop s as (a ∷ [])) c₁ t₀ c → gets e as ≡ just ws → OpIn noMem s as a c₁ c e m fs ws t₀
  ofRun {s} {as} {a} {c₁} {c} {t₀} {e = e} {m} {fs = fs} {ws} Rn E g = record
    { vruns = vm-runs Rn ; rel = Run.rel Rn ; runs = Run.runs Rn ; slots = Run.slots Rn
    ; rd    = rd-noMem fs as ws (gets-rd e as {ws} {fs} {proj₁ (walk (vop s as (a ∷ []) ⨾ c₁))} g (λ n mn → mem-unionˡ n as (minusN (proj₁ (walk c₁)) (a ∷ [])) mn) (Run.names Rn))
    ; names = λ n mn na → Run.names Rn n (def-live (vop s as (a ∷ [])) c₁ a refl n mn na)
    ; apC   = proj₂ (def-sep (vop s as (a ∷ [])) c₁ a refl refl (Run.apartC Rn))
    ; D = Run.D Rn ; defd = Run.defd Rn ; dfn = Run.dfn Rn ; ns = Run.ns Rn ; hns = Run.hns Rn ; nx = Run.nx Rn ; lb = Run.lab Rn
    ; at   = subst (At image (fpc fs)) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.at Rn)
    ; bel  = subst (All Bl) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.bel Rn)
    ; fall = subst (FallAt (fpc fs) (Run.nx Rn)) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.fall Rn) }

  -- ★ from the run at the literal before it: the literal's name the immediate
  ofLit : ∀ {d n s as a c₁ c t₀ frm bl e m st fs} → (Rn : Run (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ c₁) e m st) fs)
        → (K : Known (vlit {b = int} d (+ n)) d (vop s as (a ∷ []) ⨾ c₁) e m fs (Run.D Rn)) → Known.o K ≡ ro-lit n
        → FoldT (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ c₁) t₀ c
        → ∀ {ws} → gets (set e d (Known.w K)) as ≡ just ws → memN d (proj₁ (walk c₁)) ≡ false
        → OpIn (atH d (ro-lit n)) s as a c₁ c (set e d (Known.w K)) (Known.m₁ K) fs ws t₀
  ofLit {d} {n} {s} {as} {a} {c₁} {c} {t₀} {frm} {bl} {e} {m} {st} {fs} Rn K oK E {ws} g dead = record
    { vruns = Known.k-runs K ; rel = Known.k-rel K ; runs = Run.runs Rn ; slots = Run.slots Rn
    ; rd    = subst (λ o′ → RdM (atH d o′) fs as ws) oK (KR.rdm as g (λ _ my → my))
    ; names = λ y my na → KR.rd-c₁ y (def-live (vop s as (a ∷ [])) c₁ a refl y my na) (λ q → t≢f (trans (sym (subst (λ z → memN z (proj₁ (walk c₁)) ≡ true) q my)) dead))
    ; apC   = proj₂ (def-sep (vop s as (a ∷ [])) c₁ a refl refl (proj₂ (def-sep (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ c₁) d refl refl (Run.apartC Rn))))
    ; D = unionN (d ∷ []) (Run.D Rn) ; defd = Known.k-defd K
    ; dfn = def-set e d (Known.w K) (Run.D Rn) (Run.dfn Rn) ; ns = ns-set e d (Known.w K) (Run.ns Rn) (Known.k-ns K) ; hns = Known.k-hns K
    ; nx = Run.nx Rn ; lb = Run.lab Rn
    ; at   = subst (At image (fpc fs)) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.at Rn)
    ; bel  = subst (All Bl) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.bel Rn)
    ; fall = subst (FallAt (fpc fs) (Run.nx Rn)) (cong proj₁ (E ps (Run.nx Rn) (Run.lab Rn))) (Run.fall Rn) }
    where
      t≢f : true ≡ false → ⊥
      t≢f ()
      module KR = KnownRd (vlit {b = int} d (+ n)) d (vop s as (a ∷ []) ⨾ c₁) frm bl e m st fs Rn K as
                          (λ y my → mem-unionˡ y as (minusN (proj₁ (walk c₁)) (a ∷ [])) my)

  -- a register SigOp leaves the relation as it was: backwards too
  rel-unres : ∀ {s ws m f} → RegEx s ws m → MemRel B (proj₂ (opRun s ws 1 m)) f → MemRel B m f
  rel-unres X R = record
    { al-eq = trans (sym (RegEx.r-al X)) (MemRel.al-eq R) ; hlt-eq = trans (sym (RegEx.r-hlt X)) (MemRel.hlt-eq R)
    ; flt-eq = trans (sym (RegEx.r-flt X)) (MemRel.flt-eq R) ; lft-eq = trans (sym (RegEx.r-lft X)) (MemRel.lft-eq R)
    ; log-eq = trans (sym (RegEx.r-log X)) (MemRel.log-eq R) ; pub = λ l pl → trans (sym (RegEx.r-pub X l pl)) (MemRel.pub R l pl) }

  -- ★★ the flag's VCode step on the comparison's word: the opposite one's flag, when flipped; the registers alone change
  flag-step : ∀ {t a′ z T} → TagI t a′ z T → ∀ o n₁ n₂ (e : Env) m → e a′ ≡ just (bitW (cmp-word bits o n₁ n₂))
            → Σ (Registers FS) λ ρ → stepI T e m ≡ (set e t (sv-nz (bitW (cmp-word bits (if z then c-not o else o) n₁ n₂))) , mem (record (Mem.loc m) { regs = ρ }) (Mem.alloc m))
  flag-step {t} t-nz o n₁ n₂ e m q = _ ,
    trans (cong (Data.Maybe.maybe′ (λ y → set e t (outOf (nzRun y m)) , nzRun y m) (e , faultM m)) q) (by (cmp-word bits o n₁ n₂))
    where
      by : ∀ b → (set e t (outOf (nzRun (bitW b) m)) , nzRun (bitW b) m)
               ≡ (set e t (sv-nz (bitW b)) , mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (bitW b)) Output (sv-nz (bitW b)) }) (Mem.alloc m))
      by b = cong (λ z → set e t (outOf z) , z)
               (cong (λ g → if g then mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (bitW b)) Output (sv-nz (bitW b)) }) (Mem.alloc m) else faultM (withO (bitW b) m)) (bit-word {FS} b))
  flag-step {t} t-z o n₁ n₂ e m q = _ ,
    trans (cong (Data.Maybe.maybe′ (λ y → set e t (outOf (zRun y m)) , zRun y m) (e , faultM m)) q)
          (trans (by (cmp-word bits o n₁ n₂)) (cong (λ x → set e t x , M₂) flip))
    where
      M₂ = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (bitW (cmp-word bits o n₁ n₂))) Output (sv-z (bitW (cmp-word bits o n₁ n₂))) }) (Mem.alloc m)
      by : ∀ b → (set e t (outOf (zRun (bitW b) m)) , zRun (bitW b) m)
               ≡ (set e t (sv-z (bitW b)) , mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (bitW b)) Output (sv-z (bitW b)) }) (Mem.alloc m))
      by b = cong (λ z → set e t (outOf z) , z)
               (cong (λ g → if g then mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Output (bitW b)) Output (sv-z (bitW b)) }) (Mem.alloc m) else faultM (withO (bitW b) m)) (bit-word {FS} b))
      fbit : ∀ b → sv-z {FS} (bitW b) ≡ sv-nz (bitW (not b))
      fbit true  = refl
      fbit false = refl
      flip : sv-z {FS} (bitW (cmp-word bits o n₁ n₂)) ≡ sv-nz (bitW (cmp-word bits (c-not o) n₁ n₂))
      flip = trans (fbit (cmp-word bits o n₁ n₂)) (cong (λ b → sv-nz (bitW b)) (sym (word-not o n₁ n₂)))

  -- … a step in place
  flag-go : ∀ {t a′ z T} → TagI t a′ z T → ∀ frm bl c e m st
          → stepS VP (vstate frm bl (T ⨾ c) e m st)
            ≡ (if LocState.halted (Mem.loc m) then vstate frm bl (T ⨾ c) e m st else vstate frm bl c (proj₁ (stepI T e m)) (proj₂ (stepI T e m)) st)
  flag-go t-nz frm bl c e m st = refl
  flag-go t-z  frm bl c e m st = refl

  -- ★★ THE SEGMENT from the SigOp: its two steps, the flat stretch, the run after it
  module TagAt {mf : ℕ → Mem′} {s : Sig} {as : List ℕ} {a t a′ : ℕ} {z : Bool} {T : VIns ℕ} {c : VCode ℕ} {s′ : Sig} {cc : AbstractTrace} {ars : List ROpnd}
               {e : Env} {m : Mem} {fs : FlatState} {ws : List W} (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
               (In : OpIn mf s as a (T ⨾ c) c e m fs ws (tagT s′ as t cc ars))
               (TI : TagI t a′ z T) (tq : tagS z s a t a′ ≡ just s′)
               (oe : opRegs mf (spillFor s′ (litsM mf as)) as ≡ just (cc , ars))
               (g : gets e as ≡ just ws) (X : RegEx s ws m) (X′ : present (decodeWs (SigOpInfo.baseA (Sig.info s′)) ws) ≡ true → RegEx s′ ws m)
               (rs : FrameSemantics.fs-rsig FS (Sig.info s′) (litsOf ars) ≡ true)
               (rk : FrameSemantics.fs-rkill FS (Sig.info s′) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s′) (litsM mf as))
               (dead : memN a (proj₁ (walk c)) ≡ false) where
    open OpIn In
    c₁ = T ⨾ c
    i₀ = vop s as (a ∷ [])
    si = Sig.info s
    si′ = Sig.info s′
    TV = tag-inv z s a t a′ tq
    aq : a ≡ a′
    aq = proj₁ TV
    inR : inReg t ≡ true
    inR = proj₁ (proj₂ (proj₂ TV))
    o = proj₁ (proj₂ (proj₂ (proj₂ TV)))
    CS = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TV))))
    CS′ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TV))))
    o′ = if z then c-not o else o

    -- the two comparisons' words
    CV = cmp-val (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) o CS ws (RegEx.r-dec X)
    n₁ = proj₁ CV
    n₂ = proj₁ (proj₂ CV)
    rest = proj₁ (proj₂ (proj₂ CV))
    wsq : ws ≡ SV-Lit fits-int n₁ ∷ SV-Lit fits-int n₂ ∷ rest
    wsq = proj₁ (proj₂ (proj₂ (proj₂ CV)))
    v = rAns s ws
    vq : v ≡ bitW (cmp-word bits o n₁ n₂)
    vq = proj₂ (proj₂ (proj₂ (proj₂ CV)))
    dec′ : present (decodeWs (SigOpInfo.baseA si′) ws) ≡ true
    dec′ = subst (λ u → present (decodeWs (SigOpInfo.baseA si′) u) ≡ true) (sym wsq)
             (dec-any si′ o′ CS′ n₁ n₂ rest)
    Y = X′ dec′
    v′ = rAns s′ ws
    bq : v′ ≡ bitW (cmp-word bits o′ n₁ n₂)
    bq = val (cmp-val (SigOpInfo.name si′) (SigOpInfo.sem si′) (SigOpInfo.baseA si′) (SigOpInfo.conB si′) o′ CS′ ws (RegEx.r-dec Y))
      where
        hd : ∀ {x₁ x₂ y₁ y₂ : ℕ} {r₁ r₂ : List W} → _≡_ {A = List W} (SV-Lit fits-int x₁ ∷ SV-Lit fits-int x₂ ∷ r₁) (SV-Lit fits-int y₁ ∷ SV-Lit fits-int y₂ ∷ r₂) → x₁ ≡ y₁ × x₂ ≡ y₂
        hd refl = refl , refl
        val : (Σ ℕ λ x₁ → Σ ℕ λ x₂ → Σ (List W) λ r → ws ≡ SV-Lit fits-int x₁ ∷ SV-Lit fits-int x₂ ∷ r × v′ ≡ SV-Lit fits-int (cmp-bit bits o′ x₁ x₂))
            → v′ ≡ bitW (cmp-word bits o′ n₁ n₂)
        val (x₁ , x₂ , r , wq , q) =
          let h = hd (trans (sym wq) wsq) in trans q (cong₂ (λ y₁ y₂ → bitW (cmp-word bits o′ y₁ y₂)) (proj₁ h) (proj₂ h))
    tg : W
    tg = sv-nz (bitW (cmp-word bits o′ n₁ n₂))

    -- ★ the VCode machine: the SigOp, its flag
    e₁ = set e a v
    m₁ = proj₂ (opRun s ws 1 m)
    e₂ = set e₁ t tg
    σ₀ = vstate frm bl (i₀ ⨾ c₁) e m st
    σ₁ = vstate frm bl c₁ e₁ m₁ st
    h₁ : LocState.halted (Mem.loc m₁) ≡ false
    h₁ = trans (RegEx.r-hlt X) vruns
    s₁ : stepS VP σ₀ ≡ σ₁
    s₁ = trans (step-eq {σ₀} {vstate frm bl c₁ (proj₁ (stepI i₀ e m)) (proj₂ (stepI i₀ e m)) st} refl vruns)
               (cong (λ q → vstate frm bl c₁ (proj₁ q) (proj₂ q) st) (st-reg s as a e m g X))
    e₁a : e₁ a′ ≡ just (bitW (cmp-word bits o n₁ n₂))
    e₁a = trans (subst (λ y → e₁ y ≡ just v) aq (set-same e a v)) (cong just vq)
    FL = flag-step TI o n₁ n₂ e₁ m₁ e₁a
    m₂ : Mem
    m₂ = mem (record (Mem.loc m₁) { regs = proj₁ FL }) (Mem.alloc m₁)
    σ₂ = vstate frm bl c e₂ m₂ st
    s₂ : stepS VP σ₁ ≡ σ₂
    s₂ = trans (step-eq {σ₁} {vstate frm bl c (proj₁ (stepI T e₁ m₁)) (proj₂ (stepI T e₁ m₁)) st} (flag-go TI frm bl c e₁ m₁ st) h₁)
               (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st) (proj₂ FL))

    -- ★ the flat machine: the SigOp into `t`'s register
    out = proj₁ (walk c)
    Lin = minusN out (t ∷ [])
    t₁  = cc ++ tailR s′ ars t
    t₀  = tagT s′ as t cc ars
    fsT = runS t₁ fs
    sepT = def-sep T c t (tagI-def TI) (tagI-copy TI) apC
    nA : ∀ n → memN n out ≡ true → n ≢ a
    nA n mn q = t≢f (trans (sym (subst (λ y → memN y out ≡ true) q mn)) dead)
      where
        t≢f : true ≡ false → ⊥
        t≢f ()
    liv : ∀ n → memN n out ≡ true → n ≢ t → memN n Lin ≡ true
    liv n mn nt = mem-minus n out (t ∷ []) mn (not-one nt)
    nmE : NamesAt e fs Lin
    nmE n mn w en =
      let mm = minus-mem n out (t ∷ []) mn
      in names n (def-live T c t (tagI-def TI) n (proj₁ mm) (one-not′ n (proj₂ mm))) (nA n (proj₁ mm)) w en
      where
        one-not′ : ∀ y → memN y (t ∷ []) ≡ false → y ≢ t
        one-not′ y q refl = t≢f (trans (sym (cong (Data.Bool._∨ false) (refl-ᵇ y))) q)
          where
            t≢f : true ≡ false → ⊥
            t≢f ()
    PO = rsig-run mf s′ as t cc ars e m fs {ws} {Lin} {out} oe rd Y rs rk rel runs (fits fs slots) nmE liv (proj₁ sepT)
    hT : LocState.halted (floc fsT) ≡ false
    hT = proj₂ (proj₂ PO)
    Kp₁ : All Keeps t₁
    Kp₁ = vopR-allM {Keeps} kp-load kp-rsig mf s′ as t cc ars (kp-store Output _) oe
    slT : AllocState.frame-slots (falloc fsT) ≡ FR
    slT = trans (proj₁ (runS-keeps t₁ Kp₁ fs)) slots
    R₂ : MemRel B m₂ fsT
    R₂ = rel-regs (proj₁ FL) (rel-res X (rel-unres Y (proj₁ PO)))

    -- … the 0/1 word there made the tag
    ct = col t
    rgT = LocState.regs (floc fsT)
    -- (`t` itself at its location: the same run, `t` asked for alone)
    POt = rsig-run mf s′ as t cc ars e m fs {ws} {[]} {t ∷ []} oe rd Y rs rk rel runs (fits fs slots) (λ _ ()) (λ n mn nt → ⊥-elim (nt (is n mn))) (λ n mn nt → ⊥-elim (nt (is n mn)))
      where
        is : ∀ n → memN n (t ∷ []) ≡ true → n ≡ t
        is n mn = ≡ᵇ⇒≡′ {n} {t} (trans (sym (Data.Bool.Properties.∨-identityʳ (n ≡ᵇ t))) mn)
    rt : rdC fsT ct ≡ just v′
    rt = proj₁ (proj₂ POt) t (cong (Data.Bool._∨ false) (refl-ᵇ t)) v′ (set-same e t v′)
    ov = okval (Registers.gp-ok rgT ct) (Registers.gp rgT ct) v′
           (subst (λ b → (if b then (if Registers.gp-ok rgT ct then just (Registers.gp rgT ct) else nothing)
                          else readLoc (floc fsT) (AtStack (cur (falloc fsT)) (slot k B ct))) ≡ just v′) inR rt)
    gate : regRd (floc fsT) (Gp ct) ∧ bit-dom (Registers.gp rgT ct) ≡ true
    gate = ∧-t (∧-t (proj₁ (fits fsT slT t) inR) (proj₁ ov)) (trans (cong bit-dom (trans (proj₂ ov) bq)) (bit-dom-ok (cmp-word bits o′ n₁ n₂)))
    fs′ : FlatState
    fs′ = record fsT { floc = record (floc fsT) { regs = writeReg rgT (Gp ct) (sv-nz (Registers.gp rgT ct)) } ; fpc = suc (fpc fsT) }
    run′ : runS t₀ fs ≡ fs′
    run′ = trans (runS-++ t₁ (instr-reg-op (r-bit (Gp ct)) ∷ []) fs)
             (trans (cong (λ b → if b then fsT else flat-step-straight (instr-reg-op (r-bit (Gp ct))) fsT) hT)
                    (cong (λ b → straight-at b (instr-reg-op (r-bit (Gp ct))) fsT) gate))
    PB : Post m₂ fsT fs′ t tg
    PB = At.postGp m₂ fsT R₂ hT t tg (sv-nz (Registers.gp rgT ct)) (cong sv-nz (trans (proj₂ ov) bq)) inR (suc (fpc fsT))

    -- ★ the run after it
    nm₂ : NamesAt e₂ fs′ out
    nm₂ = def-step {e₁} {fsT} {fs′} {t} {tg} {Lin} {out} nmL (Post.at-d PB) (Post.others PB) liv (proj₁ sepT)
      where
        nmL : NamesAt e₁ fsT Lin
        nmL n mn w en =
          let mm = minus-mem n out (t ∷ []) mn
              nt = λ q → t≢f (trans (sym (subst (λ y → memN y (t ∷ []) ≡ true) (sym q) (cong (Data.Bool._∨ false) (refl-ᵇ t)))) (proj₂ mm))
          in proj₁ (proj₂ PO) n (proj₁ mm) w (trans (set-other e t v′ n nt) (trans (sym (set-other e a v n (nA n (proj₁ mm)))) en))
          where
            t≢f : true ≡ false → ⊥
            t≢f ()
    rest₀ = proj₁ (codeC ps nx lb c)
    StT : All Straight t₀
    StT = ++⁺ (vopR-allM st-load st-rsig mf s′ as t cc ars (st-store Output _) oe) (st-bit (Gp ct) ∷ [])
    Kp : All Keeps t₀
    Kp = ++⁺ Kp₁ (keeps-of (instr-reg-op (r-bit (Gp ct))) (λ _ _ → refl) (λ _ _ → refl) ∷ [])
    chR = run-straight image t₀ fs (λ _ → At-++ˡ image (fpc fs) t₀ rest₀ at) StT
    h′ : LocState.halted (floc (runS t₀ fs)) ≡ false
    h′ = trans (cong (λ f → LocState.halted (floc f)) run′) hT
    pc′ = runS-pc t₀ fs h′
    defdT : codeD (unionN (a ∷ []) D) c₁ ≡ true
    defdT = ∧-r (subN as D) defd
    run₂ : Run σ₂ (runS t₀ fs)
    run₂ = record
      { rel    = subst (MemRel B m₂) (sym run′) (Post.rel PB)
      ; runs   = h′
      ; slots  = trans (proj₁ (runS-keeps t₀ Kp fs)) slots
      ; names  = subst (λ f → NamesAt e₂ f out) (sym run′) nm₂
      ; apartC = proj₂ sepT
      ; D      = unionN (t ∷ []) (unionN (a ∷ []) D)
      ; defd   = dT TI defdT
      ; dfn    = def-set e₁ t tg (unionN (a ∷ []) D) (def-set e a v D dfn)
      ; ns     = ns-set e₁ t tg (ns-set e a v ns (subst NS (sym vq) ns-lit)) ns-tag
      ; hns    = op-hns s ws 1 m hns
      ; nx     = nx
      ; lab    = lb
      ; at     = subst (λ q → At image q rest₀) (sym pc′) (At-++ʳ image (fpc fs) t₀ rest₀ at)
      ; bel    = ++⁻ʳ t₀ bel
      ; fall   = subst (λ q → FallAt q nx rest₀) (sym pc′) (fall-++ (fpc fs) nx t₀ rest₀ fall) }
      where
        dT : ∀ {z′ T′} → TagI t a′ z′ T′ → codeD (unionN (a ∷ []) D) (T′ ⨾ c) ≡ true → codeD (unionN (t ∷ []) (unionN (a ∷ []) D)) c ≡ true
        dT t-nz q = ∧-r (subN (a′ ∷ []) (unionN (a ∷ []) D)) q
        dT t-z  q = ∧-r (subN (a′ ∷ []) (unionN (a ∷ []) D)) q
