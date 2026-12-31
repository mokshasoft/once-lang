------------------------------------------------------------------------
-- Plan 0.159: A PUSH FUNCTION'S CHECKED STEPS ON riscv64, as `EventEngine` asks them — a word pushed under the
-- frontier's check (`c-push`, `c-push-at`: `push-room`, then the keep's two instructions, `FlatSimulation.keep-core`),
-- a bump under the stack pointer (`l-bumpt`: `top-code n`, then alloc-heap's two instructions, `alloc-core`) and the
-- limit's read where the function is left (`l-fits`: `fits-code`). As x86-64's (`FlatSimulation.cpush-*`, `PushAlloc`).
-- (Its own module: FlatSimulation is at the module cap.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Float.Dyadic using (binary64)

module Once.Adequacy.ArchCorrectness.RiscV64.PushAlloc
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _*_; _⊓_; _≤_; _<_; s≤s; z≤n; _≡ᵇ_; _<ᵇ_)
open import Data.Nat.Properties using (+-identityʳ; +-assoc; +-comm; +-suc; ≤-trans; m≤n+m; m⊓n≤m; m⊓n≤n; ⊓-glb; m+n≤o⇒m≤o∸n)
open import Data.Bool using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Product.Base
import Data.Integer as ℤ
open import Data.Maybe.Base using (just; nothing)
open import Data.List using (_∷_; []; _++_; drop; length)
open import Data.List.Properties using (++-assoc; length-++)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (falloc; floc; fpc; fclosure; flink; fret)
open LocState using (halted; regs; heapMem; stackMem)
open AllocState using (next-heap-ref)
open import Once.CCC.Machine.Locations using (Slot)
open import Once.Memory.HeapAddress using (module HeapLocation; module HeapRef)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp)
import Once.CCC.Target.RiscV64.Semantics as R
open R.State using () renaming (halted to rhalted)
open import Once.CCC.Target.RiscV64.Syntax
  using (Program; slots; addi; sd; ld; mv; call-sym; lla-sym; bgeu-fwd; bltu-fwd2; beqz-fwd3; local-1; local-2; local-3)
open import Once.Target.RiscV64.PhysReg using (Reg; ra; sp; t1; s2)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Target.RiscV64.AbstractToRiscV
  using (compile-trace; compile-abstract; fits-code; top-code; push-room; reg-for)
open import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas
  using (exec-1; step-ld; step-lla-sym; step-bgeu-taken; step-bgeu-not; step-local-1; find-local-1-past-call
        ; step-bltu2-taken; step-bltu2-not; step-local-2; skip2; hit2; step-beqz3-taken; step-beqz3-not; step-local-3; find-local-3-past-push)
import Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence as FC
module C = FC FS word-eq using (keeps-t1-riscv64; reg-for-areg; module FlatCorrespondence)
open C.FlatCorrespondence using (HeapView)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (fetch-block-nth; blk-off; blk-off-suc)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation o FS word-eq fmt-eq
  using (CodeAt; PartRun; nx; nlt-≥; drop-skip; r-after; real-of; reg-at; pc-land; top-part; keep-core; alloc-post; alloc-core
        ; ret-ra; ra-miss; rreg'; riscv64-link-claim; module CompiledCorrespondence)
open CompiledCorrespondence using (CompiledCorr)
open CompiledCorrespondence.CompiledCorr using (dataCorr; pc-off; ret-eq; code-eq)

private
  Exh : Program → R.State → Set
  Exh cp s = Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s') × rhalted s' ≡ false
               × R.fetch cp (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))

  -- past a push's check: the state three instructions on (every register, memory, the halt flag kept); or the call
  PushRoom : Program → R.State → Set → Set
  PushRoom cp s P = ((∀ n → R.exec (2 + n) cp s ≡ R.exec n cp (record s { pc = R.State.pc s + 3 })) × P) ⊎ Exh cp s

  b-< : ∀ a b → (a <ᵇ b) ≡ true → a < b
  b-< zero    zero    ()
  b-< zero    (suc b) _ = s≤s z≤n
  b-< (suc a) zero    ()
  b-< (suc a) (suc b) e = s≤s (b-< a b e)

  nz-< : ∀ w → (w ≡ᵇ 0) ≡ false → (0 <ᵇ w) ≡ true
  nz-< zero    ()
  nz-< (suc w) _ = refl

-- ★ A CHECKED PUSH'S CHECK (`push-room`, `bltu s2, sp, 2f ; call once_exhausted ; 2:`): the frontier below the stack
-- pointer. No register changes.
push-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → rhalted s ≡ false
  → CodeAt cp (R.State.pc s) (push-room ++ R′)
  → PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < R.readReg (R.State.regs s) sp)
push-part {hv} cp s R′ dc halt-s code = go (R.readReg (R.State.regs s) s2 <ᵇ L) refl
  where
    p = R.State.pc s
    L = R.readReg (R.State.regs s) sp
    f0 : R.fetch cp p ≡ just (bltu-fwd2 s2 sp)
    f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (code 0)
    f1 : R.fetch cp (p + 1) ≡ just (call-sym host-exhausted-symbol)
    f1 = code 1
    f2 : R.fetch cp (suc (p + 1)) ≡ just local-2
    f2 = trans (cong (R.fetch cp) (sym (+-suc p 1))) (code 2)
    go : ∀ bb → (R.readReg (R.State.regs s) s2 <ᵇ L) ≡ bb → PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < L)
    go true b = inj₁ (ex , subst (_< L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (b-< _ L b))
      where
        q1 : R.State
        q1 = record s { pc = suc (p + 1) }
        q2 : R.State
        q2 = record s { pc = suc (p + 1) + 1 }
        tgt : R.find-local-2 cp (p + 1) ≡ just (suc (p + 1))
        tgt = trans (skip2 {cp} {p + 1} f1 refl) (hit2 {cp} {suc (p + 1)} f2)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-bltu2-taken {cp} {s} {s2} {sp} f0 b tgt
        st1 : R.step-not-halted cp q1 ≡ just q2
        st1 = step-local-2 {cp} {q1} f2
        ex : ∀ n → R.exec (2 + n) cp s ≡ R.exec n cp (record s { pc = p + 3 })
        ex n = trans (exec-1 {cp} {1 + n} {s} {q1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {n} {q1} {q2} halt-s st1 halt-s)
                     (cong (λ q → R.exec n cp (record s { pc = q })) (nx p 2 (sym (+-suc p 1)))))
    go false b = inj₂ (1 , q1 , exec-1 {cp} {0} {s} {q1} halt-s (step-bltu2-not {cp} {s} {s2} {sp} f0 b) halt-s , halt-s , f1)
      where
        q1 : R.State
        q1 = record s { pc = p + 1 }

-- ★ PAST THE CHECK: the keep's push (`keep-core`) of a register holding the word's encoding, at the descended view — its
-- room a whole word (`room-word`: the frontier and the stack pointer at whole words)
PushedAt : HeapView → AbstractTrace → FlatState → R.State → R.State → AbstractInstr → ℕ → Set₁
PushedAt hv prog fs s s4 I c =
  Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
    × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
    × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
    × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ R.readReg (R.State.regs s) sp)
    × (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
    × Σ R.State (λ post → (∀ n → R.exec (suc (suc c) + n) (compile-trace prog) s ≡ R.exec n (compile-trace prog) post)
        × (R.State.pc post ≡ R.State.pc s4 + 1 + 1)
        × C.FlatCorrespondence.FlatCorr hv′ (flat-exec-instr I prog fs) post
        × C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) (flink (flat-exec-instr I prog fs))
             (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr I prog fs))) (AllocState.marks (falloc (flat-exec-instr I prog fs)))
             (fret (flat-exec-instr I prog fs))))

cpush-tail : ∀ {hv : HeapView} prog fs (s s4 : R.State) (I : AbstractInstr) (x : Reg) (v : StoredValue FS) (c : ℕ)
  → CompiledCorr hv prog fs s → flink fs ≡ nothing
  → C.FlatCorrespondence.FlatCorr hv fs s4 → R.State.memory s4 ≡ R.State.memory s → rreg' s4 ra ≡ rreg' s ra → rhalted s4 ≡ false
  → R.fetch (compile-trace prog) (R.State.pc s4) ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
  → R.fetch (compile-trace prog) (R.State.pc s4 + 1) ≡ just (sd x sp 0)
  → R.readReg (R.writeReg (R.State.regs s4) sp (R.readReg (R.State.regs s4) sp ∸ slot-size)) x ≡ C.FlatCorrespondence.enc-sv hv v
  → R.readReg (R.State.regs s4) sp ≡ R.readReg (R.State.regs s) sp
  → C.FlatCorrespondence.HeapView.hfront hv < R.readReg (R.State.regs s) sp
  → Σ ℕ (λ k → R.readReg (R.State.regs s) sp ≡ k * slot-size)
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → (∀ n → R.exec (c + n) (compile-trace prog) s ≡ R.exec n (compile-trace prog) s4)
  → flat-exec-instr I prog fs ≡ push-word v fs
  → PushedAt hv prog fs s s4 I c
cpush-tail {hv} prog fs s s4 I x v c cc no-link dc4 meq raeq halt4 fetch4 fetch5 wv sp4 lt sl sp<mod ex step-eq =
  go (keep-core prog fs s4 x v dc4 ret4 halt4 fetch4 fetch5 wv lo' lo'≤lo front-lo' lo'≤sp fits4 (subst (_< R.W.modulus) (sym sp4) sp<mod))
  where
    dc = dataCorr cc
    cp = compile-trace prog
    L = R.readReg (R.State.regs s) sp
    L4 = R.readReg (R.State.regs s4) sp
    rw : C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤ L
    rw = C.FlatCorrespondence.room-word hv lt sl
    rm4 : C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤ L4
    rm4 = subst (C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤_) (sym sp4) rw
    fits4 : slot-size ≤ L4
    fits4 = ≤-trans (m≤n+m slot-size (C.FlatCorrespondence.HeapView.hfront hv)) rm4
    lo' : ℕ
    lo' = C.FlatCorrespondence.HeapView.lo hv ⊓ (L4 ∸ slot-size)
    lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv
    lo'≤lo = m⊓n≤m (C.FlatCorrespondence.HeapView.lo hv) (L4 ∸ slot-size)
    lo'≤sp : lo' ≤ L4 ∸ slot-size
    lo'≤sp = m⊓n≤n (C.FlatCorrespondence.HeapView.lo hv) (L4 ∸ slot-size)
    front-lo' : C.FlatCorrespondence.Floor hv lo'
    front-lo' = C.FlatCorrespondence.mkFloor
      (⊓-glb (C.FlatCorrespondence.HeapView.front-lo hv) (m+n≤o⇒m≤o∸n (C.FlatCorrespondence.HeapView.hfront hv) rm4))
    hv′ = C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo'
    ret4 : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s4) (riscv64-link-claim s4) nothing
             (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    ret4 = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s4) (riscv64-link-claim s4) z
             (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                 no-link
             (C.FlatCorrespondence.ret-agree-above (blk-off prog) (R.State.memory s) (R.State.memory s4)
                (riscv64-link-claim s) (riscv64-link-claim s4) (flink fs) (stackMem (floc fs))
                (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                (λ a _ → cong (λ mm → mm a) meq) (λ a v′ le e → trans raeq e) (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc))
    go : Σ R.State (λ post → (∀ n → R.exec (2 + n) cp s4 ≡ R.exec n cp post) × (R.State.pc post ≡ R.State.pc s4 + 1 + 1)
           × C.FlatCorrespondence.FlatCorr hv′ (push-word v fs) post
           × C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) nothing
             (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
       → PushedAt hv prog fs s s4 I c
    go (post , ex1 , pce , dp , rp) =
      hv′ , refl , refl , refl
      , subst (λ d → C.FlatCorrespondence.HeapView.hfront hv + d ≤ L) (sym (+-identityʳ slot-size)) rw
      , (λ _ → refl)
      , post
      , (λ n → trans (cong (λ q → R.exec q cp s) (sym (trans (+-suc c (suc n)) (cong suc (+-suc c n))))) (trans (ex (2 + n)) (ex1 n)))
      , pce
      , subst (λ z → C.FlatCorrespondence.FlatCorr hv′ z post) (sym step-eq) dp
      , subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) (flink z)
             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
              (sym step-eq)
              (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) lk
             (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
                     (sym no-link) rp)

-- …a block's correspondence where the step landed
land-at : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s → ∀ (hv′ : HeapView) fs′ (post : R.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs′ post → R.State.pc post ≡ blk-off prog (fpc fs′)
  → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) (flink fs′)
             (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog fs′ post
land-at prog fs s cc hv′ fs′ post d pce r ca =
  record { dataCorr = d ; pc-off = pce ; ret-eq = r ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }

-- ★ A CHECKED PUSH (`c-push r` ↔ `push-room ; addi sp ; sd r`): the check, then the push past it; or the call
cpush-step-riscv64 : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push r))
  → C.FlatCorrespondence.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → Σ ℕ (λ k → R.readReg (R.State.regs s) sp ≡ k * slot-size)
  → flink fs ≡ nothing
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ R.readReg (R.State.regs s) sp)
      × Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push r)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
cpush-step-riscv64 {hv} prog fs s r cc h ft rr er sl no-link sp<mod = by (push-part cp s rest dc halt-s code-at)
  where
    I = instr-ctrl (c-push r)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    p = R.State.pc s
    rest = addi sp sp (ℤ.-_ (ℤ.+ slot-size)) ∷ sd (reg-for r) sp 0 ∷ compile-trace (drop (suc (fpc fs)) prog)
    v = readReg (regs (floc fs)) r
    vr = C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp p (push-room ++ rest)
    code-at k = trans (cong (R.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft)
    step-eq : flat-exec-instr I prog fs ≡ push-word v fs
    step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) er
    s4 : R.State
    s4 = record s { pc = p + 3 }
    dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
    dc4 = C.FlatCorrespondence.keep-all dc (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
    fin : PushedAt hv prog fs s s4 I 2 → _
    fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
      inj₁ (hv′ , hf , hl , hs , rm , 3 , post , ex′ 0
           , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post d
               (trans pce (trans (trans (+-assoc (p + 3) 1 1) (+-assoc p 3 2)) (trans (cong (_+ 5) po)
                 (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
               rt ca)
    by : PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < R.readReg (R.State.regs s) sp) → _
    by (inj₂ x) = inj₂ x
    by (inj₁ (ex , lt)) =
      fin (cpush-tail prog fs s s4 I (reg-for r) v 2 cc no-link dc4 refl refl halt-s (code-at 3)
             (trans (cong (R.fetch cp) (+-assoc p 3 1)) (code-at 4))
             (trans (r-after s r (R.readReg (R.State.regs s) sp ∸ slot-size) (p + 1) (real-of (regs (floc fs)) r vr)) (reg-at dc r {vr}))
             refl lt sl sp<mod ex step-eq)

-- ★ A CELL'S PUSH (`c-push-at r k` ↔ `ld t1, k(r) ; beqz t1, 3f ; push-room ; addi sp ; sd t1 ; 3:`): a null skipped,
-- the jump over the checked push to `3:`
cpush-at-null-riscv64 : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just 0
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ record fs { fpc = suc (fpc fs) }
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s'))
cpush-at-null-riscv64 {hv} prog fs s r k cc h ft om step-eq =
  2 , q3 , ex
  , subst (λ z → CompiledCorr hv prog z q3) (sym step-eq)
      (pc-land prog fs s I cc ft hv q3 (C.FlatCorrespondence.keep-all dc (C.keeps-t1-riscv64 s 0 0 (R.State.pc q3)))
         (λ a _ → refl) refl (trans (cong (_+ 1) (at2 5)) (+-assoc p 7 1)) (λ _ → refl))
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    p = R.State.pc s
    B = compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n B) zero
    code-at n = trans (cong (R.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    i2 = (p + 1) + 1
    at2 : ∀ j → j + i2 ≡ p + (2 + j)
    at2 j = trans (+-comm j i2) (trans (cong (_+ j) (+-assoc p 1 1)) (+-assoc p 2 j))
    fj : ∀ j → R.fetch cp (j + i2) ≡ R.fetch (drop (2 + j) B) zero
    fj j = trans (cong (R.fetch cp) (at2 j)) (code-at (2 + j))
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 0 ; pc = p + 1 }
    q2 : R.State
    q2 = record q1 { pc = 5 + i2 }
    q3 : R.State
    q3 = record q2 { pc = 5 + i2 + 1 }
    f0 : R.fetch cp p ≡ just (ld t1 (reg-for r) (slots k))
    f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (code-at 0)
    st0 : R.step-not-halted cp s ≡ just q1
    st0 = step-ld {cp} {s} {t1} {reg-for r} {slots k} {0} f0
            (trans (cong (λ q → R.readMem (R.State.memory s) (q + slots k)) (cong (R.readReg (R.State.regs s)) (C.reg-for-areg r))) om)
    st1 : R.step-not-halted cp q1 ≡ just q2
    st1 = step-beqz3-taken {cp} {q1} {t1} (code-at 1) refl
            (find-local-3-past-push {cp} {i2} (fj 0) (fj 1) (fj 2) (fj 3) (fj 4) (fj 5))
    st2 : R.step-not-halted cp q2 ≡ just q3
    st2 = step-local-3 {cp} {q2} (fj 5)
    ex : R.exec 3 cp s ≡ just q3
    ex = trans (exec-1 {cp} {2} {s} {q1} halt-s st0 halt-s)
        (trans (exec-1 {cp} {1} {q1} {q2} halt-s st1 halt-s)
               (exec-1 {cp} {0} {q2} {q3} halt-s st2 halt-s))

-- …a word pushed: the load and its test (not 0), then the checked push of `t1` and `3:`
cpush-at-word-riscv64 : ∀ {hv : HeapView} prog fs s r k v → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just (C.FlatCorrespondence.enc-sv hv v)
  → (C.FlatCorrespondence.enc-sv hv v ≡ᵇ 0) ≡ false
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ push-word v fs
  → Σ ℕ (λ k → R.readReg (R.State.regs s) sp ≡ k * slot-size)
  → flink fs ≡ nothing
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ R.readReg (R.State.regs s) sp)
      × Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
cpush-at-word-riscv64 {hv} prog fs s r k v cc h ft om nz step-eq sl no-link sp<mod = by (push-part cp q2 R′ dc2 halt-s code2)
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    p = R.State.pc s
    w = C.FlatCorrespondence.enc-sv hv v
    R′ = addi sp sp (ℤ.-_ (ℤ.+ slot-size)) ∷ sd t1 sp 0 ∷ local-3 ∷ compile-trace (drop (suc (fpc fs)) prog)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (R.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 w ; pc = p + 1 }
    q2 : R.State
    q2 = record q1 { pc = p + 1 + 1 }
    dc2 : C.FlatCorrespondence.FlatCorr hv fs q2
    dc2 = C.FlatCorrespondence.keep-all dc (record { kr-role = λ ρ {re} → C.FlatCorrespondence.KeepsRoles.kr-role (C.keeps-t1-riscv64 s w w (p + 1 + 1)) ρ {re} ; kr-mem = refl ; kr-halt = refl })
    at2 : ∀ n → (p + 1 + 1) + n ≡ p + (2 + n)
    at2 n = trans (cong (_+ n) (+-assoc p 1 1)) (+-assoc p 2 n)
    code2 : CodeAt cp (R.State.pc q2) (push-room ++ R′)
    code2 n = trans (cong (R.fetch cp) (at2 n)) (code-at (2 + n))
    f0 : R.fetch cp p ≡ just (ld t1 (reg-for r) (slots k))
    f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (code-at 0)
    st0 : R.step-not-halted cp s ≡ just q1
    st0 = step-ld {cp} {s} {t1} {reg-for r} {slots k} {w} f0
            (trans (cong (λ q → R.readMem (R.State.memory s) (q + slots k)) (cong (R.readReg (R.State.regs s)) (C.reg-for-areg r))) om)
    st1 : R.step-not-halted cp q1 ≡ just q2
    st1 = step-beqz3-not {cp} {q1} {t1} (code-at 1) (nz-< w nz)
    ex2 : ∀ n → R.exec (2 + n) cp s ≡ R.exec n cp q2
    ex2 n = trans (exec-1 {cp} {1 + n} {s} {q1} halt-s st0 halt-s) (exec-1 {cp} {n} {q1} {q2} halt-s st1 halt-s)
    s4 : R.State
    s4 = record q2 { pc = R.State.pc q2 + 3 }
    dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
    dc4 = C.FlatCorrespondence.keep-all dc2 (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
    fin : PushedAt hv prog fs s s4 I 4 → _
    fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
      inj₁ (hv′ , hf , hl , hs , rm , 6 , post′
           , trans (ex′ 1) (exec-1 {cp} {0} {post} {post′} hp st-l3 hp)
           , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post′
               (C.FlatCorrespondence.keep-all d (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }))
               (trans (cong (_+ 1) pc5) (trans (+-assoc p 7 1) (trans (cong (_+ 8) po)
                 (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
               rt ca)
      where
        post′ : R.State
        post′ = record post { pc = R.State.pc post + 1 }
        pc5 : R.State.pc post ≡ p + 7
        pc5 = trans pce (trans (trans (+-assoc (p + 1 + 1 + 3) 1 1) (+-assoc (p + 1 + 1) 3 2)) (at2 5))
        hp : rhalted post ≡ false
        hp = trans (C.FlatCorrespondence.FlatCorr.halt-eq d) (trans (cong (λ z → halted (floc z)) step-eq) h)
        st-l3 : R.step-not-halted cp post ≡ just post′
        st-l3 = step-local-3 {cp} {post} (trans (cong (R.fetch cp) pc5) (code-at 7))
    by : PushRoom cp q2 (C.FlatCorrespondence.HeapView.hfront hv < R.readReg (R.State.regs q2) sp) → _
    by (inj₂ (c , s′ , e , hs′ , f′)) = inj₂ (2 + c , s′ , trans (ex2 c) e , hs′ , f′)
    by (inj₁ (ex , lt)) =
      fin (cpush-tail prog fs s s4 I t1 v 4 cc no-link dc4 refl refl halt-s (code2 3)
             (trans (cong (R.fetch cp) (+-assoc (p + 1 + 1) 3 1)) (code2 4))
             refl refl lt sl sp<mod (λ n → trans (ex2 (2 + n)) (ex n)) step-eq)

-- ★ (D833 option a) THE LIMIT'S READ WHERE A BUMPING FUNCTION IS LEFT (`fits-code`): `lla t1, rec ; ld t1 ;
-- bgeu t1, s2, 1f ; call once_exhausted ; 1:` — the record's limit against the frontier; only `t1` changes
fits-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true → rhalted s ≡ false
  → CodeAt cp (R.State.pc s) (fits-code ++ R′)
  → PartRun cp s 5 (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv)
fits-part {hv} cp s R′ dc st halt-s code = go (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) s2) refl
  where
    p = R.State.pc s
    L = C.FlatCorrespondence.HeapView.hlim hv
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = p + 1 }
    q2 : R.State
    q2 = record q1 { regs = R.writeReg (R.State.regs q1) t1 L ; pc = p + 1 + 1 }
    e2 = nx p 1 refl
    e3 = nx p 2 e2
    f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
    f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (code 0)
    f2 : R.fetch cp (p + 1 + 1) ≡ just (bgeu-fwd t1 s2)
    f2 = trans (cong (R.fetch cp) e2) (code 2)
    f3 : R.fetch cp (p + 1 + 1 + 1) ≡ just (call-sym host-exhausted-symbol)
    f3 = trans (cong (R.fetch cp) e3) (code 3)
    e4 : suc (p + 1 + 1 + 1) ≡ p + 4
    e4 = trans (cong suc e3) (sym (+-suc p 3))
    f4 : R.fetch cp (suc (p + 1 + 1 + 1)) ≡ just local-1
    f4 = trans (cong (R.fetch cp) e4) (code 4)
    st0 : R.step-not-halted cp s ≡ just q1
    st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
    st1 : R.step-not-halted cp q1 ≡ just q2
    st1 = step-ld {cp} {q1} {t1} {t1} {0} {L} (code 1)
            (trans (cong (R.readMem (R.State.memory s)) (+-identityʳ R.heap-base)) (C.FlatCorrespondence.FlatCorr.lim-eq dc st))
    go : ∀ bb → (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) s2) ≡ bb → PartRun cp s 5 (C.FlatCorrespondence.HeapView.hfront hv ≤ L)
    go false b = inj₁ (4 , q4 , ex , C.keeps-t1-riscv64 s R.heap-base L _ , refl , nx p 4 e4
                      , subst (_≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (nlt-≥ _ _ b))
      where
        q3 : R.State
        q3 = record q2 { pc = suc (p + 1 + 1 + 1) }
        q4 : R.State
        q4 = record q3 { pc = suc (p + 1 + 1 + 1) + 1 }
        st2 : R.step-not-halted cp q2 ≡ just q3
        st2 = step-bgeu-taken {cp} {q2} {t1} {s2} f2 b (find-local-1-past-call {cp} {p + 1 + 1 + 1} f3 f4)
        st3 : R.step-not-halted cp q3 ≡ just q4
        st3 = step-local-1 {cp} {q3} f4
        ex : ∀ n → R.exec (4 + n) cp s ≡ R.exec n cp q4
        ex n = trans (exec-1 {cp} {3 + n} {s} {q1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {2 + n} {q1} {q2} halt-s st1 halt-s)
              (trans (exec-1 {cp} {1 + n} {q2} {q3} halt-s st2 halt-s)
                     (exec-1 {cp} {n} {q3} {q4} halt-s st3 halt-s)))
    go true b = inj₂ (3 , q3 , ex , halt-s , f3)
      where
        q3 : R.State
        q3 = record q2 { pc = p + 1 + 1 + 1 }
        ex : R.exec 3 cp s ≡ just q3
        ex = trans (exec-1 {cp} {2} {s} {q1} halt-s st0 halt-s)
            (trans (exec-1 {cp} {1} {q1} {q2} halt-s st1 halt-s)
                   (exec-1 {cp} {0} {q2} {q3} halt-s (step-bgeu-not {cp} {q2} {t1} {s2} f2 b) halt-s))

fits-step-riscv64 : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → fetch prog (fpc fs) ≡ just (instr-list l-fits)
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-list l-fits) prog fs) s'
        × (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv)))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
fits-step-riscv64 {hv} prog fs s cc h st ft = by (fits-part cp s rest dc st halt-s code-at)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (R.State.pc s) (fits-code ++ rest)
    code-at k = trans (cong (R.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k (instr-list l-fits) ft)
    by : PartRun cp s 5 (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv) → _
    by (inj₂ r) = inj₂ r
    by (inj₁ (c , s′ , ex , kr , ra′ , pc′ , le)) =
      inj₁ (c , s′ , trans (cong (λ q → R.exec q cp s) (sym (+-identityʳ c))) (ex 0)
           , pc-land prog fs s (instr-list l-fits) cc ft hv s′ (C.FlatCorrespondence.keep-all dc kr)
               (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) ra′ pc′ (λ _ → refl)
           , le)


-- ★ (D833 option a) A BUMP UNDER THE STACK POINTER (`top-code n`, then `mov d, r15 ; add r15, n*8`): the check finds
-- the room (the frontier plus the cells below `%rsp`), the core bumps at the extended view; or `once_exhausted`
bumpt-step-riscv64 : ∀ {hv : HeapView} prog fs s r n → (cc : CompiledCorr hv prog fs s)
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-bumpt r n))
  → FlatMachine.gate-ok {FS} (instr-list (l-bumpt r n)) (floc fs) (falloc fs) ≡ true
  → C.FlatCorrespondence.RegsReal
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → C.FlatCorrespondence.HeapView.HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ (C.FlatCorrespondence.Fresh hv n (R.readReg (R.State.regs s) sp)) (λ rm → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc)) rm)
                       prog (flat-exec-instr (instr-list (l-bumpt r n)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
bumpt-step-riscv64 {hv} prog fs s r n cc h ft gk rr wf1 wfcl wfgp wf-heap wf-stack fresh-abs sp-fits =
  by (top-part cp s n tl dc halt-s sp-fits code-at)
  where
    I = instr-list (l-bumpt r n)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    p = R.State.pc s
    T = top-code n
    tl : Program
    tl = mv (reg-for r) s2 ∷ addi s2 s2 (ℤ.+ (slots n)) ∷ compile-trace (drop (suc (fpc fs)) prog)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp p (T ++ tl)
    code-at k = trans (trans (cong (R.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft))
                      (cong (λ q → R.fetch (drop k q) zero) (++-assoc T (mv (reg-for r) s2 ∷ addi s2 s2 (ℤ.+ (slots n)) ∷ []) _))
    past : ∀ k → R.fetch cp ((p + length T) + k) ≡ R.fetch (drop k tl) zero
    past k = trans (cong (R.fetch cp) (+-assoc p (length T) k))
                   (trans (code-at (length T + k)) (cong (λ q → R.fetch q zero) (drop-skip T tl k)))
    spv = R.readReg (R.State.regs s) sp
    EV : ∀ {lo} → C.FlatCorrespondence.Fresh hv n lo → HeapView
    EV rm = C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm
    Done : ℕ → Set
    Done lo = Σ (C.FlatCorrespondence.Fresh hv n lo) (λ rm → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s')
                × CompiledCorr (EV rm) prog (flat-exec-instr I prog fs) s')))
    by : PartRun cp s (length T) (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ spv) → Done spv ⊎ Exh cp s
    by (inj₂ x) = inj₂ x
    by (inj₁ (c , s4 , ex , kr , ra4 , pc4 , le)) = inj₁ (subst Done e (rm4 , c + 2 , post , ex′ , cc′))
      where
        post = alloc-post s4 r n
        dc4 = C.FlatCorrespondence.keep-all dc kr
        e : R.readReg (R.State.regs s4) sp ≡ spv
        e = C.FlatCorrespondence.KeepsRoles.kr-role kr role-sp
        rm4 : C.FlatCorrespondence.Fresh hv n (R.readReg (R.State.regs s4) sp)
        rm4 = C.FlatCorrespondence.mkFresh (subst (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤_) (sym e) le)
        halt4 : rhalted s4 ≡ false
        halt4 = trans (C.FlatCorrespondence.KeepsRoles.kr-halt kr) halt-s
        f-mv : R.fetch cp (R.State.pc s4) ≡ just (mv (reg-for r) s2)
        f-mv = trans (cong (R.fetch cp) (trans pc4 (sym (+-identityʳ _)))) (past 0)
        f-add : R.fetch cp (R.State.pc s4 + 1) ≡ just (addi s2 s2 (ℤ.+ (slots n)))
        f-add = trans (cong (λ q → R.fetch cp (q + 1)) pc4) (past 1)
        core = alloc-core cp fs s4 r n dc4 halt4 f-mv f-add (rr r gk) wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm4
                 (subst (_< R.W.modulus) (sym e) sp-fits)
        ex′ : R.exec (c + 2) cp s ≡ just post
        ex′ = trans (ex 2) (Data.Product.Base.proj₁ core)
        pce : R.State.pc post ≡ blk-off prog (suc (fpc fs))
        pce = trans (cong (λ q → q + 1 + 1) pc4)
                (trans (trans (+-assoc (p + length T) 1 1) (+-assoc p (length T) 2))
                  (trans (cong (p +_) (sym (length-++ T))) (trans (cong (_+ length (compile-abstract I)) po) (sym (blk-off-suc prog (fpc fs) I ft)))))
        cc′ : CompiledCorr (EV rm4) prog (flat-exec-instr I prog fs) post
        cc′ = subst (λ t → CompiledCorr (EV rm4) prog t post) (sym (straight-pass I fs gk))
                (record { dataCorr = Data.Product.Base.proj₂ core ; pc-off = pce
                        ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (riscv64-link-claim post)
                                                 (flink fs) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                         (sym (C.FlatCorrespondence.KeepsRoles.kr-mem kr))
                                         (ret-ra prog fs s post (trans (ra-miss (R.State.regs s4) r (R.readReg (R.State.regs s4) s2)) ra4) (ret-eq cc))
                        ; code-eq = code-eq cc })
