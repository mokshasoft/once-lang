------------------------------------------------------------------------
-- Plan 0.159: A PUSH FUNCTION'S CHECKED STEPS ON x86-32, as `EventEngine` asks them (riscv64's twin) — a word pushed
-- under the frontier's check (`c-push`, `c-push-at`: `push-room`, then the push, `FlatSimulation.keep-core`), a bump
-- under the stack pointer (`l-bumpt`: `top-code n`, then alloc-heap's two instructions, `alloc-core`) and the limit's
-- read where the function is left (`l-fits`: `fits-code`).
-- (Its own module: FlatSimulation is at the module cap.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-32.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Float.Dyadic using (binary32)

module Once.Adequacy.ArchCorrectness.X86-32.PushAlloc
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary32)
  where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _*_; _⊓_; _≤_; _<_; _≡ᵇ_)
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ; +-assoc; +-comm; +-suc; ≤-trans; m≤n+m; m⊓n≤m; m⊓n≤n; ⊓-glb; m+n≤o⇒m≤o∸n)
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Product.Base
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
import Once.CCC.Target.X86-32.Semantics as X
open X using (mkflags; _<ᵇ_) renaming (readReg to xreadReg; writeReg to xwriteReg)
open X.State using (memory; flags; pc) renaming (regs to xregs; halted to xhalted)
open import Once.CCC.Target.X86-32.Syntax using (Program; reg; imm; mem; cmp; mov; add; push; test; slots; abs-sym; call-sym; jbe-fwd; local-1; je-fwd3; local-3)
open import Once.Target.X86-32.PhysReg using (Reg; esi; esp; edx)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-trace; compile-abstract; fits-code; top-code; push-room; place-of; reg-for)
open import Once.Adequacy.ArchCorrectness.X86-32.StepLemmas using (exec-1; step-cmp-rm; step-jbe-taken; step-jbe-not; step-local-1; find-local-1-past-call; step-mov-rm; step-test-rr; step-je3-taken; step-je3-not; step-local-3; find-local-3-past-push)
import Once.Adequacy.ArchCorrectness.X86-32.FlatCorrespondence as FC
module C = FC FS word-eq using (keeps-edx-x86; module FlatCorrespondence)
open C.FlatCorrespondence using (HeapView)
open import Once.Adequacy.ArchCorrectness.X86-32.FlatComposition FS using (module FlatComposition)
open FlatComposition using (fetch-block-nth; blk-off; blk-off-suc)
open import Once.Adequacy.ArchCorrectness.X86-32.FlatSimulation o FS word-eq fmt-eq
  using (CodeAt; PartRun; PushRoom; lim-read; room-a2; push-a3; push-a4; be-≤; pc-land; top-part; push-part; keep-core; opnd-read; reg-at; drop-skip
        ; alloc-post; alloc-core; x86-32-link-claim; module CompiledCorrespondence)
open CompiledCorrespondence using (CompiledCorr)
open CompiledCorrespondence.CompiledCorr using (dataCorr; pc-off; ret-eq; code-eq)

-- ★ (D834 option a) THE LIMIT'S READ WHERE A BUMPING FUNCTION IS LEFT (`fits-code`): `cmp %esi, rec ; jbe 1f ;
-- call once_exhausted ; 1:` — the frontier against the record's limit; only the flags change
fits-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true → xhalted s ≡ false
  → CodeAt cp (pc s) (fits-code ++ R)
  → PartRun cp s 4 (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv)
fits-part {hv} cp s R dc st halt-s code = go (X.Flags.cf (flags s1) ∨ X.Flags.zf (flags s1)) refl
  where
    L = C.FlatCorrespondence.HeapView.hlim hv
    m = abs-sym alloc-record-symbol 0
    f0 : X.fetch cp (pc s) ≡ just (cmp (reg esi) (mem m))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { flags = mkflags (xreadReg (xregs s) esi ≡ᵇ L) (xreadReg (xregs s) esi <ᵇ L) (xreadReg (xregs s) esi X.W.<ˢ L)
                  ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just jbe-fwd
    f1 = code 1
    f2 : X.fetch cp (pc s1 + 1) ≡ just (call-sym host-exhausted-symbol)
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code 2)
    f3 : X.fetch cp (suc (pc s1 + 1)) ≡ just local-1
    f3 = trans (cong (X.fetch cp) (push-a3 (pc s))) (code 3)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-cmp-rm {cp} {s} {esi} {m} {L} f0 (lim-read s dc st)
    go : ∀ bb → (X.Flags.cf (flags s1) ∨ X.Flags.zf (flags s1)) ≡ bb → PartRun cp s 4 (C.FlatCorrespondence.HeapView.hfront hv ≤ L)
    go true be = inj₁ (3 , s3 , ex , kr , push-a4 (pc s) , le)
      where
        le : C.FlatCorrespondence.HeapView.hfront hv ≤ L
        le = subst (_≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (be-≤ (xreadReg (xregs s) esi) L be)
        s2 : X.State
        s2 = record s1 { pc = suc (pc s1 + 1) }
        s3 : X.State
        s3 = record s2 { pc = pc s2 + 1 }
        kr : C.FlatCorrespondence.KeepsRoles s s3
        kr = record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }
        st1 : X.step-not-halted cp s1 ≡ just s2
        st1 = step-jbe-taken {cp} {s1} f1 be (find-local-1-past-call {cp} {pc s1 + 1} f2 f3)
        st2 : X.step-not-halted cp s2 ≡ just s3
        st2 = step-local-1 {cp} {s2} f3
        ex : ∀ n → X.exec (3 + n) cp s ≡ X.exec n cp s3
        ex n = trans (exec-1 {cp} {2 + n} {s} {s1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {1 + n} {s1} {s2} halt-s st1 halt-s)
                     (exec-1 {cp} {n} {s2} {s3} halt-s st2 halt-s))
    go false be = inj₂ (2 , s2 , ex2 , halt-s , f2)
      where
        s2 : X.State
        s2 = record s1 { pc = pc s1 + 1 }
        st1 : X.step-not-halted cp s1 ≡ just s2
        st1 = step-jbe-not {cp} {s1} f1 be
        ex2 : X.exec 2 cp s ≡ just s2
        ex2 = trans (exec-1 {cp} {1} {s} {s1} halt-s st0 halt-s)
                    (exec-1 {cp} {0} {s1} {s2} halt-s st1 halt-s)

fits-step-x86 : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → fetch prog (fpc fs) ≡ just (instr-list l-fits)
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-list l-fits) prog fs) s'
        × (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv)))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × X.fetch (compile-trace prog) (pc s') ≡ just (call-sym host-exhausted-symbol)))
fits-step-x86 {hv} prog fs s cc h st ft = by (fits-part cp s rest dc st halt-s code-at)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (pc s) (fits-code ++ rest)
    code-at k = trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k (instr-list l-fits) ft)
    by : PartRun cp s 4 (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv) → _
    by (inj₂ r) = inj₂ r
    by (inj₁ (c , s′ , ex , kr , pc′ , le)) =
      inj₁ (c , s′ , trans (cong (λ q → X.exec q cp s) (sym (+-identityʳ c))) (ex 0)
           , pc-land prog fs s (instr-list l-fits) cc ft hv s′ (C.FlatCorrespondence.keep-all dc kr)
               (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) pc′ (λ _ → refl)
           , le)

-- ★ (the other tree walks W4) PAST A CHECKED PUSH'S CHECK (`push-part`): the keep's push (`keep-core`) of a register
-- holding the word's encoding, at the descended view — its room a whole word (`room-word`: the frontier and the stack
-- pointer at whole words)
PushedAt : HeapView → AbstractTrace → FlatState → X.State → X.State → AbstractInstr → ℕ → Set₁
PushedAt hv prog fs s s4 I c =
  Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
    × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
    × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
    × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) esp)
    × (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
    × Σ X.State (λ post → (∀ n → X.exec (suc c + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) post) × (X.State.pc post ≡ X.State.pc s4 + 1)
        × C.FlatCorrespondence.FlatCorr hv′ (flat-exec-instr I prog fs) post
        × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-32-link-claim post) (flink (flat-exec-instr I prog fs))
            (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr I prog fs))) (AllocState.marks (falloc (flat-exec-instr I prog fs)))
            (fret (flat-exec-instr I prog fs))))

cpush-tail : ∀ {hv : HeapView} prog fs (s s4 : X.State) (I : AbstractInstr) (x : Reg) (v : StoredValue FS) (c : ℕ)
  → CompiledCorr hv prog fs s → flink fs ≡ nothing
  → C.FlatCorrespondence.FlatCorr hv fs s4 → X.State.memory s4 ≡ X.State.memory s → xhalted s4 ≡ false
  → X.fetch (compile-trace prog) (X.State.pc s4) ≡ just (push (reg x))
  → X.readReg (xregs s4) x ≡ C.FlatCorrespondence.enc-sv hv v
  → X.readReg (xregs s4) esp ≡ X.readReg (xregs s) esp
  → C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s) esp
  → Σ ℕ (λ k → X.readReg (xregs s) esp ≡ k * slot-size)
  → (∀ n → X.exec (c + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) s4)
  → flat-exec-instr I prog fs ≡ push-word v fs
  → PushedAt hv prog fs s s4 I c
cpush-tail {hv} prog fs s s4 I x v c cc no-link dc4 meq halt4 fetch4 wv sp4 lt sl ex step-eq =
  go (keep-core prog fs s4 x v dc4 ret4 halt4 fetch4 wv lo' lo'≤lo front-lo' lo'≤esp fits4)
  where
    dc = dataCorr cc
    cp = compile-trace prog
    L = X.readReg (xregs s) esp
    L4 = X.readReg (xregs s4) esp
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
    lo'≤esp : lo' ≤ L4 ∸ slot-size
    lo'≤esp = m⊓n≤n (C.FlatCorrespondence.HeapView.lo hv) (L4 ∸ slot-size)
    front-lo' : C.FlatCorrespondence.Floor hv lo'
    front-lo' = C.FlatCorrespondence.mkFloor
      (⊓-glb (C.FlatCorrespondence.HeapView.front-lo hv) (m+n≤o⇒m≤o∸n (C.FlatCorrespondence.HeapView.hfront hv) rm4))
    hv′ = C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo'
    agr : ∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s4 a ≡ X.State.memory s a
    agr a _ = cong (λ mm → mm a) meq
    ret4 : C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s4) (x86-32-link-claim s4) nothing
             (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    ret4 = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s4) (x86-32-link-claim s4) z
                          (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                 no-link
             (C.FlatCorrespondence.ret-agree-above (blk-off prog) (X.State.memory s) (X.State.memory s4)
                (x86-32-link-claim s) (x86-32-link-claim s4) (flink fs) (stackMem (floc fs))
                (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                agr (λ a v′ le e → trans (agr a le) e) (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc))
    go : Σ X.State (λ post → (∀ n → X.exec (1 + n) cp s4 ≡ X.exec n cp post) × (X.State.pc post ≡ X.State.pc s4 + 1)
           × C.FlatCorrespondence.FlatCorr hv′ (push-word v fs) post
           × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-32-link-claim post) nothing
               (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
       → PushedAt hv prog fs s s4 I c
    go (post , ex1 , pce , dp , rp) =
      hv′ , refl , refl , refl
      , subst (λ d → C.FlatCorrespondence.HeapView.hfront hv + d ≤ L) (sym (+-identityʳ slot-size)) rw
      , (λ _ → refl)
      , post
      , (λ n → trans (cong (λ q → X.exec q cp s) (sym (+-suc c n))) (trans (ex (1 + n)) (ex1 n)))
      , pce
      , subst (λ z → C.FlatCorrespondence.FlatCorr hv′ z post) (sym step-eq) dp
      , subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-32-link-claim post) (flink z)
                       (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
              (sym step-eq)
              (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-32-link-claim post) lk
                               (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
                     (sym no-link) rp)

-- …a block's correspondence where the step landed
land-at : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s → ∀ (hv′ : HeapView) fs′ (post : X.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs′ post → X.State.pc post ≡ blk-off prog (fpc fs′)
  → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-32-link-claim post) (flink fs′)
      (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog fs′ post
land-at prog fs s cc hv′ fs′ post d pce r ca =
  record { dataCorr = d ; pc-off = pce ; ret-eq = r ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }

private
  at3 : ∀ p j → j + (((p + 1) + 1) + 1) ≡ p + (3 + j)
  at3 zero    j = +-comm j 3
  at3 (suc p) j = trans (+-suc j (((p + 1) + 1) + 1)) (cong suc (at3 p j))
  at3′ : ∀ p n → (((p + 1) + 1) + 1) + n ≡ p + (3 + n)
  at3′ zero    n = refl
  at3′ (suc p) n = cong suc (at3′ p n)

-- ★ (the other tree walks W4) A CHECKED PUSH (`c-push r` ↔ `push-room ; pushq r`): the check (`push-part`), then the
-- push past it (`cpush-tail`); or the call of `once_exhausted`
cpush-step-x86 : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push r))
  → C.FlatCorrespondence.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → Σ ℕ (λ k → X.readReg (xregs s) esp ≡ k * slot-size)
  → flink fs ≡ nothing
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) esp)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push r)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × X.fetch (compile-trace prog) (pc s') ≡ just (call-sym host-exhausted-symbol)))
cpush-step-x86 {hv} prog fs s r cc h ft rr er sl no-link = by (push-part cp s rest dc halt-s code-at)
  where
    I = instr-ctrl (c-push r)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = push (reg (reg-for r)) ∷ compile-trace (drop (suc (fpc fs)) prog)
    v = readReg (regs (floc fs)) r
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (pc s) (push-room ++ rest)
    code-at k = trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft)
    step-eq : flat-exec-instr I prog fs ≡ push-word v fs
    step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) er
    by : PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s) esp) → _
    by (inj₂ x) = inj₂ x
    by (inj₁ (F , ex , lt)) = fin (cpush-tail prog fs s s4 I (reg-for r) v 3 cc no-link dc4 refl halt-s (code-at 4)
                                     (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) refl lt sl ex step-eq)
      where
        s4 = record s { flags = F ; pc = pc s + 4 }
        dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
        dc4 = C.FlatCorrespondence.keep-all dc (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
        fin : PushedAt hv prog fs s s4 I 3 → _
        fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
          inj₁ (hv′ , hf , hl , hs , rm , 3 , post , trans (cong (λ q → X.exec q cp s) (sym (+-identityʳ 4))) (ex′ 0)
               , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post d
                   (trans pce (trans (+-assoc (pc s) 4 1) (trans (cong (_+ 5) po)
                     (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
                   rt ca)

-- ★ (the other tree walks W4) A CELL'S PUSH (`c-push-at r k` ↔ `movl k(r), %edx ; testq ; je 3f ; push-room ;
-- pushq %edx ; 3:`): a null skipped — the jump over the checked push to `3:`
cpush-at-null-x86 : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just 0
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ record fs { fpc = suc (fpc fs) }
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s'))
cpush-at-null-x86 {hv} prog fs s r k cc h ft om step-eq =
  3 , s4 , ex
  , subst (λ z → CompiledCorr hv prog z s4) (sym step-eq)
      (pc-land prog fs s I cc ft hv s4 (C.FlatCorrespondence.keep-all dc (C.keeps-edx-x86 s 0 F2 pc4))
         (λ a _ → refl) (trans (cong (_+ 1) (at3 (pc s) 5)) (+-assoc (pc s) 8 1)) (λ _ → refl))
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    i3 = ((pc s + 1) + 1) + 1
    s1 = record s { regs = xwriteReg (xregs s) edx 0 ; pc = pc s + 1 }
    F2 = mkflags (0 ≡ᵇ 0) false false
    s2 = record s1 { flags = F2 ; pc = pc s1 + 1 }
    s3 = record s2 { pc = 5 + i3 }
    pc4 = pc s3 + 1
    s4 = record s3 { pc = pc4 }
    f0 : X.fetch cp (pc s) ≡ just (mov (reg edx) (place-of (p-at r k)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code-at 0)
    f1 : X.fetch cp (pc s1) ≡ just (test (reg edx) (reg edx))
    f1 = code-at 1
    f2 : X.fetch cp (pc s2) ≡ just je-fwd3
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code-at 2)
    fj : ∀ j → X.fetch cp (j + i3) ≡ X.fetch (drop (3 + j) (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    fj j = trans (cong (X.fetch cp) (at3 (pc s) j)) (code-at (3 + j))
    tgt : X.find-local-3 cp (pc s2 + 1) ≡ just (5 + i3)
    tgt = find-local-3-past-push {cp} {i3}
            (trans (cong (X.fetch cp) (sym (+-identityˡ i3))) (fj 0)) (fj 1) (fj 2) (fj 3) (fj 4) (fj 5)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {edx} f0 (trans (opnd-read s (ro-at r k)) om)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-test-rr {cp} {s1} {edx} f1
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-je3-taken {cp} {s2} f2 refl tgt
    st3 : X.step-not-halted cp s3 ≡ just s4
    st3 = step-local-3 {cp} {s3} (fj 5)
    ex : X.exec 4 cp s ≡ just s4
    ex = trans (exec-1 {cp} {3} {s} {s1} halt-s st0 halt-s)
        (trans (exec-1 {cp} {2} {s1} {s2} halt-s st1 halt-s)
        (trans (exec-1 {cp} {1} {s2} {s3} halt-s st2 halt-s)
               (exec-1 {cp} {0} {s3} {s4} halt-s st3 halt-s)))

-- …a word pushed: the load and its test (not 0), then the checked push of `%edx` (`push-part`, `cpush-tail`) and `3:`
cpush-at-word-x86 : ∀ {hv : HeapView} prog fs s r k v → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just (C.FlatCorrespondence.enc-sv hv v)
  → (C.FlatCorrespondence.enc-sv hv v ≡ᵇ 0) ≡ false
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ push-word v fs
  → Σ ℕ (λ k → X.readReg (xregs s) esp ≡ k * slot-size)
  → flink fs ≡ nothing
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) esp)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × X.fetch (compile-trace prog) (pc s') ≡ just (call-sym host-exhausted-symbol)))
cpush-at-word-x86 {hv} prog fs s r k v cc h ft om nz step-eq sl no-link = by (push-part cp s3 R dc3 halt-s code3)
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    w = C.FlatCorrespondence.enc-sv hv v
    R = push (reg edx) ∷ local-3 ∷ compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    s1 = record s { regs = xwriteReg (xregs s) edx w ; pc = pc s + 1 }
    F2 = mkflags (w ≡ᵇ 0) false false
    s2 = record s1 { flags = F2 ; pc = pc s1 + 1 }
    s3 = record s2 { pc = pc s2 + 1 }
    dc3 : C.FlatCorrespondence.FlatCorr hv fs s3
    dc3 = C.FlatCorrespondence.keep-all dc (C.keeps-edx-x86 s w F2 (pc s2 + 1))
    code3 : CodeAt cp (pc s3) (push-room ++ R)
    code3 n = trans (cong (X.fetch cp) (at3′ (pc s) n)) (code-at (3 + n))
    f0 : X.fetch cp (pc s) ≡ just (mov (reg edx) (place-of (p-at r k)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code-at 0)
    f1 : X.fetch cp (pc s1) ≡ just (test (reg edx) (reg edx))
    f1 = code-at 1
    f2 : X.fetch cp (pc s2) ≡ just je-fwd3
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code-at 2)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {edx} f0 (trans (opnd-read s (ro-at r k)) om)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-test-rr {cp} {s1} {edx} f1
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-je3-not {cp} {s2} f2 nz
    ex3 : ∀ n → X.exec (3 + n) cp s ≡ X.exec n cp s3
    ex3 n = trans (exec-1 {cp} {2 + n} {s} {s1} halt-s st0 halt-s)
           (trans (exec-1 {cp} {1 + n} {s1} {s2} halt-s st1 halt-s)
                  (exec-1 {cp} {n} {s2} {s3} halt-s st2 halt-s))
    by : PushRoom cp s3 (C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s3) esp) → _
    by (inj₂ (c , s′ , e , hs′ , f′)) = inj₂ (3 + c , s′ , trans (ex3 c) e , hs′ , f′)
    by (inj₁ (F , ex , lt)) = fin (cpush-tail prog fs s s4 I edx v 6 cc no-link dc4 refl halt-s (code3 4) refl refl lt sl
                                     (λ n → trans (ex3 (3 + n)) (ex n)) step-eq)
      where
        s4 = record s3 { flags = F ; pc = pc s3 + 4 }
        dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
        dc4 = C.FlatCorrespondence.keep-all dc3 (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
        fin : PushedAt hv prog fs s s4 I 6 → _
        fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
          inj₁ (hv′ , hf , hl , hs , rm , 7 , post′
               , trans (cong (λ q → X.exec q cp s) (sym (+-comm 7 1))) (trans (ex′ 1) (exec-1 {cp} {0} {post} {post′} hp st-l3 hp))
               , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post′
                   (C.FlatCorrespondence.keep-all d (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }))
                   (trans (cong (_+ 1) (trans pce (trans (+-assoc (pc s3) 4 1) (at3′ (pc s) 5))))
                     (trans (+-assoc (pc s) 8 1) (trans (cong (_+ 9) po)
                       (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
                   rt ca)
          where
            post′ = record post { pc = X.State.pc post + 1 }
            hp : xhalted post ≡ false
            hp = trans (C.FlatCorrespondence.FlatCorr.halt-eq d) (trans (cong (λ z → halted (floc z)) step-eq) h)
            f8 : X.fetch cp (X.State.pc post) ≡ just local-3
            f8 = trans (cong (X.fetch cp) (trans pce (+-assoc (pc s3) 4 1))) (code3 5)
            st-l3 : X.step-not-halted cp post ≡ just post′
            st-l3 = step-local-3 {cp} {post} f8

-- ★ (D834 option a) A BUMP UNDER THE STACK POINTER (`top-code n`, then `mov d, esi ; add esi, n*8`): the check finds
-- the room (the frontier plus the cells below `%esp`), the core bumps at the extended view; or `once_exhausted`
bumpt-step-x86 : ∀ {hv : HeapView} prog fs s r n → (cc : CompiledCorr hv prog fs s)
  → halted (floc fs) ≡ false
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → fetch prog (fpc fs) ≡ just (instr-list (l-bumpt r n))
  → FlatMachine.gate-ok {FS} (instr-list (l-bumpt r n)) (floc fs) (falloc fs) ≡ true
  → C.FlatCorrespondence.RegsReal
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → C.FlatCorrespondence.HeapView.HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  → xreadReg (xregs s) esp < X.W.modulus
  → Σ (C.FlatCorrespondence.Fresh hv n (xreadReg (xregs s) esp)) (λ rm → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc)) rm)
                       prog (flat-exec-instr (instr-list (l-bumpt r n)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × X.fetch (compile-trace prog) (pc s') ≡ just (call-sym host-exhausted-symbol)))
bumpt-step-x86 {hv} prog fs s r n cc h st ft gk rr wf1 wfcl wfgp wf-heap wf-stack fresh-abs sp-fits =
  by (top-part cp s n tl dc st halt-s sp-fits code-at)
  where
    I = instr-list (l-bumpt r n)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    T = top-code n
    tl : Program
    tl = mov (reg (reg-for r)) (reg esi) ∷ add (reg esi) (imm (slots n)) ∷ rest
    code-at : CodeAt cp (pc s) (T ++ tl)
    code-at k = trans (trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft))
                      (cong (λ q → X.fetch (drop k q) zero) (++-assoc T (mov (reg (reg-for r)) (reg esi) ∷ add (reg esi) (imm (slots n)) ∷ []) rest))
    past : ∀ k → X.fetch cp ((pc s + length T) + k) ≡ X.fetch (drop k tl) zero
    past k = trans (cong (X.fetch cp) (+-assoc (pc s) (length T) k))
                   (trans (code-at (length T + k)) (cong (λ q → X.fetch q zero) (drop-skip T tl k)))
    sp = xreadReg (xregs s) esp
    EV : ∀ {lo} → C.FlatCorrespondence.Fresh hv n lo → HeapView
    EV rm = C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm
    Done : ℕ → Set
    Done lo = Σ (C.FlatCorrespondence.Fresh hv n lo) (λ rm → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s')
                × CompiledCorr (EV rm) prog (flat-exec-instr I prog fs) s')))
    by : PartRun cp s (length T) (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ sp) → Done sp ⊎ _
    by (inj₂ x) = inj₂ x
    by (inj₁ (c , s4 , ex , kr , pc4 , le)) = inj₁ (subst Done e (rm4 , c + 2 , alloc-post s4 r n , ex′ , cc′))
      where
        dc4 = C.FlatCorrespondence.keep-all dc kr
        e : xreadReg (xregs s4) esp ≡ sp
        e = C.FlatCorrespondence.KeepsRoles.kr-role kr role-sp
        rm4 : C.FlatCorrespondence.Fresh hv n (xreadReg (xregs s4) esp)
        rm4 = C.FlatCorrespondence.mkFresh (subst (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤_) (sym e) le)
        halt4 : xhalted s4 ≡ false
        halt4 = trans (C.FlatCorrespondence.KeepsRoles.kr-halt kr) halt-s
        f-mov : X.fetch cp (pc s4) ≡ just (mov (reg (reg-for r)) (reg esi))
        f-mov = trans (cong (X.fetch cp) (trans pc4 (sym (+-identityʳ _)))) (past 0)
        f-add : X.fetch cp (pc s4 + 1) ≡ just (add (reg esi) (imm (slots n)))
        f-add = trans (cong (λ p → X.fetch cp (p + 1)) pc4) (past 1)
        core = alloc-core cp fs s4 r n dc4 halt4 f-mov f-add (rr r gk) wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm4
                 (subst (_< X.W.modulus) (sym e) sp-fits)
        ex′ : X.exec (c + 2) cp s ≡ just (alloc-post s4 r n)
        ex′ = trans (ex 2) (Data.Product.Base.proj₁ core)
        pce : pc (alloc-post s4 r n) ≡ blk-off prog (suc (fpc fs))
        pce = trans (cong (λ p → p + 1 + 1) pc4)
                (trans (trans (+-assoc (pc s + length T) 1 1) (+-assoc (pc s) (length T) 2))
                  (trans (cong (pc s +_) (sym (length-++ T)))
                    (trans (cong (_+ length (compile-abstract I)) po) (sym (blk-off-suc prog (fpc fs) I ft)))))
        cc′ : CompiledCorr (EV rm4) prog (flat-exec-instr I prog fs) (alloc-post s4 r n)
        cc′ = subst (λ t → CompiledCorr (EV rm4) prog t (alloc-post s4 r n)) (sym (straight-pass I fs gk))
                (record { dataCorr = Data.Product.Base.proj₂ core ; pc-off = pce
                        ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (λ a v → m a ≡ just v)
                                                 (FlatState.flink fs) (C.FlatCorrespondence.frames-of (falloc fs))
                                                 (AllocState.marks (falloc fs)) (FlatState.fret fs))
                                         (sym (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) (ret-eq cc)
                        ; code-eq = code-eq cc })
