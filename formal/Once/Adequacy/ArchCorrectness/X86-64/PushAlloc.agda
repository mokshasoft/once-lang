------------------------------------------------------------------------
-- Plan 0.159, the other tree walks, D833 option a: A PUSH FUNCTION'S ALLOCATION ON x86-64. A bump under the stack
-- pointer (`l-bumpt`: `top-room n`, then alloc-heap's two instructions, `FlatSimulation.alloc-core`) and the limit's
-- read where the function is left (`l-fits`: `fits-code`), as `EventEngine`'s `bumpt-step` and `fits-step` ask them.
-- (Its own module: FlatSimulation is at the module cap.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Float.Dyadic using (binary64)

module Once.Adequacy.ArchCorrectness.X86-64.PushAlloc
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
open import Data.Nat.Properties using (+-identityʳ; +-assoc)
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Product.Base
open import Data.Maybe.Base using (just; nothing)
open import Data.List using (_∷_; []; _++_; drop; length)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (falloc; floc; fpc; fclosure)
open LocState using (halted; regs; heapMem; stackMem)
open AllocState using (next-heap-ref)
open import Once.CCC.Machine.Locations using (Slot)
open import Once.Memory.HeapAddress using (module HeapLocation; module HeapRef)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp)
import Once.CCC.Target.X86-64.Semantics as X
open X using (mkflags; _<ᵇ_) renaming (readReg to xreadReg)
open X.State using (memory; flags; pc) renaming (regs to xregs; halted to xhalted)
open import Once.CCC.Target.X86-64.Syntax using (Program; reg; imm; mem; cmp; mov; add; slots; rip+sym; call-sym; jbe-fwd; local-1)
open import Once.Target.X86-64.PhysReg using (r15; rsp)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Target.X86-64.AbstractToX86 using (compile-trace; fits-code; top-room; reg-for)
open import Once.Adequacy.ArchCorrectness.X86-64.StepLemmas using (exec-1; step-cmp-rm; step-jbe-taken; step-jbe-not; step-local-1; find-local-1-past-call)
import Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence as FC
module C = FC FS word-eq using (module FlatCorrespondence)
open C.FlatCorrespondence using (HeapView)
open import Once.Adequacy.ArchCorrectness.X86-64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (fetch-block-nth; blk-off; blk-off-suc)
open import Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation o FS word-eq fmt-eq
  using (CodeAt; PartRun; lim-read; room-a2; push-a3; push-a4; be-≤; pc-land; top-part; alloc-post; alloc-core; module CompiledCorrespondence)
open CompiledCorrespondence using (CompiledCorr)
open CompiledCorrespondence.CompiledCorr using (dataCorr; pc-off)

-- ★ (D833 option a) THE LIMIT'S READ WHERE A BUMPING FUNCTION IS LEFT (`fits-code`): `cmp %r15, rec ; jbe 1f ;
-- call once_exhausted ; 1:` — the frontier against the record's limit; only the flags change
fits-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true → xhalted s ≡ false
  → CodeAt cp (pc s) (fits-code ++ R)
  → PartRun cp s 4 (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv)
fits-part {hv} cp s R dc st halt-s code = go (X.Flags.cf (flags s1) ∨ X.Flags.zf (flags s1)) refl
  where
    L = C.FlatCorrespondence.HeapView.hlim hv
    m = rip+sym alloc-record-symbol 0
    f0 : X.fetch cp (pc s) ≡ just (cmp (reg r15) (mem m))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { flags = mkflags (xreadReg (xregs s) r15 ≡ᵇ L) (xreadReg (xregs s) r15 <ᵇ L) (xreadReg (xregs s) r15 X.W.<ˢ L)
                  ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just jbe-fwd
    f1 = code 1
    f2 : X.fetch cp (pc s1 + 1) ≡ just (call-sym host-exhausted-symbol)
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code 2)
    f3 : X.fetch cp (suc (pc s1 + 1)) ≡ just local-1
    f3 = trans (cong (X.fetch cp) (push-a3 (pc s))) (code 3)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-cmp-rm {cp} {s} {r15} {m} {L} f0 (lim-read s dc st)
    go : ∀ bb → (X.Flags.cf (flags s1) ∨ X.Flags.zf (flags s1)) ≡ bb → PartRun cp s 4 (C.FlatCorrespondence.HeapView.hfront hv ≤ L)
    go true be = inj₁ (3 , s3 , ex , kr , push-a4 (pc s) , le)
      where
        le : C.FlatCorrespondence.HeapView.hfront hv ≤ L
        le = subst (_≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (be-≤ (xreadReg (xregs s) r15) L be)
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


-- ★ (D833 option a) A BUMP UNDER THE STACK POINTER (`top-room n`, then `mov d, r15 ; add r15, n*8`): the check finds
-- the room (the frontier plus the cells below `%rsp`), the core bumps at the extended view; or `once_exhausted`
bumpt-step-x86 : ∀ {hv : HeapView} prog fs s r n → (cc : CompiledCorr hv prog fs s)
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
  → xreadReg (xregs s) rsp < X.W.modulus
  → Σ (C.FlatCorrespondence.Fresh hv n (xreadReg (xregs s) rsp)) (λ rm → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc)) rm)
                       prog (flat-exec-instr (instr-list (l-bumpt r n)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × X.fetch (compile-trace prog) (pc s') ≡ just (call-sym host-exhausted-symbol)))
bumpt-step-x86 {hv} prog fs s r n cc h ft gk rr wf1 wfcl wfgp wf-heap wf-stack fresh-abs sp-fits =
  by (top-part cp s n (mov (reg (reg-for r)) (reg r15) ∷ add (reg r15) (imm (slots n)) ∷ rest) dc halt-s code-at)
  where
    I = instr-list (l-bumpt r n)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (pc s) (top-room n ++ (mov (reg (reg-for r)) (reg r15) ∷ add (reg r15) (imm (slots n)) ∷ rest))
    code-at k = trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft)
    sp = xreadReg (xregs s) rsp
    EV : ∀ {lo} → C.FlatCorrespondence.Fresh hv n lo → HeapView
    EV rm = C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm
    Done : ℕ → Set
    Done lo = Σ (C.FlatCorrespondence.Fresh hv n lo) (λ rm → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s')
                × CompiledCorr (EV rm) prog (flat-exec-instr I prog fs) s')))
    by : PartRun cp s 5 (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ sp) → Done sp ⊎ _
    by (inj₂ x) = inj₂ x
    by (inj₁ (c , s4 , ex , kr , pc4 , le)) = inj₁ (subst Done e (rm4 , c + 2 , alloc-post s4 r n , ex′ , cc′))
      where
        dc4 = C.FlatCorrespondence.keep-all dc kr
        e : xreadReg (xregs s4) rsp ≡ sp
        e = C.FlatCorrespondence.KeepsRoles.kr-role kr role-sp
        rm4 : C.FlatCorrespondence.Fresh hv n (xreadReg (xregs s4) rsp)
        rm4 = C.FlatCorrespondence.mkFresh (subst (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤_) (sym e) le)
        halt4 : xhalted s4 ≡ false
        halt4 = trans (C.FlatCorrespondence.KeepsRoles.kr-halt kr) halt-s
        f-mov : X.fetch cp (pc s4) ≡ just (mov (reg (reg-for r)) (reg r15))
        f-mov = trans (cong (X.fetch cp) pc4) (code-at 5)
        f-add : X.fetch cp (pc s4 + 1) ≡ just (add (reg r15) (imm (slots n)))
        f-add = trans (cong (λ p → X.fetch cp (p + 1)) pc4) (trans (cong (X.fetch cp) (+-assoc (pc s) 5 1)) (code-at 6))
        core = alloc-core cp fs s4 r n dc4 halt4 f-mov f-add (rr r gk) wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm4
                 (subst (_< X.W.modulus) (sym e) sp-fits)
        ex′ : X.exec (c + 2) cp s ≡ just (alloc-post s4 r n)
        ex′ = trans (ex 2) (Data.Product.Base.proj₁ core)
        pce : pc (alloc-post s4 r n) ≡ blk-off prog (suc (fpc fs))
        pce = trans (cong (λ p → p + 1 + 1) pc4)
                (trans (trans (+-assoc (pc s + 5) 1 1) (+-assoc (pc s) 5 2))
                  (trans (cong (_+ 7) po) (sym (blk-off-suc prog (fpc fs) I ft))))
        cc′ : CompiledCorr (EV rm4) prog (flat-exec-instr I prog fs) (alloc-post s4 r n)
        cc′ = subst (λ t → CompiledCorr (EV rm4) prog t (alloc-post s4 r n)) (sym (straight-pass I fs gk))
                (record { dataCorr = Data.Product.Base.proj₂ core ; pc-off = pce
                        ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (λ a v → m a ≡ just v)
                                                 (FlatState.flink fs) (C.FlatCorrespondence.frames-of (falloc fs))
                                                 (AllocState.marks (falloc fs)) (FlatState.fret fs))
                                         (sym (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) (CompiledCorrespondence.CompiledCorr.ret-eq cc)
                        ; code-eq = CompiledCorrespondence.CompiledCorr.code-eq cc })
