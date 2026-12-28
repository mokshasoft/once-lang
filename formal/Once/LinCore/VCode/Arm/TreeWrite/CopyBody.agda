-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyBody — plan 0.159, the other tree walks, map B36: ★★ THE LENT COPY'S NODE RUN,
-- from its block, its fresh cell `m` allocated: its block (`NodeCopy.NC.Node.node-copy`: the copy's words, the waiting
-- children's words in the copy's fields and their holes pushed, the first child's hole and word), its first child's run
-- into the first hole, the pushed children's runs (`node-body`). Its writes are its fresh blocks' (the copy's cell
-- first, `CopySetup.Range`), so the walked tree is only read and the children's answers are kept; the copy's cell
-- then holds the words, the children's copies (`HoleFill.HF.H.upd`): the answer's node (`CopySetup.CMeaning.mc-node`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.CopyBody (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in; in-rng)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOut fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyHoles fmt ans bw using (module CH)
open import Once.LinCore.VCode.Arm.TreeWrite.HoleFill fmt ans bw using (off-inj; module HF)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.NodeCopy
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.TreeWrite.CopyChain

module CB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bump; bumpN; bumpN-+; next-bumpN; size-new; size-old)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; stepOf; module Loop)
  open Lowering U ncty using (cellOff; seqI; module TreeNames)

  module Run {C : CCode} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : CSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open CCode C
    open CSetup S
    open Loop S θ hp₀ al₀
    open CO.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀
    open BK using (headC; popT; Hole)
    open SM fG using (sz; szL; szs; szs-↭)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms; kids-len; sz-kids)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; KidsAt; ka∷; ka[]; ka-walk)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks; ka-eq)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (szs-pushK; pushK-all; pushK-nd; pushK-back)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; stkH; Pend)
    open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
    open TreeNames x using (t; acc; d; flds)
    open Wait frm bl st x acc t wC (stepOf C) src using (pushH; wrQ; ldC)
    module NN = Once.LinCore.VCode.Arm.TreeWrite.NodeCopy.NC.Node fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                  lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks popL 1 3

    private
      tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
      tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

      ka-at : ∀ {hp hp′ ci qs′ ks′} → (∀ k → hp′ (cellLoc ci k) ≡ hp (cellLoc ci k)) → KidsAt hp ci θ wC qs′ ks′ → KidsAt hp′ ci θ wC qs′ ks′
      ka-at q ka[]      = ka[]
      ka-at q (ka∷ h K) = ka∷ (trans (q _) h) (ka-at q K)

      ka-hd : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))
      ka-hd (ka∷ h K) = h

      ka-tl : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → KidsAt hp ci θ wC qs′ ks′
      ka-tl (ka∷ h K) = K

      not1 : ∀ {l l′ : HeapLocation} → ¬ l ≡ l′ → ¬ l ∈ (l′ ∷ [])
      not1 ne (here e) = ne e

      utl : ∀ {q : ℕ} {qs′} → Unique (q ∷ qs′) → Unique qs′
      utl (_ Data.List.Relation.Unary.AllPairs.∷ u) = u

      p∉ : ∀ {q} → q ∈ qs → ¬ p ≡ q
      p∉ qm e = go kU qm e
        where
          go : ∀ {q} → Unique (p ∷ qs) → q ∈ qs → ¬ p ≡ q
          go (px Data.List.Relation.Unary.AllPairs.∷ _) m e′ = Data.List.Relation.Unary.All.lookup px m e′

      -- (a block below another is not in a run of blocks above it)
      below : ∀ {b M′ k} → b < M′ → ¬ b ∈ rng M′ k
      below {b} {M′} {k} lt m = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt (proj₁ (rng-in M′ k m)))

      above : ∀ {b M′ k} → M′ + k ≤ b → ¬ b ∈ rng M′ k
      above {b} {M′} {k} le m = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (proj₂ (rng-in M′ k m)) le)

    module At′ {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS})
               (Mn : CMeaning φ ansOf Good alF) (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv))
               (M : ℕ → Bool) (N₀ NF : ℕ)
               (oldIn : AllocState.next-heap-ref al₀ ≤ N₀) (frz : ∀ b → N₀ ≤ b → M b ≡ false)
               (aF : ∀ b → N₀ ≤ b → b < NF → LiveB alF b wC) where
      open CMeaning Mn
      open Range csK φ
      open At φ ansOf Good alF Mn csK M N₀ NF

      -- ★★ A NODE'S RUN, from its block, its copy's cell the next block: its block's run `O`, its first child's `IH1`, its pushed
      -- children's `IH2`, each a module's parameter (the runs named, their results small)
      record BodyIn : Set where
        field
          f   : ℕ
          i   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          wp  : List W
          vvp : VV (θ , hp₀ , al₀) pv wp
          at  : At hp₀ (place θ i) 0 (ordW wp)
          ilt : θ i < AllocState.next-heap-ref al₀
          le  : szL fG pv ≤ f
          gd  : Good (mmu i (minr pv) , nv)
          a   : AllocState {FS}
          kp  : MV T × ℕ
          kq  : List (MV T × ℕ)
          φi  : φ i ≡ AllocState.next-heap-ref a
          kN  : wk (kidsN pv nv) ≡ kp ∷ kq
          A   : AOT φ (suc (AllocState.next-heap-ref a)) kp
          AL  : AOL φ (suc (AllocState.next-heap-ref a) + sz (proj₁ kp)) (pushK kq [])
          n0  : N₀ ≤ AllocState.next-heap-ref a
          nf  : AllocState.next-heap-ref a + sz (mmu i (minr pv)) ≤ NF
          e₀  : Env
          m   : Mem
          rs  : List W
          ex  : e₀ x ≡ just (cellPtr (place θ i))
          em  : e₀ acc ≡ just (cellPtr (place φ i))
          ag  : Agr m
          St  : Stk (bump wC a) M rs m
          rt  : RT f
          rl  : ∀ L → RL f L

      module Body (I : BodyIn) where
        open BodyIn I
        open NN using (NOut; module NOut)
        ResT : Set
        ResT = Out nodeB e₀ m a rs [] (sz (mmu i (minr pv))) (λ h → AnsV h (mmu i (minr pv) , nv))
        N : ℕ
        N = AllocState.next-heap-ref a
        a₁ = bump wC a
        c ci : Id
        c = place φ i
        ci = place θ i
        module NA = NodeAt vvp at nv c
        module HH = CH.H {FS} U ncty wordOf ldConst fr P {G} frm bl st x acc t wC (stepOf C) src c
        module HL′ = HF.H {FS} U ncty wordOf ldConst fr P {G} frm bl st x acc t t wC (stepOf C) ldC c
        ok = mc-ok vvp at nv c
        cw = NA.CO.cwrs ok
        n0c : N₀ ≤ φ i
        n0c = subst (N₀ ≤_) (sym φi) n0
        θlt : θ i < N₀
        θlt = Data.Nat.Properties.<-≤-trans ilt oldIn
        nc : ¬ φ i ≡ θ i
        nc e = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans θlt (subst (N₀ ≤_) e n0c))
        bsC : AllocState.block-size a₁ (φ i) ≡ wC
        bsC = size-new wC 1 a (φ i) (Data.Nat.Properties.≤-reflexive (sym φi))
                (subst (_< N + 1) (sym φi) (Data.Nat.Properties.m<m+n N (Data.Nat.Properties.0<1+n {0})))
        live : M (φ i) ≡ false
        live = frz (φ i) n0c
        KAll = NA.ND.kids-at p qs kE (kids-len pv nv)
        WK = wk-↭ pv nv
        KA : KidsAt hp₀ ci θ wC (map src (p ∷ qs)) (kp ∷ kq)
        KA = subst (KidsAt hp₀ ci θ wC (map src (p ∷ qs))) kN (ka-walk (map src (p ∷ qs)) (proj₁ KAll) (Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ perm))
        TVs : All (TV θ hp₀ al₀) (kp ∷ kq)
        TVs = subst (All (TV θ hp₀ al₀)) kN (Data.List.Relation.Binary.Permutation.Propositional.Properties.All-resp-↭ (↭-sym WK) (proj₂ KAll))
        GL : All Good (kp ∷ kq)
        GL = subst (All Good) kN (Data.List.Relation.Binary.Permutation.Propositional.Properties.All-resp-↭ (↭-sym WK) (mc-kids i pv nv gd))
        agI : ∀ k → hpOf m (cellLoc ci k) ≡ hp₀ (cellLoc ci k)
        agI k = ag _ θlt
        KAm : KidsAt (hpOf m) ci θ wC (map src (p ∷ qs)) (kp ∷ kq)
        KAm = ka-at agI KA
        L = pushH c qs kq []
        n0<N : ∀ {b} → b < N₀ → ¬ b ≡ N
        n0<N lt e = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt (subst (N₀ ≤_) (sym e) n0))
        lenQ : length qs ≡ length kq
        lenQ = Data.Nat.Properties.suc-injective (trans (cong length kE) (trans (kids-len pv nv) (trans (sym (Data.List.Relation.Binary.Permutation.Propositional.Properties.↭-length WK)) (cong length kN))))
        UQ : Unique qs
        UQ = utl kU
        FST : map proj₁ L ≡ pushK kq []
        FST = HL′.fst-pushH qs kq [] lenQ
        SZ : szL fG pv ≡ sz (proj₁ kp) + szs kq
        SZ = trans (sz-kids pv nv) (trans (szs-↭ (↭-sym WK)) (cong szs kN))
        SZL : szs (map proj₁ L) ≡ szs kq
        SZL = trans (cong szs FST) (trans (szs-pushK kq []) (Data.Nat.Properties.+-identityʳ (szs kq)))
        holeP : Hole a₁ M c (cellOff wC p)
        holeP = record { lt = subst (cellOff wC p <_) (sym bsC) (kB (here refl)) ; fz = live
                       ; old = subst (_< suc N) (sym φi) (Data.Nat.Properties.n<1+n N) }
        ALL : N + suc (szL fG pv) ≡ suc N + szL fG pv
        ALL = Data.Nat.Properties.+-suc N (szL fG pv)
        nf1 : suc N + sz (proj₁ kp) ≤ NF
        nf1 = Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (suc N) (subst (sz (proj₁ kp) ≤_) (sym SZ) (Data.Nat.Properties.m≤m+n _ _)))
                (subst (_≤ NF) ALL nf)
        a₂ = bumpN wC (sz (proj₁ kp)) a₁
        N₂ : AllocState.next-heap-ref a₂ ≡ suc N + sz (proj₁ kp)
        N₂ = next-bumpN wC (sz (proj₁ kp)) a₁
        HL : ∀ {l} → l ∈ map proj₂ L → Σ ℕ λ q → q ∈ qs × (l ≡ cellLoc c (cellOff wC q))
        HL lm = by (HL′.holes-pushH qs kq [] lm)
          where
            by : _ → Σ ℕ λ q → q ∈ qs × (_ ≡ cellLoc c (cellOff wC q))
            by (inj₁ r) = r
            by (inj₂ ())
        notP : ∀ {l} → l ∈ map proj₂ L → ¬ l ≡ cellLoc c (cellOff wC p)
        notP lm e = let (q , qm , e′) = HL lm in p∉ qm (off-inj {U} {ncty} wC p q (cong HeapLocation.heap-offset (trans (sym e) e′)))
        N∉1 : ¬ N ∈ rng (suc N) (sz (proj₁ kp))
        N∉1 = below (Data.Nat.Properties.n<1+n N)
        N∉2 : ∀ {k} → ¬ N ∈ rng (AllocState.next-heap-ref a₂) k
        N∉2 = below (subst (N <_) (sym N₂) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n N) (Data.Nat.Properties.m≤m+n (suc N) _)))
        refc : ∀ k → ref-of {FS} (cellLoc c k) ≡ N
        refc k = φi
        c∉1 : ¬ φ i ∈ rng (suc N) (sz (proj₁ kp))
        c∉1 rm = N∉1 (subst (_∈ rng (suc N) (sz (proj₁ kp))) φi rm)
        c∉2 : ∀ {k′} → ¬ φ i ∈ rng (AllocState.next-heap-ref a₂) k′
        c∉2 {k′} rm = N∉2 (subst (_∈ rng (AllocState.next-heap-ref a₂) k′) φi rm)
        lt₂ : ∀ {q} → q ∈ qs → cellOff wC q < AllocState.block-size a₂ (φ i)
        lt₂ qm = subst (cellOff wC _ <_) (sym (trans (size-old wC (sz (proj₁ kp)) a₁ (φ i) (subst (_< suc N) (sym φi) (Data.Nat.Properties.n<1+n N))) bsC)) (kB (there qm))
        UL : Unique (map proj₂ L)
        UL = HL′.uniq-pushH qs kq [] UQ [] Data.List.Relation.Unary.AllPairs.[]
        AL₂ : AOL φ (AllocState.next-heap-ref a₂) (map proj₁ L)
        AL₂ = subst₂ (AOL φ) (sym N₂) (sym FST) AL
        allL : ∀ {Q : MV T × ℕ → Set} → All Q kq → All (λ pd → Q (proj₁ pd)) L
        allL {Q} aq = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All Q) (sym FST) (pushK-all kq [] aq []))
        EQ2 : AllocState.next-heap-ref a₂ + szs (map proj₁ L) ≡ N + suc (szL fG pv)
        EQ2 = trans (cong₂′ N₂ SZL) (trans (Data.Nat.Properties.+-assoc (suc N) (sz (proj₁ kp)) (szs kq)) (trans (cong (suc N +_) (sym SZ)) (sym ALL)))
          where
            cong₂′ : ∀ {a′ b′ c′ d′ : ℕ} → a′ ≡ b′ → c′ ≡ d′ → a′ + c′ ≡ b′ + d′
            cong₂′ refl refl = refl
        Nin : N ∈ rng N (suc (szL fG pv))
        Nin = here refl
        sub1 : ∀ {b} → b ∈ rng (suc N) (sz (proj₁ kp)) → b ∈ rng N (suc (szL fG pv))
        sub1 bm = let (lo , hi) = rng-in (suc N) (sz (proj₁ kp)) bm
                  in in-rng N (suc (szL fG pv)) (Data.Nat.Properties.<⇒≤ lo) (Data.Nat.Properties.<-≤-trans hi (subst (suc N + sz (proj₁ kp) ≤_) (sym ALL)
                       (Data.Nat.Properties.+-monoʳ-≤ (suc N) (subst (sz (proj₁ kp) ≤_) (sym SZ) (Data.Nat.Properties.m≤m+n _ _)))))
        sub2 : ∀ {b} → b ∈ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L)) → b ∈ rng N (suc (szL fG pv))
        sub2 {b} bm = let (lo , hi) = rng-in _ _ bm
                  in in-rng N (suc (szL fG pv)) (Data.Nat.Properties.≤-trans (subst (N ≤_) (sym N₂) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n N) (Data.Nat.Properties.m≤m+n (suc N) _))) lo)
                       (subst (b <_) EQ2 hi)
        Lb : List ℕ
        Lb = map (ref-of {FS}) (map proj₂ L) ++ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L))
        OT : Set
        OT = NOut nodeB e₀ m popC headC (proj₁ kp) θ c a₁ M (stkH L ++ rs) (wrQ c θ qs kq (NA.CO.wrC (hpOf m) cw))
        module M1 (O : OT) where
          m₁ = NOut.m′ O
          wmiss : ∀ hl → ¬ ref-of {FS} hl ≡ N → hpOf m₁ hl ≡ hpOf m hl
          wmiss hl ne = trans (NOut.heap O hl)
                          (trans (HH.wrQ-missR θ qs kq _ hl (λ e → ne (trans e φi)))
                                 (NA.CO.wrC-miss (hpOf m) cw hl (λ {j} e → ne (trans (cong (ref-of {FS}) (sym e)) φi))))
          ag₁ : Agr m₁
          ag₁ hl lt = trans (wmiss hl (n0<N lt)) (ag hl lt)
          KA₁ : KidsAt (hpOf m₁) c θ wC qs kq
          KA₁ = ka-eq (NOut.heap O) (HH.ka-wrQ θ qs kq _ UQ lenQ)
          HC₁ : All (HF.HCw {FS} U ncty wordOf ldConst fr P {G} (λ kv → treeW θ (proj₁ kv)) (hpOf m₁)) L
          HC₁ = HL′.hc-pushH θ qs kq [] KA₁ []
          IH1T : Set
          IH1T = Out (if isNil (proj₁ kp) then popC else headC) (NOut.e′ O) m₁ a₁ (stkH L ++ rs) (cellLoc c (cellOff wC p) ∷ []) (sz (proj₁ kp))
                    (λ h → (h (cellLoc c (cellOff wC p)) ≡ just (treeW φ (proj₁ kp))) × AnsV h kp)
          module M2 (IH1 : IH1T) where
            m₂ = Out.m′ IH1
            off₁ : ∀ hl → ¬ hl ∈ (cellLoc c (cellOff wC p) ∷ []) → ¬ ref-of {FS} hl ∈ rng (suc N) (sz (proj₁ kp)) → hpOf m₂ hl ≡ hpOf m₁ hl
            off₁ = Out.off IH1
            got₁ : (hpOf m₂ (cellLoc c (cellOff wC p)) ≡ just (treeW φ (proj₁ kp))) × AnsV (hpOf m₂) kp
            got₁ = Out.got IH1
            ag₂ : Agr m₂
            ag₂ hl lt = trans (off₁ hl (not1 (λ e → n0<N lt (trans (cong (ref-of {FS}) e) φi)))
                                           (below (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans n0 (Data.Nat.Properties.n≤1+n N)))))
                              (ag₁ hl lt)
            HIt : All (HoleIt a₂ m₂) L
            HIt = Data.List.Relation.Unary.All.tabulate (λ {pd} pm → mk pd pm (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₂ pm))
              where
                mk : ∀ pd → pd ∈ L → proj₂ pd ∈ map proj₂ L → HoleIt a₂ m₂ pd
                mk pd pm lm = let (q , qm , e) = HL lm in record
                  { hi = c ; hk = cellOff wC q ; he = e
                  ; hl = record { lt = lt₂ qm ; fz = live ; old = subst (_< AllocState.next-heap-ref a₂) (sym φi) (subst (N <_) (sym N₂) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n N) (Data.Nat.Properties.m≤m+n (suc N) _))) }
                  ; lo = n0c
                  ; hc = trans (off₁ (proj₂ pd) (not1 (notP lm)) (λ rm → N∉1 (subst (_∈ rng (suc N) (sz (proj₁ kp))) (trans (cong (ref-of {FS}) e) φi) rm)))
                               (Data.List.Relation.Unary.All.lookup HC₁ pm) }
            IH2T : Set
            IH2T = Out popT (Out.e′ IH1) m₂ a₂ rs (map proj₂ L) (szs (map proj₁ L))
                      (λ h → All (λ pd → (h (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) L × All (λ pd → AnsV h (proj₁ pd)) L)
            module M3 (IH2 : IH2T) where
              m₃ = Out.m′ IH2
              h₃ : Heap
              h₃ = hpOf m₃
              off₂ : ∀ hl → ¬ hl ∈ map proj₂ L → ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L)) → h₃ hl ≡ hpOf m₂ hl
              off₂ = Out.off IH2
              got₂ : All (λ pd → (h₃ (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) L × All (λ pd → AnsV h₃ (proj₁ pd)) L
              got₂ = Out.got IH2
              STK : Stk (bumpN wC (sz (mmu i (minr pv))) a) M rs m₃
              STK = subst (λ z → Stk z M rs m₃)
                      (trans (bumpN-+ wC (sz (proj₁ kp)) (szs (map proj₁ L)) a₁) (cong (λ z → bumpN wC z a₁) (trans (cong (sz (proj₁ kp) +_) SZL) (sym SZ))))
                      (Out.stk IH2)
              module CH′ = Once.LinCore.VCode.Arm.TreeWrite.CopyChain.Chain {FS} {W} {hpOf m} {hpOf m₁} {hpOf m₂} {h₃} N (cellLoc c (cellOff wC p)) (map proj₂ L)
                             (rng (suc N) (sz (proj₁ kp))) (rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L))) wmiss off₁ off₂ φi
                             (λ lm → let (q , qm , e) = HL lm in trans (cong (ref-of {FS}) e) φi) N∉1 N∉2
              OFF : ∀ hl → ¬ hl ∈ [] → ¬ ref-of {FS} hl ∈ rng N (suc (szL fG pv)) → h₃ hl ≡ hpOf m hl
              OFF hl _ nr = CH′.off-all (rng N (suc (szL fG pv))) Nin sub1 sub2 hl nr
              WORDS : ∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q) → h₃ (cellLoc c k) ≡ NA.CO.wrC (hpOf m) cw (cellLoc c k)
              WORDS k nk = trans (CH′.keep-cell (cellLoc c k) φi (λ e → nk (here refl) (cong HeapLocation.heap-offset e))
                                    (λ lm → let (q , qm , e) = HL lm in nk (there qm) (cong HeapLocation.heap-offset e)))
                             (trans (NOut.heap O _) (HH.wrQ-missL θ qs kq _ _ (λ qm e → nk (there qm) (sym (cong HeapLocation.heap-offset e)))))
              HP : h₃ (cellLoc c (cellOff wC p)) ≡ just (treeW φ (proj₁ kp))
              HP = trans (CH′.keep-p (λ lm → notP lm refl)) (proj₁ got₁)
              KEEP : ∀ {q} → q ∈ qs → ¬ cellLoc c (cellOff wC q) ∈ map proj₂ L → h₃ (cellLoc c (cellOff wC q)) ≡ hpOf m₁ (cellLoc c (cellOff wC q))
              KEEP {q} qm nm = CH′.keep-cell _ φi (λ e → p∉ qm (sym (off-inj {U} {ncty} wC q p (cong HeapLocation.heap-offset e)))) nm
              KIDS : KidsAt h₃ c φ wC (p ∷ qs) (kp ∷ kq)
              KIDS = ka∷ HP (HF.kw-at {FS} U ncty wordOf ldConst fr P {G} φ (proj₁ (HL′.upd θ (λ kv → treeW φ (proj₁ kv)) (λ _ _ _ → refl) qs kq [] UQ [] KA₁ KEEP (proj₁ (got₂)))))
              a1 : AnsV h₃ kp
              a1 = ans-frame A (Data.List.Relation.Unary.All.head GL) Lb dj
                     (λ hl nm → off₂ hl (λ lm → nm (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (Data.List.Membership.Propositional.Properties.∈-map⁺ (ref-of {FS}) lm)))
                                              (λ rm → nm (Data.List.Membership.Propositional.Properties.∈-++⁺ʳ _ rm)))
                     (proj₂ (got₁))
                where
                  dj : ∀ {b} → b ∈ rng (suc N) (sz (proj₁ kp)) → ¬ b ∈ Lb
                  dj {b} bm lm = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (map (ref-of {FS}) (map proj₂ L)) lm)
                    where
                      by : _ → Data.Empty.⊥
                      by (inj₁ hm) = let (l , l∈ , e) = Data.List.Membership.Propositional.Properties.∈-map⁻ (ref-of {FS}) hm
                                         (q , qm , e′) = HL l∈
                                     in N∉1 (subst (_∈ rng (suc N) (sz (proj₁ kp))) (trans e (trans (cong (ref-of {FS}) e′) φi)) bm)
                      by (inj₂ rm) = above (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym N₂)) (proj₁ (rng-in _ _ rm))) bm
              aq : All (AnsV h₃) kq
              aq = proj₁ (pushK-back (λ j nv′ g → mc-nil j nv′ h₃ g) kq [] (Data.List.Relation.Unary.All.tail GL)
                            (subst (All (AnsV h₃)) FST (Data.List.Relation.Unary.All.Properties.map⁺ (proj₂ (got₂)))))
              ANS : AnsV h₃ (mmu i (minr pv) , nv)
              ANS = mc-node vvp at nv h₃ (hpOf m) gd WORDS (subst (KidsAt h₃ c φ wC (p ∷ qs)) (sym kN) KIDS)
                      (Data.List.Relation.Binary.Permutation.Propositional.Properties.All-resp-↭ WK (subst (All (AnsV h₃)) (sym kN) (a1 ∷ aq)))
                      (aF (φ i) n0c (subst (_< NF) (sym φi) (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.m<m+n N (Data.Nat.Properties.0<1+n {szL fG pv})) nf)))
              σ₀ σ₁ σ₂ σ₃ : VState
              σ₀ = vstate frm bl nodeB e₀ m st
              σ₁ = vstate frm bl (if isNil (proj₁ kp) then popC else headC) (NOut.e′ O) m₁ st
              σ₂ = vstate frm bl popT (Out.e′ IH1) m₂ st
              σ₃ = vstate frm bl popT (Out.e′ IH2) m₃ st
              RUN : stepsS P (NOut.N O + (Out.N IH1 + Out.N IH2)) σ₀ ≡ σ₃
              RUN = steps-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (NOut.run O) (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
              TR : Tr (NOut.N O + (Out.N IH1 + Out.N IH2)) σ₀
              TR = tr-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ (NOut.run O) (NOut.tr O) (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))
              res : ResT
              res = record
                { N = NOut.N O + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = m₃ ; run = RUN
                ; off = OFF ; got = ANS ; stk = STK
                ; log = trans (Out.log IH2) (trans (Out.log IH1) (NOut.log O)) ; tr = TR }
            res : ResT
            res = M3.res (rl L a₂ rs (subst (_≤ f) (sym SZL) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs kq) (sz (proj₁ kp))) (subst (_≤ f) SZ le)))
                    (allL (Data.List.Relation.Unary.All.tail TVs)) (allL (Data.List.Relation.Unary.All.tail GL))
                    (Data.List.Relation.Unary.All.Properties.map⁻ (subst (All _) (sym FST) (pushK-nd kq [] [])))
                    AL₂ (subst (N₀ ≤_) (sym N₂) (Data.Nat.Properties.≤-trans n0 (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n N) (Data.Nat.Properties.m≤m+n (suc N) _))))
                    (subst (_≤ NF) (sym EQ2) nf) UL (Out.e′ IH1) m₂ HIt ag₂ (Out.stk IH1))
          res : ResT
          res = M2.res (rt kp (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n _ _) (subst (_≤ f) SZ le)) (Data.List.Relation.Unary.All.head TVs)
                  (Data.List.Relation.Unary.All.head GL) a₁ A (Data.Nat.Properties.≤-trans n0 (Data.Nat.Properties.n≤1+n N)) nf1
                  (NOut.e′ O) m₁ (stkH L ++ rs) c (cellOff wC p) holeP n0c (NOut.hE O) (NOut.xE O) ag₁ (NOut.stk O))
        res : ResT
        res = M1.res (NN.node-copy ci NA.ND.H (syms pv nv) NA.ND.sym-ok c ws ok cc cpE flc wb popC headC bp b1 e₀ m θ {a₁} {M} rs kq (proj₁ kp)
              ex em nc (λ ow → trans (agI _) (NA.ND.hO ow)) live
              (λ mem → subst (cellOff wC _ <_) (sym bsC) (wB mem)) (λ qm → subst (cellOff wC _ <_) (sym bsC) (kB (there qm)))
              (subst (cellOff wC p <_) (sym bsC) (kB (here refl))) (ka-tl KAm) (ka-hd KAm) St)

      node-body : ∀ f i (pv : MV (LF∙ G T)) nv {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
                → θ i < AllocState.next-heap-ref al₀ → szL fG pv ≤ f → Good (mmu i (minr pv) , nv) → ∀ (a : AllocState {FS})
                → AOT φ (AllocState.next-heap-ref a) (mmu i (minr pv) , nv) → N₀ ≤ AllocState.next-heap-ref a
                → AllocState.next-heap-ref a + sz (mmu i (minr pv)) ≤ NF
                → ∀ (e₀ : Env) m rs → e₀ x ≡ just (cellPtr (place θ i)) → e₀ acc ≡ just (cellPtr (place φ i)) → Agr m → Stk (bump wC a) M rs m
                → RT f → (∀ L → RL f L)
                → Out nodeB e₀ m a rs [] (sz (mmu i (minr pv))) (λ h → AnsV h (mmu i (minr pv) , nv))

      node-body f i pv nv {wp} vvp at ilt le gd a (ao-node {kp = kp} {kq} φi kN A AL) n0 nf e₀ m rs ex em ag St rt rl =
        Body.res (record { f = f ; i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; ilt = ilt ; le = le ; gd = gd ; a = a ; kp = kp ; kq = kq
                         ; φi = φi ; kN = kN ; A = A ; AL = AL ; n0 = n0 ; nf = nf ; e₀ = e₀ ; m = m ; rs = rs ; ex = ex ; em = em ; ag = ag ; St = St
                         ; rt = rt ; rl = rl })
