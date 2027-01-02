-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.ChildCall — plan 0.159 arm 2 B (R4c): ★ A CHILD'S CALL BLOCK RUN. The node
-- function's call path for child `k` (`TreeRecCode.preL`/`lastJ`): the words it needs past the call pushed
-- (`keeps hs`), the child's word loaded where it has not been (`ldK`, child 0), the child's fold called by `vcallt`
-- (`NodeRun.GAtS true`: the children's hypothesis), the pushed words popped into fresh names (`pops fs`). The child's
-- cells are freed, the caller's frames kept (`SK`), and the names hold: the child's answer at its name, the popped
-- words at theirs.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; map; reverse; foldr)
import Data.List.Base
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.ChildCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns; _⨾_; vld; vcallt; module Machine; module Step)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.FoldFun

module CC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ld-step; ldM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; module Cells)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur)
  module NRm = Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Gen)
  module FFm = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (if-map; module Gen)
  open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl; shift-frame; shift-≺)
  open FlatMachine {FS} using (enter-frame)

  -- (a change of the frames alone: every value's words, every cell, as they were)
  record SameAl (al al′ : AllocState {FS}) : Set where
    field
      sa-size : ∀ x → AllocState.block-size al′ x ≡ AllocState.block-size al x
      sa-next : AllocState.next-heap-ref al′ ≡ AllocState.next-heap-ref al
      sa-free : ∀ x → AllocState.freed al′ x ≡ AllocState.freed al x

  vv-same : ∀ {θ H H′ al al′} → (∀ l → H′ l ≡ H l) → SameAl al al′ → ∀ {A} {v : MV A} {ws} → VV (θ , H , al) v ws → VV (θ , H′ , al′) v ws
  vv-same hs sa = Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf {L = []}
                    (record { h-miss = λ hl _ → hs hl ; a-size = SameAl.sa-size sa ; a-next = SameAl.sa-next sa ; a-free = λ x _ → SameAl.sa-free sa x })
                    (λ _ _ _ → [])

  cells-same : ∀ {k al al′ is} → SameAl al al′ → Cells k al is → Cells k al′ is
  cells-same {k} {al} {al′} sa C = record
    { c-live = Data.List.Relation.Unary.All.map (λ {x} q → trans (SameAl.sa-size sa x) (proj₁ q) , trans (SameAl.sa-free sa x) (proj₂ q)) (Cells.c-live C)
    ; c-pos = Cells.c-pos C ; c-uniq = Cells.c-uniq C
    ; c-below = Data.List.Relation.Unary.All.map (λ q → subst (_ Data.Nat.<_) (sym (SameAl.sa-next sa)) q) (Cells.c-below C) }

  sa-enterN : ∀ n a M → (∀ x → M x ≡ AllocState.freed a x) → SameAl a (record (enterN n a) { freed = M })
  sa-enterN zero    a M eM = record { sa-size = λ _ → refl ; sa-next = refl ; sa-free = eM }
  sa-enterN (suc n) a M eM = record { sa-size = SameAl.sa-size R ; sa-next = SameAl.sa-next R ; sa-free = eM }
    where R = sa-enterN n a M eM

  sa-stk : ∀ {a₀ rs m} → Stk a₀ (AllocState.freed a₀) rs m → SameAl a₀ (Mem.alloc m)
  sa-stk {a₀} {rs} S = subst (SameAl a₀) (sym (Stk.al S)) (sa-enterN (length rs) a₀ (AllocState.freed a₀) (λ _ → refl))

  -- (nothing pushed yet)
  stk-0 : ∀ m → LocState.halted (Mem.loc m) ≡ false → Stk (Mem.alloc m) (AllocState.freed (Mem.alloc m)) [] m
  stk-0 m h = record { al = refl ; sf = tt ; hlt = h }

  gets-len : ∀ (e : Env) hs {ws} → gets e hs ≡ just ws → length ws ≡ length hs
  gets-len e [] refl = refl
  gets-len e (h ∷ hs) q = by (gets-inv e h hs q)
    where
      by : (Σ W λ w → Σ (List W) λ ws′ → (_ ≡ w ∷ ws′) × (e h ≡ just w) × (gets e hs ≡ just ws′)) → _
      by (w , ws′ , refl , _ , eg) = cong suc (gets-len e hs eg)

  reverseAcc-[] : ∀ (ws : List W) → Data.List.Base.reverseAcc [] ws ≡ reverse ws
  reverseAcc-[] ws = refl

  -- (a frame not below the caller's is not below a pushed one)
  up-not : ∀ c n f → (f ≺ c → ⊥) → f ≺ up c n → ⊥
  up-not c zero    f nf lt = nf lt
  up-not c (suc n) f nf lt = nf (≺-trans lt (up-≺ c 0 (suc n) (s≤s z≤n)))

  -- (L1) generic in the fold's answer word (`ansW`) and the mode (`own`: the child's cells freed, else nothing)
  module _ {G E} (fG : Flat G) (ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W) (own : Bool) (g : CanonicalName) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open FFm.Gen fG ansW own using (frees; CellsO)
    module NRG = NRm.Gen fG ansW own g

    -- the child's word loaded first (child 0), or loaded already (the last child, owned: before the node's free)
    ldIf : Bool → ℕ → ℕ → ℕ → VCode ℕ → VCode ℕ
    ldIf true  a xp o c = vld a xp o ⨾ c
    ldIf false a xp o c = c

    data LdPre (e : Env) (m : Mem) (a xp o : ℕ) (cw : W) : Bool → Set where
      by-ld  : ∀ ci → e xp ≡ just (cellPtr ci) → LocState.heapMem (Mem.loc m) (cellLoc ci o) ≡ just cw → LdPre e m a xp o cw true
      by-env : e a ≡ just cw → LdPre e m a xp o cw false

    envL : Bool → Env → ℕ → W → Env
    envL true  e a cw = set e a cw
    envL false e a cw = e

    callC : List ℕ → Bool → ℕ → ℕ → ℕ → ℕ → List ℕ → VCode ℕ → VCode ℕ
    callC hs pl a xp o c₁ fs rest = keepsC hs (ldIf pl a xp o (vcallt g (a ∷ []) (c₁ ∷ []) ⨾ popsC (reverse fs) rest))

    -- ★ child `j q`'s call block run
    record CallOut (frm : ℕ) bl (rest : VCode ℕ) st (e : Env) (m : Mem) (hs : List ℕ) (hws : List W) (fs : List ℕ) (pl : Bool)
                   (a xp o c₁ : ℕ) (cw : W) (θ : Id → ℕ) (eE : MV E) (j : Id) (q : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) : Set where
      field
        N   : ℕ
        m′  : Mem
        run : stepsS Pv N (vstate frm bl (callC hs pl a xp o c₁ fs rest) e m st)
              ≡ vstate frm bl rest (sets (set (envL pl e a cw) c₁ (ansW eE (mmu j (minr q)) n)) (reverse fs) (reverse hws)) m′ st
        fd  : Freed m m′ (frees θ (mmu j (minr q)))
        sk  : SK (cur m) m m′
        tr  : Tr N (vstate frm bl (callC hs pl a xp o c₁ fs rest) e m st)

    private
      record PreOut (frm : ℕ) bl (c₁ : ℕ) (k′ : VCode ℕ) st (e : Env) (m : Mem) (pl : Bool) (a xp o : ℕ) (cw : W) (a₀ : AllocState {FS}) (rs : List W) : Set where
        k : VCode ℕ
        k = vcallt g (a ∷ []) (c₁ ∷ []) ⨾ k′
        field
          N   : ℕ
          m′  : Mem
          run : stepsS Pv N (vstate frm bl (ldIf pl a xp o k) e m st) ≡ vstate frm bl k (envL pl e a cw) m′ st
          stk : Stk a₀ (AllocState.freed a₀) rs m′
          sm  : Same m m′
          sks : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
          tr  : Tr N (vstate frm bl (ldIf pl a xp o k) e m st)

      pre-run : ∀ frm bl c₁ k′ st (e : Env) m pl a xp o cw {a₀ rs} → LdPre e m a xp o cw pl → Stk a₀ (AllocState.freed a₀) rs m
              → PreOut frm bl c₁ k′ st e m pl a xp o cw a₀ rs
      pre-run frm bl c₁ k′ st e m true a xp o cw (by-ld ci ep hp) S = record
        { N = 1 ; m′ = ldM m (cellPtr ci) cw ; run = ld-step frm bl (vcallt g (a ∷ []) (c₁ ∷ []) ⨾ k′) st a xp o ci e m ep hp (Stk.hlt S)
        ; stk = record { al = Stk.al S ; sf = Stk.sf S ; hlt = Stk.hlt S }
        ; sm = record { s-heap = λ _ → refl ; s-log = refl } ; sks = λ _ _ → refl
        ; tr = tr-step (λ _ → tt) tr-0 }
      pre-run frm bl c₁ k′ st e m false a xp o cw (by-env _) S = record
        { N = 0 ; m′ = m ; run = refl ; stk = S ; sm = same-refl m ; sks = λ _ _ → refl ; tr = tr-0 }

      envL-a : ∀ pl (e : Env) m a xp o cw → LdPre e m a xp o cw pl → envL pl e a cw a ≡ just cw
      envL-a true  e m a xp o cw _ = Once.LinCore.VCode.Sim.Names.N.set-hit fmt ans bw {FS} ldConst e a cw
      envL-a false e m a xp o cw (by-env ea) = ea

      ldpre-heap : ∀ {pl e m m′ a xp o cw} → (∀ l → LocState.heapMem (Mem.loc m′) l ≡ LocState.heapMem (Mem.loc m) l) → LdPre e m a xp o cw pl → LdPre e m′ a xp o cw pl
      ldpre-heap hs (by-ld ci ep hp) = by-ld ci ep (trans (hs _) hp)
      ldpre-heap hs (by-env ea)      = by-env ea

    callRun : ∀ frm bl rest st (e : Env) m hs hws fs pl a xp o c₁ cw θ (eE : MV E) j q n
            → gets e hs ≡ just hws → length fs ≡ length hs → LdPre e m a xp o cw pl
            → NRG.GAtS true j q
            → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) (mmu {F = Kone ⊕f G} j (minr q)) (cw ∷ [])
            → CellsO m θ (mmu j (minr q))
            → LocState.halted (Mem.loc m) ≡ false
            → CallOut frm bl rest st e m hs hws fs pl a xp o c₁ cw θ eE j q n
    callRun frm bl rest st e m hs hws fs pl a xp o c₁ cw θ eE j q n eg lf lp ih vv C h =
      case ih frm bl C3 st eL m₂ a c₁ cw θ eE n (envL-a pl e m a xp o cw lp)
              (vv-same (λ l → Same.s-heap smp l) (sa-stk S₂) vv) (FFm.if-map own (cells-same (sa-stk S₂)) C) (Stk.hlt S₂) of λ where
        (N₃ , m₃ , RUN₃ , FD , T₃ , SK₃) →
          let S₃ = stk-mid (Freed.f-M FD) S₂ (Freed.f-al FD) SK₃ (Freed.f-hlt FD)
              PO = pops-run frm bl rest st (set eL c₁ aw) (reverse fs) (reverse hws) [] m₃ lr
                     (subst (λ ws → Stk a₀ (Freed.f-M FD) ws m₃) (sym (Data.List.Properties.++-identityʳ (reverse hws))) S₃)
              m₄ = PopsOut.m′ PO
          in record
            { N = length hs + (PreOut.N PR + (N₃ + Lf))
            ; m′ = m₄
            ; run = trans (steps-+ (length hs) (PreOut.N PR + (N₃ + Lf)) σ₀) (trans (cong (stepsS Pv (PreOut.N PR + (N₃ + Lf))) (KeepsOut.run KO))
                      (trans (steps-+ (PreOut.N PR) (N₃ + Lf) _) (trans (cong (stepsS Pv (N₃ + Lf)) (PreOut.run PR))
                        (trans (steps-+ N₃ Lf _) (trans (cong (stepsS Pv Lf) RUN₃) (PopsOut.run PO))))))
            ; fd = record
                { f-miss = λ hl nin → trans (Same.s-heap (PopsOut.sm PO) hl) (trans (Freed.f-miss FD hl nin) (Same.s-heap smp hl))
                ; f-hit  = λ hl mi → trans (Same.s-heap (PopsOut.sm PO) hl) (Freed.f-hit FD hl mi)
                ; f-M    = Freed.f-M FD
                ; f-al   = Stk.al (PopsOut.stk PO)
                ; f-M-miss = λ x nin → trans (Freed.f-M-miss FD x nin) (SameAl.sa-free (sa-stk S₂) x)
                ; f-hlt  = Stk.hlt (PopsOut.stk PO)
                ; f-log  = trans (Same.s-log (PopsOut.sm PO)) (trans (Freed.f-log FD) (Same.s-log smp)) }
            ; sk = λ f k nf → trans (PopsOut.sks PO f k)
                     (trans (SK₃ f k (λ lt → up-not c (length hws) f nf (subst (f ≺_) (cur₂) lt)))
                       (trans (PreOut.sks PR f k) (KeepsOut.skp KO f k nf)))
            ; tr = tr-+ {length hs} (KeepsOut.tr KO)
                     (subst (Tr (PreOut.N PR + (N₃ + Lf))) (sym (KeepsOut.run KO))
                       (tr-+ {PreOut.N PR} (PreOut.tr PR)
                         (subst (Tr (N₃ + Lf)) (sym (PreOut.run PR))
                           (tr-+ {N₃} T₃ (subst (Tr Lf) (sym RUN₃) (PopsOut.tr PO)))))) }
      where
        a₀ = Mem.alloc m
        c  = AllocState.current-frame a₀
        Lf = length (reverse fs)
        aw = ansW eE (mmu j (minr q)) n
        eL = envL pl e a cw
        C3 = popsC (reverse fs) rest
        C2 = vcallt g (a ∷ []) (c₁ ∷ []) ⨾ C3
        C1 = ldIf pl a xp o C2
        σ₀ = vstate frm bl (keepsC hs C1) e m st
        KO = keeps-run frm bl C1 st e hs [] hws m eg (stk-0 m h)
        lh : length hws ≡ length hs
        lh = gets-len e hs eg
        PR = pre-run frm bl c₁ C3 st e (KeepsOut.m′ KO) pl a xp o cw (ldpre-heap (Same.s-heap (KeepsOut.sm KO)) lp)
               (subst (λ ws → Stk a₀ (AllocState.freed a₀) ws (KeepsOut.m′ KO)) (reverseAcc-[] hws) (KeepsOut.stk KO))
        m₂ = PreOut.m′ PR
        S₂ = PreOut.stk PR
        smp : Same m m₂
        smp = same-trans (KeepsOut.sm KO) (PreOut.sm PR)
        cur₂ : AllocState.current-frame (Mem.alloc m₂) ≡ up c (length hws)
        cur₂ = trans (cong AllocState.current-frame (Stk.al S₂)) (trans (cur-enterN (length (reverse hws)) a₀) (cong (up c) (Data.List.Properties.length-reverse hws)))
        lr : length (reverse fs) ≡ length (reverse hws)
        lr = trans (Data.List.Properties.length-reverse fs) (trans lf (trans (sym lh) (sym (Data.List.Properties.length-reverse hws))))
