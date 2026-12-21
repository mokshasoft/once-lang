-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Push — plan 0.159 arm 2 B (R4c): ★ WORDS PUSHED ACROSS A CALL. The node function
-- keeps the words it needs past a child's call on the stack (`TreeRecCode.keeps`: a `vkeep` each, a frame of one
-- word entered), and pops them back after it (`pops`: a `vpop` each, the frame left). `Stk a₀ M rs m`: the words
-- `rs` (the top first) pushed above an allocator `a₀`, each at slot 0 of its frame, the allocator `a₀`'s but for its
-- freed marks `M`. Pushes (`keeps-run`) and pops (`pops-run`) keep it; so does a call that writes no frame but those
-- deeper than the top (`NodeRun.SK`: `stk-mid`), which a child's call is.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length; foldr; reverseAcc)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.Recursion.Push (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns; _⨾_; vkeep; vpop; module Machine; module Step)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

module PP {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; pushM; popM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS; VState)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (step-run)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-step; steps-+)
  open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl; shift-frame; shift-≺; _≟F_)
  open FlatMachine {FS} using (enter-frame; leave-frame; pop-mem)
  open MemOps {FS} using (writeStackMem; writeStackMem-aux)

  W : Set
  W = StoredValue FS

  -- the frame `n` pushes above `c`
  up : Frame → ℕ → Frame
  up c zero    = c
  up c (suc n) = shift-frame (up c n) 1

  up-≺ : ∀ c j n → j < n → up c n ≺ up c j
  up-≺ c j (suc n) lt = sub (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
    where
      sub : (j < n) ⊎ (j ≡ n) → up c (suc n) ≺ up c j
      sub (inj₁ jn)   = ≺-trans (shift-≺ (up c n) 1 (s≤s z≤n)) (up-≺ c j n jn)
      sub (inj₂ refl) = shift-≺ (up c n) 1 (s≤s z≤n)

  -- the allocator after `n` pushes
  enterN : ℕ → AllocState {FS} → AllocState {FS}
  enterN zero    a = a
  enterN (suc n) a = enter-frame 1 (enterN n a)

  cur-enterN : ∀ n a → AllocState.current-frame (enterN n a) ≡ up (AllocState.current-frame a) n
  cur-enterN zero    a = refl
  cur-enterN (suc n) a = cong (λ f → shift-frame f 1) (cur-enterN n a)

  -- ★ the words `rs` (the top first), each at slot 0 of its frame above `c`
  StkF : Frame → List W → (Frame → ℕ → Maybe W) → Set
  StkF c []       sm = ⊤
  StkF c (w ∷ rs) sm = (sm (up c (suc (length rs))) 0 ≡ just w) × StkF c rs sm

  record Stk (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (m : Mem) : Set where
    field
      al  : Mem.alloc m ≡ record (enterN (length rs) a₀) { freed = M }
      sf  : StkF (AllocState.current-frame a₀) rs (LocState.stackMem (Mem.loc m))
      hlt : LocState.halted (Mem.loc m) ≡ false

  -- (a frame's slots, as another's are written)
  write-miss : ∀ (sm : Frame → ℕ → Maybe W) f k v f′ k′ → (f ≡ f′ → ⊥) → writeStackMem sm f k v f′ k′ ≡ sm f′ k′
  write-miss sm f k v f′ k′ ne = by (f ≟F f′)
    where
      by : ∀ d → writeStackMem-aux d (Data.Nat._≟_ k k′) (sm f′ k′) v ≡ sm f′ k′
      by (no _)   = refl
      by (yes eq) = ⊥-elim (ne eq)

  write-hit : ∀ (sm : Frame → ℕ → Maybe W) f v → writeStackMem sm f 0 v f 0 ≡ just v
  write-hit sm f v = by (f ≟F f)
    where
      by : ∀ d → writeStackMem-aux d (Data.Nat._≟_ 0 0) (sm f 0) v ≡ just v
      by (yes _) = refl
      by (no ne) = ⊥-elim (ne refl)

  private
    ne-≺ : ∀ {f f′} → f ≺ f′ → f ≡ f′ → ⊥
    ne-≺ lt refl = ≺-irrefl lt

    stkF-write : ∀ c rs (sm : Frame → ℕ → Maybe W) f v → (∀ j → j < length rs → f ≺ up c (suc j)) → StkF c rs sm
               → StkF c rs (writeStackMem sm f 0 v)
    stkF-write c []       sm f v lt _         = tt
    stkF-write c (w ∷ rs) sm f v lt (h , s) =
      trans (write-miss sm f 0 v _ 0 (ne-≺ (lt (length rs) (Data.Nat.Properties.n<1+n _)))) h
      , stkF-write c rs sm f v (λ j jl → lt j (Data.Nat.Properties.m<n⇒m<1+n jl)) s

  -- ★ a push
  stk-push : ∀ {a₀ M rs m} w → Stk a₀ M rs m → Stk a₀ M (w ∷ rs) (pushM w m)
  stk-push {a₀} {M} {rs} {m} w S = record
    { al  = cong (enter-frame 1) (Stk.al S)
    ; sf  = subst (λ f → writeStackMem sm F 0 w f 0 ≡ just w) fr-eq (write-hit sm F w)
            , stkF-write c rs sm (shift-frame (AllocState.current-frame (Mem.alloc m)) 1) w
                (λ j jl → subst (λ f → f ≺ up c (suc j)) (sym fr-eq) (up-≺ c (suc j) (suc (length rs)) (s≤s jl))) (Stk.sf S)
    ; hlt = Stk.hlt S }
    where
      c = AllocState.current-frame a₀
      sm = LocState.stackMem (Mem.loc m)
      F = shift-frame (AllocState.current-frame (Mem.alloc m)) 1
      fr-eq : shift-frame (AllocState.current-frame (Mem.alloc m)) 1 ≡ up c (suc (length rs))
      fr-eq = cong (λ f → shift-frame f 1) (trans (cong AllocState.current-frame (Stk.al S)) (cur-enterN (length rs) a₀))

  -- ★ a pop: the top word, the frame left
  pop-eq : ∀ {a₀ M w rs} (m : Mem) → Stk a₀ M (w ∷ rs) m
         → popM m ≡ mem (pop-mem Output (just w) (Mem.loc m)) (record (enterN (length rs) a₀) { freed = M })
  pop-eq {a₀} {M} {w} {rs} m S =
    trans (cong (λ a → popM (mem (Mem.loc m) a)) (Stk.al S))
          (cong (λ v → mem (pop-mem Output v (Mem.loc m)) (record (enterN (length rs) a₀) { freed = M }))
                (trans (cong (λ f → LocState.stackMem (Mem.loc m) f 0) (cong (λ f → shift-frame f 1) (cur-enterN (length rs) a₀))) (proj₁ (Stk.sf S))))

  stk-pop : ∀ {a₀ M w rs} (m : Mem) → (S : Stk a₀ M (w ∷ rs) m) → Stk a₀ M rs (popM m)
  stk-pop {a₀} {M} {w} {rs} m S = subst (Stk a₀ M rs) (sym (pop-eq m S)) (record { al = refl ; sf = proj₂ (Stk.sf S) ; hlt = Stk.hlt S })

  out-pop : ∀ {a₀ M w rs} (m : Mem) → Stk a₀ M (w ∷ rs) m → outOf (popM m) ≡ w
  out-pop m S = trans (cong outOf (pop-eq m S)) (writeReg-same (LocState.regs (Mem.loc m)) Output _)

  -- ★ a call between: no frame but those deeper than the top written, only the freed marks changed
  stk-mid : ∀ {a₀ M rs m m′} M′ → Stk a₀ M rs m → Mem.alloc m′ ≡ record (Mem.alloc m) { freed = M′ }
          → (∀ f k → (f ≺ AllocState.current-frame (Mem.alloc m) → ⊥) → LocState.stackMem (Mem.loc m′) f k ≡ LocState.stackMem (Mem.loc m) f k)
          → LocState.halted (Mem.loc m′) ≡ false → Stk a₀ M′ rs m′
  stk-mid {a₀} {M} {rs} {m} {m′} M′ S ea sk h = record
    { al  = trans ea (cong (λ a → record a { freed = M′ }) (Stk.al S))
    ; sf  = keep rs Data.Nat.Properties.≤-refl (Stk.sf S)
    ; hlt = h }
    where
      c = AllocState.current-frame a₀
      top : AllocState.current-frame (Mem.alloc m) ≡ up c (length rs)
      top = trans (cong AllocState.current-frame (Stk.al S)) (cur-enterN (length rs) a₀)
      nb : ∀ j → j < length rs → up c (suc j) ≺ AllocState.current-frame (Mem.alloc m) → ⊥
      nb j jl lt = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n jl)
        where
          lt′ : up c (suc j) ≺ up c (length rs)
          lt′ = subst (up c (suc j) ≺_) top lt
          by : (suc j < length rs) ⊎ (suc j ≡ length rs) → ⊥
          by (inj₁ l) = ≺-irrefl (≺-trans lt′ (up-≺ c (suc j) (length rs) l))
          by (inj₂ e) = ≺-irrefl (subst (λ n → up c (suc j) ≺ up c n) (sym e) lt′)
      keep : ∀ qs → length qs ≤ length rs → StkF c qs (LocState.stackMem (Mem.loc m)) → StkF c qs (LocState.stackMem (Mem.loc m′))
      keep [] _ _ = tt
      keep (q ∷ qs) le (hq , s) = trans (sk _ 0 (nb (length qs) le)) hq , keep qs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n _) le) s

  ----------------------------------------------------------------------
  -- ★ the runs
  ----------------------------------------------------------------------

  keep-step : ∀ frm bl c st s (e : Env) m {v} → e s ≡ just v → LocState.halted (Mem.loc m) ≡ false
            → stepS Pv (vstate frm bl (vkeep s ⨾ c) e m st) ≡ vstate frm bl c e (pushM v m) st
  keep-step frm bl c st s e m es h =
    trans (step-run refl h) (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st) (cong (maybe′ (λ x → e , pushM x m) (e , _)) es))

  pop-step : ∀ frm bl c st d (e : Env) m → LocState.halted (Mem.loc m) ≡ false
           → stepS Pv (vstate frm bl (vpop d ⨾ c) e m st) ≡ vstate frm bl c (set e d (outOf (popM m))) (popM m) st
  pop-step frm bl c st d e m h = step-run refl h

  keepsC popsC : List ℕ → VCode ℕ → VCode ℕ
  keepsC ns k = foldr (λ n k → vkeep n ⨾ k) k ns
  popsC  ns k = foldr (λ n k → vpop n ⨾ k) k ns

  -- what pushes and pops keep: the heap, the event log
  record Same (m m′ : Mem) : Set where
    field
      s-heap : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ LocState.heapMem (Mem.loc m) l
      s-log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)

  same-refl : ∀ m → Same m m
  same-refl m = record { s-heap = λ _ → refl ; s-log = refl }

  same-trans : ∀ {m₀ m₁ m₂} → Same m₀ m₁ → Same m₁ m₂ → Same m₀ m₂
  same-trans a b = record { s-heap = λ l → trans (Same.s-heap b l) (Same.s-heap a l) ; s-log = trans (Same.s-log b) (Same.s-log a) }

  same-pop : ∀ {a₀ M w rs} m → Stk a₀ M (w ∷ rs) m → Same m (popM m)
  same-pop m S = record { s-heap = λ l → cong (λ q → LocState.heapMem (Mem.loc q) l) (pop-eq m S)
                        ; s-log = cong (λ q → LocState.ev-log (Mem.loc q)) (pop-eq m S) }

  -- ★ the words of `hs` pushed, the first first
  record KeepsOut (frm : ℕ) bl (k : VCode ℕ) st (e : Env) (m : Mem) (hs : List ℕ) (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs ws : List W) : Set where
    field
      m′  : Mem
      run : stepsS Pv (length hs) (vstate frm bl (keepsC hs k) e m st) ≡ vstate frm bl k e m′ st
      stk : Stk a₀ M (reverseAcc rs ws) m′
      sm  : Same m m′
      skp : ∀ f j → (f ≺ AllocState.current-frame a₀ → ⊥) → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
      tr  : Tr (length hs) (vstate frm bl (keepsC hs k) e m st)

  gets-inv : ∀ (e : Env) h hs {ws} → gets e (h ∷ hs) ≡ just ws
           → Σ W λ w → Σ (List W) λ ws′ → (ws ≡ w ∷ ws′) × (e h ≡ just w) × (gets e hs ≡ just ws′)
  gets-inv e h hs q = by (e h) refl (gets e hs) refl q
    where
      by : ∀ mv → e h ≡ mv → ∀ mg → gets e hs ≡ mg → ∀ {ws} → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing mg) nothing mv ≡ just ws
         → Σ W λ w → Σ (List W) λ ws′ → (ws ≡ w ∷ ws′) × (e h ≡ just w) × (gets e hs ≡ just ws′)
      by (just w) eh (just ws′) eg refl = w , ws′ , refl , eh , eg
      by (just w) eh nothing eg ()
      by nothing eh mg eg ()

  keeps-run : ∀ frm bl k st (e : Env) hs {a₀ M} rs ws m → gets e hs ≡ just ws → Stk a₀ M rs m → KeepsOut frm bl k st e m hs a₀ M rs ws
  keeps-run frm bl k st e [] rs [] m eg S = record { m′ = m ; run = refl ; stk = S ; sm = same-refl m ; skp = λ _ _ _ → refl ; tr = tr-0 }
  keeps-run frm bl k st e [] rs (w ∷ ws) m () S
  keeps-run frm bl k st e (h ∷ hs) {a₀} {M} rs ws m eg S = go ws (gets-inv e h hs eg)
    where
      go : ∀ ws → (Σ W λ w → Σ (List W) λ ws′ → (ws ≡ w ∷ ws′) × (e h ≡ just w) × (gets e hs ≡ just ws′)) → KeepsOut frm bl k st e m (h ∷ hs) a₀ M rs ws
      go .(w ∷ ws′) (w , ws′ , refl , eh , eg′) = record
        { m′ = KeepsOut.m′ R
        ; run = trans (cong (stepsS Pv (length hs)) KS) (KeepsOut.run R)
        ; stk = KeepsOut.stk R
        ; sm = same-trans (record { s-heap = λ _ → refl ; s-log = refl }) (KeepsOut.sm R)
        ; skp = λ f j nf → trans (KeepsOut.skp R f j nf)
                  (write-miss (LocState.stackMem (Mem.loc m)) (shift-frame (AllocState.current-frame (Mem.alloc m)) 1) 0 w f j
                    (λ eq → nf (subst (_≺ AllocState.current-frame a₀) (trans (sym fr-eq) eq) (up-≺ (AllocState.current-frame a₀) 0 (suc (length rs)) (s≤s z≤n)))))
        ; tr = tr-step (λ _ → tt) (subst (Tr (length hs)) (sym KS) (KeepsOut.tr R)) }
        where
          KS = keep-step frm bl (keepsC hs k) st h e m eh (Stk.hlt S)
          fr-eq : shift-frame (AllocState.current-frame (Mem.alloc m)) 1 ≡ up (AllocState.current-frame a₀) (suc (length rs))
          fr-eq = cong (λ f → shift-frame f 1) (trans (cong AllocState.current-frame (Stk.al S)) (cur-enterN (length rs) a₀))
          R = keeps-run frm bl k st e hs (w ∷ rs) ws′ (pushM w m) eg′ (stk-push w S)

  -- ★ the top words popped into `ps`, the first first
  record PopsOut (frm : ℕ) bl (k : VCode ℕ) st (e : Env) (m : Mem) (ps : List ℕ) (ws : List W) (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) : Set where
    field
      m′  : Mem
      run : stepsS Pv (length ps) (vstate frm bl (popsC ps k) e m st) ≡ vstate frm bl k (sets e ps ws) m′ st
      stk : Stk a₀ M rs m′
      sm  : Same m m′
      sks : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
      tr  : Tr (length ps) (vstate frm bl (popsC ps k) e m st)

  pops-run : ∀ frm bl k st (e : Env) ps ws {a₀ M} rs m → length ps ≡ length ws → Stk a₀ M (ws Data.List.Base.++ rs) m → PopsOut frm bl k st e m ps ws a₀ M rs
  pops-run frm bl k st e [] [] rs m _ S = record { m′ = m ; run = refl ; stk = S ; sm = same-refl m ; sks = λ _ _ → refl ; tr = tr-0 }
  pops-run frm bl k st e (p ∷ ps) (w ∷ ws) rs m le S = record
    { m′ = PopsOut.m′ R
    ; run = trans (cong (stepsS Pv (length ps)) PS) (PopsOut.run R)
    ; stk = PopsOut.stk R
    ; sm = same-trans (same-pop m S) (PopsOut.sm R)
    ; sks = λ f j → trans (PopsOut.sks R f j) (cong (λ q → LocState.stackMem (Mem.loc q) f j) (pop-eq m S))
    ; tr = tr-step (λ _ → tt) (subst (Tr (length ps)) (sym PS) (PopsOut.tr R)) }
    where
      PS : stepS Pv (vstate frm bl (popsC (p ∷ ps) k) e m _) ≡ vstate frm bl (popsC ps k) (set e p w) (popM m) _
      PS = trans (pop-step frm bl (popsC ps k) _ p e m (Stk.hlt S)) (cong (λ v → vstate frm bl (popsC ps k) (set e p v) (popM m) _) (out-pop m S))
      R = pops-run frm bl k st (set e p w) ps ws rs (popM m) (Data.Nat.Properties.suc-injective le) (stk-pop m S)
