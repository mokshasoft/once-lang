-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedLock — plan 0.159 step 4a (3e): A CALL AND A RETURN, ACROSS FUNCTIONS EMITTED AS THEY ARE AND
-- FUNCTIONS EMITTED THROUGH THEIR FRAME REGISTER. With no word pushed the emitted program `R` and the plain one `C` are in
-- equal states, and a chain of `C` that pushes nothing once in another function (`Steady.Tame`: a call's, a return's) is one of
-- `R` (`lock`). What is kept (`Locked`): the pc outside the framed functions, or at one's entry, in its entry's code with its
-- frame made (`Hd`), or in its body, its frame's register set (`FramedChain.At`); every return address outside their bodies.
-- `Map`: what of the two programs that asks.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedLock (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                          (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) where

open import Data.Nat.Properties using (n≤0⇒n≡0)
open import Data.Bool.Base using (true; false; if_then_else_; _∧_)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; module Straight; pc-step)
open import Once.LinCore.VCode.Emit.Frames {FS} using (step-fret)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; module Keeps)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shift-of; shifts; shift-≤; push-of; pushes; crosses; Tame; unpushed-tame; push-shift)
open import Once.LinCore.VCode.Emit.Lockstep {FS} C R using (Next; n-on; n-lab; n-in; n-back; Alike; module Alike; step-alike; ret-back; jump-fret; branch-fret)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (onto; based)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own; own-in)
open import Once.LinCore.VCode.Emit.Mates {FS} using (goes)
import Once.LinCore.VCode.Emit.FramedCode
import Once.LinCore.VCode.Emit.FramedChain
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls; chain-ctrls-subst-start)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; flat-exec-instr; straight-at; straight-go; gate-ok; fetch; find-label; find-entry; ≡ᵇ-self; polar; reg-test)
open FlatState using (floc; falloc; fpc; fret)
open LocState using (halted; regs)
open AllocState using (frame-slots)

-- what runs in a framed function's entry, its frame made and its register not yet set
Head : AbstractInstr → Set
Head i = Straight i × Keeps i

setR : AbstractInstr
setR = instr-load (s-addr-slot 0) rF

module _ {I : Set} (FRs : I → ℕ) (Pl : ℕ → Set) (En Hd Bd : I → ℕ → Set) where
  private
    module FC (f : I) (fs : FlatState) = Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H (FRs f) (own (falloc fs)) C R (Bd f)

  -- outside the framed functions, or at one's entry
  Go : ℕ → Set
  Go pc = Pl pc ⊎ Σ I λ f → En f pc

  -- ★ what of the two programs is asked
  record Map : Set where
    field
      labels  : ∀ l → find-label R l ≡ find-label C l
      entries : ∀ e → find-entry R e ≡ find-entry C e
      plain   : ∀ {pc i} → Pl pc → fetch C pc ≡ just i → fetch R pc ≡ just i
      on      : ∀ {pc} → Pl pc → Go (suc pc)
      lands   : ∀ {pc i l q} → Pl pc → fetch C pc ≡ just i → goes i ≡ just l → find-label C l ≡ just q → Go q
      enters  : ∀ {e j} → find-entry C e ≡ just j → Go j
      entry   : ∀ {f pc i} → En f pc → fetch C pc ≡ just i
              → (Σ _ λ e → i ≡ instr-ctrl (c-entry e (FRs f))) × (fetch R pc ≡ just i) × Hd f (suc pc)
      head    : ∀ {f pc i} → Hd f pc → fetch C pc ≡ just i
              → (fetch R pc ≡ just i) × ((Head i × Hd f (suc pc)) ⊎ ((i ≡ setR) × Bd f (suc pc)))
      body    : ∀ f fs → FC.Twin f fs
      reg     : regIn FS rF ≡ true

  -- ★ what a chain keeps
  data Locked (fs : FlatState) : Set where
    at-go : Go (fpc fs) → All Go (fret fs) → Locked fs
    at-hd : ∀ f → Hd f (fpc fs) → frame-slots (falloc fs) ≡ FRs f → All Go (fret fs) → Locked fs
    at-bd : ∀ f → FC.At f fs fs → All Go (fret fs) → Locked fs

  -- … and asks: no push once in another function
  Calm : ∀ {n a b} → Locked a → FlatSteps C n a b → Set
  Calm (at-go _ _)     ch = Tame ch
  Calm (at-hd _ _ _ _) ch = pushes ch ≡ 0
  Calm (at-bd _ _ _)   ch = pushes ch ≡ 0

  private
    -- one step, alike
    record Pace (fs : FlatState) (i : AbstractInstr) : Set where
      constructor pace
      field
        it    : AbstractInstr
        got   : fetch R (fpc fs) ≡ just it
        run   : flat-exec-instr it R fs ≡ flat-exec-instr i C fs
        ctrl  : ctrl-of it ≡ ctrl-of i
        shift : shift-of it ≡ shift-of i
        push  : push-of it ≡ push-of i
        cross : crosses it ≡ crosses i

    tail-0 : ∀ {m n} → m + n ≡ 0 → n ≡ 0
    tail-0 {zero} e = e

    head-0 : ∀ {m n} → m + n ≡ 0 → m ≡ 0
    head-0 {zero} e = refl

    t≢f : true ≡ false → ⊥
    t≢f ()

    tame-tail : ∀ {n a b} c (rest : FlatSteps C n a b) → (if c then pushes rest ≡ 0 else Tame rest) → Tame rest
    tame-tail true  rest p = unpushed-tame rest p
    tame-tail false rest t = t

    gp-ok : ∀ (rg : Registers FS) i v → reg-ok (writeReg rg (Gp i) v) (Gp i) ≡ true
    gp-ok rg i v = cong (λ b → if b then true else reg-ok rg (Gp i)) (≡ᵇ-self i)

  module _ (M : Map) where
    private
      -- the same instruction in both
      as-is : ∀ {fs i} → fetch R (fpc fs) ≡ just i → Pace fs i
      as-is {fs} {i} g = pace i g (Alike.same (step-alike (Map.labels M) (Map.entries M) i fs)) refl refl refl refl

      goes-on : ∀ {fs i} → halted (floc (flat-exec-instr i C fs)) ≡ false → Next i fs (flat-exec-instr i C fs)
      goes-on {fs} {i} = Alike.next (step-alike (Map.labels M) (Map.entries M) i fs)

      -- the frame's register set: the body's first
      set-at : ∀ f fs → Bd f (suc (fpc fs)) → frame-slots (falloc fs) ≡ FRs f → halted (floc (flat-step-straight setR fs)) ≡ false
             → FC.At f (flat-step-straight setR fs) (flat-step-straight setR fs)
      set-at f fs b sl = by (gate-ok setR (floc fs) (falloc fs))
        where
          by : ∀ c → halted (floc (straight-at c setR fs)) ≡ false → FC.At f (straight-at c setR fs) (straight-at c setR fs)
          by false h = ⊥-elim (t≢f h)
          by true  h = subst (λ x → FC.At f x x) (sym ex) (Once.LinCore.VCode.Emit.FramedChain.at-st sl
            (based (writeReg-same (regs (floc fs)) rF _) (cong₂ _∧_ (Map.reg M) (gp-ok (regs (floc fs)) (k ∸ 1) (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) 0))))
                   (λ j lt → own-in (falloc fs) j lt))
            (λ _ _ w → w) b)
            where
              ex : straight-at true setR fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) rF (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) 0)) } ; fpc = suc (fpc fs) }
              ex = cong (λ g → record fs { floc = AbstractExec.reg-guard {FS} g (floc fs) (AbstractExec.load-src {FS} (s-addr-slot 0) rF (floc fs) (falloc fs)) ; fpc = suc (fpc fs) }) (Map.reg M)

      -- in a body
      in-body : ∀ f fs {i} → FC.At f fs fs → fetch C (fpc fs) ≡ just i → halted (floc (flat-exec-instr i C fs)) ≡ false → All Go (fret fs)
              → push-of i ≡ 0 → Pace fs i × Locked (flat-exec-instr i C fs)
      in-body f fs S e h rs z = by (Map.body M f fs (fpc fs) (FC.At.here {f} {fs} S) e) h z
        where
          open FC f fs
          -- a step that moves no frame
          still : ∀ {i} → Fit (fpc fs) i → shift-of i ≡ 0 → halted (floc (flat-exec-instr i C fs)) ≡ false
                → fret (flat-exec-instr i C fs) ≡ fret fs → Pace fs i × Locked (flat-exec-instr i C fs)
          still {i} F s h′ r =
            pace (Link.it L) (Link.got L) (trans (Link.run L) (cong (λ A → onto A (flat-exec-instr i C fs)) (sym (Same.frames (Link.kept L)))))
                 (Link.ctrl L) (trans (Link.still L) (sym s))
                 (trans (proj₁ (push-shift (Link.it L) (Link.still L))) (sym (proj₁ (push-shift i s))))
                 (trans (proj₂ (push-shift (Link.it L) (Link.still L))) (sym (proj₂ (push-shift i s))))
            , at-bd f (subst (λ A → Once.LinCore.VCode.Emit.FramedChain.At fmt {FS} ldConst k ro H (FRs f) A C R (Bd f) (flat-exec-instr i C fs)) (sym (Same.frames (Link.kept L))) (Link.next L))
                      (subst (All Go) (sym r) rs)
            where
              L = carry1 F s S h′
          by : ∀ {i} → Fit (fpc fs) i → halted (floc (flat-exec-instr i C fs)) ≡ false → push-of i ≡ 0 → Pace fs i × Locked (flat-exec-instr i C fs)
          by F@(f-one {i} o _ _ _) h′ z′ =
            still F (n≤0⇒n≡0 (subst (shift-of i ≤_) (Straight.s-ctrl so) (shift-≤ i))) h′ (trans (cong fret (Straight.s-exec so C fs)) (step-fret i fs))
            where so = Once.LinCore.VCode.Emit.FramedCode.one-straight fmt {FS} ldConst k ro H (FRs f) o
          by F@(f-label _ _)            h′ z′ = still F refl h′ refl
          by F@(f-jmp {l} _ _ _)        h′ z′ = still F refl h′ (jump-fret (find-label C l) fs)
          by F@(f-br {c} {y} {l} _ _ _ _) h′ z′ = still F refl h′ (branch-fret (polar y (reg-test (falloc fs) (floc fs) c)) l C fs)
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-ret b) g _) h′ z′ = as-is g , back (ret-back b fs h′) rs
            where
              back : ∀ {rl} → rl ≡ fpc (flat-exec-instr (instr-ctrl (c-ret b)) C fs) ∷ fret (flat-exec-instr (instr-ctrl (c-ret b)) C fs) → All Go rl
                   → Locked (flat-exec-instr (instr-ctrl (c-ret b)) C fs)
              back refl (g′ ∷ gs) = at-go g′ gs
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-push _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-keep _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-at _ _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-pop _ _) _ _) h′ ()

      step : ∀ {fs i} (S : Locked fs) (r : halted (floc fs) ≡ false) (e : fetch C (fpc fs) ≡ just i) → halted (floc (flat-exec-instr i C fs)) ≡ false
           → ∀ {n b} (rest : FlatSteps C n (flat-exec-instr i C fs) b) → Calm S ((r , e) ∷ rest)
           → Pace fs i × Σ (Locked (flat-exec-instr i C fs)) λ S′ → Calm S′ rest
      step {fs} {i} (at-go (inj₁ p) rs) r e h rest c =
        let (S′ , c′) = to (goes-on h) in as-is (Map.plain M p e) , S′ , c′
        where
          fs′ = flat-exec-instr i C fs
          t = tame-tail (crosses i) rest c
          at : Go (fpc fs′) → All Go (fret fs′) → Σ (Locked fs′) λ S′ → Calm S′ rest
          at g gs = at-go g gs , t
          back : ∀ {rl} → rl ≡ fpc fs′ ∷ fret fs′ → All Go rl → Σ (Locked fs′) λ S′ → Calm S′ rest
          back refl (g ∷ gs) = at g gs
          to : Next i fs fs′ → Σ (Locked fs′) λ S′ → Calm S′ rest
          to (n-on q s)          = at (subst Go (sym q) (Map.on M p)) (subst (All Go) (sym s) rs)
          to (n-lab l q g w v s) = at (subst Go (sym v) (Map.lands M p e g w)) (subst (All Go) (sym s) rs)
          to (n-in e′ j w v s)   = at (subst Go (sym v) (Map.enters M w)) (subst (All Go) (sym s) (Map.on M p ∷ rs))
          to (n-back q)          = back q rs
      step {fs} (at-go (inj₂ (f , p)) rs) r e h rest c = by (Map.entry M p e) rest c
        where
          by : ∀ {i} → (Σ _ λ e′ → i ≡ instr-ctrl (c-entry e′ (FRs f))) × (fetch R (fpc fs) ≡ just i) × Hd f (suc (fpc fs))
             → ∀ {n b} (rest : FlatSteps C n (flat-exec-instr i C fs) b) → (if crosses i then pushes rest ≡ 0 else Tame rest)
             → Pace fs i × Σ (Locked (flat-exec-instr i C fs)) λ S′ → Calm S′ rest
          by ((_ , refl) , g , q) rest c = as-is g , at-hd f q refl rs , c
      step {fs} {i} (at-hd f p sl rs) r e h rest c = by (Map.head M p e) h rest (tail-0 {push-of i} c)
        where
          by : ∀ {i} → (fetch R (fpc fs) ≡ just i) × ((Head i × Hd f (suc (fpc fs))) ⊎ ((i ≡ setR) × Bd f (suc (fpc fs))))
             → halted (floc (flat-exec-instr i C fs)) ≡ false → ∀ {n b} (rest : FlatSteps C n (flat-exec-instr i C fs) b) → pushes rest ≡ 0
             → Pace fs i × Σ (Locked (flat-exec-instr i C fs)) λ S′ → Calm S′ rest
          by {i} (g , inj₁ ((s , kp) , q)) h rest c =
            as-is g , at-hd f (subst (Hd f) (sym (trans (cong fpc ex) (pc-step i fs (subst (λ x → halted (floc x) ≡ false) ex h)))) q)
                              (trans (cong (λ x → frame-slots (falloc x)) ex) (trans (Keeps.k-slots kp fs) sl))
                              (subst (All Go) (sym (trans (cong fret ex) (step-fret i fs))) rs) , c
            where ex = Straight.s-exec s C fs
          by (g , inj₂ (refl , q)) h rest c =
            as-is g , at-bd f (set-at f fs q sl h) (subst (All Go) (sym (step-fret setR fs)) rs) , c
      step {fs} {i} (at-bd f S rs) r e h rest c =
        let (P , S′) = in-body f fs S e h rs (head-0 c) in P , S′ , later S′ (tail-0 {push-of i} c)
        where
          later : ∀ S′ → pushes rest ≡ 0 → Calm S′ rest
          later (at-go _ _)     z = unpushed-tame rest z
          later (at-hd _ _ _ _) z = z
          later (at-bd _ _ _)   z = z

      starts : ∀ {n a b} → FlatSteps C n a b → halted (floc b) ≡ false → halted (floc a) ≡ false
      starts []            h = h
      starts ((r , _) ∷ _) h = r

      -- a chain moved to an equal start: its counts
      moved : ∀ {n a b c} (q : a ≡ b) (ch : FlatSteps R n a c) → let ch′ = subst (λ s → FlatSteps R n s c) q ch in
              (shifts ch′ ≡ shifts ch) × (pushes ch′ ≡ pushes ch) × (Tame ch → Tame ch′)
      moved refl ch = refl , refl , λ t → t

    -- ★★ THE CHAIN IN LOCKSTEP
    lock : ∀ {n fs fs′} (ch : FlatSteps C n fs fs′) → halted (floc fs′) ≡ false → (S : Locked fs) → Calm S ch
         → Σ (FlatSteps R n fs fs′) λ ch′ → (chain-ctrls ch′ ≡ chain-ctrls ch) × (shifts ch′ ≡ shifts ch) × (pushes ch′ ≡ pushes ch) × (Tame ch → Tame ch′) × Locked fs′
    lock []                                                 h S c = [] , refl , refl , refl , (λ t → t) , S
    lock (_∷_ {k = n} {fs' = fs′} {i = i} (r , e) rest) h S c =
      let (P , S′ , c′)            = step S r e (starts rest h) rest c
          (ch , ct , sh , pu , ta , E) = lock rest h S′ c′
          ch₁ = subst (λ s → FlatSteps R n s fs′) (sym (Pace.run P)) ch
          (s₁ , p₁ , t₁) = moved (sym (Pace.run P)) ch
      in (r , Pace.got P) ∷ ch₁
       , cong₂ _+_ (Pace.ctrl P) (trans (chain-ctrls-subst-start (sym (Pace.run P)) ch) ct)
       , cong₂ _+_ (Pace.shift P) (trans s₁ sh)
       , cong₂ _+_ (Pace.push P) (trans p₁ pu)
       , tame (Pace.cross P) (λ z → trans p₁ (trans pu z)) (λ t → t₁ (ta t))
       , E
      where
        tame : ∀ {b b′} {A A′ B B′ : Set} → b′ ≡ b → (A → A′) → (B → B′) → (if b then A else B) → (if b′ then A′ else B′)
        tame {true}  refl f g = f
        tame {false} refl f g = g
