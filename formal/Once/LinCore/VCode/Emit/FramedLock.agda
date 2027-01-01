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

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedLock (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                          (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) where

open import Data.Nat.Properties using (n≤0⇒n≡0; <-irrefl)
open import Data.Bool.Base using (true; false; if_then_else_; _∧_)
open import Data.List.Base using (_∷_; []; length)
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
open import Once.LinCore.VCode.Emit.Steady {FS} using (shift-of; shifts; shift-≤; push-of; pushes; crosses; Tame; unpushed-tame; push-shift; enters; enter-of)
open import Once.LinCore.VCode.Emit.Lockstep {FS} C R using (Next; n-on; n-lab; n-in; n-back; Alike; module Alike; step-alike; ret-back)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (onto; based)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own; own-in)
open import Once.LinCore.Machine.JumpOf using (jump-of)
import Once.LinCore.VCode.Emit.FramedCode
import Once.LinCore.VCode.Emit.FramedChain
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls; chain-ctrls-subst-start)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; flat-exec-instr; straight-at; straight-go; gate-ok; fetch; find-label; find-entry; ≡ᵇ-self)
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
      lands   : ∀ {pc i l q} → Pl pc → fetch C pc ≡ just i → jump-of i ≡ just l → find-label C l ≡ just q → Go q
      calls   : ∀ {e j} → find-entry C e ≡ just j → Go j
      entry   : ∀ {f pc i} → En f pc → fetch C pc ≡ just i
              → (Σ _ λ e → i ≡ instr-ctrl (c-entry e (FRs f))) × (fetch R pc ≡ just i) × Hd f (suc pc)
      head    : ∀ {f pc i} → Hd f pc → fetch C pc ≡ just i
              → (fetch R pc ≡ just i) × ((Head i × Hd f (suc pc)) ⊎ ((i ≡ setR) × Bd f (suc pc)))
      body    : ∀ f A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H (FRs f) A C R (Bd f)
      -- (asked where a framed function is)
      reg     : I → regIn FS rF ≡ true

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
            (based (writeReg-same (regs (floc fs)) rF _) (cong₂ _∧_ (Map.reg M f) (gp-ok (regs (floc fs)) (k ∸ 1) (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) 0))))
                   (λ j lt → own-in (falloc fs) j lt))
            (λ _ _ w → w) b)
            where
              ex : straight-at true setR fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) rF (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) 0)) } ; fpc = suc (fpc fs) }
              ex = cong (λ g → record fs { floc = AbstractExec.reg-guard {FS} g (floc fs) (AbstractExec.load-src {FS} (s-addr-slot 0) rF (floc fs) (falloc fs)) ; fpc = suc (fpc fs) }) (Map.reg M f)

      -- … in it still, the return addresses as they were; or returned
      InOut : I → FlatState → FlatState → Set
      InOut f fs fs′ = (FC.At f fs′ fs′ × (fret fs′ ≡ fret fs)) ⊎ (Go (fpc fs′) × All Go (fret fs′))

      -- in a body
      in-body : ∀ f fs {i} → FC.At f fs fs → fetch C (fpc fs) ≡ just i → halted (floc (flat-exec-instr i C fs)) ≡ false → All Go (fret fs)
              → push-of i ≡ 0 → Pace fs i × InOut f fs (flat-exec-instr i C fs)
      in-body f fs S e h rs z = by (Map.body M f (own (falloc fs)) (fpc fs) (FC.At.here {f} {fs} S) e) h z
        where
          open FC f fs
          -- a step that moves no frame
          still : ∀ {i} → Fit (fpc fs) i → shift-of i ≡ 0 → halted (floc (flat-exec-instr i C fs)) ≡ false
                → Pace fs i × InOut f fs (flat-exec-instr i C fs)
          still {i} F s h′ =
            pace (Link.it L) (Link.got L) (trans (Link.run L) (cong (λ A → onto A (flat-exec-instr i C fs)) (sym (Same.frames (Link.kept L)))))
                 (Link.ctrl L) (trans (Link.still L) (sym s))
                 (trans (proj₁ (push-shift (Link.it L) (Link.still L))) (sym (proj₁ (push-shift i s))))
                 (trans (proj₂ (push-shift (Link.it L) (Link.still L))) (sym (proj₂ (push-shift i s))))
            , inj₁ (subst (λ A → Once.LinCore.VCode.Emit.FramedChain.At fmt {FS} ldConst k ro H (FRs f) A C R (Bd f) (flat-exec-instr i C fs)) (sym (Same.frames (Link.kept L))) (Link.next L)
                    , Same.backs (Link.kept L))
            where
              L = carry1 F s S h′
          by : ∀ {i} → Fit (fpc fs) i → halted (floc (flat-exec-instr i C fs)) ≡ false → push-of i ≡ 0 → Pace fs i × InOut f fs (flat-exec-instr i C fs)
          by F@(f-one {i} o _ _ _) h′ z′ =
            still F (n≤0⇒n≡0 (subst (shift-of i ≤_) (Straight.s-ctrl so) (shift-≤ i))) h′
            where so = Once.LinCore.VCode.Emit.FramedCode.one-straight fmt {FS} ldConst k ro H (FRs f) o
          by F@(f-label _ _)            h′ z′ = still F refl h′
          by F@(f-jmp {l} _ _ _)        h′ z′ = still F refl h′
          by F@(f-br {c} {y} {l} _ _ _ _) h′ z′ = still F refl h′
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-ret b) g _) h′ z′ = as-is g , back (ret-back b fs h′) rs
            where
              back : ∀ {rl} → rl ≡ fpc (flat-exec-instr (instr-ctrl (c-ret b)) C fs) ∷ fret (flat-exec-instr (instr-ctrl (c-ret b)) C fs) → All Go rl
                   → InOut f fs (flat-exec-instr (instr-ctrl (c-ret b)) C fs)
              back refl (g′ ∷ gs) = inj₂ (g′ , gs)
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-push _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-keep _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-at _ _) _ _)  h′ ()
          by (f-move (Once.LinCore.VCode.Emit.FramedCode.m-pop _ _) _ _) h′ ()

      -- outside the framed functions: a step stays outside, or goes to one's entry
      plain-on : ∀ {fs i} → Pl (fpc fs) → All Go (fret fs) → fetch C (fpc fs) ≡ just i → halted (floc (flat-exec-instr i C fs)) ≡ false
               → Go (fpc (flat-exec-instr i C fs)) × All Go (fret (flat-exec-instr i C fs))
      plain-on {fs} {i} p rs e h = to (goes-on h)
        where
          fs′ = flat-exec-instr i C fs
          back : ∀ {rl} → rl ≡ fpc fs′ ∷ fret fs′ → All Go rl → Go (fpc fs′) × All Go (fret fs′)
          back refl (g ∷ gs) = g , gs
          to : Next i fs fs′ → Go (fpc fs′) × All Go (fret fs′)
          to (n-on q s)          = subst Go (sym q) (Map.on M p) , subst (All Go) (sym s) rs
          to (n-lab l q g w v s) = subst Go (sym v) (Map.lands M p e g w) , subst (All Go) (sym s) rs
          to (n-in e′ j w v s)   = subst Go (sym v) (Map.calls M w) , subst (All Go) (sym s) (Map.on M p ∷ rs)
          to (n-back q)          = back q rs

      step : ∀ {fs i} (S : Locked fs) (r : halted (floc fs) ≡ false) (e : fetch C (fpc fs) ≡ just i) → halted (floc (flat-exec-instr i C fs)) ≡ false
           → ∀ {n b} (rest : FlatSteps C n (flat-exec-instr i C fs) b) → Calm S ((r , e) ∷ rest)
           → Pace fs i × Σ (Locked (flat-exec-instr i C fs)) λ S′ → Calm S′ rest
      step {fs} {i} (at-go (inj₁ p) rs) r e h rest c =
        let (g , gs) = plain-on p rs e h in as-is (Map.plain M p e) , at-go g gs , tame-tail (crosses i) rest c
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
        let (P , S′) = in-body f fs S e h rs (head-0 c) in P , on S′ , later (on S′) (tail-0 {push-of i} c)
        where
          on : InOut f fs (flat-exec-instr i C fs) → Locked (flat-exec-instr i C fs)
          on (inj₁ (S′ , q))  = at-bd f S′ (subst (All Go) (sym q) rs)
          on (inj₂ (g , gs)) = at-go g gs
          later : ∀ S′ → pushes rest ≡ 0 → Calm S′ rest
          later (at-go _ _)     z = unpushed-tame rest z
          later (at-hd _ _ _ _) z = z
          later (at-bd _ _ _)   z = z

      starts : ∀ {n a b} → FlatSteps C n a b → halted (floc b) ≡ false → halted (floc a) ≡ false
      starts []            h = h
      starts ((r , _) ∷ _) h = r

      -- a chain moved to an equal start: its counts
      moved : ∀ {n a b c} (q : a ≡ b) (ch : FlatSteps R n a c) → let ch′ = subst (λ s → FlatSteps R n s c) q ch in
              (shifts ch′ ≡ shifts ch) × (pushes ch′ ≡ pushes ch) × (enters ch′ ≡ enters ch)
      moved refl ch = refl , refl , refl

    -- ★★ THE CHAIN IN LOCKSTEP
    lock : ∀ {n fs fs′} (ch : FlatSteps C n fs fs′) → halted (floc fs′) ≡ false → (S : Locked fs) → Calm S ch
         → Σ (FlatSteps R n fs fs′) λ ch′ → (chain-ctrls ch′ ≡ chain-ctrls ch) × (shifts ch′ ≡ shifts ch) × (pushes ch′ ≡ pushes ch) × (enters ch′ ≡ enters ch) × Locked fs′
    lock []                                                 h S c = [] , refl , refl , refl , refl , S
    lock (_∷_ {k = n} {fs' = fs′} {i = i} (r , e) rest) h S c =
      let (P , S′ , c′)            = step S r e (starts rest h) rest c
          (ch , ct , sh , pu , en , E) = lock rest h S′ c′
          ch₁ = subst (λ s → FlatSteps R n s fs′) (sym (Pace.run P)) ch
          (s₁ , p₁ , e₁) = moved (sym (Pace.run P)) ch
      in (r , Pace.got P) ∷ ch₁
       , cong₂ _+_ (Pace.ctrl P) (trans (chain-ctrls-subst-start (sym (Pace.run P)) ch) ct)
       , cong₂ _+_ (Pace.shift P) (trans s₁ sh)
       , cong₂ _+_ (Pace.push P) (trans p₁ pu)
       , cong₂ _+_ (cong (λ b → if b then 1 else 0) (Pace.cross P)) (trans e₁ en)
       , E

    -- ★★ … AND OUTSIDE THE FRAMED FUNCTIONS, with no entry, the very chain, even to a halted end; it stays outside them
    same : ∀ {n fs fs′} (ch : FlatSteps C n fs fs′) → enters ch ≡ 0 → (halted (floc fs) ≡ false → Go (fpc fs) × All Go (fret fs))
         → Σ (FlatSteps R n fs fs′) λ ch′ → (chain-ctrls ch′ ≡ chain-ctrls ch) × (shifts ch′ ≡ shifts ch) × (pushes ch′ ≡ pushes ch) × (enters ch′ ≡ enters ch)
             × (halted (floc fs′) ≡ false → Go (fpc fs′) × All Go (fret fs′))
    same []                                       z g = [] , refl , refl , refl , refl , g
    same {fs = fs} {fs′} (_∷_ {k = n} {i = i} (r , e) rest) z g = by (g r)
      where
        by : Go (fpc fs) × All Go (fret fs) → _
        by (inj₁ p , rs) =
          let (ch , ct , sh , pu , en , o) = same rest (tail-0 {enter-of i} z) (plain-on p rs e)
              P  = as-is (Map.plain M p e)
              q  = sym (Pace.run P)
              (s₁ , p₁ , e₁) = moved q ch
          in (r , Map.plain M p e) ∷ subst (λ s → FlatSteps R n s fs′) q ch
           , cong (ctrl-of i +_) (trans (chain-ctrls-subst-start q ch) ct) , cong (shift-of i +_) (trans s₁ sh)
           , cong (push-of i +_) (trans p₁ pu) , cong (enter-of i +_) (trans e₁ en) , o
        by (inj₂ (f , p) , rs) = ⊥-elim (no (proj₁ (Map.entry M p e)) (head-0 z))
          where
            no : (Σ _ λ e′ → i ≡ instr-ctrl (c-entry e′ (FRs f))) → enter-of i ≡ 0 → ⊥
            no (_ , refl) ()

    -- ★★ A RETURN OUT OF A BODY: no entry, no push, a return address fewer at its end — outside the bodies
    leaves : ∀ {n f fs fs′} (ch : FlatSteps C n fs fs′) → halted (floc fs′) ≡ false → FC.At f fs fs → All Go (fret fs)
           → pushes ch ≡ 0 → enters ch ≡ 0 → length (fret fs′) < length (fret fs) → Go (fpc fs′) × All Go (fret fs′)
    leaves []                                                h S rs z y l = ⊥-elim (<-irrefl refl l)
    leaves {f = f} {fs} {fs′} (_∷_ {i = i} (r , e) rest) h S rs z y l =
      by (proj₂ (in-body f fs S e (starts rest h) rs (head-0 z)))
      where
        by : InOut f fs (flat-exec-instr i C fs) → Go (fpc fs′) × All Go (fret fs′)
        by (inj₁ (S′ , q)) =
          leaves rest h S′ (subst (All Go) (sym q) rs) (tail-0 {push-of i} z) (tail-0 {enter-of i} y) (subst (λ x → length (fret fs′) < length x) (sym q) l)
        by (inj₂ g)        = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (same rest (tail-0 {enter-of i} y) (λ _ → g)))))) h
