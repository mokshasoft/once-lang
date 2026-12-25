------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.RegisterResidue (was `EmitRegEx`, T4b) — D655 (plan 0.159): the register SigOp's residue
-- `RegEx` from the VCode machine's own semantics.
--
-- The VCode machine runs every SigOp through the frame's buffer (`opRun`):
-- the operands' words stored at slots 0…, the argument set (a scalar its
-- word in `Input1`, any other base the buffer's address), the flat
-- `instr-sigop`, the answer from `Output`. For a register SigOp (pure, its
-- answer one word) that run IS the register SigOp: its answer is
-- `rSigopVal` of the words (the in-place reader `readTyped` reads back what
-- `decodeWs` decodes), it keeps the allocator, the flags, the log and every
-- public word. What is left: the words decode (typing), the target computes
-- the body inline (`fs-rsig`, the instantiation), and the buffer is in the
-- frame (the emission's layout).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-in-reg?; FitsInReg; fits-int; fits-float)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers)
open import Once.Res using (Res; stopped; returns)
open import Once.Semantics.Machine using (module Value)
import Once.Spec.Type as ST

module Once.LinCore.VCode.Emit.RegisterResidue (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module VBufRun; Holds; holds-same)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
import Once.LinCore.VCode.Compile.Emit
open Value using (⟦_⟧)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (unread?; exec-abstract; tsize; readTyped; readTyped-int; readTyped-float; pure-sigop-out-aux; pure-sigop-out-val; res-sv
                             ; sigop-store; sigop-store-id; sigop-gate; arg-words; ans-words; decode-at; exec-sigop-output; exec-sigop-halts
                             ; exec-sigop-faults; sigop-events; ans-had; sigop-answer)
open ExecFinal {FS} using (range-ok; ans-ok; after-arg; in-window; live-frames)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (present)

------------------------------------------------------------------------
-- ★ the in-place reader reads back what `decodeWs` decodes
------------------------------------------------------------------------

-- a decoded argument: read at its window, the rest's words after it, its words counted
dec-read : ∀ {A} (b : ST.Base ST.∅ₖ A) (s : LocState FS) f j ws {a rest}
         → Holds s f j ws → decodeWs b ws ≡ just (a , rest)
         → readTyped A (AtStack f j) s ≡ just a × Holds s f (tsize A + j) rest × tsize A + length rest ≡ length ws
dec-read (ST.b-var {i = ()} _)
dec-read ST.b-Unit s f j ws h refl = refl , h , refl
dec-read ST.b-Void s f j ws h ()
dec-read ST.b-Int s f j [] h ()
dec-read ST.b-Int s f j (SV-Lit fits-int v ∷ ws) (e₀ , h) refl = cong readTyped-int e₀ , h , refl
dec-read ST.b-Int s f j (SV-Lit fits-float v ∷ ws) h ()
dec-read ST.b-Int s f j (SV-Ptr _ ∷ ws) h ()
dec-read ST.b-Int s f j (SV-Tag _ ∷ ws) h ()
dec-read ST.b-Int s f j (SV-Code _ ∷ ws) h ()
dec-read ST.b-Float s f j [] h ()
dec-read ST.b-Float s f j (SV-Lit fits-float v ∷ ws) (e₀ , h) refl = cong readTyped-float e₀ , h , refl
dec-read ST.b-Float s f j (SV-Lit fits-int v ∷ ws) h ()
dec-read ST.b-Float s f j (SV-Ptr _ ∷ ws) h ()
dec-read ST.b-Float s f j (SV-Tag _ ∷ ws) h ()
dec-read ST.b-Float s f j (SV-Code _ ∷ ws) h ()
dec-read (ST.b-+ _ _) s f j ws h ()
dec-read {A} (ST.b-* {A₁} {A₂} bl br) s f j ws {a} {rest} h q = go₁ (decodeWs bl ws) refl q
  where
    open Data.Nat.Properties using (+-assoc; +-comm)
    Goal : Set
    Goal = readTyped A (AtStack f j) s ≡ just a × Holds s f (tsize A + j) rest × tsize A + length rest ≡ length ws
    go₂ : ∀ a₁ r₁ → decodeWs bl ws ≡ just (a₁ , r₁) → ∀ m₂ → decodeWs br r₁ ≡ m₂ → decPair2 a₁ m₂ ≡ just (a , rest) → Goal
    go₂ a₁ r₁ e₁ nothing            e₂ ()
    go₂ a₁ r₁ e₁ (just (a₂ , r₂)) e₂ refl =
      cong₂ (AbstractExec.combine-typed {FS}) (proj₁ D₁) (proj₁ D₂)
      , subst (λ n → Holds s f n r₂) (sym ix) (proj₁ (proj₂ D₂))
      , trans (+-assoc (tsize A₁) (tsize A₂) (length r₂)) (trans (cong (tsize A₁ +_) (proj₂ (proj₂ D₂))) (proj₂ (proj₂ D₁)))
      where
        D₁ = dec-read bl s f j ws h e₁
        D₂ = dec-read br s f (tsize A₁ + j) r₁ (proj₁ (proj₂ D₁)) e₂
        ix : tsize A₁ + tsize A₂ + j ≡ tsize A₂ + (tsize A₁ + j)
        ix = trans (cong (_+ j) (+-comm (tsize A₁) (tsize A₂))) (+-assoc (tsize A₂) (tsize A₁) j)
    go₁ : ∀ m₁ → decodeWs bl ws ≡ m₁ → decPair (decodeWs br) m₁ ≡ just (a , rest) → Goal
    go₁ nothing            e₁ ()
    go₁ (just (a₁ , r₁)) e₁ q′ = go₂ a₁ r₁ e₁ (decodeWs br r₁) refl q′

------------------------------------------------------------------------
-- ★ the buffer's window passes the SigOp's gate
------------------------------------------------------------------------

private
  pick-here : ∀ {X : Set} → X → (d : Dec X) → ∀ l → win-pick d true l ≡ true
  pick-here x (yes _) l = refl
  pick-here x (no ¬x) l = ⊥-elim (¬x x)

-- a slot of the current frame inside its reservation is in a live frame's window
cur-window : ∀ (al : AllocState {FS}) j → (j <ᵇ AllocState.frame-slots al) ≡ true
           → in-window (live-frames al) (AllocState.current-frame al) j ≡ true
cur-window al j lt =
  subst (λ b → win-pick (FrameSemantics._≟F_ FS (AllocState.current-frame al) (AllocState.current-frame al)) b
                        (in-window (AllocState.saved-frames al) (AllocState.current-frame al) j) ≡ true)
        (sym lt) (pick-here refl (FrameSemantics._≟F_ FS (AllocState.current-frame al) (AllocState.current-frame al)) _)

-- `n` words from the buffer's slot 0
buf-range : ∀ B (al : AllocState {FS}) n → n ≤ suc B → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true)
          → range-ok (live-frames al) n (SV-Ptr (AtStack (AllocState.current-frame al) 0)) ≡ true
buf-range B al zero    le bf = refl
buf-range B al (suc n) le bf =
  cur-window al (n + 0) (bf (n + 0) (subst (_< suc B) (sym (Data.Nat.Properties.+-identityʳ n)) le))

------------------------------------------------------------------------
-- ★ (D656) THE INSTANTIATION: the arch computes inline what the emission inlines, and reads memory
-- operands where the emission places them (per arch by computation: `fs-rsig` is `RegOps.inline`)
------------------------------------------------------------------------

record Inst (ro : RegOps) : Set where
  field
    -- (plan 0.159) the bodies the target computes inline, at the operands' literals (`RegOps.inlineL`: a divide
    -- by a safe literal); `inlineL` reads its literals pointwise, and on a target with no immediates not at all
    inl   : ∀ {A B} (si : SigOpInfo A B) ls → (RegOps.inline ro si ∨ RegOps.inlineL ro si ls) ≡ true → FrameSemantics.fs-rsig FS si ls ≡ true
    inlL-ext   : ∀ {A B} (si : SigOpInfo A B) ls ls′ → (∀ i → ls i ≡ ls′ i) → RegOps.inlineL ro si ls ≡ RegOps.inlineL ro si ls′
    inlL-noimm : RegOps.imm-opnd ro ≡ false → ∀ {A B} (si : SigOpInfo A B) ls → RegOps.inlineL ro si ls ≡ RegOps.inline ro si
    memop : RegOps.mem-opnd ro ≡ true → FrameSemantics.fs-memop FS ≡ true
    -- (plan 0.159) an immediate operand where the machine reads one (the flat machine's immediate flag, `opnds-fit`, D917)
    immop : RegOps.imm-opnd ro ≡ true → FrameSemantics.fs-immop FS ≡ true
    -- plan 0.166 (D788): the machine clears at a buffer SigOp no more of the block than the checker keeps names out of
    sclob : FrameSemantics.fs-sclob FS ≤ RegOps.sig-clob ro
    -- (plan 0.159, the x86 divide) the machine's kill of `Output`/`Input1` is the target's (`RegOps.rkill`, what
    -- `Emit.spillFor` reads), read pointwise in its literals, and on a target with no immediates not at all
    rkill-eq    : ∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rkill FS si ls ≡ RegOps.rkill ro si ls
    rkill-ext   : ∀ {A B} (si : SigOpInfo A B) ls ls′ → (∀ i → ls i ≡ ls′ i) → RegOps.rkill ro si ls ≡ RegOps.rkill ro si ls′
    rkill-noimm : RegOps.imm-opnd ro ≡ false → ∀ {A B} (si : SigOpInfo A B) ls ls′ → RegOps.rkill ro si ls ≡ RegOps.rkill ro si ls′

------------------------------------------------------------------------
-- ★★ THE VCODE MACHINE'S SIGOP RUN, AT A REGISTER SIGOP
------------------------------------------------------------------------

-- (D816) the run itself reads the buffer's bound alone (the lowering's simulation, at its own frame, uses it too)
module RegExAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (B : ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withI; outOf; bufIn; argM; ansM; ansOut; opRun; kind; Kind; k-reg; k-mem; k-none; faultM)
  open VBufRun ldConst B using (VBuf; module VBuf; bufIn-core)
  open RegAns ldConst using (RegEx; rAns)

  private
    rd-r : ∀ (s : LocState FS) rg l → readLoc (record s { regs = rg }) l ≡ readLoc s l
    rd-r s rg (AtStack f j)  = refl
    rd-r s rg (AtDynamic hl) = refl

  -- ★ the argument set: what the SigOp reads, its gate's argument half, the rest as it was
  record ArgOK {A} (b : ST.Base ST.∅ₖ A) (m₀ mA : Mem) (a : ⟦ A ⟧) : Set where
    field
      a-dec   : decode-at b (readReg (LocState.regs (Mem.loc mA)) Input1) (Mem.loc mA) ≡ just a
      a-val   : ∀ {B′} (si : SigOpInfo A B′) fitB
              → pure-sigop-out-aux si (Mem.loc mA) (just fitB) (sv-as-loc (readReg (LocState.regs (Mem.loc mA)) Input1)) ≡ pure-sigop-out-val si fitB (just a)
      a-range : range-ok (live-frames (Mem.alloc mA)) (arg-words b) (readReg (LocState.regs (Mem.loc mA)) Input1) ≡ true
      a-alloc : Mem.alloc mA ≡ Mem.alloc m₀
      a-io    : Registers.in1-ok (LocState.regs (Mem.loc mA)) ≡ true
      a-mem   : ∀ l → readLoc (Mem.loc mA) l ≡ readLoc (Mem.loc m₀) l
      a-hlt   : LocState.halted (Mem.loc mA) ≡ LocState.halted (Mem.loc m₀)
      a-flt   : LocState.faulted (Mem.loc mA) ≡ LocState.faulted (Mem.loc m₀)
      a-lft   : LocState.left (Mem.loc mA) ≡ LocState.left (Mem.loc m₀)
      a-log   : LocState.ev-log (Mem.loc mA) ≡ LocState.ev-log (Mem.loc m₀)

  -- `lea-slot 0` inside the frame: the buffer's address in `Output`
  lea0 : ∀ m₀ → (0 <ᵇ AllocState.frame-slots (Mem.alloc m₀)) ≡ true
       → run (lea-slot 0) m₀ ≡ mem (record (Mem.loc m₀) { regs = writeReg (LocState.regs (Mem.loc m₀)) Output (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0)) }) (Mem.alloc m₀)
  lea0 m₀ b0 =
    cong (λ G → if G then mem (proj₁ (exec-abstract (lea-slot 0) (Mem.loc m₀) (Mem.alloc m₀))) (proj₂ (exec-abstract (lea-slot 0) (Mem.loc m₀) (Mem.alloc m₀)))
                else faultM m₀) b0
    where open Data.Bool using (if_then_else_)

  -- a structured (or no) argument: the buffer's address in `Input1`
  arg-buf : ∀ {A} (b : ST.Base ST.∅ₖ A) (m₀ : Mem) {a}
          → (0 <ᵇ AllocState.frame-slots (Mem.alloc m₀)) ≡ true
          → (∀ {B′} (si : SigOpInfo A B′) fitB → pure-sigop-out-val si fitB (readTyped A (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0)
                (record (Mem.loc m₀) { regs = writeReg (writeReg (LocState.regs (Mem.loc m₀)) Output (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0))) Input1
                                                         (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0)) })) ≡ pure-sigop-out-val si fitB (just a))
          → decode-at b (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0))
              (record (Mem.loc m₀) { regs = writeReg (writeReg (LocState.regs (Mem.loc m₀)) Output (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0))) Input1
                                                       (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0)) }) ≡ just a
          → range-ok (live-frames (Mem.alloc m₀)) (arg-words b) (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m₀)) 0)) ≡ true
          → ArgOK b m₀ (run mov-to-input (run (lea-slot 0) m₀)) a
  arg-buf b m₀ {a} b0 vl dc rg =
    subst (λ z → ArgOK b m₀ (run mov-to-input z) a) (sym (lea0 m₀ b0)) (record
      { a-dec = dc ; a-val = vl ; a-range = rg ; a-alloc = refl ; a-io = refl
      ; a-mem = λ { (AtStack f j) → refl ; (AtDynamic hl) → refl }
      ; a-hlt = refl ; a-flt = refl ; a-lft = refl ; a-log = refl })

  -- ★ the argument set from the buffer holding the words
  arg-ok : ∀ {A} (b : ST.Base ST.∅ₖ A) ws (m₀ : Mem) {a rest} → decodeWs b ws ≡ just (a , rest)
         → Holds (Mem.loc m₀) (AllocState.current-frame (Mem.alloc m₀)) 0 ws → length ws ≤ suc B
         → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m₀)) ≡ true)
         → ArgOK b m₀ (argM (kind b) ws m₀) a
  arg-ok (ST.b-var {i = ()} _)
  arg-ok ST.b-Void ws m₀ () h le bf
  arg-ok (ST.b-+ _ _) ws m₀ () h le bf
  arg-ok ST.b-Int [] m₀ () h le bf
  arg-ok ST.b-Int (SV-Lit fits-int v ∷ ws) m₀ refl h le bf = record
    { a-dec = refl ; a-val = λ si fitB → refl ; a-range = refl ; a-alloc = refl ; a-io = refl ; a-mem = rd-r (Mem.loc m₀) _
    ; a-hlt = refl ; a-flt = refl ; a-lft = refl ; a-log = refl }
  arg-ok ST.b-Int (SV-Lit fits-float v ∷ ws) m₀ () h le bf
  arg-ok ST.b-Int (SV-Ptr _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Int (SV-Tag _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Int (SV-Code _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Float [] m₀ () h le bf
  arg-ok ST.b-Float (SV-Lit fits-float v ∷ ws) m₀ refl h le bf = record
    { a-dec = refl ; a-val = λ si fitB → refl ; a-range = refl ; a-alloc = refl ; a-io = refl ; a-mem = rd-r (Mem.loc m₀) _
    ; a-hlt = refl ; a-flt = refl ; a-lft = refl ; a-log = refl }
  arg-ok ST.b-Float (SV-Lit fits-int v ∷ ws) m₀ () h le bf
  arg-ok ST.b-Float (SV-Ptr _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Float (SV-Tag _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Float (SV-Code _ ∷ ws) m₀ () h le bf
  arg-ok ST.b-Unit ws m₀ refl h le bf =
    arg-buf ST.b-Unit m₀ (bf 0 (Data.Nat.s≤s Data.Nat.z≤n)) (λ si fitB → refl) refl refl
  arg-ok {A} (ST.b-* bl br) ws m₀ {a} e h le bf =
    arg-buf (ST.b-* bl br) m₀ (bf 0 (Data.Nat.s≤s Data.Nat.z≤n)) (λ si fitB → cong (pure-sigop-out-val si fitB) rdA) rdA
            (buf-range B al (tsize A) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (tsize A) _) (subst (_≤ suc B) (sym (proj₂ (proj₂ D))) le)) bf)
    where
      al = Mem.alloc m₀
      f₀ = AllocState.current-frame al
      P = SV-Ptr (AtStack f₀ 0)
      sA = record (Mem.loc m₀) { regs = writeReg (writeReg (LocState.regs (Mem.loc m₀)) Output P) Input1 P }
      D = dec-read (ST.b-* bl br) sA f₀ 0 ws (holds-same {Mem.loc m₀} {sA} {f₀} 0 ws (λ j′ → refl) h) e
      rdA : readTyped A (AtStack f₀ 0) sA ≡ just a
      rdA = proj₁ D

  -- ★ a register answer's codomain: not in memory, one word
  reg-cod : ∀ {B′} (b : ST.Base ST.∅ₖ B′) → kind b ≡ k-reg → in-memory? B′ ≡ false × Σ (FitsInReg B′) λ f → fits-in-reg? B′ ≡ just f
  reg-cod (ST.b-var {i = ()} _)
  reg-cod ST.b-Int     _ = refl , fits-int , refl
  reg-cod ST.b-Float   _ = refl , fits-float , refl
  reg-cod ST.b-Unit    ()
  reg-cod ST.b-Void    ()
  reg-cod (ST.b-* _ _) ()
  reg-cod (ST.b-+ _ _) ()

  private
    res-rs : ∀ {B′} (f : FitsInReg B′) (r : Res ⟦ B′ ⟧) → res-sv f r ≡ rSigopRes {FS} f r
    res-rs f (returns v) = refl
    res-rs f stopped     = refl

  -- ★★ THE RESIDUE, OF THE VCODE MACHINE'S RUN: a pure SigOp with a register answer, on words that
  -- decode, inside the frame
  regEx : ∀ (s : Sig) ws m {a rest}
        → effect (Sig.info s) ≡ Pure → kind (SigOpInfo.conB (Sig.info s)) ≡ k-reg
        → decodeWs (SigOpInfo.baseA (Sig.info s)) ws ≡ just (a , rest)
        → LocState.halted (Mem.loc m) ≡ false
        → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → length ws ≤ suc B
        → RegEx s ws m
  regEx s ws m {a} {rest} pe kr dc hm bf le = record
    { r-dec  = cong present dc
    ; r-word = trans (cong proj₁ op-eq) (cong (_∷ []) w-eq)
    ; r-al   = trans (cong (λ z → Mem.alloc (proj₂ z)) op-eq) (trans (ArgOK.a-alloc G) (VBuf.v-alloc V))
    ; r-hlt  = trans (cong (λ z → LocState.halted (Mem.loc (proj₂ z))) op-eq) (trans hT (sym hm))
    ; r-flt  = trans (cong (λ z → LocState.faulted (Mem.loc (proj₂ z))) op-eq) (trans fT (trans (ArgOK.a-flt G) (VBuf.v-flt V)))
    ; r-lft  = trans (cong (λ z → LocState.left (Mem.loc (proj₂ z))) op-eq) (trans (ArgOK.a-lft G) (VBuf.v-lft V))
    ; r-log  = trans (cong (λ z → LocState.ev-log (Mem.loc (proj₂ z))) op-eq) (trans lT (trans (ArgOK.a-log G) (VBuf.v-log V)))
    ; r-pub  = λ l pl → trans (cong (λ z → readLoc (Mem.loc (proj₂ z)) l) op-eq) (trans (pT l) (trans (ArgOK.a-mem G l) (VBuf.v-pub V l pl))) }
    where
      si = Sig.info s
      bA = SigOpInfo.baseA si
      bB = SigOpInfo.conB si
      V : VBuf m (bufIn 0 ws m) 0 ws
      V = bufIn-core 0 ws m bf le
      m₀ = bufIn 0 ws m
      bf₀ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m₀)) ≡ true
      bf₀ j′ lt = subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym (VBuf.v-alloc V)) (bf j′ lt)
      H₀ : Holds (Mem.loc m₀) (AllocState.current-frame (Mem.alloc m₀)) 0 ws
      H₀ = subst (λ q → Holds (Mem.loc m₀) (AllocState.current-frame q) 0 ws) (sym (VBuf.v-alloc V)) (VBuf.v-holds V)
      mA = argM (kind bA) ws m₀
      G : ArgOK bA m₀ mA a
      G = arg-ok bA ws m₀ dc H₀ le bf₀
      sA = Mem.loc mA
      alA = Mem.alloc mA
      mS = run (instr-sigop si) mA
      T = proj₁ (exec-abstract (instr-sigop si) sA alA)
      op-eq : opRun s ws 1 m ≡ (outOf mS ∷ [] , mS)
      op-eq = cong (λ K → ansOut K (length ws) 1 (run (instr-sigop si) (ansM K (length ws) mA))) kr
      RC = reg-cod bB kr
      fitB = proj₁ (proj₂ RC)
      -- the answer: the register SigOp's
      w-eq : exec-sigop-output si sA ≡ rAns s ws
      w-eq = trans (cong (λ e → AbstractExec.exec-sigop-output-of {FS} e si sA) pe)
             (trans (cong (λ f → pure-sigop-out-aux si sA f (sv-as-loc (readReg (LocState.regs sA) Input1))) (proj₂ (proj₂ RC)))
             (trans (ArgOK.a-val G si fitB)
             (trans (res-rs fitB _)
                    (sym (trans (cong (λ e → rSigopVal si e (fits-in-reg? (Sig.sB s)) (decodeWs bA ws)) pe)
                         (trans (cong (λ f → rSigopVal si Pure f (decodeWs bA ws)) (proj₂ (proj₂ RC)))
                                (cong (rSigopVal si Pure (just fitB)) dc)))))))
      -- the gate passes: the argument's window (`ArgOK`), no answer in memory
      gS : sigop-gate alA si sA ≡ true
      gS = cong₂ _∧_ (cong₂ (λ i b → i ∧ (not b ∨ reg-ok (LocState.regs sA) Output)) (ArgOK.a-io G) (proj₁ RC)) (cong₂ _∧_ (ArgOK.a-range G)
             (cong (λ b → ans-ok (live-frames alA) (Data.Bool.if b then tsize (Sig.sB s) else 0) (readReg (LocState.regs sA) Output)
                          ∧ (not b ∨ after-arg (arg-words bA) (readReg (LocState.regs sA) Input1) (readReg (LocState.regs sA) Output))
                          ∧ ans-had {Sig.sB s} b (sv-as-loc (readReg (LocState.regs sA) Output)) (sigop-answer si sA)) (proj₁ RC)))
      -- it decodes: no fault
      fS : exec-sigop-faults si sA ≡ false
      fS = trans (cong (λ e → AbstractExec.exec-sigop-faults-of {FS} e si sA) pe) (cong unread? (ArgOK.a-dec G))
      hS : exec-sigop-halts si sA ≡ false
      hS = trans (cong (λ e → AbstractExec.exec-sigop-halts-of {FS} e si sA) pe) (cong unread? (ArgOK.a-dec G))
      hT : LocState.halted T ≡ false
      hT = cong₂ (λ x y → x ∨ not y) hS gS
      fT : LocState.faulted T ≡ LocState.faulted sA
      fT = cong₂ (λ x y → x ∨ (not y ∨ LocState.faulted sA)) fS gS
      -- pure: no event
      lT : LocState.ev-log T ≡ LocState.ev-log sA
      lT = trans (cong (λ e → LocState.ev-log sA ++ AbstractExec.sigop-events-of {FS} e si sA) pe) (Data.List.Properties.++-identityʳ (LocState.ev-log sA))
      -- the answer in a register: memory as it was
      pT : ∀ l → readLoc T l ≡ readLoc sA l
      pT (AtStack f j)  = cong (λ z → LocState.stackMem z f j) (sigop-store-id si sA (proj₁ RC))
      pT (AtDynamic hl) = cong (λ z → LocState.heapMem z hl) (sigop-store-id si sA (proj₁ RC))

------------------------------------------------------------------------
-- ★ (D655) what is left of the residue: the words decode (typing); the target computes the body
-- inline (the instantiation, `Inst`, D656)
------------------------------------------------------------------------

module RegExOf (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; kind; k-reg; k-mem; k-none)
  open RegAns ldConst using (RegEx)
  open RegExAt ldConst B using (regEx)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro

  RegIn : Sig → List (StoredValue FS) → Set
  RegIn s ws = present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true

  private
    pure-of : ∀ {B′} (e : EffectShape B′) → E.pureE e ≡ true → e ≡ Pure
    pure-of Pure        _ = refl
    pure-of (Emits _)   ()
    pure-of (Halts _)   ()
    pure-of Answers     ()

    regk-of : ∀ {B′} (b : ST.Base ST.∅ₖ B′) → E.regK (E.kind b) ≡ true → kind b ≡ k-reg
    regk-of (ST.b-var {i = ()} _)
    regk-of ST.b-Int     _ = refl
    regk-of ST.b-Float   _ = refl
    regk-of ST.b-Unit    ()
    regk-of ST.b-Void    ()
    regk-of (ST.b-* _ _) ()
    regk-of (ST.b-+ _ _) ()

    just-of : ∀ {X : Set} (mx : Maybe X) → present mx ≡ true → Σ X λ x → mx ≡ just x
    just-of (just x) _ = x , refl
    just-of nothing  ()

  -- the register SigOp's residue over the rest of the emission's test (a pure body over words, its answer a
  -- register's; `regSig`'s and `regSigL`'s alike; the machine's own gate, `fs-rsig` at the emitted operands,
  -- is the flat run's, `RSigStep.rsig-run`)
  regEx-by : ∀ (s : Sig) ws m
           → (E.pureE (effect (Sig.info s)) ∧ E.wordsB (SigOpInfo.baseA (Sig.info s)) ∧ E.regK (E.kind (SigOpInfo.conB (Sig.info s)))) ≡ true
           → RegIn s ws → LocState.halted (Mem.loc m) ≡ false
           → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → length ws ≤ suc B
           → RegEx s ws m
  regEx-by s ws m r₁ pd hm bf le =
    let si = Sig.info s
        D  = just-of (decodeWs (SigOpInfo.baseA si) ws) pd
        pe = ∧-l (E.pureE (effect si)) r₁
        rk = ∧-r (E.wordsB (SigOpInfo.baseA si)) (∧-r (E.pureE (effect si)) r₁)
    in regEx s ws m {proj₁ (proj₁ D)} {proj₂ (proj₁ D)} (pure-of (effect si) pe) (regk-of (SigOpInfo.conB si) rk) (proj₂ D) hm bf le

  -- ★★ the register SigOp's residue at a running VCode state inside the frame
  regEx-of : ∀ (s : Sig) ws m → E.regSig s ≡ true → RegIn s ws
           → LocState.halted (Mem.loc m) ≡ false
           → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → length ws ≤ suc B
           → RegEx s ws m
  regEx-of s ws m rg = regEx-by s ws m (∧-r (E.inlOp (Sig.info s)) rg)

  -- ★ the machine's gate at a register SigOp of the emission's own test: inline at any operands
  rsig-inl : ∀ (I : Inst ro) (s : Sig) → E.regSig s ≡ true → ∀ ls → FrameSemantics.fs-rsig FS (Sig.info s) ls ≡ true
  rsig-inl I s rg ls = Inst.inl I (Sig.info s) ls (cong (_∨ RegOps.inlineL ro (Sig.info s) ls) (∧-l (E.inlOp (Sig.info s)) rg))

