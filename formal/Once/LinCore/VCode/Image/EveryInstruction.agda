-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.EveryInstruction (was `VImgQ`, T4b) — plan 0.159 (D743 item 7, the VCode image's shape
-- facts): ★ A PROPERTY OF EVERY INSTRUCTION OF THE EMITTED PROGRAM, by the
-- form each emission helper writes. `VCode.Emit.ImageFacts.CodeQ.QI` asks its property
-- of EVERY load and store; the image's facts the apex reads (no record word,
-- `EmittableI`, `AllocMinI`, a call's or a code word's target) hold of the
-- forms the emission writes, not of every form. `QR Q P` asks `Q` of each
-- form the emission writes (a load by its source's shape, a store by its
-- place's), and of the forms an instruction of the VCode decides (a cell's
-- size, a call's name, a code word's label, a sigop, a literal) only where
-- the VCode instruction has `P` (`AllF P`: every instruction of a function).
-- `progQ`: `Q` of every instruction of `progC mainF fs` past its start,
-- for ANY main and functions (no program is evaluated: D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.EveryInstruction (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; suc)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Data.List using (List; []; _∷_; _++_)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.Type using (fits-int)
import Data.Integer
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)
import Once.LinCore.VCode.Compile.Emit
import Once.SigOp.Info
import Once.LinCore.VCode.Emit.ImageFacts

------------------------------------------------------------------------
-- ★ every instruction of a code, of a function
------------------------------------------------------------------------

AllC : (VIns ℕ → Set) → VCode ℕ → Set
AllC P (i ⨾ c)             = P i × AllC P c
AllC P (jmp l as)          = ⊤
AllC P (brt t l₀ a₀ l₁ a₁) = ⊤
AllC P (ret xs)            = ⊤
AllC P leave               = ⊤

AllF : (VIns ℕ → Set) → VFun ℕ → Set
AllF P f = AllC P (VFun.entry f) × All (λ b → AllC P (VBlock.body b)) (VFun.blocks f)

-- a property every instruction has
allC-any : ∀ {P : VIns ℕ → Set} → (∀ i → P i) → ∀ c → AllC P c
allC-any p (i ⨾ c)             = p i , allC-any p c
allC-any p (jmp l as)          = tt
allC-any p (brt t l₀ a₀ l₁ a₁) = tt
allC-any p (ret xs)            = tt
allC-any p leave               = tt

allF-any : ∀ {P : VIns ℕ → Set} → (∀ i → P i) → ∀ f → AllF P f
allF-any p f = allC-any p (VFun.entry f) , Data.List.Relation.Unary.All.tabulate (λ {b} _ → allC-any p (VBlock.body b))

------------------------------------------------------------------------
-- ★ the forms the emission writes
------------------------------------------------------------------------

-- an operand the target takes as it stands (the emission's `okO`)
OpndOk : RegOps → ROpnd → Set
OpndOk ro (ro-reg _)  = ⊤
OpndOk ro (ro-at _ _) = RegOps.mem-opnd ro ≡ true
OpndOk ro (ro-lit _)  = RegOps.imm-opnd ro ≡ true

-- the conditions the emission writes: a tag's or a compare's, of an operand the target takes (decision B:
-- never the compare with 0, which `VCode.Compile.ZfJoin` writes in the file's image)
data EmitCond (ro : RegOps) : Cond → Set where
  ec-tag : ∀ r → EmitCond ro (cd-tag r)
  ec-cmp : ∀ o r x → OpndOk ro x → EmitCond ro (cd-cmp o r x)

module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro
    using (module InFun; Loc; lr; ls; moveL; movesL; pmSeq; pmOK; regSig; kind; Kind; k-reg; k-mem; k-none; bufOf; colOf; usesF; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)

  -- (`progC mainF fs` is its start, then this)
  tailOf : VFun ℕ → List (VFun ℕ) → AbstractTrace
  tailOf mainF fs = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF ++ funsC fs

  progC-tail : ∀ mainF fs → progC mainF fs ≡ instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ tailOf mainF fs
  progC-tail mainF fs = refl

  record QR (Q : AbstractInstr → Set) (P : VIns ℕ → Set) : Set₁ where
    field
      q-lreg  : ∀ a r → Q (instr-load (s-reg a) r)
      q-lslot : ∀ j r → Q (instr-load (s-word (p-slot j)) r)
      q-lat   : ∀ a j r → Q (instr-load (s-word (p-at a j)) r)
      q-lconst : ∀ n r → Q (instr-load (s-const fits-int (Data.Integer.+ n)) r)
      q-lads  : ∀ j r → Q (instr-load (s-addr-slot j) r)
      q-lada  : ∀ a j r → Q (instr-load (s-addr-at a j) r)
      q-ltag  : ∀ d t → P (vtag d t) → ∀ r → Q (instr-load (s-tag t) r)
      q-lcode : ∀ d ℓ → P (vcode d ℓ) → ∀ r → Q (instr-load (s-code ℓ) r)
      q-sslot : ∀ r j → Q (instr-store r (p-slot j))
      q-sat   : ∀ r a j → Q (instr-store r (p-at a j))
      -- (its register: any where the target's allocator writes any, else Output)
      q-alloc : ∀ d j → P (valloc d j) → ∀ r {a : RegOps.alloc-any ro ≡ false → r ≡ Output} → Q (instr-alloc-heap r j)
      q-free  : ∀ p j → P (vfree p j) → Q (instr-free-heap j)
      q-chain : ∀ f l j → P (vfreec f l j) → Q (instr-free-chain j)
      q-op    : ∀ op → Q (instr-reg-op op)
      q-sig   : ∀ s as rs → P (vop s as rs) → Q (instr-sigop (Sig.info s))
      q-lit   : ∀ {b} d (v : Lit b) → P (vlit d v) → Q (ldConst v)
      q-call  : ∀ f as rs → P (vcall f as rs) → Q (instr-ctrl (c-call-fn f))
      q-cc    : ∀ c w as rs → P (vcallc c w as rs) → Q instr-call-closure
      q-sv    : Q instr-save-closure-reg
      q-jmp   : ∀ ℓ → Q (instr-ctrl (c-jmp ℓ))
      q-br    : ∀ r z ℓ {c : EmitCond ro r} → Q (instr-ctrl (c-branch-reg r z ℓ))
      q-lab   : ∀ ℓ → Q (instr-ctrl (c-label ℓ))
      q-ret   : ∀ n → Q (instr-ctrl (c-ret n))
      q-lv    : Q (instr-ctrl c-leave)
      q-ent   : ∀ e n → Q (instr-ctrl (c-entry e n))

  private
    true≢false : true ≡ false → ⊥
    true≢false ()

  module _ {Q : AbstractInstr → Set} {P : VIns ℕ → Set} (R : QR Q P) where
    open QR R

    iteQ : ∀ b {xs ys : AbstractTrace} → All Q xs → All Q ys → All Q (if b then xs else ys)
    iteQ true  p q = p
    iteQ false p q = q

    ite1 : ∀ b {x y : AbstractInstr} → Q x → Q y → Q (if b then x else y)
    ite1 true  p q = p
    ite1 false p q = q

    -- a move, location to location
    moveQ : ∀ m → All Q (moveL m)
    moveQ (lr i , lr j) = q-lreg _ _ ∷ []
    moveQ (lr i , ls j) = q-sslot _ _ ∷ []
    moveQ (ls i , lr j) = q-lslot _ _ ∷ []
    moveQ (ls i , ls j) = q-lslot _ _ ∷ q-sslot _ _ ∷ []

    movesLQ : ∀ q → All Q (movesL q)
    movesLQ []      = []
    movesLQ (m ∷ q) = ++⁺ (moveQ m) (movesLQ q)

    module In (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
      open InFun owner B fb col us
      private
        module CQ = Once.LinCore.VCode.Emit.ImageFacts.CodeQ fmt {FS} ldConst k ro owner B fb col us

      getQ : ∀ r n → Q (get r n)
      getQ r n = ite1 (inReg n) (q-lreg _ _) (q-lslot _ _)

      putQ : ∀ n → All Q (put n)
      putQ n = iteQ (inReg n) (q-lreg _ _ ∷ []) (q-sslot _ _ ∷ [])

      intoQ : ∀ n s → (∀ r → Q (instr-load s r)) → All Q (into n s)
      intoQ n s qs = iteQ (inReg n) (qs _ ∷ []) (qs _ ∷ q-sslot _ _ ∷ [])

      toSlotQ : ∀ n j → All Q (toSlot n j)
      toSlotQ n j = iteQ (inReg n) (q-sslot _ _ ∷ []) (q-lslot _ _ ∷ q-sslot _ _ ∷ [])

      fromSlotQ : ∀ j n → All Q (fromSlot j n)
      fromSlotQ j n = intoQ n _ (λ _ → q-lslot _ _)

      toBufQ : ∀ j ns → All Q (toBuf j ns)
      toBufQ j []       = []
      toBufQ j (n ∷ ns) = ++⁺ (toSlotQ n j) (toBufQ (suc j) ns)

      fromBufQ : ∀ j ns → All Q (fromBuf j ns)
      fromBufQ j []       = []
      fromBufQ j (n ∷ ns) = ++⁺ (fromSlotQ j n) (fromBufQ (suc j) ns)

      -- a name as a pointer base, then code at the base's register
      baseR : ∀ n (F : AbstractReg → AbstractTrace) → (∀ r → All Q (F r)) → All Q (proj₁ (base n) ++ F (proj₂ (base n)))
      baseR n F f = go (inReg n)
        where
          pr : AbstractTrace → AbstractReg → AbstractTrace × AbstractReg
          pr = _,_
          go : ∀ b → All Q (proj₁ (if b then pr [] (gp n) else pr (restore-input (sl n) ∷ []) Input1)
                            ++ F (proj₂ (if b then pr [] (gp n) else pr (restore-input (sl n) ∷ []) Input1)))
          go true  = f (gp n)
          go false = q-lslot _ _ ∷ f Input1

      -- a jump's moves: the checked sequence, or the buffer
      movesQ : ∀ ps l as → All Q (movesTo ps l as)
      movesQ ps l as = iteQ (pmOK (pairsA as (ps l)) (pmSeq (pairsL as (ps l))))
                            (movesLQ (pmSeq (pairsL as (ps l))))
                            (++⁺ (toBufQ 0 (proj₁ (differ as (ps l)))) (fromBufQ 0 (proj₂ (differ as (ps l)))))

      gotoQ : ∀ nx l → All Q (goto nx l)
      gotoQ nx l = iteQ (l Data.Nat.≡ᵇ nx) [] (q-jmp _ ∷ [])

      jumpQ : ∀ ps nx l as → All Q (jumpTo ps nx l as)
      jumpQ ps nx l as = ++⁺ (movesQ ps l as) (gotoQ nx l)

      -- a sigop through the buffer
      argCQ : ∀ kd as → All Q (argC kd as)
      argCQ k-reg  (a ∷ as) = getQ Input1 a ∷ []
      argCQ k-reg  []       = q-lads _ _ ∷ q-lreg _ _ ∷ []
      argCQ k-mem  as       = q-lads _ _ ∷ q-lreg _ _ ∷ []
      argCQ k-none as       = q-lads _ _ ∷ q-lreg _ _ ∷ []

      ansCQ : ∀ kd a → All Q (ansC kd a)
      ansCQ k-mem  a = q-lads _ _ ∷ []
      ansCQ k-reg  a = []
      ansCQ k-none a = []

      outCQ : ∀ kd a rs → All Q (outC kd a rs)
      outCQ k-reg  a (r ∷ rs) = putQ r
      outCQ k-reg  a []       = []
      outCQ k-mem  a rs       = fromBufQ a rs
      outCQ k-none a rs       = []

      callAreaQ : ∀ as → All Q (callArea as)
      callAreaQ as = ++⁺ (toBufQ 0 as) (q-lads _ _ ∷ q-lreg _ _ ∷ [])

      -- (D778) words through the registers: the checked parallel move, or the buffer
      toRegsQ : ∀ ns → All Q (namesToRegs ns)
      toRegsQ ns = iteQ (pmOK (toRegsP 0 ns) (pmSeq (dropSame (toRegsP 0 ns)))) (movesLQ (pmSeq (dropSame (toRegsP 0 ns))))
                        (++⁺ (toBufQ 0 ns) (movesLQ (bufPairs 0 (Data.List.length ns))))

      fromRegsQ : ∀ rs → All Q (regsToNames rs)
      fromRegsQ rs = iteQ (pmOK (fromRegsP 0 rs) (pmSeq (dropSame (fromRegsP 0 rs)))) (movesLQ (pmSeq (dropSame (fromRegsP 0 rs))))
                          (++⁺ (movesLQ (regPairs 0 (Data.List.length rs))) (fromBufQ 0 rs))

      areaQ : ∀ r → All Q (areaIf r)
      areaQ true  = []
      areaQ false = q-lads _ _ ∷ q-lreg _ _ ∷ []

      callPassQ : ∀ as rs → All Q (callPass as rs)
      callPassQ as rs = iteQ (inRegsN (Data.List.length as)) (++⁺ (toRegsQ as) (areaQ (inRegsN (Data.List.length rs)))) (callAreaQ as)

      callBackQ : ∀ rs → All Q (callBack rs)
      callBackQ rs = iteQ (inRegsN (Data.List.length rs)) (fromRegsQ rs) (fromBufQ 0 rs)

      vopBufQ : ∀ s as rs → P (vop s as rs) → All Q (vopBuf s as rs)
      vopBufQ s as rs ps =
        ++⁺ (toBufQ 0 as) (++⁺ (argCQ kA as) (++⁺ (ansCQ kB (Data.List.length as)) (q-sig s as rs ps ∷ outCQ kB (Data.List.length as) rs)))
        where
          kA = kind (Once.SigOp.Info.SigOpInfo.baseA (Sig.info s))
          kB = kind (Once.SigOp.Info.SigOpInfo.conB (Sig.info s))

      -- the operands' loads (D628, D635/D637)
      consRQ : ∀ r t mx {c ars} → All Q t → (∀ {c′ ars′} → mx ≡ just (c′ , ars′) → All Q c′) → consR r t mx ≡ just (c , ars) → All Q c
      consRQ r t (just (c′ , rs′)) qt kq refl = ++⁺ qt (kq refl)
      consRQ r t nothing           qt kq ()

      -- a known operand's load: a register, a word at a base, or (f610a6486's immediate) a literal
      srcQ : ∀ o r → Q (instr-load (srcO o) r)
      srcQ (ro-reg a)  r = q-lreg _ _
      srcQ (ro-at a j) r = q-lat _ _ _
      srcQ (ro-lit n)  r = q-lconst _ _

      opRegsQ : ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → All Q c
      opAtQ   : ∀ mf mo a free as {c ars} → opAt mf mo a free as ≡ just (c , ars) → All Q c
      opKnQ   : ∀ mf b o free as {c ars} → opKn mf b o free as ≡ just (c , ars) → All Q c
      opLdQ   : ∀ mf src → (∀ r → Q (instr-load src r)) → ∀ free as {c ars} → opLd mf src free as ≡ just (c , ars) → All Q c
      opRegsQ mf free []       refl = []
      opRegsQ mf free (a ∷ as) e    = opAtQ mf (mf a) a free as e
      opAtQ mf (just o)        a free as e = opKnQ mf (okO o) o free as e
      opAtQ mf nothing         a free as e = go (inReg a) e
        where
          go : ∀ b {c ars} → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
             → All Q c
          go true  e′ = consRQ (ro-reg (gp a)) [] (opRegs mf free as) [] (opRegsQ mf free as) e′
          go false e′ = opLdQ mf (s-word (p-slot (sl a))) (λ _ → q-lslot _ _) free as e′
      opKnQ mf true  o free as e = consRQ o [] (opRegs mf free as) [] (opRegsQ mf free as) e
      opKnQ mf false o free as e = opLdQ mf (srcO o) (srcQ o) free as e
      opLdQ mf src qs []       as ()
      opLdQ mf src qs (f ∷ fs) as e = consRQ (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as) (qs f ∷ []) (opRegsQ mf fs as) e

      -- …and the operands they leave: each one the target takes
      consRK : ∀ r t mx {c ars} → OpndOk ro r → (∀ {c′ ars′} → mx ≡ just (c′ , ars′) → All (OpndOk ro) ars′)
             → consR r t mx ≡ just (c , ars) → All (OpndOk ro) ars
      consRK r t (just (c′ , rs′)) ok kq refl = ok ∷ kq refl
      consRK r t nothing           ok kq ()

      okK : ∀ o → okO o ≡ true → OpndOk ro o
      okK (ro-reg _)  e = tt
      okK (ro-at _ _) e = e
      okK (ro-lit _)  e = e

      opRegsK : ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → All (OpndOk ro) ars
      opAtK   : ∀ mf mo a free as {c ars} → opAt mf mo a free as ≡ just (c , ars) → All (OpndOk ro) ars
      opRgK   : ∀ mf b a free as {c ars} → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
              → All (OpndOk ro) ars
      opKnK   : ∀ mf b o free as {c ars} → okO o ≡ b → opKn mf b o free as ≡ just (c , ars) → All (OpndOk ro) ars
      opLdK   : ∀ mf src free as {c ars} → opLd mf src free as ≡ just (c , ars) → All (OpndOk ro) ars
      opRegsK mf free []       refl = []
      opRegsK mf free (a ∷ as) e    = opAtK mf (mf a) a free as e
      opAtK mf (just o)        a free as e = opKnK mf (okO o) o free as refl e
      opAtK mf nothing         a free as e = opRgK mf (inReg a) a free as e
      opRgK mf true  a free as e = consRK (ro-reg (gp a)) [] (opRegs mf free as) tt (opRegsK mf free as) e
      opRgK mf false a free as e = opLdK mf (s-word (p-slot (sl a))) free as e
      opKnK mf true  o free as ob e = consRK o [] (opRegs mf free as) (okK o ob) (opRegsK mf free as) e
      opKnK mf false o free as ob e = opLdK mf (srcO o) free as e
      opLdK mf src []       as ()
      opLdK mf src (f ∷ fs) as e = consRK (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as) tt (opRegsK mf fs as) e

      second : ∀ {x y xs} → All (OpndOk ro) (x ∷ y ∷ xs) → OpndOk ro y
      second (_ ∷ k ∷ _) = k

      vopRegQ : ∀ s as rs mx → P (vop s as rs) → (∀ {c ars} → mx ≡ just (c , ars) → All Q c) → All Q (vopReg s as rs mx)
      vopRegQ s as []            mx                ps kq = vopBufQ s as [] ps
      vopRegQ s as (r ∷ [])      nothing           ps kq = vopBufQ s as (r ∷ []) ps
      vopRegQ s as (r ∷ [])      (just (c , ars))  ps kq = ++⁺ (kq refl) (iteQ (inReg r) (q-op _ ∷ []) (q-op _ ∷ q-sslot _ _ ∷ []))
      vopRegQ s as (r ∷ r′ ∷ rs) mx                ps kq = vopBufQ s as (r ∷ r′ ∷ rs) ps

      -- (the fused one: its sigop on registers, no buffer)
      vopRegJ : ∀ s as r c ars → All Q c → All Q (vopReg s as (r ∷ []) (just (c , ars)))
      vopRegJ s as r c ars qc = ++⁺ qc (iteQ (inReg r) (q-op _ ∷ []) (q-op _ ∷ q-sslot _ _ ∷ []))

      -- an allocation: into its name's register only where the target's allocator writes any
      allocQ : ∀ d j → P (valloc d j) → ∀ any b → RegOps.alloc-any ro ≡ any
             → All Q (if any Data.Bool.∧ b then instr-alloc-heap (gp d) j ∷ [] else instr-alloc-heap Output j ∷ put d)
      allocQ d j pi true  true  e = q-alloc d j pi (gp d) {λ n → ⊥-elim (true≢false (trans (sym e) n))} ∷ []
      allocQ d j pi true  false e = q-alloc d j pi Output {λ _ → refl} ∷ putQ d
      allocQ d j pi false b     e = q-alloc d j pi Output {λ _ → refl} ∷ putQ d

      -- ★ an instruction's code
      movQ : ∀ d s → All Q (insC (vmov d s))
      movQ d s = iteQ (locN s Data.Nat.≡ᵇ locN d) []
                      (iteQ (inReg s) (iteQ (inReg d) (q-lreg _ _ ∷ []) (q-sslot _ _ ∷ [])) (intoQ d _ (λ _ → q-lslot _ _)))

      insQ : ∀ i → P i → All Q (insC i)
      insQ (vmov d s)         pi = movQ d s
      insQ (vld d p j)        pi = baseR p (λ r → into d (s-word (p-at r j))) (λ r → intoQ d _ (λ _ → q-lat _ _ _))
      insQ (vst p j s)        pi = baseR p (λ r → if inReg s then instr-store (gp s) (p-at r j) ∷ [] else load-from-slot (sl s) ∷ instr-store Output (p-at r j) ∷ [])
                                     (λ r → iteQ (inReg s) (q-sat _ _ _ ∷ []) (q-lslot _ _ ∷ q-sat _ _ _ ∷ []))
      insQ (vaddr d p j)      pi = baseR p (λ r → into d (s-addr-at r j)) (λ r → intoQ d _ (λ _ → q-lada _ _ _))
      insQ (valloc d j)       pi = allocQ d j pi (RegOps.alloc-any ro) (inReg d) refl
      insQ (vfree p j)        pi = getQ Input1 p ∷ q-free p j pi ∷ []
      insQ (vfreec f l j)     pi = getQ Output f ∷ getQ Input1 l ∷ q-chain f l j pi ∷ []
      insQ (vlit d v)         pi = q-lit d v pi ∷ putQ d
      insQ (vtag d t)         pi = intoQ d _ (q-ltag d t pi)
      insQ (vcode d ℓ)        pi = intoQ d _ (q-lcode d ℓ pi)
      insQ (vop s as rs)      pi = iteQ (regSig s) (vopRegQ s as rs _ pi (opRegsQ noMem (spillFor s (litsM noMem as)) as)) (vopBufQ s as rs pi)
      insQ (vnz d s)          pi = getQ Output s ∷ q-op _ ∷ putQ d
      insQ (vz d s)           pi = getQ Output s ∷ q-op _ ∷ putQ d
      insQ (vcall f as rs)    pi = ++⁺ (callPassQ as rs) (q-call f as rs pi ∷ callBackQ rs)
      insQ (vcallc c w as rs) pi = getQ Input1 c ∷ q-lada _ _ _ ∷ q-lreg _ _ ∷ q-sv ∷ ++⁺ (callPassQ as rs) (q-cc c w as rs pi ∷ callBackQ rs)

      testQ : ∀ t → All Q (testC t)
      testQ t = iteQ (inReg t) [] (q-lslot _ _ ∷ [])

      -- a branch on a prefix's condition (a tested name, or a fused compare)
      brtKQ : ∀ nx m pre bj l₀ l₁ J₀ J₁ → All Q pre → (∀ z ℓ → Q (bj z ℓ)) → All Q J₀ → All Q J₁
            → All Q (proj₁ (brtK nx m pre bj l₀ l₁ J₀ J₁))
      brtKQ nx m pre bj l₀ l₁ []       []       qp qb Q₀ Q₁ = ++⁺ qp (iteQ (l₀ Data.Nat.≡ᵇ nx) (qb _ _ ∷ []) (qb _ _ ∷ gotoQ nx l₁))
      brtKQ nx m pre bj l₀ l₁ []       (j ∷ js) qp qb Q₀ Q₁ = ++⁺ qp (qb _ _ ∷ ++⁺ Q₁ (gotoQ nx l₁))
      brtKQ nx m pre bj l₀ l₁ (i ∷ is) []       qp qb Q₀ Q₁ = ++⁺ qp (qb _ _ ∷ ++⁺ Q₀ (gotoQ nx l₀))
      brtKQ nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) qp qb Q₀ Q₁ = ++⁺ qp (qb _ _ ∷ ++⁺ Q₁ (q-jmp _ ∷ q-lab _ ∷ ++⁺ Q₀ (gotoQ nx l₀)))

      brtQ : ∀ nx m t l₀ l₁ J₀ J₁ → All Q J₀ → All Q J₁ → All Q (proj₁ (brtC nx m t l₀ l₁ J₀ J₁))
      brtQ nx m t l₀ l₁ J₀ J₁ = brtKQ nx m (testC t) (br t) l₀ l₁ J₀ J₁ (testQ t) (λ z ℓ → q-br _ z ℓ {ec-tag _})

      retOutQ : ∀ j xs → All Q (retOut j xs)
      retOutQ j []       = []
      retOutQ j (n ∷ ns) = ++⁺ (iteQ (inReg n) (q-sat _ _ _ ∷ []) (q-lslot _ _ ∷ q-sat _ _ _ ∷ [])) (retOutQ (suc j) ns)

      -- ★★ a code
      codeQ : ∀ ps nx m c → AllC P c → All Q (proj₁ (codeC ps nx m c))
      viewQ : ∀ ps nx m c → AllC P c → CQ.CodeV ps nx m c → All Q (proj₁ (codeC ps nx m c))
      codeQ ps nx m (i ⨾ c)             a = viewQ ps nx m (i ⨾ c) a (CQ.codeV ps nx m i c)
      codeQ ps nx m (jmp l as)          a = jumpQ ps nx l as
      codeQ ps nx m (brt t l₀ a₀ l₁ a₁) a = brtQ nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (movesQ ps l₀ a₀) (movesQ ps l₁ a₁)
      codeQ ps nx m (ret xs)            a = ++⁺ (iteQ (inRegsN (Data.List.length xs)) (toRegsQ xs) (q-lslot _ _ ∷ retOutQ 0 xs)) (q-ret _ ∷ [])
      codeQ ps nx m leave               a = q-lv ∷ []
      viewQ ps nx m .(i ⨾ c) (pi , a) (CQ.v-seq i c e) = subst (λ r → All Q (proj₁ r)) (sym e) (++⁺ (insQ i pi) (codeQ ps nx m c a))
      viewQ ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) (pi , (po , a)) (CQ.v-reg i s as r c mf cc ars eo e) =
        subst (λ r′ → All Q (proj₁ r′)) (sym e)
              (++⁺ (vopRegJ s as r cc ars (opRegsQ _ _ as eo)) (codeQ ps nx m c a))
      viewQ ps nx m .(i ⨾ c) (pi , a) (CQ.v-jmp i c b l as ar e) =
        subst (λ r′ → All Q (proj₁ r′)) (sym e) (++⁺ (iteQ b [] (insQ i pi)) (jumpQ ps nx l as))
      viewQ ps nx m .(i ⨾ c) (pi , a) (CQ.v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) =
        subst (λ r′ → All Q (proj₁ r′)) (sym e)
              (brtKQ nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (opRegsQ mf spillRegs as eo) (λ z ℓ → q-br _ z ℓ {ec-cmp _ _ _ (second (opRegsK mf spillRegs as eo))})
                     (movesQ ps l₀ a₀) (movesQ ps l₁ a₁))

      -- ★ the blocks, the parameters' copy-in, a body
      blocksQ : ∀ ps l m bs → All (λ b → AllC P (VBlock.body b)) bs → All Q (blocksC ps l m bs)
      blocksQ ps l m []       []       = []
      blocksQ ps l m (b ∷ bs) (a ∷ as) = q-lab _ ∷ ++⁺ (codeQ ps (suc l) m (VBlock.body b) a) (blocksQ ps (suc l) _ bs as)

      paramsQ : ∀ j ns → All Q (paramsIn j ns)
      paramsQ j []       = []
      paramsQ j (n ∷ ns) = ++⁺ (intoQ n _ (λ _ → q-lat _ _ _)) (paramsQ (suc j) ns)

      entryQ : ∀ prs → All Q (if inRegsN (Data.List.length prs) then regsToNames prs else paramsIn 0 prs)
      entryQ prs = iteQ (inRegsN (Data.List.length prs)) (fromRegsQ prs) (paramsQ 0 prs)

      bodyQ : ∀ f → AllF P f → All Q (bodyC f)
      bodyQ f (ae , ab) = ++⁺ (codeQ _ 0 _ (VFun.entry f) ae) (blocksQ _ 0 _ (VFun.blocks f) ab)

    -- ★★ a function, the functions, the program past its start
    saveQ : ∀ b B → All Q (saveIf b B)
    saveQ true  B = []
    saveQ false B = q-lreg _ _ ∷ q-sslot _ _ ∷ []

    funQ : ∀ f → AllF P f → All Q (funC f)
    funQ f a = q-ent _ _ ∷ ++⁺ (saveQ (inRegsN (retsF f)) (bufOf f))
               (++⁺ (In.entryQ (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (VFun.params f))
                     (In.bodyQ (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f a))

    funsQ : ∀ fs → All (AllF P) fs → All Q (funsC fs)
    funsQ []       []       = []
    funsQ (f ∷ fs) (a ∷ as) = ++⁺ (funQ f a) (funsQ fs as)

    progQ : ∀ mainF fs → AllF P mainF → All (AllF P) fs → All Q (tailOf mainF fs)
    progQ mainF fs am afs = ++⁺ (In.bodyQ (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF am) (funsQ fs afs)
