-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.EveryInstruction (was `EmitForms`, T4b) — plan 0.159 (D743 item 7, the VCode image's
-- shape facts): ★ WHAT THE EMISSION WRITES, as data. Every instruction of an emitted code is one of these forms:
--   * `Plain`: a load, a store, a register op — nothing to say of it but that it is there;
--   * `SForm P`: a VCode instruction's own, with what is known of that instruction (`P`, a predicate on `VIns`):
--     a cell's size, a tag, a callee;
--   * `BForm P L`: a body's: those, the jumps, branches (`EmitCond`) and returns, and a label `L` holds of;
--   * `PForm P L`: a program's: those and the functions' entries.
-- One proof (`progF`, by `VCode.Emit.View`'s induction over an emitted code) for ANY main and functions (no
-- program evaluated, D700); a fact of the image's instructions is a function on the forms, mapped over it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.EveryInstruction (fmt : TargetNum) {FS : FrameSemantics} where

import Once.Spec.Name
open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Once.LinCore.VCode.Compile.Alloc fmt using (argBase)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Type using (FitsInReg; fits-int)
open import Once.Semantics.Machine using (LitPayload)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.CCC.Machine.SMCore
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
import Once.LinCore.Compile.Loader
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.View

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

-- over the instructions: a consequence, two facts together
allC-map : ∀ {P Q : VIns ℕ → Set} → (∀ i → P i → Q i) → ∀ c → AllC P c → AllC Q c
allC-map h (i ⨾ c)             (p , a) = h i p , allC-map h c a
allC-map h (jmp l as)          a       = tt
allC-map h (brt t l₀ a₀ l₁ a₁) a       = tt
allC-map h (ret xs)            a       = tt
allC-map h leave               a       = tt

allF-map : ∀ {P Q : VIns ℕ → Set} → (∀ i → P i → Q i) → ∀ f → AllF P f → AllF Q f
allF-map h f (ae , ab) = allC-map h (VFun.entry f) ae , Data.List.Relation.Unary.All.map (λ {b} → allC-map h (VBlock.body b)) ab

allC-zip : ∀ {P Q : VIns ℕ → Set} c → AllC P c → AllC Q c → AllC (λ i → P i × Q i) c
allC-zip (i ⨾ c)             (p , a) (q , b) = (p , q) , allC-zip c a b
allC-zip (jmp l as)          a       b       = tt
allC-zip (brt t l₀ a₀ l₁ a₁) a       b       = tt
allC-zip (ret xs)            a       b       = tt
allC-zip leave               a       b       = tt

allF-zip : ∀ {P Q : VIns ℕ → Set} f → AllF P f → AllF Q f → AllF (λ i → P i × Q i) f
allF-zip f (a , as) (b , bs) =
  allC-zip (VFun.entry f) a b , Data.List.Relation.Unary.All.zipWith (λ {x} (p , q) → allC-zip (VBlock.body x) p q) (as , bs)

-- nothing asked of the instructions
Any : VIns ℕ → Set
Any _ = ⊤

anyC : ∀ c → AllC Any c
anyC = allC-any (λ _ → tt)

anyF : ∀ f → AllF Any f
anyF = allF-any (λ _ → tt)

anyFs : ∀ fs → All (AllF Any) fs
anyFs fs = Data.List.Relation.Unary.All.tabulate (λ {f} _ → anyF f)

------------------------------------------------------------------------
-- ★ a literal's load, the machine's
------------------------------------------------------------------------

LdC : (∀ {b} → Lit b → AbstractInstr) → Set
LdC ldConst = ∀ {b} (v : Lit b) → Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x

ld-loader : LdC Once.LinCore.Compile.Loader.ldConst
ld-loader {int}   v = _ , _ , v , refl
ld-loader {float} v = _ , _ , v , refl

------------------------------------------------------------------------
-- ★ the forms the emission writes
------------------------------------------------------------------------

-- an operand the target takes as it stands (the emission's `okO`)
OpndOk : RegOps → ROpnd → Set
OpndOk ro (ro-reg _)  = ⊤
OpndOk ro (ro-at _ _) = RegOps.mem-opnd ro ≡ true
OpndOk ro (ro-lit _)  = RegOps.imm-opnd ro ≡ true

-- the conditions the emission writes: a tag's, a compare's of an operand the target takes, a word's where it lies
-- (decision B: never the compare with 0, which `VCode.Compile.ZfJoin` writes in the file's image)
data EmitCond (ro : RegOps) : Cond → Set where
  ec-tag : ∀ r → EmitCond ro (cd-tag r)
  ec-cmp : ∀ o r x → OpndOk ro x → EmitCond ro (cd-cmp o r x)
  ec-mem : ∀ r j → RegOps.mem-opnd ro ≡ true → EmitCond ro (cd-mem r j)

data Plain : AbstractInstr → Set where
  p-lreg  : ∀ a r → Plain (instr-load (s-reg a) r)
  p-lslot : ∀ j r → Plain (instr-load (s-word (p-slot j)) r)
  p-lat   : ∀ a j r → Plain (instr-load (s-word (p-at a j)) r)
  p-const : ∀ {A} (p : FitsInReg A) (x : LitPayload p) r → Plain (instr-load (s-const p x) r)
  p-lads  : ∀ j r → Plain (instr-load (s-addr-slot j) r)
  p-lada  : ∀ a j r → Plain (instr-load (s-addr-at a j) r)
  p-sslot : ∀ r j → Plain (instr-store r (p-slot j))
  p-sat   : ∀ r a j → Plain (instr-store r (p-at a j))
  p-op    : ∀ op → Plain (instr-reg-op op)
  p-sv    : Plain instr-save-closure-reg

-- the pushes and the pop of a tree walk
data StackOf : VIns ℕ → FlatCtrl → Set where
  so-push  : ∀ s r → StackOf (vpush s) (c-push r)
  so-pushz : ∀ p j r → StackOf (vpushz p j) (c-push-at r j)
  so-keep  : ∀ s r → StackOf (vkeep s) (c-keep r)
  so-pop   : ∀ d r → StackOf (vpop d) (c-pop r)

-- an allocation from a loop's held free list, a check of the arena's room
data ListOf : VIns ℕ → ListOp → Set where
  lo-take  : ∀ d j r → ListOf (vtake d j) (l-take r j)
  lo-give  : ∀ s j r → ListOf (vgive s j) (l-give r j)
  lo-bump  : ∀ d j r → ListOf (vbump d j) (l-bump r j)
  lo-bumpt : ∀ d j r → ListOf (vbumpt d j) (l-bumpt r j)
  lo-fits  : ListOf vfits l-fits
  lo-room  : ∀ n → ListOf (vroom n) (l-room n)

data SForm (ro : RegOps) (P : VIns ℕ → Set) : AbstractInstr → Set where
  x-plain : ∀ {i} → Plain i → SForm ro P i
  x-tag   : ∀ {d t} → P (vtag d t) → ∀ r → SForm ro P (instr-load (s-tag t) r)
  x-code  : ∀ {d ℓ} → P (vcode d ℓ) → ∀ r → SForm ro P (instr-load (s-code ℓ) r)
  -- (its register: any where the target's allocator writes any, else Output)
  x-alloc : ∀ {d j} → P (valloc d j) → ∀ r → (RegOps.alloc-any ro ≡ false → r ≡ Output) → SForm ro P (instr-alloc-heap r j)
  x-free  : ∀ {p j} → P (vfree p j) → ∀ cf cl → SForm ro P (instr-free-chain j cf cl)
  x-chain : ∀ {f l j} → P (vfreec f l j) → ∀ cf cl → SForm ro P (instr-free-chain j cf cl)
  x-sig   : ∀ {s as rs} → P (vop s as rs) → SForm ro P (instr-sigop (Sig.info s))
  x-fn    : ∀ {f as rs} → P (vcall f as rs) → SForm ro P (instr-ctrl (c-call-fn f))
  x-top   : ∀ {f as rs} → P (vcallt f as rs) → SForm ro P (instr-ctrl (c-call-top f))
  x-clos  : ∀ {c w as rs} → P (vcallc c w as rs) → SForm ro P instr-call-closure
  x-stack : ∀ {i c} → P i → StackOf i c → SForm ro P (instr-ctrl c)
  x-list  : ∀ {i o} → P i → ListOf i o → SForm ro P (instr-list o)

data BForm (ro : RegOps) (P : VIns ℕ → Set) (L : LabelId → Set) : AbstractInstr → Set where
  x-s    : ∀ {i} → SForm ro P i → BForm ro P L i
  x-jmp  : ∀ ℓ → BForm ro P L (instr-ctrl (c-jmp ℓ))
  x-br   : ∀ {cd} → EmitCond ro cd → ∀ z ℓ → BForm ro P L (instr-ctrl (c-branch-reg cd z ℓ))
  x-ret  : ∀ n → BForm ro P L (instr-ctrl (c-ret n))
  x-lv   : BForm ro P L (instr-ctrl c-leave)
  x-lab  : ∀ {ℓ} → L ℓ → BForm ro P L (instr-ctrl (c-label ℓ))

data PForm (ro : RegOps) (P : VIns ℕ → Set) : AbstractInstr → Set where
  x-b   : ∀ {i} → BForm ro P (λ _ → ⊤) i → PForm ro P i
  x-ent : ∀ e n → PForm ro P (instr-ctrl (c-entry e n))

-- what a branch on either side of a Boolean holds
ite : ∀ {Q : AbstractInstr → Set} b {xs ys : AbstractTrace} → All Q xs → All Q ys → All Q (if b then xs else ys)
ite true  p q = p
ite false p q = q

ite1 : ∀ {Q : AbstractInstr → Set} b {x y : AbstractInstr} → Q x → Q y → Q (if b then x else y)
ite1 true  p q = p
ite1 false p q = q

------------------------------------------------------------------------
-- ★★ at the emission
------------------------------------------------------------------------

module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro
    using (module InFun; Loc; lr; ls; lo; moveL; movesL; pmSeq; pmOK; regSig; kind; Kind; k-reg; k-mem; k-none; bufOf; usesF; inRegsN; argsInRegs; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; regFramed; setF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)

  -- (`progC mainF fs` is its start, then this)
  tailOf : VFun ℕ → List (VFun ℕ) → AbstractTrace
  tailOf mainF fs = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF ++ funsC fs

  progC-tail : ∀ mainF fs → progC mainF fs ≡ instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ tailOf mainF fs
  progC-tail mainF fs = refl

  -- a move, location to location
  moveF : ∀ m → All Plain (moveL m)
  moveF (lr i , lr j) = p-lreg _ _ ∷ []
  moveF (lr i , ls j) = p-sslot _ _ ∷ []
  moveF (ls i , lr j) = p-lslot _ _ ∷ []
  moveF (ls i , ls j) = p-lslot _ _ ∷ p-sslot _ _ ∷ []
  moveF (lr i , lo)   = p-lreg _ _ ∷ []
  moveF (ls i , lo)   = p-lslot _ _ ∷ []
  moveF (lo , lr j)   = p-lreg _ _ ∷ []
  moveF (lo , ls j)   = p-sslot _ _ ∷ []
  moveF (lo , lo)     = []

  movesF : ∀ q → All Plain (movesL q)
  movesF []      = []
  movesF (m ∷ q) = ++⁺ (moveF m) (movesF q)

  -- the area's address kept
  saveF : ∀ b B → All Plain (saveIf b B)
  saveF true  B = []
  saveF false B = p-lreg _ _ ∷ p-sslot _ _ ∷ []

  module In (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
    open InFun owner B fb col us
    open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (Br; b-tag; b-cmp; b-mem; brI; tagT; Ways; codeI)

    getF : ∀ r n → Plain (get r n)
    getF r n = ite1 {Plain} (inReg n) (p-lreg _ _) (p-lslot _ _)

    putF : ∀ n → All Plain (put n)
    putF n = ite (inReg n) (p-lreg _ _ ∷ []) (p-sslot _ _ ∷ [])

    toSlotF : ∀ n j → All Plain (toSlot n j)
    toSlotF n j = ite (inReg n) (p-sslot _ _ ∷ []) (p-lslot _ _ ∷ p-sslot _ _ ∷ [])

    toBufF : ∀ j ns → All Plain (toBuf j ns)
    toBufF j []       = []
    toBufF j (n ∷ ns) = ++⁺ (toSlotF n j) (toBufF (suc j) ns)

    -- a source's word into a name: any property of its load, and of a store into a slot
    intoG : ∀ {Q : AbstractInstr → Set} → (∀ {i} → Plain i → Q i) → ∀ n s → (∀ r → Q (instr-load s r)) → All Q (into n s)
    intoG pl n s q = ite (inReg n) (q _ ∷ []) (q _ ∷ pl (p-sslot _ _) ∷ [])

    intoF : ∀ n s → (∀ r → Plain (instr-load s r)) → All Plain (into n s)
    intoF = intoG (λ p → p)

    litF : ∀ {b} n (v : Lit b) → All Plain (litInto n (ldConst v))
    litF n v = subst (λ i → All Plain (litInto n i)) (sym (proj₂ (proj₂ (proj₂ (ld v))))) (intoF n _ (p-const _ _))

    fromBufF : ∀ j ns → All Plain (fromBuf j ns)
    fromBufF j []       = []
    fromBufF j (n ∷ ns) = ++⁺ (intoF n _ (p-lslot j)) (fromBufF (suc j) ns)

    -- a name as a pointer base, then code at the base's register
    baseG : ∀ {Q : AbstractInstr → Set} → (∀ {i} → Plain i → Q i) → ∀ n (F : AbstractReg → AbstractTrace) → (∀ r → All Q (F r))
          → All Q (proj₁ (base n) ++ F (proj₂ (base n)))
    baseG {Q} pl n F f = go (inReg n)
      where
        at : AbstractTrace → AbstractReg → AbstractTrace × AbstractReg
        at = _,_
        go : ∀ b → All Q (proj₁ (if b then at [] (gp n) else at (restore-input (sl n) ∷ []) Input1)
                          ++ F (proj₂ (if b then at [] (gp n) else at (restore-input (sl n) ∷ []) Input1)))
        go true  = f (gp n)
        go false = pl (p-lslot _ _) ∷ f Input1

    -- a jump's moves: the checked sequence, or the buffer
    movesToF : ∀ ps l as → All Plain (movesTo ps l as)
    movesToF ps l as = ite (pmOK (pairsA as (ps l)) (pmSeq (pairsL as (ps l))))
                           (movesF (pmSeq (pairsL as (ps l))))
                           (++⁺ (toBufF 0 (proj₁ (differ as (ps l)))) (fromBufF 0 (proj₂ (differ as (ps l)))))

    -- a sigop through the buffer
    argCF : ∀ kd as → All Plain (argC kd as)
    argCF k-reg  (a ∷ as) = getF Input1 a ∷ []
    argCF k-reg  []       = p-lads _ _ ∷ p-lreg _ _ ∷ []
    argCF k-mem  as       = p-lads _ _ ∷ p-lreg _ _ ∷ []
    argCF k-none as       = p-lads _ _ ∷ p-lreg _ _ ∷ []

    ansCF : ∀ kd a → All Plain (ansC kd a)
    ansCF k-mem  a = p-lads _ _ ∷ []
    ansCF k-reg  a = []
    ansCF k-none a = []

    outCF : ∀ kd a rs → All Plain (outC kd a rs)
    outCF k-reg  a (r ∷ rs) = putF r
    outCF k-reg  a []       = []
    outCF k-mem  a rs       = fromBufF a rs
    outCF k-none a rs       = []

    -- (D778) words through the registers: the checked parallel move, or the buffer
    -- (D814: from `Gp o`)
    toRegsF : ∀ o ns → All Plain (namesToRegs o ns)
    toRegsF o ns = ite (pmOK (toRegsP o ns) (pmSeq (dropSame (toRegsP o ns)))) (movesF (pmSeq (dropSame (toRegsP o ns))))
                       (++⁺ (toBufF 0 ns) (movesF (bufPairs o 0 (length ns))))

    fromRegsF : ∀ o rs → All Plain (regsToNames o rs)
    fromRegsF o rs = ite (pmOK (fromRegsP o rs) (pmSeq (dropSame (fromRegsP o rs)))) (movesF (pmSeq (dropSame (fromRegsP o rs))))
                         (++⁺ (movesF (regPairs o 0 (length rs))) (fromBufF 0 rs))

    areaF : ∀ r → All Plain (areaIf r)
    areaF true  = []
    areaF false = p-lads _ _ ∷ p-lreg _ _ ∷ []

    passF : ∀ as rs → All Plain (callPass as rs)
    passF as rs = ite (argsInRegs (length as)) (++⁺ (toRegsF argBase as) (areaF (inRegsN (length rs))))
                      (++⁺ (toBufF 0 as) (p-lads _ _ ∷ p-lreg _ _ ∷ []))

    backF : ∀ rs → All Plain (callBack rs)
    backF rs = ite (inRegsN (length rs)) (fromRegsF 0 rs) (fromBufF 0 rs)

    -- the operands' loads (D628, D635/D637), and the operands they leave: each one the target takes
    Loaded : AbstractTrace → List ROpnd → Set
    Loaded c ars = All Plain c × All (OpndOk ro) ars

    consRF : ∀ r t mx {c ars} → OpndOk ro r → All Plain t → (∀ {c′ ars′} → mx ≡ just (c′ , ars′) → Loaded c′ ars′)
           → consR r t mx ≡ just (c , ars) → Loaded c ars
    consRF r t (just (c′ , rs′)) ok pt h refl = ++⁺ pt (proj₁ (h refl)) , ok ∷ proj₂ (h refl)
    consRF r t nothing           ok pt h ()

    -- a known operand's load: a register, a word at a base, or (f610a6486's immediate) a literal
    srcF : ∀ o r → Plain (instr-load (srcO o) r)
    srcF (ro-reg a)  r = p-lreg _ _
    srcF (ro-at a j) r = p-lat _ _ _
    srcF (ro-lit n)  r = p-const _ _ _

    okF : ∀ o → okO o ≡ true → OpndOk ro o
    okF (ro-reg _)  e = tt
    okF (ro-at _ _) e = e
    okF (ro-lit _)  e = e

    opRegsF : ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → Loaded c ars
    opAtF   : ∀ mf mo a free as {c ars} → opAt mf mo a free as ≡ just (c , ars) → Loaded c ars
    opRgF   : ∀ mf b a free as {c ars} → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
            → Loaded c ars
    opKnF   : ∀ mf b o free as {c ars} → okO o ≡ b → opKn mf b o free as ≡ just (c , ars) → Loaded c ars
    opLdF   : ∀ mf src → (∀ r → Plain (instr-load src r)) → ∀ free as {c ars} → opLd mf src free as ≡ just (c , ars) → Loaded c ars
    opRegsF mf free []       refl = [] , []
    opRegsF mf free (a ∷ as) e    = opAtF mf (mf a) a free as e
    opAtF mf (just o)        a free as e = opKnF mf (okO o) o free as refl e
    opAtF mf nothing         a free as e = opRgF mf (inReg a) a free as e
    opRgF mf true  a free as e = consRF (ro-reg (gp a)) [] (opRegs mf free as) tt [] (opRegsF mf free as) e
    opRgF mf false a free as e = opLdF mf (s-word (p-slot (sl a))) (p-lslot _) free as e
    opKnF mf true  o free as ob e = consRF o [] (opRegs mf free as) (okF o ob) [] (opRegsF mf free as) e
    opKnF mf false o free as ob e = opLdF mf (srcO o) (srcF o) free as e
    opLdF mf src p []       as ()
    opLdF mf src p (f ∷ fs) as e = consRF (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as) tt (p f ∷ []) (opRegsF mf fs as) e

    -- a register sigop on its operands; with its answer kept as a tag
    regF : ∀ s as r {c ars} → All Plain c → All Plain (vopReg s as (r ∷ []) (just (c , ars)))
    regF s as r pc = ++⁺ pc (ite (inReg r) (p-op _ ∷ []) (p-op _ ∷ p-sslot _ _ ∷ []))

    tagF : ∀ s as t {c ars} → All Plain c → All Plain (tagT s as t c ars)
    tagF s as t pc = ++⁺ (regF s as t pc) (p-op _ ∷ [])

    testF : ∀ t → All Plain (testC t)
    testF t = ite (inReg t) [] (p-lslot _ _ ∷ [])

    retOutF : ∀ j xs → All Plain (retOut j xs)
    retOutF j []       = []
    retOutF j (n ∷ ns) = ++⁺ (ite (inReg n) (p-sat _ _ _ ∷ []) (p-lslot _ _ ∷ p-sat _ _ _ ∷ [])) (retOutF (suc j) ns)

    retF : ∀ xs → All Plain (if inRegsN (length xs) then namesToRegs 0 xs else restore-input B ∷ retOut 0 xs)
    retF xs = ite (inRegsN (length xs)) (toRegsF 0 xs) (p-lslot _ _ ∷ retOutF 0 xs)

    paramsF : ∀ j ns → All Plain (paramsIn j ns)
    paramsF j []       = []
    paramsF j (n ∷ ns) = ++⁺ (intoF n _ (p-lat _ _)) (paramsF (suc j) ns)

    entryF : ∀ prs → All Plain (if argsInRegs (length prs) then regsToNames argBase prs else paramsIn 0 prs)
    entryF prs = ite (argsInRegs (length prs)) (fromRegsF argBase prs) (paramsF 0 prs)

    ----------------------------------------------------------------------
    -- ★ an instruction's own code
    ----------------------------------------------------------------------

    module _ {P : VIns ℕ → Set} where

      pl : ∀ {t} → All Plain t → All (SForm ro P) t
      pl = Data.List.Relation.Unary.All.map x-plain

      -- an instruction at a name: in its register, or through `Output` to or from its slot
      outF : ∀ d {F : AbstractReg → AbstractInstr} → (∀ r → SForm ro P (F r))
           → All (SForm ro P) (if inReg d then F (gp d) ∷ [] else F Output ∷ store-at-slot (sl d) ∷ [])
      outF d f = ite (inReg d) (f _ ∷ []) (f _ ∷ x-plain (p-sslot _ _) ∷ [])

      inF : ∀ s {F : AbstractReg → AbstractInstr} → (∀ r → SForm ro P (F r))
          → All (SForm ro P) (if inReg s then F (gp s) ∷ [] else load-from-slot (sl s) ∷ F Output ∷ [])
      inF s f = ite (inReg s) (f _ ∷ []) (x-plain (p-lslot _ _) ∷ f _ ∷ [])

      vopBufF : ∀ s as rs → P (vop s as rs) → All (SForm ro P) (vopBuf s as rs)
      vopBufF s as rs ps =
        ++⁺ (pl (toBufF 0 as)) (++⁺ (pl (argCF kA as)) (++⁺ (pl (ansCF kB (length as))) (x-sig ps ∷ pl (outCF kB (length as) rs))))
        where
          kA = kind (SigOpInfo.baseA (Sig.info s))
          kB = kind (SigOpInfo.conB (Sig.info s))

      vopRegF : ∀ s as rs mx → P (vop s as rs) → (∀ {c ars} → mx ≡ just (c , ars) → Loaded c ars) → All (SForm ro P) (vopReg s as rs mx)
      vopRegF s as []            mx                ps h = vopBufF s as [] ps
      vopRegF s as (r ∷ [])      nothing           ps h = vopBufF s as (r ∷ []) ps
      vopRegF s as (r ∷ [])      (just (c , ars))  ps h = pl (regF s as r (proj₁ (h refl)))
      vopRegF s as (r ∷ r′ ∷ rs) mx                ps h = vopBufF s as (r ∷ r′ ∷ rs) ps

      -- an allocation: into its name's register only where the target's allocator writes any
      allocF : ∀ d j → P (valloc d j) → ∀ any b → RegOps.alloc-any ro ≡ any
             → All (SForm ro P) (if any ∧ b then instr-alloc-heap (gp d) j ∷ [] else instr-alloc-heap Output j ∷ put d)
      allocF d j p true  true  e = x-alloc p (gp d) (λ n → ⊥-elim (t≢f (trans (sym e) n))) ∷ []
        where
          t≢f : true ≡ false → Data.Empty.⊥
          t≢f ()
      allocF d j p true  false e = x-alloc p Output (λ _ → refl) ∷ pl (putF d)
      allocF d j p false b     e = x-alloc p Output (λ _ → refl) ∷ pl (putF d)

      movF : ∀ d s → All Plain (insC (vmov d s))
      movF d s = ite (locN s ≡ᵇ locN d) []
                     (ite (inReg s) (ite (inReg d) (p-lreg _ _ ∷ []) (p-sslot _ _ ∷ [])) (intoF d _ (p-lslot _)))

      insF : ∀ i → P i → All (SForm ro P) (insC i)
      insF (vmov d s)         p = pl (movF d s)
      insF (vld d q j)        p = pl (baseG (λ x → x) q (λ r → into d (s-word (p-at r j))) (λ r → intoF d _ (p-lat _ _)))
      insF (vst q j s)        p = pl (baseG (λ x → x) q (λ r → if inReg s then instr-store (gp s) (p-at r j) ∷ [] else load-from-slot (sl s) ∷ instr-store Output (p-at r j) ∷ [])
                                        (λ r → ite (inReg s) (p-sat _ _ _ ∷ []) (p-lslot _ _ ∷ p-sat _ _ _ ∷ [])))
      insF (vaddr d q j)      p = pl (baseG (λ x → x) q (λ r → into d (s-addr-at r j)) (λ r → intoF d _ (p-lada _ _)))
      insF (valloc d j)       p = allocF d j p (RegOps.alloc-any ro) (inReg d) refl
      insF (vfree q j)        p = ++⁺ (ite _ [] (x-plain (getF Input1 q) ∷ [])) (x-free p _ _ ∷ [])
      insF (vfreec f l j)     p = ++⁺ (ite (inReg f) [] (x-plain (getF Output f) ∷ [])) (++⁺ (ite (inReg l) [] (x-plain (getF Input1 l) ∷ [])) (x-chain p _ _ ∷ []))
      insF (vpush s)          p = inF s (λ r → x-stack p (so-push s r))
      insF (vpop d)           p = outF d (λ r → x-stack p (so-pop d r))
      insF (vpushz q j)       p = baseG x-plain q (λ r → instr-ctrl (c-push-at r j) ∷ []) (λ r → x-stack p (so-pushz q j r) ∷ [])
      insF (vkeep s)          p = inF s (λ r → x-stack p (so-keep s r))
      insF (vtake d j)        p = outF d (λ r → x-list p (lo-take d j r))
      insF (vgive s j)        p = inF s (λ r → x-list p (lo-give s j r))
      insF (vbump d j)        p = outF d (λ r → x-list p (lo-bump d j r))
      insF (vbumpt d j)       p = outF d (λ r → x-list p (lo-bumpt d j r))
      insF vfits              p = x-list p lo-fits ∷ []
      insF (vroom n)          p = x-list p (lo-room n) ∷ []
      insF (vlit d v)         p = pl (litF d v)
      insF (vtag d t)         p = intoG x-plain d _ (x-tag p)
      insF (vcode d ℓ)        p = intoG x-plain d _ (x-code p)
      insF (vop s as rs)      p = ite (regSig s) (vopRegF s as rs _ p (opRegsF noMem (spillFor s (litsM noMem as)) as)) (vopBufF s as rs p)
      insF (vnz d s)          p = pl (getF Output s ∷ p-op _ ∷ putF d)
      insF (vz d s)           p = pl (getF Output s ∷ p-op _ ∷ putF d)
      insF (vcall f as rs)    p = ++⁺ (pl (passF as rs)) (x-fn p ∷ pl (backF rs))
      insF (vcallt f as rs)   p = ++⁺ (pl (passF as rs)) (x-top p ∷ pl (backF rs))
      insF (vcallc c w as rs) p =
        x-plain (getF Input1 c) ∷ x-plain (p-lada _ _ _) ∷ x-plain (p-lreg _ _) ∷ x-plain p-sv ∷ ++⁺ (pl (passF as rs)) (x-clos p ∷ pl (backF rs))

    ----------------------------------------------------------------------
    -- ★★ a code, the blocks, a body
    ----------------------------------------------------------------------

    -- a branch's setup and its condition
    brF : ∀ {pre cd} → Br pre cd → All Plain pre × EmitCond ro cd
    brF (b-tag t)                    = testF t , ec-tag _
    brF (b-cmp mf as {x = x} o e)    = proj₁ (opRegsF mf spillRegs as e) , ec-cmp o _ x (second (proj₂ (opRegsF mf spillRegs as e)))
      where
        second : ∀ {x y xs} → All (OpndOk ro) (x ∷ y ∷ xs) → OpndOk ro y
        second (_ ∷ ok ∷ _) = ok
    brF (b-mem r j e)                = [] , ec-mem r j e

    module _ {P : VIns ℕ → Set} {L : LabelId → Set} where

      pb : ∀ {t} → All Plain t → All (BForm ro P L) t
      pb = Data.List.Relation.Unary.All.map (λ p → x-s (x-plain p))

      gotoF : ∀ nx l → All (BForm ro P L) (goto nx l)
      gotoF nx l = ite (l ≡ᵇ nx) [] (x-jmp _ ∷ [])

      jumpF : ∀ ps nx l as → All (BForm ro P L) (jumpTo ps nx l as)
      jumpF ps nx l as = ++⁺ (pb (movesToF ps l as)) (gotoF nx l)

      -- (its stub, where both sides have moves)
      brtKF : ∀ nx m {pre cd} l₀ l₁ J₀ J₁ → (∀ {x xs y ys} → J₀ ≡ x ∷ xs → J₁ ≡ y ∷ ys → L (lab m)) → All Plain pre × EmitCond ro cd → All Plain J₀ → All Plain J₁
            → All (BForm ro P L) (proj₁ (brtK nx m pre (brI cd) l₀ l₁ J₀ J₁))
      brtKF nx m l₀ l₁ []       []       s (p , c) q₀ q₁ = ++⁺ (pb p) (ite (l₀ ≡ᵇ nx) (x-br c _ _ ∷ []) (x-br c _ _ ∷ gotoF nx l₁))
      brtKF nx m l₀ l₁ []       (j ∷ js) s (p , c) q₀ q₁ = ++⁺ (pb p) (x-br c _ _ ∷ ++⁺ (pb q₁) (gotoF nx l₁))
      brtKF nx m l₀ l₁ (i ∷ is) []       s (p , c) q₀ q₁ = ++⁺ (pb p) (x-br c _ _ ∷ ++⁺ (pb q₀) (gotoF nx l₀))
      brtKF nx m l₀ l₁ (i ∷ is) (j ∷ js) s (p , c) q₀ q₁ =
        ++⁺ (pb p) (x-br c _ _ ∷ ++⁺ (pb q₁) (x-jmp _ ∷ x-lab (s refl refl) ∷ ++⁺ (pb q₀) (gotoF nx l₀)))

      -- (its one label the stub's, `lab m`)
      codeF : ∀ ps nx m c → L (lab m) → AllC P c → All (BForm ro P L) (proj₁ (codeC ps nx m c))
      codeF ps nx m c s = codeI W c
        where
          W : Ways ps nx m (AllC P) (λ r → All (BForm ro P L) (proj₁ r))
          W = record
            { h-tail  = proj₂
            ; h-arm   = λ _ _ → tt
            ; w-ins   = λ {i} h r → ++⁺ (Data.List.Relation.Unary.All.map x-s (insF i (proj₁ h))) r
            ; w-op    = λ mf s as {t} e r → ++⁺ (pb (regF s as t (proj₁ (opRegsF mf _ as e)))) r
            ; w-bit   = λ mf s as {t} e r → ++⁺ (pb (tagF s as t (proj₁ (opRegsF mf _ as e)))) r
            ; w-jmp   = λ {l} {as} _ → jumpF ps nx l as
            ; w-brt   = λ {t} {l₀} {a₀} {l₁} {a₁} _ b → brtKF nx m l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (λ _ _ → s) (brF b) (movesToF ps l₀ a₀) (movesToF ps l₁ a₁)
            ; w-ret   = λ xs _ → ++⁺ (pb (retF xs)) (x-ret _ ∷ [])
            ; w-leave = x-lv ∷ [] }

      blocksF : ∀ ps l m bs → (∀ t → L (lab t)) → All (λ b → AllC P (VBlock.body b)) bs → All (BForm ro P L) (blocksC ps l m bs)
      blocksF ps l m []       s []       = []
      blocksF ps l m (b ∷ bs) s (a ∷ as) = x-lab (s _) ∷ ++⁺ (codeF ps (suc l) m (VBlock.body b) (s _) a) (blocksF ps (suc l) _ bs s as)

      bodyF : ∀ f → (∀ t → L (lab t)) → AllF P f → All (BForm ro P L) (bodyC f)
      bodyF f s (ae , ab) = ++⁺ (codeF _ 0 _ (VFun.entry f) (s _) ae) (blocksF _ 0 _ (VFun.blocks f) s ab)

  ----------------------------------------------------------------------
  -- ★★ a function, its labels its owner's; the functions; the program past its start
  ----------------------------------------------------------------------

  -- a label of `o`'s
  Own : EntryId → LabelId → Set
  Own o ℓ = Σ ℕ λ t → ℓ ≡ Once.LinCore.VCode.Compile.Emit.labOf fmt o t

  bodyOf : VFun ℕ → AbstractTrace
  bodyOf f = InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

  bodyO : ∀ {P} f → AllF P f → All (BForm ro P (Own (VFun.name f))) (bodyOf f)
  bodyO f a = In.bodyF (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f (λ t → t , refl) a

  -- the frame's register set; the parameters in, and it
  setP : ∀ b → All Plain (setF b)
  setP true  = p-lads _ _ ∷ []
  setP false = []

  enterF : ∀ f → All Plain ((if argsInRegs (length (VFun.params f)) then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
                             else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f)) ++ setF (regFramed f))
  enterF f = ++⁺ (In.entryF (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (VFun.params f)) (setP (regFramed f))

  -- a function's code before its body: the entry's keep, the parameters in, the frame's register set
  headF : ∀ f → All Plain (saveIf (inRegsN (retsF f)) (bufOf f)
                           ++ ((if argsInRegs (length (VFun.params f)) then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
                                else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f)) ++ setF (regFramed f)))
  headF f = ++⁺ (saveF (inRegsN (retsF f)) (bufOf f)) (enterF f)

  -- past its entry
  restO : ∀ {P} f → AllF P f → All (BForm ro P (Own (VFun.name f))) (Data.List.Base.drop 1 (funC f))
  restO f a = ++⁺ (Data.List.Relation.Unary.All.map (λ p → x-s (x-plain p)) (saveF (inRegsN (retsF f)) (bufOf f)))
                (++⁺ (Data.List.Relation.Unary.All.map (λ p → x-s (x-plain p)) (enterF f))
                     (bodyO f a))

  anyL : ∀ {P L i} → BForm ro P L i → PForm ro P i
  anyL (x-s s)      = x-b (x-s s)
  anyL (x-jmp ℓ)    = x-b (x-jmp ℓ)
  anyL (x-br c z ℓ) = x-b (x-br c z ℓ)
  anyL (x-ret n)    = x-b (x-ret n)
  anyL x-lv         = x-b x-lv
  anyL (x-lab _)    = x-b (x-lab tt)

  funF : ∀ {P} f → AllF P f → All (PForm ro P) (funC f)
  funF f a = x-ent _ _ ∷ Data.List.Relation.Unary.All.map anyL (restO f a)

  funsF : ∀ {P} fs → All (AllF P) fs → All (PForm ro P) (funsC fs)
  funsF []       []       = []
  funsF (f ∷ fs) (a ∷ as) = ++⁺ (funF f a) (funsF fs as)

  progF : ∀ {P} mainF fs → AllF P mainF → All (AllF P) fs → All (PForm ro P) (tailOf mainF fs)
  progF mainF fs am afs = ++⁺ (Data.List.Relation.Unary.All.map anyL (bodyO mainF am)) (funsF fs afs)
