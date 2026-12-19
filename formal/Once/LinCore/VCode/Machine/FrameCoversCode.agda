-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.FrameCoversCode (was `VFit`, T4b) — plan 0.159 R2b (D736): ★ THE FRAME COVERS THE CODE.
-- A sigop's buffer (`opRun`: its argument's and answer's words, from slot
-- 0) lies inside the frame's reservation when the reservation covers the
-- code that runs: the current code's need (`VCode.Compile.Lower.needC`), its blocks'
-- (`needB`), and each suspended caller's at its own reservation (`FitS`).
-- A machine invariant: every step keeps it (`fit-step`), given that every
-- function's reservation covers its entry and blocks (`FitF`, what a frame
-- sizing at least `VFun.frame` gives: `mkFun`'s reservation is their need).
-- Proved once over `stepS`, so no landing carries it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≤_; _⊔_; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; cong)
open import Relation.Nullary.Decidable using (does)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; load-at)
import Once.CCC.Machine.Flat
open import Once.CCC.Label using (_≟ᴱ_; e-fn)

module Once.LinCore.VCode.Machine.FrameCoversCode
  (fmt : TargetNum) (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needC; needB; needOp)

module F {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; gets; sets; stepI; use; run; withI; pureW)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr

  -- ★ (plan 0.159 route 1) THE FRAME THE CODE REACHES: the buffered ops' buffers — a word SigOp steps to its register
  -- value with no frame (D816, `Step.vopRun`; `OpRun.op-runW`), so it needs none. (`Lower.needC`, the lowering's
  -- reservation, counts every op's; this is at most it, `needS-le`.)
  needOpS : Sig → ℕ → ℕ → ℕ
  needOpS s a r = if pureW s then 0 else needOp s a r

  -- a SigOp that is no word SigOp needs its buffer
  needOpS-nw : ∀ s a r → pureW s ≡ false → needOpS s a r ≡ needOp s a r
  needOpS-nw s a r q = cong (λ b → if b then 0 else needOp s a r) q

  needS : VCode ℕ → ℕ
  needS (vop s as rs ⨾ c) = needOpS s (length as) (length rs) ⊔ needS c
  {-# CATCHALL #-}
  needS (i ⨾ c)           = needS c
  needS (jmp l as)        = 0
  needS (brt t l₀ a₀ l₁ a₁) = 0
  needS (ret xs)          = 0
  needS leave             = 0

  needBS : List (VBlock ℕ) → ℕ
  needBS []       = 0
  needBS (b ∷ bs) = needS (VBlock.body b) ⊔ needBS bs

  private
    opS-le : ∀ (b : Bool) n → (if b then 0 else n) ≤ n
    opS-le true  n = z≤n
    opS-le false n = Data.Nat.Properties.≤-refl

  needS-le : ∀ c → needS c ≤ needC c
  needS-le (vop s as rs ⨾ c) = Data.Nat.Properties.⊔-mono-≤ (opS-le (pureW s) (needOp s (length as) (length rs))) (needS-le c)
  needS-le ((vmov _ _) ⨾ c) = needS-le c
  needS-le ((vld _ _ _) ⨾ c) = needS-le c
  needS-le ((vst _ _ _) ⨾ c) = needS-le c
  needS-le ((vaddr _ _ _) ⨾ c) = needS-le c
  needS-le ((valloc _ _) ⨾ c) = needS-le c
  needS-le ((vfree _ _) ⨾ c) = needS-le c
  needS-le ((vfreec _ _ _) ⨾ c) = needS-le c
  needS-le ((vlit _ _) ⨾ c) = needS-le c
  needS-le ((vtag _ _) ⨾ c) = needS-le c
  needS-le ((vcode _ _) ⨾ c) = needS-le c
  needS-le ((vpush _) ⨾ c) = needS-le c
  needS-le ((vpop _) ⨾ c) = needS-le c
  needS-le ((vpushz _ _) ⨾ c) = needS-le c
  needS-le ((vtake _ _) ⨾ c) = needS-le c
  needS-le ((vgive _ _) ⨾ c) = needS-le c
  needS-le ((vbump _ _) ⨾ c) = needS-le c
  needS-le ((vbumpt _ _) ⨾ c) = needS-le c
  needS-le (vfits ⨾ c) = needS-le c
  needS-le ((vroom _) ⨾ c) = needS-le c
  needS-le ((vkeep _) ⨾ c) = needS-le c
  needS-le ((vcallt _ _ _) ⨾ c) = needS-le c
  needS-le ((vnz _ _) ⨾ c) = needS-le c
  needS-le ((vz _ _) ⨾ c) = needS-le c
  needS-le ((vcall _ _ _) ⨾ c) = needS-le c
  needS-le ((vcallc _ _ _ _) ⨾ c) = needS-le c
  needS-le (jmp l as)        = z≤n
  needS-le (brt t l₀ a₀ l₁ a₁) = z≤n
  needS-le (ret xs)          = z≤n
  needS-le leave             = z≤n

  needBS-le : ∀ bs → needBS bs ≤ needB bs
  needBS-le []       = z≤n
  needBS-le (b ∷ bs) = Data.Nat.Properties.⊔-mono-≤ (needS-le (VBlock.body b)) (needBS-le bs)

  -- a suspended caller's code and blocks inside its reservation
  FitSusp : Susp → Set
  FitSusp (susp b bl e c rs) = needS c ≤ b × needBS bl ≤ b

  -- ★ the machine's code, blocks and suspended callers inside their reservations
  -- (a record: a goal `FitS (if … then … else …)` unifies with a lemma's by the state, not unfolded)
  record FitS (σ : VState) : Set where
    constructor fitS
    field
      f-code   : needS (VState.code σ) ≤ VState.frame σ
      f-blocks : needBS (VState.blocks σ) ≤ VState.frame σ
      f-stack  : All FitSusp (VState.stack σ)
  open FitS

  -- a function's entry and blocks inside its reservation
  FitF : VFun ℕ → Set
  FitF f = needS (VFun.entry f) ≤ fr f × needBS (VFun.blocks f) ≤ fr f

  FitM : Maybe (VFun ℕ) → Set
  FitM nothing  = ⊤
  FitM (just f) = FitF f

  find-fit : ∀ P → All FitF P → ∀ x → FitM (findFn P x)
  find-fit []       []         x = tt
  find-fit (g ∷ gs) (fg ∷ fa) x = pick (does (VFun.name g ≟ᴱ x))
    where
      pick : (b : Bool) → FitM (if b then just g else findFn gs x)
      pick true  = fg
      pick false = find-fit gs fa x

  private
    -- the code after an instruction needs no more
    need-tail : ∀ i c → needS c ≤ needS (i ⨾ c)
    need-tail (vmov _ _) c       = Data.Nat.Properties.≤-refl
    need-tail (vld _ _ _) c      = Data.Nat.Properties.≤-refl
    need-tail (vst _ _ _) c      = Data.Nat.Properties.≤-refl
    need-tail (vaddr _ _ _) c    = Data.Nat.Properties.≤-refl
    need-tail (valloc _ _) c     = Data.Nat.Properties.≤-refl
    need-tail (vfree _ _) c      = Data.Nat.Properties.≤-refl
    need-tail (vfreec _ _ _) c   = Data.Nat.Properties.≤-refl
    need-tail (vlit _ _) c       = Data.Nat.Properties.≤-refl
    need-tail (vtag _ _) c       = Data.Nat.Properties.≤-refl
    need-tail (vcode _ _) c      = Data.Nat.Properties.≤-refl
    need-tail (vop s as rs) c    = Data.Nat.Properties.m≤n⊔m _ (needS c)
    need-tail (vpush _) c = Data.Nat.Properties.≤-refl
    need-tail (vpop _) c = Data.Nat.Properties.≤-refl
    need-tail (vpushz _ _) c = Data.Nat.Properties.≤-refl
    need-tail (vtake _ _) c = Data.Nat.Properties.≤-refl
    need-tail (vgive _ _) c = Data.Nat.Properties.≤-refl
    need-tail (vbump _ _) c = Data.Nat.Properties.≤-refl
    need-tail (vbumpt _ _) c = Data.Nat.Properties.≤-refl
    need-tail vfits c = Data.Nat.Properties.≤-refl
    need-tail (vroom _) c = Data.Nat.Properties.≤-refl
    need-tail (vkeep _) c = Data.Nat.Properties.≤-refl
    need-tail (vcallt _ _ _) c = Data.Nat.Properties.≤-refl
    need-tail (vnz _ _) c        = Data.Nat.Properties.≤-refl
    need-tail (vz _ _) c         = Data.Nat.Properties.≤-refl
    need-tail (vcall _ _ _) c    = Data.Nat.Properties.≤-refl
    need-tail (vcallc _ _ _ _) c = Data.Nat.Properties.≤-refl

    BlkLe : List (VBlock ℕ) → Maybe (VBlock ℕ) → Set
    BlkLe bl nothing  = ⊤
    BlkLe bl (just b) = needS (VBlock.body b) ≤ needBS bl

    blk-up : ∀ b bs mb → BlkLe bs mb → BlkLe (b ∷ bs) mb
    blk-up b bs nothing  _ = tt
    blk-up b bs (just x) l = Data.Nat.Properties.≤-trans l (Data.Nat.Properties.m≤n⊔m (needS (VBlock.body b)) (needBS bs))

    blk-le : ∀ bl l → BlkLe bl (blockAt bl l)
    blk-le []       l       = tt
    blk-le (b ∷ bs) zero    = Data.Nat.Properties.m≤m⊔n (needS (VBlock.body b)) (needBS bs)
    blk-le (b ∷ bs) (suc l) = blk-up b bs (blockAt bs l) (blk-le bs l)

    -- the same code, blocks and callers over another memory (a fault, a load)
    fit-mv : ∀ {σ} m′ → FitS σ → FitS (record σ { vmem = m′ })
    fit-mv m′ f = fitS (f-code f) (f-blocks f) (f-stack f)

    fit-maybe : ∀ {A : Set} (k : A → VState) (z : VState) (x : Maybe A) → (∀ a → FitS (k a)) → FitS z → FitS (maybe′ k z x)
    fit-maybe k z (just a) fk _  = fk a
    fit-maybe k z nothing  _  fz = fz

    fit-if : ∀ (b : Bool) x y → FitS x → FitS y → FitS (if b then x else y)
    fit-if true  x y fx _  = fx
    fit-if false x y _  fy = fy

    fit-jump : ∀ σ l as → FitS σ → FitS (jumpS σ l as)
    fit-jump σ l as f = go (blockAt (VState.blocks σ) l) (blk-le (VState.blocks σ) l)
      where
        go : (mb : Maybe (VBlock ℕ)) → BlkLe (VState.blocks σ) mb
           → FitS (maybe′ (λ b → maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws })
                                        (faultS σ) (gets (VState.env σ) as))
                          (faultS σ) mb)
        go nothing  _ = fit-mv _ f
        go (just b) l = fit-maybe _ _ (gets (VState.env σ) as)
                          (λ _ → fitS (Data.Nat.Properties.≤-trans l (f-blocks f)) (f-blocks f) (f-stack f)) (fit-mv _ f)

    fit-call : ∀ σ mf ws c rs → FitS σ → needS c ≤ VState.frame σ → FitM mf → FitS (callS σ mf ws c rs)
    fit-call σ nothing  ws c rs f nc _          = fit-mv _ f
    fit-call σ (just g) ws c rs f nc (ne , nb) = fitS ne nb ((nc , f-blocks f) ∷ f-stack f)

    fit-ret : ∀ σ st mws → FitS σ → All FitSusp st → FitS (retS σ st mws)
    fit-ret σ []                      mws       f _         = fit-mv _ f
    fit-ret σ (susp b bl e c rs ∷ st) nothing   f _         = fit-mv _ f
    fit-ret σ (susp b bl e c rs ∷ st) (just ws) f (h ∷ hs) = fitS (proj₁ h) (proj₂ h) hs

  -- a straight instruction moves to its tail
  fit-on : ∀ {b bl e m st} i {c e′ m′} → FitS (vstate b bl (i ⨾ c) e m st) → FitS (vstate b bl c e′ m′ st)
  fit-on i {c} f = fitS (Data.Nat.Properties.≤-trans (need-tail i c) (f-code f)) (f-blocks f) (f-stack f)

  -- ★ every step keeps it (by the code: a straight instruction moves to its tail; a jump to a block; a
  -- call to a function, its caller suspended at the call's tail; a return to the caller)
  fit-step : ∀ P → All FitF P → ∀ σ → FitS σ → FitS (stepS P σ)
  fit-step P fp (vstate b bl (vcall g as rs ⨾ c) e m st) f =
    fit-if _ _ _ f (fit-maybe _ _ (gets e as) (λ ws → fit-call _ (findFn P (e-fn g)) ws c rs f (f-code f) (find-fit P fp (e-fn g))) (fit-mv _ f))
  fit-step P fp (vstate b bl (vcallt g as rs ⨾ c) e m st) f =
    fit-if _ _ _ f (fit-maybe _ _ (gets e as) (λ ws → fit-call _ (findFn P (e-fn g)) ws c rs f (f-code f) (find-fit P fp (e-fn g))) (fit-mv _ f))
  fit-step P fp (vstate b bl (vcallc x w as rs ⨾ c) e m st) f =
    fit-if _ _ _ f (fit-maybe _ _ (e x) (λ p → fit-maybe _ _ (gets e as) (λ ws → fit-maybe _ _ (codeEntry (run (load-at w) (withI p m)))
      (λ q → fit-call _ (findFn P q) ws c rs (fit-mv _ f) (f-code f) (find-fit P fp q)) (fit-mv _ f)) (fit-mv _ f)) (fit-mv _ f))
  fit-step P fp (vstate b bl (i@(vmov _ _) ⨾ c) e m st) f      = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vld _ _ _) ⨾ c) e m st) f     = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vst _ _ _) ⨾ c) e m st) f     = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vaddr _ _ _) ⨾ c) e m st) f   = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(valloc _ _) ⨾ c) e m st) f    = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vfree _ _) ⨾ c) e m st) f     = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vfreec _ _ _) ⨾ c) e m st) f  = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vlit _ _) ⨾ c) e m st) f      = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vtag _ _) ⨾ c) e m st) f      = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vcode _ _) ⨾ c) e m st) f     = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vop _ _ _) ⨾ c) e m st) f     = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vnz _ _) ⨾ c) e m st) f       = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vz _ _)  ⨾ c) e m st) f       = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vpush _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vpop _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vpushz _ _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vtake _ _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vgive _ _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vbump _ _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vbumpt _ _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@vfits ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vroom _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (i@(vkeep _) ⨾ c) e m st) f = fit-if _ _ _ f (fit-on i f)
  fit-step P fp (vstate b bl (jmp l as) e m st) f = fit-if _ _ _ f (fit-jump _ l as f)
  fit-step P fp (vstate b bl (brt t l₀ a₀ l₁ a₁) e m st) f =
    fit-if _ _ _ f (fit-maybe _ _ (e t) (λ x → fit-maybe _ _ (Once.CCC.Machine.Flat.FlatMachine.tag-test {FS} (just x)) (λ z → fit-if z _ _ (fit-jump _ l₀ a₀ f) (fit-jump _ l₁ a₁ f)) (fit-mv _ f)) (fit-mv _ f))
  fit-step P fp (vstate b bl (ret xs) e m st) f = fit-if _ _ _ f (fit-ret _ st (gets e xs) f (f-stack f))
  fit-step P fp (vstate b bl leave e m st) f = fit-if _ _ _ f (fit-mv _ f)

  fit-steps : ∀ P → All FitF P → ∀ n σ → FitS σ → FitS (stepsS P n σ)
  fit-steps P fp zero    σ f = f
  fit-steps P fp (suc n) σ f = fit-steps P fp n (stepS P σ) (fit-step P fp σ f)

  -- ★ a function made as VLower makes it (`mkFun`): its reservation is its code's need (at least one slot)
  Made : VFun ℕ → Set
  Made g = VFun.frame g ≡ 1 ⊔ (needC (VFun.entry g) ⊔ needB (VFun.blocks g))

  -- (D541) a sizing at least the function's own reservation covers its code
  made-fit : ∀ g → Made g → VFun.frame g ≤ fr g → FitF g
  made-fit g mg le =
    let top = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym mg)) le
        up  = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m 1 (needC (VFun.entry g) ⊔ needB (VFun.blocks g))) top
    in Data.Nat.Properties.≤-trans (needS-le (VFun.entry g)) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needC (VFun.entry g)) (needB (VFun.blocks g))) up)
     , Data.Nat.Properties.≤-trans (needBS-le (VFun.blocks g)) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (needC (VFun.entry g)) (needB (VFun.blocks g))) up)

  -- (D739) the sizing covers each made function's reservation (the lowering's covers every function's: `VCode.Apex.OwedInstance.Fr.frL-covers`)
  all-fit : ∀ P → All Made P → (∀ g → Made g → VFun.frame g ≤ fr g) → All FitF P
  all-fit []       []         le = []
  all-fit (g ∷ gs) (mg ∷ ms) le = made-fit g mg (le g mg) ∷ all-fit gs ms le

  -- the start: a function at its entry, nothing suspended
  -- (route 1) a sizing covering every function's code covers every program's (`VCode.Machine.FrameOf.fit-frOf`)
  fit-all : (∀ g → FitF g) → ∀ P → All FitF P
  fit-all fa []       = []
  fit-all fa (g ∷ gs) = fa g ∷ fit-all fa gs

  start-fit : ∀ g {e : Env} {m : Mem} → FitF g → FitS (vstate (fr g) (VFun.blocks g) (VFun.entry g) e m [])
  start-fit g (ne , nb) = fitS ne nb []
