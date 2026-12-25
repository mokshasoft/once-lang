-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Output (was `EmitOut`, T4b) — plan 0.159 R4 (g) (D548): ★ AN `Output` INSTRUCTION,
-- THEN `put d`: `vlit`'s shape, `valloc`'s.
--
-- `put-core`: the emission's `put d` (the `Output` word into `d`'s register,
-- or stored at its slot) from a related running state: `d`'s colour holds
-- the `Output` word. `OutI i`: an instruction writing only `Output`, with a
-- word read off the allocator alone, and the allocator (its frame kept) —
-- the heap allocation (`o-alloc`); `out-step`: `i ∷ put d` against the VCode
-- machine's `i` and naming, with `def-step` (`valloc-step`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Output (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; valloc; vbumpt)
import Once.LinCore.VCode.Compile.Emit
import Once.Allocator.AbstractInstance
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard; src-rd; store-place)
open ExecFinal {FS} using (exec-load-with-value)

-- ★ an instruction into `Output` alone: its word and allocator read off the allocator
-- (plan 0.159: scratch bits it drops first, `o-drop`, the general registers kept)
record OutI (i : AbstractInstr) : Set where
  field
    o-gate  : ∀ s al → FlatMachine.gate-ok {FS} i s al ≡ true
    o-word  : AllocState {FS} → StoredValue FS
    o-al    : AllocState {FS} → AllocState {FS}
    o-drop  : Registers FS → Registers FS
    o-gp    : ∀ rg → Registers.gp (o-drop rg) ≡ Registers.gp rg
    o-gpok  : ∀ rg → Registers.gp-ok (o-drop rg) ≡ Registers.gp-ok rg
    o-exec  : ∀ s al → AbstractExec.exec-abstract {FS} i s al ≡ (record s { regs = writeReg (o-drop (LocState.regs s)) Output (o-word al) } , o-al al)
    o-cur   : ∀ al → AllocState.current-frame (o-al al) ≡ AllocState.current-frame al
    o-slots : ∀ al → AllocState.frame-slots (o-al al) ≡ AllocState.frame-slots al

-- the heap allocation
o-alloc : ∀ j → OutI (instr-alloc-heap Output j)
o-alloc j = record
  { o-gate = λ _ _ → refl
  ; o-word = λ al → SV-Ptr (AtDynamic (proj₁ (Once.Allocator.AbstractInstance.alloc-impl j (AllocState.next-heap-ref al))))
  ; o-al = λ al → record al { next-heap-ref = proj₁ (proj₂ (Once.Allocator.AbstractInstance.alloc-impl j (AllocState.next-heap-ref al)))
                            ; block-size = size-with j (AllocState.next-heap-ref al) (AllocState.block-size al) }
  ; o-drop = dropScratch Output ; o-gp = λ _ → refl ; o-gpok = λ _ → refl
  ; o-exec = λ _ _ → refl ; o-cur = λ _ → refl ; o-slots = λ _ → refl }

-- (D833 option a) the allocation with words pushed: on this machine the same block, the same counter
o-bumpt : ∀ j → OutI (instr-list (l-bumpt Output j))
o-bumpt j = record
  { o-gate = λ _ _ → refl
  ; o-word = λ al → SV-Ptr (AtDynamic (proj₁ (Once.Allocator.AbstractInstance.alloc-impl j (AllocState.next-heap-ref al))))
  ; o-al = λ al → record al { next-heap-ref = proj₁ (proj₂ (Once.Allocator.AbstractInstance.alloc-impl j (AllocState.next-heap-ref al)))
                            ; block-size = size-with j (AllocState.next-heap-ref al) (AllocState.block-size al) }
  ; o-drop = dropScratch Output ; o-gp = λ _ → refl ; o-gpok = λ _ → refl
  ; o-exec = λ _ _ → refl ; o-cur = λ _ → refl ; o-slots = λ _ → refl }

module OutStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf; stepI; set; Env)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (put; insC; gp; sl)
  open P ldConst k ro B col using (Post; module Post; FitsC; module At; rd-regs)

  -- ★ `put d`: the `Output` word into `d`'s location
  -- (D769: `Output`'s bit set — the load and the store read it)
  put-core : ∀ d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs
           → Registers.out-ok (LocState.regs (floc fs)) ≡ true
           → Post m fs (runS (put d) fs) d (readReg (LocState.regs (floc fs)) Output)
  put-core d m fs R h Fd oo = go (col d <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      w = readReg rg Output
      al = falloc fs
      cd = col d
      jd = slot k B cd
      open At m fs R h d w using (postGp; postSl)
      go : ∀ b → (cd <ᵇ k) ≡ b → Post m fs (runS (if b then instr-load (s-reg Output) (Gp cd) ∷ [] else store-at-slot jd ∷ []) fs) d w
      go true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load (s-reg Output) (Gp cd)) fs) d w) (sym h)
          (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg Output) (Gp cd) s₀ al) ; fpc = suc (fpc fs) }) d w)
                 (sym (trans (cong (λ o → o Data.Bool.∧ (cd <ᵇ FrameSemantics.fs-gp FS)) oo) (proj₁ Fd ed)))
                 (postGp w refl ed (suc (fpc fs))))
      go false ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (store-at-slot jd) fs) d w) (sym h)
          (subst (λ G → Post m fs (straight-at G (store-at-slot jd) fs) d w) (sym (proj₂ Fd ed))
                 (subst (λ o → Post m fs (record fs { floc = reg-guard (o Data.Bool.∧ true) s₀ (store-place Output (p-slot jd) s₀ al) ; fpc = suc (fpc fs) }) d w)
                        (sym oo) (postSl rg refl refl w refl ed (suc (fpc fs)))))

  -- ★ the VCode machine's `Output` instruction
  run-out : ∀ {i} (O : OutI i) m → run i m ≡ mem (record (Mem.loc m) { regs = writeReg (OutI.o-drop O (LocState.regs (Mem.loc m))) Output (OutI.o-word O (Mem.alloc m)) }) (OutI.o-al O (Mem.alloc m))
  run-out {i} O m =
    trans (cong (λ G → if G then (let r = AbstractExec.exec-abstract {FS} i (Mem.loc m) (Mem.alloc m) in mem (proj₁ r) (proj₂ r))
                       else Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) (OutI.o-gate O (Mem.loc m) (Mem.alloc m)))
          (cong (λ r → mem (proj₁ r) (proj₂ r)) (OutI.o-exec O (Mem.loc m) (Mem.alloc m)))

  -- ★★ `i ∷ put d` from a related running state
  out-core : ∀ {i} (O : OutI i) d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs
           → Post (run i m) fs (runS (i ∷ put d) fs) d (outOf (run i m))
  out-core {i} O d m fs R h (fr , fsl) =
    subst (λ b′ → Post (run i m) fs (if b′ then fs else runS (put d) (flat-step-straight i fs)) d (outOf (run i m))) (sym h)
      (subst (λ z → Post (run i m) fs (runS (put d) z) d (outOf (run i m))) (sym fs₁-eq)
        (subst (λ z → Post z fs (runS (put d) fs₁) d (outOf z)) (sym (run-out O m)) post))
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      m₁ = mem (record (Mem.loc m) { regs = writeReg (OutI.o-drop O (LocState.regs (Mem.loc m))) Output (OutI.o-word O (Mem.alloc m)) }) (OutI.o-al O (Mem.alloc m))
      fs₁ : FlatState
      fs₁ = record fs { floc = record s₀ { regs = writeReg (OutI.o-drop O rg) Output (OutI.o-word O al) } ; falloc = OutI.o-al O al ; fpc = suc (fpc fs) }
      fs₁-eq : flat-step-straight i fs ≡ fs₁
      fs₁-eq = trans (cong (λ G → straight-at G i fs) (OutI.o-gate O s₀ al))
                     (cong (λ r → record fs { floc = proj₁ r ; falloc = proj₂ r ; fpc = suc (fpc fs) }) (OutI.o-exec O s₀ al))
      ea : Mem.alloc m ≡ al
      ea = MemRel.al-eq R
      cur-eq : cur (OutI.o-al O al) ≡ cur al
      cur-eq = OutI.o-cur O al
      R₁ : MemRel B m₁ fs₁
      R₁ = record
        { al-eq  = cong (OutI.o-al O) ea
        ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
        ; pub    = λ l pl → trans (rd-regs (Mem.loc m) _ l)
                              (trans (MemRel.pub R l pl) (sym (rd-regs s₀ _ l))) }
      F₁ : FitsC (col d) fs₁
      F₁ = fr , λ e → trans (cong (λ n → slot k B (col d) <ᵇ n) (OutI.o-slots O al)) (fsl e)
      P₁ = put-core d m₁ fs₁ R₁ h F₁ refl
      same : ∀ c → rdC fs₁ c ≡ rdC fs c
      same c = trans (cong₂ (λ g o → if c <ᵇ k then (if o c then just (g c) else nothing)
                                     else readLoc s₀ (AtStack (cur (OutI.o-al O al)) (slot k B c))) (OutI.o-gp O rg) (OutI.o-gpok O rg))
                     (cong (λ f → if c <ᵇ k then (if reg-ok rg (Gp c) then just (readReg rg (Gp c)) else nothing)
                                  else readLoc s₀ (AtStack f (slot k B c))) cur-eq)
      post : Post m₁ fs (runS (put d) fs₁) d (outOf m₁)
      post = record
        { rel    = Post.rel P₁
        ; at-d   = trans (Post.at-d P₁) (cong (λ a → just (OutI.o-word O a)) (sym ea))
        ; others = λ c ne → trans (Post.others P₁ c ne) (same c)
        ; runs   = Post.runs P₁ }

  ----------------------------------------------------------------------
  -- ★★ with the names: `valloc d j`
  ----------------------------------------------------------------------

  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  -- a step's `Post`, with the names
  post-names : ∀ {m′ fs fs′ d x} (e : Env) {Lin out : List ℕ} → Post m′ fs fs′ d x → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → MemRel B m′ fs′ × NamesAt (set e d x) fs′ out × LocState.halted (floc fs′) ≡ false
  post-names {m′} {fs} {fs′} {d} {x} e {Lin} {out} P nm live sep =
    Post.rel P , def-step {e} {fs} {fs′} {d} {x} {Lin} {out} nm (Post.at-d P) (Post.others P) live sep , Post.runs P

  out-step : ∀ {i} (O : OutI i) d (e : Env) m fs {Lin out : List ℕ}
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
           → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
           → let m′ = run i m ; fs′ = runS (i ∷ put d) fs in
             MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false
  out-step {i} O d e m fs {Lin} {out} R h Fd nm live sep = post-names e {Lin} {out} (out-core O d m fs R h Fd) nm live sep

  -- ★ (plan 0.159) the allocation into `d`'s register itself (`RegOps.alloc-any`): the block's base
  -- there, the scratch registers dropped; the VCode machine's into `Output`, its scratch bits dropped too
  -- (D833 option a: of any allocation `I` into a register whose gate is the register's and whose run is `O`'s into it)
  direct-coreG : ∀ {IO} (I : AbstractReg → AbstractInstr) (O : OutI IO)
               → (∀ r s al → FlatMachine.gate-ok {FS} (I r) s al ≡ regIn FS r)
               → (∀ r s al → AbstractExec.exec-abstract {FS} (I r) s al
                               ≡ (record s { regs = writeReg (dropScratch r (LocState.regs s)) r (OutI.o-word O al) } , OutI.o-al O al))
               → ∀ d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → (col d <ᵇ k) ≡ true
               → Post (run IO m) fs (runS (I (Gp (col d)) ∷ []) fs) d (outOf (run IO m))
  direct-coreG {IO} I′ O ge xe d m fs R h (fr , fsl) ed =
    let s₀ = floc fs
        rg = LocState.regs s₀
        al = falloc fs
        I = I′ (Gp (col d))
        m₁ = mem (record (Mem.loc m) { regs = writeReg (OutI.o-drop O (LocState.regs (Mem.loc m))) Output (OutI.o-word O (Mem.alloc m)) }) (OutI.o-al O (Mem.alloc m))
        fs₁ : FlatState
        fs₁ = record fs { floc = record s₀ { regs = dropScratch (Gp (col d)) rg } ; falloc = OutI.o-al O al }
        ea = MemRel.al-eq R
        R₁ : MemRel B m₁ fs₁
        R₁ = record
          { al-eq  = cong (OutI.o-al O) ea
          ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
          ; pub    = λ l pl → trans (rd-regs (Mem.loc m) _ l) (trans (MemRel.pub R l pl) (sym (rd-regs s₀ _ l))) }
        P₁ = At.postGp m₁ fs₁ R₁ h d (outOf m₁) (OutI.o-word O al) (cong (OutI.o-word O) (sym ea)) ed (suc (fpc fs))
        post : Post m₁ fs (record fs₁ { floc = record (floc fs₁) { regs = writeReg (dropScratch (Gp (col d)) rg) (Gp (col d)) (OutI.o-word O al) } ; fpc = suc (fpc fs) }) d (outOf m₁)
        post = record
          { rel    = Post.rel P₁
          ; at-d   = Post.at-d P₁
          ; others = λ c ne → trans (Post.others P₁ c ne)
                                (cong (λ f → if c <ᵇ k then (if reg-ok rg (Gp c) then just (readReg rg (Gp c)) else nothing)
                                             else readLoc s₀ (AtStack f (slot k B c))) (OutI.o-cur O al))
          ; runs   = Post.runs P₁ }
    in subst (λ b′ → Post (run IO m) fs (if b′ then fs else flat-step-straight I fs) d (outOf (run IO m))) (sym h)
         (subst (λ G → Post (run IO m) fs (straight-at G I fs) d (outOf (run IO m))) (sym (trans (ge (Gp (col d)) s₀ al) (fr ed)))
           (subst (λ z → Post z fs (FlatMachine.straight-go {FS} I fs) d (outOf z)) (sym (run-out O m))
             (subst (λ r → Post m₁ fs (record fs { floc = proj₁ r ; falloc = proj₂ r ; fpc = suc (fpc fs) }) d (outOf m₁)) (sym (xe (Gp (col d)) s₀ al)) post)))

  direct-core : ∀ d j m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → (col d <ᵇ k) ≡ true
              → Post (run (instr-alloc-heap Output j) m) fs (runS (instr-alloc-heap (Gp (col d)) j ∷ []) fs) d (outOf (run (instr-alloc-heap Output j) m))
  direct-core d j = direct-coreG (λ r → instr-alloc-heap r j) (o-alloc j) (λ _ _ _ → refl) (λ _ _ _ → refl) d

  -- (D833 option a) the allocation with words pushed, into `d`'s register itself
  direct-coreT : ∀ d j m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → (col d <ᵇ k) ≡ true
               → Post (run (instr-list (l-bumpt Output j)) m) fs (runS (instr-list (l-bumpt (Gp (col d)) j) ∷ []) fs) d (outOf (run (instr-list (l-bumpt Output j)) m))
  direct-coreT d j = direct-coreG (λ r → instr-list (l-bumpt r j)) (o-bumpt j) (λ _ _ _ → refl) (λ _ _ _ → refl) d

  and-r : ∀ a b → (a ∧ b) ≡ true → b ≡ true
  and-r true  b e = e
  and-r false b ()

  valloc-by : ∀ d j (e : Env) m fs {Lin out : List ℕ} b → (RegOps.alloc-any ro ∧ (col d <ᵇ k)) ≡ b
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (valloc d j) e m
                  fs′ = runS (if b then instr-alloc-heap (Gp (col d)) j ∷ [] else instr-alloc-heap Output j ∷ put d) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  valloc-by d j e m fs {Lin} {out} true  eb R h Fd nm live sep = post-names e {Lin} {out} (direct-core d j m fs R h Fd (and-r (RegOps.alloc-any ro) _ eb)) nm live sep
  valloc-by d j e m fs {Lin} {out} false eb R h Fd nm live sep = post-names e {Lin} {out} (out-core (o-alloc j) d m fs R h Fd) nm live sep

  valloc-step : ∀ d j (e : Env) m fs {Lin out : List ℕ}
              → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
              → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
              → let r = stepI (valloc d j) e m ; fs′ = runS (insC (valloc d j)) fs in
                MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  valloc-step d j e m fs {Lin} {out} = valloc-by d j e m fs {Lin} {out} (RegOps.alloc-any ro ∧ (col d <ᵇ k)) refl

  -- ★ (D833 option a) `vbumpt d j`: as `valloc`'s, into `d`'s register where it has one
  vbumpt-by : ∀ d j (e : Env) m fs {Lin out : List ℕ} b → (col d <ᵇ k) ≡ b
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (vbumpt d j) e m
                  fs′ = runS (if b then instr-list (l-bumpt (gp d) j) ∷ [] else instr-list (l-bumpt Output j) ∷ store-at-slot (sl d) ∷ []) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vbumpt-by d j e m fs {Lin} {out} true  eb R h Fd nm live sep = post-names e {Lin} {out} (direct-coreT d j m fs R h Fd eb) nm live sep
  vbumpt-by d j e m fs {Lin} {out} false eb R h Fd nm live sep =
    subst (λ c → let r = stepI (vbumpt d j) e m
                     fs′ = runS (instr-list (l-bumpt Output j) ∷ (if c then instr-load (s-reg Output) (gp d) ∷ [] else store-at-slot (sl d) ∷ [])) fs in
                 MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false)
          eb (post-names e {Lin} {out} (out-core (o-bumpt j) d m fs R h Fd) nm live sep)

  vbumpt-step : ∀ d j (e : Env) m fs {Lin out : List ℕ}
              → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
              → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
              → let r = stepI (vbumpt d j) e m ; fs′ = runS (insC (vbumpt d j)) fs in
                MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vbumpt-step d j e m fs {Lin} {out} = vbumpt-by d j e m fs {Lin} {out} (col d <ᵇ k) refl
