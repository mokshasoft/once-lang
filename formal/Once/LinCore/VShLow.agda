-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLow — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★ THE LOWERING KEEPS `VShLBase`'s RUN INVARIANT (`lowI-ok`, `lowC-ok`,
-- one mutual induction over the image code): at names in scope of their
-- types' widths (`OkN`), a continuation that does (`KH`), every code a
-- cell-free image code lowers to (`NoCellC`: a trampoline's cell part is
-- never in a block) is scoped, its targets of their arities, its calls
-- checked under `CallH`, its vops passing, its returns of `mr`'s width, and so
-- is every block it adds. The plumbing is names only; the rest is the
-- `VShL*` lemmas'.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLow (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LTy; LF∙; μt)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; module In)
open import Once.LinCore.VCode fmt using (VFun; VCode)
open import Once.LinCore.VShScope fmt using (_⊆_)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.NoCell fmt ans bw using (NoCellI; NoCellC)
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}
open import Once.LinCore.VShLPrim fmt bw {FSm} using (len-take; len-drop; module Pr)
open import Once.LinCore.VShLLoop fmt bw {FSm} using (module Lp)
open import Once.LinCore.VShLCase fmt bw {FSm} using (module Cs)
open import Once.LinCore.VShLCall fmt bw {FSm} using (module Cl)

module Lw (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (IIn; CIn)
  open Pr U ncty ldConst VP mr using (muOut-ok; xchgL-ok; prim-ok)
  open Lp U ncty ldConst VP mr using (loop-ok)
  open Cs U ncty ldConst VP mr using (case-ok; ecase-ok)
  open Cl U ncty ldConst VP mr using (kn-top; call-ok; icall-ok; icallω-ok; iobs-ok; ccopy-ok; ncopy-ok; cfree-ok; nfree-ok; lcopy-ok)

  -- an entry's names, found
  okA-lookup : ∀ {D xs T} {ns : All (λ _ → Nm) xs} → OkA D ns → (q : T ∈ xs) → OkW D T (Data.List.Relation.Unary.All.lookup ns q)
  okA-lookup {ns = n ∷ ns} (o , os) (here refl) = o
  okA-lookup {ns = n ∷ ns} (o , os) (there q)   = okA-lookup os q

  len-cat : ∀ (a b : List ℕ) {m n} → length a ≡ m → length b ≡ n → length (a ++ b) ≡ m + n
  len-cat a b la lb = trans (Data.List.Properties.length-++ a) (cong₂ _+_ la lb)

  ----------------------------------------------------------------------
  -- ★★ THE MUTUAL INDUCTION
  ----------------------------------------------------------------------

  lowI-ok : ∀ {Ω Dk D sh sh′} (i : Insᴵ sh sh′) (nm : Nms sh) (ev : IIn i) (k : Kont sh′) σ
          → NoCellI i → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowI nm i ev k σ)
  lowC-ok : ∀ {Ω Dk D sh T} (c : Codeᴵ sh T) (nm : Nms sh) (ev : CIn c) (k : Kont T) σ
          → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowC nm c ev k σ)

  -- plumbing
  lowI-ok {D = D} (unpair {A = A} {B}) (v ∥ₙ (ab ∷ o)) ev k σ nc (ov , ((sab , lab) , oo)) dk kh =
    kh _ σ D (ov , ((⊆-take (wsz A) sab , len-take (wsz A) (wsz B) ab lab) , ((⊆-drop (wsz A) sab , len-drop (wsz A) (wsz B) ab lab) , oo))) dk
  lowI-ok {D = D} pair (v ∥ₙ (a ∷ b ∷ o)) ev k σ nc (ov , ((sa , la) , ((sb , lb) , oo))) dk kh =
    kh _ σ D (ov , ((⊆-app sa sb , len-cat a b la lb) , oo)) dk
  lowI-ok {D = D} swap (v ∥ₙ (a ∷ b ∷ o)) ev k σ nc (ov , (oa , (ob , oo))) dk kh = kh _ σ D (ov , (ob , (oa , oo))) dk
  lowI-ok {D = D} unit (v ∥ₙ o) ev k σ nc (ov , oo) dk kh = kh _ σ D (ov , ((⊆-[] , refl) , oo)) dk
  lowI-ok {D = D} untag (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} untag₁ (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} tag₁ (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} oncify (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} (elend {X = X} {A}) ((e ∷ v) ∥ₙ (xa ∷ o)) ev k σ nc (((se , le) , ov) , ((sxa , lxa) , oo)) dk kh =
    kh _ σ D ((((⊆-app se (⊆-take (wsz X) sxa) , len-cat e (Data.List.take (wsz X) xa) le (len-take (wsz X) (wsz A) xa lxa)) , ((se , le) , ov)))
             , ((⊆-drop (wsz X) sxa , len-drop (wsz X) (wsz A) xa lxa) , oo)) dk
  lowI-ok {D = D} (eunlend {E = E} {X = X}) ((ex ∷ e ∷ v) ∥ₙ (b ∷ o)) ev k σ nc (((sex , lex) , (oe , ov)) , ((sb , lb) , oo)) dk kh =
    kh _ σ D ((oe , ov) , ((⊆-app (⊆-drop (wsz E) sex) sb , len-cat (Data.List.drop (wsz E) ex) b (len-drop (wsz E) (wsz X) ex lex) lb) , oo)) dk
  lowI-ok {D = D} elift (v ∥ₙ o) ev k σ nc (ov , oo) dk kh = kh _ σ D (((⊆-[] , refl) , ov) , oo) dk
  lowI-ok {D = D} (efst {E₁ = E₁} {E₂}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    kh _ σ D (((⊆-take (wsz E₁) se , len-take (wsz E₁) (wsz E₂) e le) , ((se , le) , ov)) , oo) dk
  lowI-ok {D = D} (esnd {E₁ = E₁} {E₂}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    kh _ σ D (((⊆-drop (wsz E₁) se , len-drop (wsz E₁) (wsz E₂) e le) , ((se , le) , ov)) , oo) dk
  lowI-ok {D = D} eapp ((e ∷ v) ∥ₙ o) ev k σ nc ((oe , ov) , oo) dk kh = kh _ σ D ((oe , (oe , ov)) , oo) dk
  lowI-ok {D = D} epop ((e ∷ v) ∥ₙ o) ev k σ nc ((oe , ov) , oo) dk kh = kh _ σ D (ov , oo) dk
  lowI-ok {D = D} eword ((e ∷ v) ∥ₙ (u ∷ o)) ev k σ nc ((oe , ov) , (ou , oo)) dk kh = kh _ σ D ((oe , ov) , (oe , oo)) dk
  lowI-ok {D = D} (epair {E = E} {Y} p q) ((x ∷ v) ∥ₙ o) ev k σ nc (((sx , lx) , ov) , oo) dk kh =
    kh _ σ D (((⊆-app sx (⊆-drop (wsz Y) (proj₁ ol)) , len-cat x (Data.List.drop (wsz Y) (Data.List.Relation.Unary.All.lookup v q)) lx (len-drop (wsz Y) (wsz E) (Data.List.Relation.Unary.All.lookup v q) (proj₂ ol))) , ((sx , lx) , ov)) , oo) dk
    where ol = okA-lookup ov q
  -- a prim
  lowI-ok {D = D} (prim ds g) nm@(v ∥ₙ (a ∷ o)) ev k σ nc ok@(ov , (oa , oo)) dk kh =
    prim-ok ds g ev a (λ r → k (v ∥ₙ (r ∷ o))) σ oa ⊆-refl (kn-top nm k kh ok dk)
  -- a node's layer read
  lowI-ok {D = D} (eout {F = F}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd e) (λ r → k ((r ∷ e ∷ v) ∥ₙ o)) σ (hd-in le se) ⊆-refl
      (λ r σ′ D′ lr sr dd → kh ((r ∷ e ∷ v) ∥ₙ o) σ′ D′ (((sr , lr) , okA-wk {xs = μt F ∷ _} {ns = e ∷ v} dd ((se , le) , ov)) , okA-wk dd oo) (⊆-tr dk dd))
  lowI-ok {D = D} (eoutq {F = F}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd e) (λ r → k ((r ∷ e ∷ v) ∥ₙ o)) σ (hd-in le se) ⊆-refl
      (λ r σ′ D′ lr sr dd → kh ((r ∷ e ∷ v) ∥ₙ o) σ′ D′ (((sr , lr) , okA-wk {xs = μt F ∷ _} {ns = e ∷ v} dd ((se , le) , ov)) , okA-wk dd oo) (⊆-tr dk dd))
  -- the exchange
  lowI-ok {D = D} (xchg {F = F} refl) (v ∥ₙ (p ∷ l ∷ o)) ev k σ nc (ov , ((sp , lp) , ((sl , ll) , oo))) dk kh =
    xchgL-ok F p l (λ p′ old σ′ → k (v ∥ₙ (p′ ∷ old ∷ o)) σ′) σ lp sp ll sl ⊆-refl
      (λ p′ r σ′ D′ lp′ lr sp′ sr dd → kh (v ∥ₙ (p′ ∷ r ∷ o)) σ′ D′ (okA-wk dd ov , ((sp′ , lp′) , ((sr , lr) , okA-wk dd oo))) (⊆-tr dk dd))
  -- calls, a cell's code words, a list's copy
  lowI-ok (call κ) nm ev k σ nc ok dk kh = call-ok κ ev nm k σ ok dk kh
  lowI-ok icall nm ev k σ nc ok dk kh = icall-ok ev nm k σ ok dk kh
  lowI-ok icallω nm ev k σ nc ok dk kh = icallω-ok ev nm k σ ok dk kh
  lowI-ok (iobs ds) nm ev k σ nc ok dk kh = iobs-ok ds ev nm k σ ok dk kh
  lowI-ok ccopy nm ev k σ nc ok dk kh = ccopy-ok ev nm k σ ok dk kh
  lowI-ok ncopy nm ev k σ nc ok dk kh = ncopy-ok ev nm k σ ok dk kh
  lowI-ok cfree nm ev k σ nc ok dk kh = cfree-ok ev nm k σ ok dk kh
  lowI-ok nfree nm ev k σ nc ok dk kh = nfree-ok ev nm k σ ok dk kh
  lowI-ok (lcopy l) nm ev k σ nc ok dk kh = lcopy-ok l ev nm k σ ok dk kh
  -- the loop
  lowI-ok (loop {cnt = cnt} c) nm ev k σ nc ok dk kh =
    loop-ok {cnt = cnt} nm c ev k σ (λ nm′ k′ σ′ D′ ok′ dk′ kh′ → lowC-ok c nm′ ev k′ σ′ nc ok′ dk′ kh′) ok dk kh
  -- `stuck` lowers to `leave`; a trampoline's cell part is not here
  lowI-ok stuck nm ev k σ nc ok dk kh = run-leave σ
  lowI-ok open1 nm ev k σ () ok dk kh
  lowI-ok openω nm ev k σ () ok dk kh
  lowI-ok nopen nm ev k σ () ok dk kh
  lowI-ok copen nm ev k σ () ok dk kh
  lowI-ok reclose nm ev k σ () ok dk kh
  lowI-ok fopen nm ev k σ () ok dk kh

  lowC-ok {D = D} end nm ev k σ nc ok dk kh = kh nm σ D ok dk
  lowC-ok halted nm ev k σ () ok dk kh
  lowC-ok (i ⨾ c) nm (ei , ec) k σ (ni , nc) ok dk kh =
    lowI-ok i nm ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ ni ok dk (λ nT σ′ D′ ok′ dk′ → lowC-ok c nT ec k σ′ nc ok′ dk′ kh)
  lowC-ok (case c₁ c₂) nm (e₁ , e₂) k σ (n₁ , n₂) ok dk kh =
    case-ok nm c₁ c₂ e₁ e₂ k σ (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₁ nm′ e₁ k σ′ n₁ ok′ dk′ kh)
                               (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₂ nm′ e₂ k σ′ n₂ ok′ dk′ kh) ok dk
  lowC-ok (ecase c₁ c₂) nm (e₁ , e₂) k σ (n₁ , n₂) ok dk kh =
    ecase-ok nm c₁ c₂ e₁ e₂ k σ (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₁ nm′ e₁ k σ′ n₁ ok′ dk′ kh)
                                (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₂ nm′ e₂ k σ′ n₂ ok′ dk′ kh) ok dk
