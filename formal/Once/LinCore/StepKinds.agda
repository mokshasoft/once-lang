-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StepKinds — plan 0.146 B1.4b: AN IMAGE STEP BY ITS KIND.
--
-- A step's kind is its code's head (`LocalC`, `CoveredC`: decided on the
-- code, never by a case split on the step). The one case split on a step
-- (`covered-elim`) lives here, in a module with a small signature: a split
-- of `StepI` unifies its thirteen indices for each of its constructors, and
-- costs tens of seconds in a large module. Its users give their cases as
-- functions (no index unification at the use).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Level using (Level)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Data.List using ([]; _∷_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.StepKinds
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T; call)
open Sg using (kd; dom; cod)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; _∷ˢ_; Slots; Cfg; _∥_; see; seeAt; tailˢ)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw

------------------------------------------------------------------------
-- 1. WHICH STEPS ARE LOCAL: they stay in their root's code.
------------------------------------------------------------------------

-- a primitive other than a SigOp (whose lemma is owed)
NotOp : ∀ {Γ A B} → LTm Γ A B → Set
NotOp (lop s) = ⊥
{-# CATCHALL #-}
NotOp _       = ⊤

-- by the code: its first instruction
LocalI : ∀ {sh sh′} → Insᴵ sh sh′ → Set
LocalI unpair       = ⊤
LocalI pair         = ⊤
LocalI swap         = ⊤
LocalI (xchg _)     = ⊤
LocalI (lcopy _)    = ⊤
LocalI unit         = ⊤
LocalI (prim ds g)  = NotOp g
LocalI untag        = ⊤
LocalI untag₁       = ⊤
LocalI tag₁         = ⊤
LocalI elend        = ⊤
LocalI eunlend      = ⊤
LocalI elift        = ⊤
LocalI (epair _ _)  = ⊤
LocalI efst         = ⊤
LocalI esnd         = ⊤
LocalI eout         = ⊤
LocalI eoutq        = ⊤
LocalI eapp         = ⊤
LocalI epop         = ⊤
LocalI eword        = ⊤
LocalI oncify       = ⊤
{-# CATCHALL #-}
LocalI _            = ⊥

LocalC : ∀ {sh U} → Codeᴵ sh U → Set
LocalC (i ⨾ k)       = LocalI i
LocalC (case _ _)    = ⊤
LocalC (ecase _ _)   = ⊤
LocalC end           = ⊥
LocalC halted        = ⊥

Local : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
      → StepI c r m n t c′ r′ m′ n′ → Set
Local {c = c} _ = LocalC c

-- local, and not a `case` (whose branches are also a loop's dispatch)
StraightC : ∀ {sh U} → Codeᴵ sh U → Set
StraightC (i ⨾ k)     = LocalI i
StraightC (case _ _)  = ⊥
StraightC (ecase _ _) = ⊤
StraightC end         = ⊥
StraightC halted      = ⊥

straight-local : ∀ {sh U} (c : Codeᴵ sh U) → StraightC c → LocalC c
straight-local (i ⨾ k)     l = l
straight-local (ecase _ _) l = l

------------------------------------------------------------------------
-- 2. WHICH STEPS THE WORD LAYER COVERS: the local ones, a loop's turn, a
-- body's end, a call, a return.
------------------------------------------------------------------------

CoveredI : ∀ {sh sh′} → Insᴵ sh sh′ → Set
-- a primitive: an op (D445: relative to the machine's world), or a local one
data PrimCov {Γ} : ∀ {A B} → LTm Γ A B → Set where
  pc-op  : ∀ {s : Sig} → PrimCov (lop s)
  pc-loc : ∀ {A B} {g : LTm Γ A B} → NotOp g → PrimCov g

CoveredI (loop _) = ⊤
CoveredI (prim _ g) = PrimCov g
CoveredI (call _) = ⊤
-- a dispatch through a one-shot cell's code word, and its trampoline's cell part (D440)
CoveredI icall    = ⊤
CoveredI open1    = ⊤
-- an observation's dispatch (at the empty table, D442) and its trampoline's cell part
CoveredI (iobs _) = ⊤
CoveredI nopen    = ⊤
-- a free's dispatch (a closure's, a ν's) and its trampoline's cell part (D436)
CoveredI cfree    = ⊤
CoveredI nfree    = ⊤
CoveredI fopen    = ⊤
-- a many-use dispatch and its trampoline's cell part (D444)
CoveredI icallω   = ⊤
CoveredI openω    = ⊤
-- a copy's dispatch (a closure's, a ν's) and its trampoline's cell part and fresh cell (D436)
CoveredI ccopy    = ⊤
CoveredI ncopy    = ⊤
CoveredI copen    = ⊤
CoveredI reclose  = ⊤
{-# CATCHALL #-}
CoveredI i = LocalI i

CoveredC : ∀ {sh U} → Codeᴵ sh U → Set
CoveredC (i ⨾ k)     = CoveredI i
CoveredC (case _ _)  = ⊤
CoveredC (ecase _ _) = ⊤
CoveredC end         = ⊤
CoveredC halted      = ⊥

Covered : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
        → StepI c r m n t c′ r′ m′ n′ → Set
Covered {c = c} _ = CoveredC c
------------------------------------------------------------------------
-- 3. ★ THE SPLITS ON A STEP, as eliminators. Their cases come as one
-- record: a split unifies a step's indices with the whole clause context,
-- and a record variable keeps that context small (the cases as 22 separate
-- arguments made one split 48 s, as one record ~6 s).
------------------------------------------------------------------------

module _ {ℓ : Level} {T : Sh} where

  -- what a split gives, by the step
  Motive : Set (Level.suc ℓ)
  Motive = ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m : Cfg sh} {n : ℕ} {t}
             {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set ℓ

  -- a covered step, by its kind: a straight step, a `case` (a loop's
  -- dispatch too), a loop's turn, a body's end, a call, a return
  record CoveredCases : Set (Level.suc ℓ) where
    field
      P   : Motive
      loc : ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
            (st : StepI c r m n t c′ r′ m′ n′) → StraightC c → P st
      cs₁ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {a : MV A} {os : Stk S} {n}
          → P (i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n})
      cs₂ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {b : MV B} {os : Stk S} {n}
          → P (i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b} {os = os} {n = n})
      lp  : ∀ {E Es A B S U} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U}
              {r : Ret U T} {m : Cfg (E ∷ Es ∣ A ∷ S)} {n}
          → P (i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n})
      rti : ∀ {sh U} {k : Codeᴵ sh U} {r : Ret U T} {m : Cfg sh} {n}
          → P (i-reti {k = k} {r = r} {m = m} {n = n})
      cl  : ∀ {σ Es S U} {κ : Key σ} {k : Codeᴵ (top σ ⊳ Es ∣ cod σ ∷ S) U} {r : Ret U T}
              {es : Slots (top σ ⊳ Es)} {a : MV (dom σ)} {os : Stk S} {n}
          → P (i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n})
      rt  : ∀ {t Es B S U} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots (t ⊳ Es)} {os : Stk S}
              {e′ : Slots (t ⊳ [])} {b : MV B} {n}
          → P (i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n})
      ic  : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {i} {lam : Lam once g X A B}
              {x : MV X} {a : MV A} {os : Stk S} {n}
          → P (i-icall {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      op1 : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) U} {r : Ret U T} {es : Slots Es} {i} {lam : Lam once g X A B}
              {x : MV X} {a : MV A} {os : Stk S} {n}
          → P (i-open1 {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      -- ★ D480: a many-use closure applied owned, and its owned entry's cell part
      nop : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
              {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
          → P (i-nopen {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      iob : ∀ {Γ} {ds : Defs Γ} {Es F S S′ U} {k : Codeᴵ (Es ∣ LF∙ F (Nu F) ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
              {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
          → P (i-iobs {ds = ds} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      cf  : ∀ {Es kd g X A B S U} {c : Codeᴵ (Es ∣ One ∷ S) U} {r : Ret U T} {es : Slots Es} {i} {lam : Lam kd g X A B}
              {x : MV X} {os : Stk S} {n}
          → P (i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n})
      nf  : ∀ {Es F S S′ U} {c : Codeᴵ (Es ∣ One ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
              {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
          → P (i-nfree {c = c} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      fo  : ∀ {Es kd g X A B S U} {k : Codeᴵ (Es ∣ X ∷ S) U} {r : Ret U T} {es : Slots Es} {i} {lam : Lam kd g X A B}
              {x : MV X} {os : Stk S} {n}
          → P (i-fopen {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n})
      foν : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U T} {es : Slots Es} {i}
              {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
          → P (i-fopenν {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      icω : ∀ {Es g X A B S U} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U} {r : Ret U T}
              {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {a : MV A} {os : Stk S} {n}
              (eq : see es ≡ mfn i lam x)
          → P (i-icallω {k = k} {r = r} {lam = lam} {i = i} {x = x} {es = es} {a = a} {os = os} {n = n} eq)
      opω : ∀ {Es g X A B S U} {k : Codeᴵ (X ∷ Fn many g A B ∷ Es ∣ S) U} {r : Ret U T}
              {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {os : Stk S} {n}
              (eq : see es ≡ mfn i lam x)
          → P (i-shuffle {k = k} {r = r} {n = n} (sh-openω {lam = lam} {i = i} {x = x} {es = es} {os = os} eq))
      cc  : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T}
              {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
              (eq : see es ≡ mfn i lam x)
          → P (i-ccopy {k = k} {r = r} {lam = lam} {i = i} {x = x} {es = es} {os = os} {n = n} eq)
      nc  : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T} {i} {p : MV (Coalg F S ⊗t S)}
              {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
              (eq : see es ≡ mnu i p)
          → P (i-ncopy {k = k} {r = r} {i = i} {p = p} {es = es} {os = os} {n = n} eq)
      co  : ∀ {Es kd g X A B S U} {k : Codeᴵ (X ∷ Fn kd g A B ∷ Es ∣ S) U} {r : Ret U T}
              {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
              (eq : see es ≡ mfn i lam x)
          → P (i-shuffle {k = k} {r = r} {n = n} (sh-copen {lam = lam} {i = i} {x = x} {es = es} {os = os} eq))
      coν : ∀ {Es F S S′ U} {k : Codeᴵ ((Coalg F S ⊗t S) ∷ Nu F ∷ Es ∣ S′) U} {r : Ret U T}
              {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
              (eq : see es ≡ mnu i p)
          → P (i-shuffle {k = k} {r = r} {n = n} (sh-copenν {i = i} {p = p} {es = es} {os = os} eq))
      rc  : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T}
              {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os : Stk S} {n}
              (eq : see es ≡ mfn i lam x)
          → P (i-reclose {k = k} {r = r} {lam = lam} {i = i} {x = x} {es = es} {x′ = x′} {os = os} {n = n} eq)
      rcν : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T}
              {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
              (eq : see es ≡ mnu i p)
          → P (i-recloseν {k = k} {r = r} {i = i} {p = p} {es = es} {p′ = p′} {os = os} {n = n} eq)
      op  : ∀ {Γ} {ds : Defs Γ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U T} {es : Slots Es}
              {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t}
              (run : Run ds (lop s) mone x n (gives w n′) t)
          → P (i-prim {ds = ds} {g = lop s} {k = k} {r = r} {es = es} {v = x} {w = w} {os = os} {n = n} {n′ = n′} run)
      ope : ∀ {Γ} {ds : Defs Γ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U T} {es : Slots Es}
              {x : MV ⌜ sdom s ⌝} {os : Stk S} {n t}
              (p : OpPath (opF s (toF (sdom s) (er x))) t (inj₂ Why.halted))
          → P (i-opend {ds = ds} {s = s} {k = k} {r = r} {es = es} {x = x} {os = os} {n = n} p)

  covered-elim : (C : CoveredCases) → ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
                 (st : StepI c r m n t c′ r′ m′ n′) → CoveredC c → CoveredCases.P C st
  covered-elim C i-loop          _ = CoveredCases.lp C
  covered-elim C i-reti          _ = CoveredCases.rti C
  covered-elim C i-call          _ = CoveredCases.cl C
  covered-elim C i-ret           _ = CoveredCases.rt C
  covered-elim C i-case₁         _ = CoveredCases.cs₁ C
  covered-elim C i-case₂         _ = CoveredCases.cs₂ C
  covered-elim C st@i-unpair      v = CoveredCases.loc C st v
  covered-elim C st@i-pair        v = CoveredCases.loc C st v
  covered-elim C st@i-swap        v = CoveredCases.loc C st v
  covered-elim C st@(i-xchg _)    v = CoveredCases.loc C st v
  covered-elim C st@(i-lcopy _)   v = CoveredCases.loc C st v
  covered-elim C st@i-unit        v = CoveredCases.loc C st v
  covered-elim C st@(i-prim _)    (pc-loc v) = CoveredCases.loc C st v
  covered-elim C (i-prim run)     pc-op      = CoveredCases.op C run
  covered-elim C st@i-untag       v = CoveredCases.loc C st v
  covered-elim C st@i-untag₁      v = CoveredCases.loc C st v
  covered-elim C st@i-tag₁        v = CoveredCases.loc C st v
  covered-elim C st@i-elend       v = CoveredCases.loc C st v
  covered-elim C st@i-eunlend     v = CoveredCases.loc C st v
  covered-elim C st@i-elift       v = CoveredCases.loc C st v
  covered-elim C st@(i-shuffle (sh-epair _)) v = CoveredCases.loc C st v
  covered-elim C st@(i-efst _)    v = CoveredCases.loc C st v
  covered-elim C st@(i-esnd _)    v = CoveredCases.loc C st v
  covered-elim C st@(i-eout _)    v = CoveredCases.loc C st v
  covered-elim C st@(i-eoutq _)   v = CoveredCases.loc C st v
  covered-elim C st@(i-ecase₁ _)  v = CoveredCases.loc C st v
  covered-elim C st@(i-ecase₂ _)  v = CoveredCases.loc C st v
  covered-elim C st@(i-eapp _)    v = CoveredCases.loc C st v
  covered-elim C st@i-epop        v = CoveredCases.loc C st v
  covered-elim C st@(i-eword _)   v = CoveredCases.loc C st v
  covered-elim C st@i-oncify      v = CoveredCases.loc C st v
  covered-elim C (i-opend p)      pc-op      = CoveredCases.ope C p
  covered-elim C (i-opend _)      (pc-loc ())
  covered-elim C i-icall          _ = CoveredCases.ic C
  covered-elim C (i-icallω {es = es} eq) _ = CoveredCases.icω C {es = es} eq
  covered-elim C i-iobs           _ = CoveredCases.iob C
  covered-elim C (i-ccopy {es = es} eq)  _ = CoveredCases.cc C {es = es} eq
  covered-elim C (i-ncopy {es = es} eq)  _ = CoveredCases.nc C {es = es} eq
  covered-elim C i-cfree          _ = CoveredCases.cf C
  covered-elim C i-nfree          _ = CoveredCases.nf C
  covered-elim C i-open1          _ = CoveredCases.op1 C
  covered-elim C (i-openω {es = es} eq)  _ = CoveredCases.opω C {es = es} eq
  covered-elim C i-nopen          _ = CoveredCases.nop C
  covered-elim C (i-copen {es = es} eq)  _ = CoveredCases.co C {es = es} eq
  covered-elim C (i-copenν {es = es} eq) _ = CoveredCases.coν C {es = es} eq
  covered-elim C (i-reclose {es = es} eq) _ = CoveredCases.rc C {es = es} eq
  covered-elim C (i-recloseν {es = es} eq) _ = CoveredCases.rcν C {es = es} eq
  covered-elim C i-fopen          _ = CoveredCases.fo C
  covered-elim C i-fopenν         _ = CoveredCases.foν C

  -- a local step, by its constructor
  record LocalCases : Set (Level.suc ℓ) where
    field
      P       : Motive
      unpair′ : ∀ {Es A B S U} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U} {r : Ret U T} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {n}
              → P (i-shuffle {k = k} {r = r} {n = n} (sh-unpair {es = es} {a = a} {b = b} {os = os}))
      pair′ : ∀ {Es A B S U} {k : Codeᴵ (Es ∣ (A ⊗t B) ∷ S) U} {r : Ret U T} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {n}
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-pair {es = es} {a = a} {b = b} {os = os}))
      swap′ : ∀ {Es A B S U} {k : Codeᴵ (Es ∣ B ∷ A ∷ S) U} {r : Ret U T} {es : Slots Es} {a : MV A} {b : MV B} {os : Stk S} {n}
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-swap {es = es} {a = a} {b = b} {os = os}))
      -- (D505: the exchange)
      xchg′ : ∀ {Es F L S U} {e : LF∙ F (μt F) ≡ L} {k : Codeᴵ (Es ∣ μt F ∷ L ∷ S) U} {r : Ret U T} {es : Slots Es}
                {x x′ : MV (μt F)} {a a′ : MV L} {os : Stk S} {n} (g : Xchg e x a x′ a′)
            → P (i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
      -- (D513: a list's copy, one step)
      lcopy′ : ∀ {Es F S U} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U} {r : Ret U T} {es : Slots (μt F ∷ Es)}
                 {os : Stk S} {n} (g : copyPick F ≡ just l)
             → P (i-lcopy {l = l} {k = k} {r = r} {es = es} {os = os} {n = n} g)
      unit′ : ∀ {Es S U} {k : Codeᴵ (Es ∣ One ∷ S) U} {r : Ret U T} {es : Slots Es} {os : Stk S} {n}
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-unit {es = es} {os = os}))
      prim′ : ∀ {Γ} {ds : Defs Γ} {Es A B S U} {g : LTm Γ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es}
                {v : MV A} {w : MV B} {os : Stk S} {n n′ t} (run : Run ds g mone v n (gives w n′) t) → NotOp g
            → P (i-prim {k = k} {r = r} {es = es} {os = os} run)
      untag′ : ∀ {Es l X A S U} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) U} {r : Ret U T} {es : Slots Es} {x : MV X} {a : MV A} {os : Stk S} {n}
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-untag {l = l} {es = es} {x = x} {a = a} {os = os}))
      untag₁′ : ∀ {Es l X S U} {k : Codeᴵ (Es ∣ X ∷ S) U} {r : Ret U T} {es : Slots Es} {x : MV X} {os : Stk S} {n}
              → P (i-shuffle {k = k} {r = r} {n = n} (sh-untag₁ {l = l} {es = es} {x = x} {os = os}))
      tag₁′ : ∀ {Es l X S U} {k : Codeᴵ (Es ∣ Ct l X ∷ S) U} {r : Ret U T} {es : Slots Es} {x : MV X} {os : Stk S} {n}
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-tag₁ {es = es} {x = x} {os = os}))
      case₁′ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {a : MV A} {os : Stk S} {n}
             → P (i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n})
      case₂′ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T} {es : Slots Es} {b : MV B} {os : Stk S} {n}
             → P (i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b} {os = os} {n = n})
      elend′ : ∀ {E Es X A S U} {k : Codeᴵ ((E ⊗t X) ∷ E ∷ Es ∣ A ∷ S) U} {r : Ret U T} {es : Slots (E ∷ Es)} {x : MV X} {a : MV A} {os : Stk S} {n}
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-elend {es = es} {x = x} {a = a} {os = os}))
      eunlend′ : ∀ {E Es X B S U} {k : Codeᴵ (E ∷ Es ∣ (X ⊗t B) ∷ S) U} {r : Ret U T} {e : MV E} {es : Slots (E ∷ Es)}
                   {x : MV X} {w : MV B} {os : Stk S} {n}
               → P (i-shuffle {k = k} {r = r} {n = n} (sh-eunlend {e = e} {es = es} {x = x} {w = w} {os = os}))
      elift′ : ∀ {Es S U} {k : Codeᴵ (One ∷ Es ∣ S) U} {r : Ret U T} {es : Slots Es} {os : Stk S} {n}
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-elift {es = es} {os = os}))
      -- ★ D520
      epair′ : ∀ {E Y X Es S U} {p} {q : (Y ⊗t E) ∈ Es} {k : Codeᴵ ((X ⊗t E) ∷ X ∷ Es ∣ S) U} {r : Ret U T} {e : MV E} {y : MV Y}
                 {es : Slots (X ∷ Es)} {os : Stk S} {n} (eq : seeAt q (tailˢ es) ≡ mpair y e)
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-epair {p = p} {q = q} {es = es} {os = os} eq))
      efst′ : ∀ {E₁ E₂ Es S U} {k : Codeᴵ (E₁ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S) U} {r : Ret U T} {e₁ : MV E₁} {e₂ : MV E₂}
                {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S} {n} (eq : see es ≡ mpair e₁ e₂)
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-efst {es = es} {os = os} eq))
      esnd′ : ∀ {E₁ E₂ Es S U} {k : Codeᴵ (E₂ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S) U} {r : Ret U T} {e₁ : MV E₁} {e₂ : MV E₂}
                {es : Slots ((E₁ ⊗t E₂) ∷ Es)} {os : Stk S} {n} (eq : see es ≡ mpair e₁ e₂)
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-esnd {es = es} {os = os} eq))
      eout′ : ∀ {F Es S U} {k : Codeᴵ (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S) U} {r : Ret U T} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
                (eq : see es ≡ mmu i v)
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-eout {es = es} {os = os} eq))
      eoutq′ : ∀ {F Es S U} {k : Codeᴵ (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S) U} {r : Ret U T} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
                 (eq : see es ≡ mmu i v)
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-eoutq {es = es} {os = os} eq))
      ecase₁′ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
                  {r : Ret U T} {e : MV E₁} {es : Slots ((E₁ ⊕t E₂) ∷ Es)} {os : Stk S} {n} (eq : see es ≡ minl e)
              → P (i-ecase₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} eq)
      ecase₂′ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
                  {r : Ret U T} {e : MV E₂} {es : Slots ((E₁ ⊕t E₂) ∷ Es)} {os : Stk S} {n} (eq : see es ≡ minr e)
              → P (i-ecase₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} eq)
      eapp′ : ∀ {l X Es S U} {k : Codeᴵ (X ∷ Ct l X ∷ Es ∣ S) U} {r : Ret U T} {x : MV X} {es : Slots (Ct l X ∷ Es)} {os : Stk S} {n}
                (eq : see es ≡ mct x)
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-eapp {es = es} {os = os} eq))
      epop′ : ∀ {E Es S U} {k : Codeᴵ (Es ∣ S) U} {r : Ret U T} {e : MV E} {es : Slots Es} {os : Stk S} {n}
            → P (i-shuffle {k = k} {r = r} {n = n} (sh-epop {e = e} {es = es} {os = os}))
      eword′ : ∀ {b Es S U} {k : Codeᴵ (Bt b ∷ Es ∣ Bt b ∷ S) U} {r : Ret U T} {x} {es : Slots (Bt b ∷ Es)} {os : Stk S} {n}
                 (eq : see es ≡ mbase x)
             → P (i-shuffle {k = k} {r = r} {n = n} (sh-eword {es = es} {os = os} eq))
      -- ★ D480: a many-use cell made one-shot (its word 4 into its word 1)
      oncify′ : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U} {r : Ret U T} {es : Slots Es} {i}
                  {lam : Lam many g X A B} {x : MV X} {a : MV A} {os : Stk S} {n}
              → P (i-oncify {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})

  local-elim : (C : LocalCases) → ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
               (st : StepI c r m n t c′ r′ m′ n′) → LocalC c → LocalCases.P C st
  local-elim C i-unpair                  _ = LocalCases.unpair′ C
  local-elim C i-pair                    _ = LocalCases.pair′ C
  local-elim C i-swap                    _ = LocalCases.swap′ C
  local-elim C (i-xchg g)                _ = LocalCases.xchg′ C g
  local-elim C (i-lcopy g)               _ = LocalCases.lcopy′ C g
  local-elim C i-unit                    _ = LocalCases.unit′ C
  local-elim C (i-prim run)              l = LocalCases.prim′ C run l
  local-elim C i-untag                   _ = LocalCases.untag′ C
  local-elim C i-untag₁                  _ = LocalCases.untag₁′ C
  local-elim C i-tag₁                    _ = LocalCases.tag₁′ C
  local-elim C i-case₁                   _ = LocalCases.case₁′ C
  local-elim C i-case₂                   _ = LocalCases.case₂′ C
  local-elim C i-elend                   _ = LocalCases.elend′ C
  local-elim C i-eunlend                 _ = LocalCases.eunlend′ C
  local-elim C i-elift                   _ = LocalCases.elift′ C
  local-elim C (i-shuffle (sh-epair {q = q} {es = es} eq)) _ = LocalCases.epair′ C {q = q} {es = es} eq
  local-elim C (i-efst {es = es} eq)     _ = LocalCases.efst′ C {es = es} eq
  local-elim C (i-esnd {es = es} eq)     _ = LocalCases.esnd′ C {es = es} eq
  local-elim C (i-eout {es = es} eq)     _ = LocalCases.eout′ C {es = es} eq
  local-elim C (i-eoutq {es = es} eq)    _ = LocalCases.eoutq′ C {es = es} eq
  local-elim C (i-ecase₁ {es = es} eq)   _ = LocalCases.ecase₁′ C {es = es} eq
  local-elim C (i-ecase₂ {es = es} eq)   _ = LocalCases.ecase₂′ C {es = es} eq
  local-elim C (i-eapp {es = es} eq)     _ = LocalCases.eapp′ C {es = es} eq
  local-elim C i-epop                    _ = LocalCases.epop′ C
  local-elim C (i-eword {es = es} eq)    _ = LocalCases.eword′ C {es = es} eq
  local-elim C i-oncify                _ = LocalCases.oncify′ C
  local-elim C (i-opend _)    ()
  local-elim C i-loop         ()
  local-elim C i-call         ()
  local-elim C i-ret          ()
  local-elim C i-reti         ()
  local-elim C i-icall        ()
  local-elim C (i-icallω _)   ()
  local-elim C i-iobs         ()
  local-elim C (i-ccopy _)    ()
  local-elim C (i-ncopy _)    ()
  local-elim C i-cfree        ()
  local-elim C i-nfree        ()
  local-elim C i-open1        ()
  local-elim C (i-openω _)    ()
  local-elim C i-nopen        ()
  local-elim C (i-copen _)    ()
  local-elim C (i-copenν _)   ()
  local-elim C (i-reclose _)  ()
  local-elim C (i-recloseν _) ()
  local-elim C i-fopen        ()
  local-elim C i-fopenν       ()

