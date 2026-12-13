{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared (plan 0.111 S4 (c))
--
-- ★ A DECLARED op's call means its declaration (`ExternalMeant.Meant`): its
-- symbol names the declaration's callee (`CPU.CalleeFound`), which tracks the
-- meaning (`Conforms`), and the machine's interpretation answers that meaning
-- (`CPU.DeclaredReads`).
------------------------------------------------------------------------

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Data.List.Relation.Unary.All using (All)
open import Once.Name using (showCanonical; WordName)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Call)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Signature using (Signature; WellFormed; module Decl)
import Once.Spec.ABI.Conform as Conform
open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Codegen.StackDepth using (callee-window-words)
import Once.Spec.Observation as Obs
open import Once.Adequacy.SpecInterp using (toInterp)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared
  (FS : FrameSemantics) {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum)
  (num-eq : fs-numerics FS ≡ tn)
  (Sg : Signature) (wf : WellFormed Sg) (J : Obs.Interp Sg)
  (uniq : Unique (map (λ d → showCanonical (Decl.name d)) Sg)) (words : All (λ d → WordName (Decl.name d)) Sg)
  (at-meaning : FrameSemantics.fs-interp FS ≡ toInterp tn Sg wf J)
  (cs : Conform.Callees Sg M κ tn) (conforms : Conform.Conforms Sg M κ tn J cs)
  -- each callee keeps within the words declared for its name, which the room the code keeps holds
  (needs : CanonicalName → ℕ) (within : Conform.Within Sg M κ tn cs needs)
  (reserved : ∀ n → Convention.call-words κ + needs n ≤ callee-window-words)
  where

open import Data.Empty using (⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs.Properties as AllPairs
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (inj₁; inj₂)
import Once.Core.Decl
open Once.Core.Decl using (toB-⌜⌝)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Res using (Res; returns; mapRes)
open import Once.Contract using (_∈K?_)
import Once.Spec.Type as T
open T using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
open import Once.Type using (FitsInReg; fits-int; fits-float; fits-in-reg?)
open import Once.Type.Core using (isVoid?; isUnit?)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; SigOpSem; mk-info'; ffiV; callsV)
open import Once.Arith.SigOp.Builders using (arrow-sem-eff)
import Once.SigOp.Declared
open Once.SigOp.Declared using (DeclaredIn; constant; function)
open import Once.Contract using (ISig)
open import Once.Adequacy.SpecFront.Render using (render-inj)
open import Once.Core.Decl using (toISig)
import Once.Spec.Grade as G′
open SigOpInfo using (name; sem)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Spec.Boundary using (readAt)
open import Once.IR.Semantics.Boundary using (atTarget)
open import Once.IR.Semantics.Event using (toEvent)
open import Once.IR.Semantics.Trace using (calls; callOp; callKey)
import Once.IR.Semantics.Trace as Tr
import Once.Spec.Signature as S
open S using (BTy; _∶_; operation; argAt; NotEmpty; OneName; op)
open import Once.CCC.Machine.SMCore using (LocState; module LocState; StoredValue; SV-Lit; SV-Tag; SV-Code; SV-Ptr; readReg; Input1; sv-as-loc; module AbstractExec)
open LocState using (regs; ev-log)
open AbstractExec {FS} using (decode-at; unread?; pure-sigop-out-aux; pure-sigop-out-val; res-sv; res-just; pure-ans-at; call-ans-at; call-sigop-val; call-sigop-ans; call-sigop-ans-at; call-sigop-dec)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Adequacy.CPU.Callees using (callee-at; implCallees; callee-of)
open import Once.Adequacy.CPU.CalleeFound using (callee-found)
import Once.Adequacy.CPU.DeclaredReads
import Once.Adequacy.SpecInterp.Reading
open import Once.Adequacy.SpecInterp using (toB; fromB; fromB-at)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS M κ tn using (Meant)
open Obs Sg using (module Model; module World)
open Obs.Interp J using (model; world)
open Model model using (constantᵐ; valueᵐ)
open Machine M using (State)
open Call M κ tn using (Asks; F; Callee; module Callee)

-- ★ every declaration's callee fits the room the code keeps
fits-of : ∀ h d (p : d ∈ Sg) → Convention.call-words κ + Callee.stack (callee-of cs h d p) ≤ callee-window-words
fits-of h (c ∶ S.constant b)    p = Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (Convention.call-words κ) (Conform.Within.consts within p)) (reserved c)
fits-of h (c ∶ S.value a q b)   p = Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (Convention.call-words κ) (Conform.Within.funs within p)) (reserved c)
fits-of h (c ∶ operation a q b) p = Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (Convention.call-words κ) (Conform.Within.ops within h (op p))) (reserved c)
private
  module R = Once.Adequacy.CPU.DeclaredReads Sg wf J uniq tn using (ι; constant-read; value-read; operation-call; operation-read)
  module G = Once.Adequacy.SpecInterp.Reading Sg wf J uniq tn using (ev-val; mem-view; wf-at; ⌞⌟-void; ⌞⌟-unit)

ty : BTy → Type
ty = S.⌜_⌝ {0}

-- AN OP IS DECLARED: its name is a declaration's, its types and its form that declaration's
data Declared {A B} (si : SigOpInfo A B) : Set where
  d-constant  : ∀ {b} → (name si ∶ S.constant b) ∈ Sg → A ≡ T.Unit → B ≡ ty b → sem si ≡ ffiV → Declared si
  d-value     : ∀ {a q b} → (name si ∶ S.value a q b) ∈ Sg → A ≡ ty (argAt q a) → B ≡ ty b → sem si ≡ ffiV → Declared si
  d-operation : ∀ {a q b} → (name si ∶ operation a q b) ∈ Sg → A ≡ ty (argAt q a) → B ≡ ty b
              → sem si ≡ arrow-sem-eff (isVoid? B) (isUnit? B) → Declared si

private
  one-name : OneName Sg
  one-name = AllPairs.map⁺ (AllPairs.map (λ ne e → ne (cong showCanonical e)) (AllPairs.map⁻ uniq))

  fits-yes : ∀ {B} (f : FitsInReg B) → fits-in-reg? B ≡ just f
  fits-yes fits-int   = refl
  fits-yes fits-float = refl

  -- a pure op's output, at an argument that decodes
  pure-out : ∀ {X Y} (si : SigOpInfo X Y) (bA : Base ∅ₖ X) (f : FitsInReg Y) ls (v : StoredValue FS) {x} → readReg (regs ls) Input1 ≡ v
           → decode-at bA v ls ≡ just x → pure-sigop-out-aux si ls (just f) (sv-as-loc v) ≡ pure-sigop-out-val si f (just x)
  pure-out si (b-var {i = ()} _)
  pure-out si b-Unit    f ls (SV-Ptr _)           i refl = refl
  pure-out si b-Unit    f ls (SV-Tag _)           i refl = refl
  pure-out si b-Unit    f ls (SV-Lit _ _)         i refl = refl
  pure-out si b-Unit    f ls (SV-Code _)          i refl = refl
  pure-out si b-Int     f ls (SV-Lit fits-int _)  i refl = cong (λ r → pure-sigop-out-val si f (AbstractExec.readReg-typed {FS} T.Int r)) i
  pure-out si b-Float   f ls (SV-Lit fits-float _) i refl = cong (λ r → pure-sigop-out-val si f (AbstractExec.readReg-typed {FS} T.Float r)) i
  pure-out si (b-* _ _) f ls (SV-Ptr loc)         i d    = cong (pure-sigop-out-val si f) d
  pure-out si (b-+ _ _) f ls (SV-Ptr loc)         i d    = cong (pure-sigop-out-val si f) d

  -- the interpretation's answer, read at the target
  at-target : ∀ b v → atTarget (fs-numerics FS) (ty b) (fromB tn b v) ≡ fromB tn b (readAt tn b v)
  at-target b v = trans (cong (λ t → atTarget t (ty b) (fromB tn b v)) num-eq) (fromB-at tn b v)

  ffi : ∀ {c X b v} {x : ⟦ X ⟧} → Tr.pureHalf R.ι c X (ty b) x ≡ returns (fromB tn b v)
      → mapRes (atTarget (fs-numerics FS) (ty b)) (fs-ffi FS c X (ty b) x) ≡ returns (fromB tn b (readAt tn b v))
  ffi {c} {X} {b} {v} {x} e =
    trans (cong (mapRes (atTarget (fs-numerics FS) (ty b))) (trans (cong (λ i → Tr.pureHalf i c X (ty b) x) at-meaning) e)) (cong returns (at-target b v))

  inhabited-void : ∀ {b} → NotEmpty b → b ≢ S.void
  inhabited-void ne refl = ne

private
  not-arrow : ∀ b {D k E} → ty b ≢ (D T.⇒[ k ] E)
  not-arrow S.unit    ()
  not-arrow S.void    ()
  not-arrow S.int     ()
  not-arrow S.float   ()
  not-arrow (_ S.* _) ()
  not-arrow (_ S.+ _) ()

  not-base : ∀ {X D k E} → Base ∅ₖ X → (D T.⇒[ k ] E) ≢ X
  not-base (b-var {i = ()} _)
  not-base b-Unit    ()
  not-base b-Void    ()
  not-base b-Int     ()
  not-base b-Float   ()
  not-base (b-* _ _) ()
  not-base (b-+ _ _) ()

  -- an op declared in Σ's table is declared by Σ
  by-decl : ∀ {A B} {si : SigOpInfo A B} t → (name si ∶ t) ∈ Sg → Once.SigOp.Declared.Form si S.⌜ t ⌝ᵈ → Declared si
  by-decl (S.constant b)            m (constant e _ a s)    = d-constant m a (sym e) s
  by-decl (S.constant b)            m (function e _ _)      = ⊥-elim (not-arrow b e)
  by-decl (S.value a q b)         m (constant e bB _ _)   = ⊥-elim (not-base bB e)
  by-decl (S.value a G′.Zero b)   m (function refl x s)   = d-value m x refl s
  by-decl (S.value a G′.One b)    m (function refl x s)   = d-value m x refl s
  by-decl (S.value a G′.Many b)   m (function refl x s)   = d-value m x refl s
  by-decl (operation a q b)       m (constant e bB _ _)   = ⊥-elim (not-base bB e)
  by-decl (operation a G′.Zero b) m (function refl x s)   = d-operation m x refl s
  by-decl (operation a G′.One b)  m (function refl x s)   = d-operation m x refl s
  by-decl (operation a G′.Many b) m (function refl x s)   = d-operation m x refl s

  in-table : ∀ {A B} {si : SigOpInfo A B} {T} → WordName (name si) → Once.SigOp.Declared.Form si T
           → (Σ S.Decl λ d → (d ∈ Sg) × (showCanonical (Decl.name d) ≡ showCanonical (name si)) × (S.⌜ Decl.type d ⌝ᵈ ≡ T)) → Declared si
  in-table {si = si} w f ((c ∶ t) , m , ec , refl) =
    by-decl t (subst (λ n → (n ∶ t) ∈ Sg) (render-inj c (name si) (All.lookup words m) w ec) m) f

-- ★ what a program's table says of an op (`SigOp.Declared`) is Σ's declaration
declared : ∀ {A B} (si : SigOpInfo A B) → DeclaredIn (toISig Sg) si → Declared si
declared si (T , m , w , f) = in-table w f (G.mem-view m)

module _ {ls : LocState FS} {s₁ : State} where
  private
    I = readReg (regs ls) Input1
    h = map (toEvent F) (ev-log ls)
    reached : _ → _
    reached c = callee-at (implCallees Sg cs) h (once-symbol-path c)

  -- A PURE op: a constant's or a function's value
  private
    pure-meant : ∀ {c X b} {bA : Base ∅ₖ X} {cB : Base ∅ₖ (ty b)} {x v callee}
               → decode-at bA I ls ≡ just x → NotEmpty b
               → Tr.pureHalf R.ι c X (ty b) x ≡ returns (fromB tn b v)
               → reached c ≡ just callee
               → (Asks _ b (Callee.stack callee) s₁ _ → Call.Post M κ tn b (Callee.stack callee) s₁ (λ _ → v) (Callee.run callee s₁))
               → Convention.call-words κ + Callee.stack callee ≤ callee-window-words
               → Meant ls s₁ b (mk-info' c ffiV bA cB) (reached c) x
    pure-meant {c} {X} {b} {bA} {cB} {x} {v} dec ne val found tr fit = record
      { meaning = λ _ → v
      ; callee  = _
      ; found   = found
      ; tracked = tr
      ; fits    = fit
      ; scalar  = λ _ _ f → trans (cong (λ m → pure-sigop-out-aux si ls m (sv-as-loc I)) (fits-yes f))
                              (trans (pure-out si bA f ls I refl dec) (cong (res-sv f) res))
      ; answer  = λ _ _ _ → trans (cong (pure-ans-at si) dec) (cong res-just res)
      ; runs    = λ _ → cong unread? dec
      ; halts   = λ n → ⊥-elim (n ne) }
      where
        si : SigOpInfo X (ty b)
        si = mk-info' c ffiV bA cB
        res = ffi {c} {X} {b} {v} {x} val

    -- an argument, as its declaration's
    asked : ∀ {a b n} .(bA : Base ∅ₖ (ty a)) (x : ⟦ ty a ⟧) → Asks _ b n s₁ _ → Asks a b n s₁ (toB tn a x)
    asked {a} {b} {n} bA x = subst (λ q → Asks (proj₁ q) b n s₁ (proj₂ q)) (G.ev-val a bA x)

    -- an operation's callee, and what it tracks
    module Op {c a q b} (m : (c ∶ operation a q b) ∈ Sg) (x : ⟦ ty (argAt q a) ⟧) where
      F′ = callee-found cs h one-name m
      p  = proj₁ F′
      V : NotEmpty b → S.⟦ b ⟧ᵇ
      V = World.answer world (op p) h (toB tn (argAt q a) x)
      tracks : ∀ .(bA : Base ∅ₖ (ty (argAt q a))) → Asks _ b _ s₁ _ → Call.Post M κ tn b _ s₁ V _
      tracks bA ask = Conform.Conforms.ops conforms h (op p) s₁ (toB tn (argAt q a) x) (asked {argAt q a} {b} bA x ask)
      fit = fits-of h _ p

    void-meant : ∀ {c a q b} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → (c ∶ operation a q b) ∈ Sg
               → b ≡ S.void → (v : ty b ≡ T.Void) (du : Dec (ty b ≡ T.Unit))
               → Meant ls s₁ b (mk-info' c (arrow-sem-eff (yes v) du) bA cB) (reached c) x
    void-meant {bA = bA} {x = x} m refl refl du = record
      { meaning = Op.V m x ; callee = _ ; found = proj₂ (Op.F′ m x) ; tracked = Op.tracks m x bA ; fits = Op.fit m x
      ; scalar = λ () ; answer = λ () ; runs = λ () ; halts = λ _ → refl , refl }

    unit-meant : ∀ {c a q b} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → (c ∶ operation a q b) ∈ Sg
               → decode-at bA I ls ≡ just x → b ≡ S.unit → (¬v : ty b ≢ T.Void) (u : ty b ≡ T.Unit)
               → Meant ls s₁ b (mk-info' c (arrow-sem-eff (no ¬v) (yes u)) bA cB) (reached c) x
    unit-meant {bA = bA} {x = x} m dec refl ¬v refl = record
      { meaning = Op.V m x ; callee = _ ; found = proj₂ (Op.F′ m x) ; tracked = Op.tracks m x bA ; fits = Op.fit m x
      ; scalar = λ _ _ () ; answer = λ _ _ () ; runs = λ _ → cong unread? dec ; halts = λ n → ⊥-elim (n tt) }

    data-meant : ∀ {c a q b} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → (c ∶ operation a q b) ∈ Sg
               → decode-at bA I ls ≡ just x → (¬v : ty b ≢ T.Void) (¬u : ty b ≢ T.Unit)
               → Meant ls s₁ b (mk-info' c callsV bA cB) (reached c) x
    data-meant {c} {a} {q} {b} {bA} {cB} {x} m dec ¬v ¬u = record
      { meaning = Op.V m x ; callee = _ ; found = proj₂ (Op.F′ m x) ; tracked = Op.tracks m x bA ; fits = Op.fit m x
      ; scalar  = λ ne yp f → trans (cong (call-sigop-val si ls) (fits-yes f)) (out ne yp f (call-sigop-dec si))
      ; answer  = λ ne yp _ → val ne yp (call-sigop-dec si)
      ; runs    = λ _ → cong unread? dec
      ; halts   = λ n → ⊥-elim (n (inhabited (G.wf-at wf m))) }
      where
        si : SigOpInfo (ty (argAt q a)) (ty b)
        si = mk-info' c callsV bA cB
        K  = callKey (callOp c (ty (argAt q a)) bA (ty b))
        inhabited : S.EffCod b → NotEmpty b
        inhabited (inj₁ refl)            = ⊥-elim (¬u refl)
        inhabited (inj₂ (inj₁ refl))     = ⊥-elim (¬v refl)
        inhabited (inj₂ (inj₂ (ne , _))) = ne
        key : K ∈ calls (FrameSemantics.fs-interp FS)
        key = subst (λ i → K ∈ calls i) (sym at-meaning) (R.operation-call m ¬v ¬u)
        read : ∀ {i} → i ≡ R.ι → ∀ ne → S.notEmpty? b ≡ yes ne → (k : K ∈ calls i)
             → Tr.answer i (ev-log ls) (callOp c (ty (argAt q a)) bA (ty b)) k x ≡ fromB tn b (Op.V m x ne)
        read refl ne yp k = R.operation-read (Op.p m x) (ev-log ls) bA k x ne yp
        ans : ∀ ne → S.notEmpty? b ≡ yes ne → (k : K ∈ calls (FrameSemantics.fs-interp FS))
            → atTarget (fs-numerics FS) (ty b) (Tr.answer (FrameSemantics.fs-interp FS) (ev-log ls) (callOp c (ty (argAt q a)) bA (ty b)) k x)
              ≡ fromB tn b (readAt tn b (Op.V m x ne))
        ans ne yp k = trans (cong (atTarget (fs-numerics FS) (ty b)) (read at-meaning ne yp k)) (at-target b (Op.V m x ne))
        out : ∀ ne → S.notEmpty? b ≡ yes ne → ∀ f (d : Dec (K ∈ calls (FrameSemantics.fs-interp FS)))
            → call-sigop-ans si ls f d ≡ SV-Lit f (fromB tn b (readAt tn b (Op.V m x ne)))
        out ne yp f (yes k) = trans (cong (call-sigop-ans-at si ls f k) dec) (cong (SV-Lit f) (ans ne yp k))
        out ne yp f (no ¬k) = ⊥-elim (¬k key)
        val : ∀ ne → S.notEmpty? b ≡ yes ne → (d : Dec (K ∈ calls (FrameSemantics.fs-interp FS)))
            → call-ans-at si ls d (decode-at bA I ls) ≡ just (fromB tn b (readAt tn b (Op.V m x ne)))
        val ne yp (yes k) = trans (cong (call-ans-at si ls (yes k)) dec) (cong just (ans ne yp k))
        val ne yp (no ¬k) = ⊥-elim (¬k key)

    operation-meant : ∀ {c a q b} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → (c ∶ operation a q b) ∈ Sg
                    → decode-at bA I ls ≡ just x → (dv : Dec (ty b ≡ T.Void)) (du : Dec (ty b ≡ T.Unit))
                    → Meant ls s₁ b (mk-info' c (arrow-sem-eff dv du) bA cB) (reached c) x
    operation-meant {b = b} m dec (yes v) du       = void-meant m (G.⌞⌟-void b v) v du
    operation-meant {b = b} m dec (no ¬v) (yes u)  = unit-meant m dec (G.⌞⌟-unit b u) ¬v u
    operation-meant         m dec (no ¬v) (no ¬u)  = data-meant m dec ¬v ¬u

    ty-inj : ∀ {b b′} → ty b ≡ ty b′ → b ≡ b′
    ty-inj {b} {b′} e = trans (sym (toB-⌜⌝ b)) (trans (cong Once.Core.Decl.toB e) (toB-⌜⌝ b′))

    constant-case : ∀ {c b b′} {bA : Base ∅ₖ T.Unit} {cB : Base ∅ₖ (ty b)} {x} → b ≡ b′ → (c ∶ S.constant b′) ∈ Sg
                  → decode-at bA I ls ≡ just x → Meant ls s₁ b (mk-info' c ffiV bA cB) (reached c) x
    constant-case {bA = bA} {cB} {x} refl m dec =
      let (p , found) = callee-found cs h one-name m in
      pure-meant {cB = cB} dec (proj₁ (G.wf-at wf m)) (R.constant-read p) found
        (λ ask → Conform.Conforms.consts conforms p s₁ x (asked {S.unit} bA x ask)) (fits-of h _ p)

    value-case : ∀ {c a q b b′} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → b ≡ b′ → (c ∶ S.value a q b′) ∈ Sg
               → decode-at bA I ls ≡ just x → Meant ls s₁ b (mk-info' c ffiV bA cB) (reached c) x
    value-case {a = a} {q} {bA = bA} {cB} {x} refl m dec =
      let (p , found) = callee-found cs h one-name m in
      pure-meant {cB = cB} dec (proj₁ (G.wf-at wf m)) (R.value-read p x) found
        (λ ask → Conform.Conforms.funs conforms p s₁ (toB tn (argAt q a) x) (asked {argAt q a} bA x ask)) (fits-of h _ p)

    operation-case : ∀ {c a q b b′} {bA : Base ∅ₖ (ty (argAt q a))} {cB : Base ∅ₖ (ty b)} {x} → b ≡ b′ → (c ∶ operation a q b′) ∈ Sg
                   → decode-at bA I ls ≡ just x
                   → Meant ls s₁ b (mk-info' c (arrow-sem-eff (isVoid? (ty b)) (isUnit? (ty b))) bA cB) (reached c) x
    operation-case {b = b} refl m dec = operation-meant m dec (isVoid? (ty b)) (isUnit? (ty b))

  -- ★ a declared op's call means its declaration
  declared-meant : ∀ {X b} (si : SigOpInfo X (ty b)) → Declared si → ∀ x → decode-at (SigOpInfo.baseA si) I ls ≡ just x
                 → Meant ls s₁ b si (reached (name si)) x
  declared-meant (mk-info' c _ bA cB) (d-constant m refl e refl)  x dec = constant-case (ty-inj e) m dec
  declared-meant (mk-info' c _ bA cB) (d-value {a} {q} m refl e refl)     x dec = value-case {a = a} {q} (ty-inj e) m dec
  declared-meant (mk-info' c _ bA cB) (d-operation {a} {q} m refl e refl) x dec = operation-case {a = a} {q} (ty-inj e) m dec
