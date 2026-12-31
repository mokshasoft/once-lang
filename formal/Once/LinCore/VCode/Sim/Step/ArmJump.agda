------------------------------------------------------------------------
-- (plan 0.159, ana Part B, B3) THE JUMP TO A WHILE'S ARM: the test's `brt` passes the configuration's
-- names to the arm block's parameters. Distinct names written read back their words
-- (`gets-sets-uniq`), so a configuration moves onto any distinct, sized names (`cfg-move`); fresh
-- names are distinct (`freshS-uniq`); an arm's names (`Lower.armNames`: the payload's when distinct,
-- else fresh) are sized, distinct and below their builder's counter (`armNames-ok`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.ArmJump
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg; _∥_)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_; St; module St; freshV; freshN; module Lowering)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Compile.While fmt bw using (uniqN; belowB; ArmV; armV; around; aout; ano)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.LoopEntry

-- the lists' arithmetic
split-eq : ∀ {X : Set} (a a′ : List X) {b b′ : List X} → length a ≡ length a′ → a ++ b ≡ a′ ++ b′ → a ≡ a′ × b ≡ b′
split-eq []      []        _ e = refl , e
split-eq (x ∷ a) (x′ ∷ a′) l e =
  let (hx , t) = Data.List.Properties.∷-injective e
      (ea , eb) = split-eq a a′ (Data.Nat.Properties.suc-injective l) t
  in cong₂ _∷_ hx ea , eb

not-true : ∀ {b} → not b ≡ true → b ≡ false
not-true {false} _ = refl
not-true {true}  ()

∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-l true  _  = refl
∧-l false ()

∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧-r true  e  = e
∧-r false ()

-- ★ a name not among others
memN-miss : ∀ x xs → memN x xs ≡ false → All (λ y → ¬ x ≡ y) xs
memN-miss-at : ∀ x y ys b → (x Data.Nat.≡ᵇ y) ≡ b → (b Data.Bool.Base.∨ memN x ys) ≡ false → All (λ z → ¬ x ≡ z) (y ∷ ys)

memN-miss x []       _ = []
memN-miss x (y ∷ ys) m = memN-miss-at x y ys (x Data.Nat.≡ᵇ y) refl m

memN-miss-at x y ys false eb mm =
  (λ eq → subst Data.Bool.Base.T eb (Data.Nat.Properties.≡⇒≡ᵇ x y eq)) ∷ memN-miss x ys mm
memN-miss-at x y ys true  eb ()

-- names at or past a counter are not a name below it
≡ᵇ-below : ∀ x y → suc x ≤ y → (x Data.Nat.≡ᵇ y) ≡ false
≡ᵇ-below zero    (suc y) _                = refl
≡ᵇ-below (suc x) (suc y) (Data.Nat.s≤s p) = ≡ᵇ-below x y p

memN-below : ∀ x ys → All (λ y → suc x ≤ y) ys → memN x ys ≡ false
memN-below x []       []       = refl
memN-below x (y ∷ ys) (p ∷ ps) = cong₂ Data.Bool.Base._∨_ (≡ᵇ-below x y p) (memN-below x ys ps)

memN-++ : ∀ x xs ys → memN x (xs ++ ys) ≡ (memN x xs Data.Bool.Base.∨ memN x ys)
memN-++ x []       ys = refl
memN-++ x (z ∷ zs) ys =
  trans (cong ((x Data.Nat.≡ᵇ z) Data.Bool.Base.∨_) (memN-++ x zs ys))
        (sym (Data.Bool.Properties.∨-assoc (x Data.Nat.≡ᵇ z) (memN x zs) (memN x ys)))

-- ★ distinct names below a counter, then distinct names at or past it, are distinct
uniq-++ : ∀ {c} xs ys → uniqN xs ≡ true → uniqN ys ≡ true → All (_< c) xs → All (c ≤_) ys → uniqN (xs ++ ys) ≡ true
uniq-++ []       ys _ uy _          _  = uy
uniq-++ (x ∷ xs) ys u uy (bx ∷ bxs) by =
  let mx = not-true (∧-l (not (memN x xs)) u)
      my = memN-below x ys (All.map (λ q → Data.Nat.Properties.≤-trans bx q) by)
  in cong₂ _∧_ (cong not (trans (memN-++ x xs ys) (cong₂ Data.Bool.Base._∨_ mx my))) (uniq-++ xs ys (∧-r (not (memN x xs)) u) uy bxs by)

module AJ {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (SizedA; SizedN)
  open Lowering U ncty using (catA; flatN; freshA; freshS; armNamesV; armNames)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁻; gets-len; set-hit; sets-miss; freshV-ge; freshV-below)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; BelowA; BelowN)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P
    using (SameA; envN-same; stkN-same; catA-len; freshA-ge; freshA-below; freshS-below; freshS-sized)

  gets-cons : ∀ (e : Env) d ds {w ws} → e d ≡ just w → gets e ds ≡ just ws → gets e (d ∷ ds) ≡ just (w ∷ ws)
  gets-cons e d ds {w} ed eg =
    trans (cong (maybe′ (λ v → maybe′ (λ vs → just (v ∷ vs)) nothing (gets e ds)) nothing) ed)
          (cong (maybe′ (λ vs → just (w ∷ vs)) nothing) eg)

  -- ★ distinct names written read back their words
  gets-sets-uniq : ∀ (e : Env) ds ws → uniqN ds ≡ true → length ds ≡ length ws → gets (sets e ds ws) ds ≡ just ws
  gets-sets-uniq e []       []       _ _ = refl
  gets-sets-uniq e (d ∷ ds) (w ∷ ws) u l =
    let nd = memN-miss d ds (not-true (∧-l (not (memN d ds)) u))
    in gets-cons (sets (set e d w) ds ws) d ds
         (trans (sets-miss (set e d w) ds ws d nd) (set-hit e d w))
         (gets-sets-uniq (set e d w) ds ws (∧-r (not (memN d ds)) u) (Data.Nat.Properties.suc-injective l))

  -- each component reads the same words, of two equally sized namings
  sameA-split : ∀ {xs : List LTy} (ns gs : All (λ _ → Nm) xs) {e e′ : Env} {ws}
              → SizedA ns → SizedA gs → gets e (catA ns) ≡ just ws → gets e′ (catA gs) ≡ just ws → SameA e e′ ns gs
  sameA-split []       []       _          _          _  _  = _
  sameA-split (n ∷ ns) (g ∷ gs) {e} {e′} (ln , lns) (lg , lgs) gn gg =
    let (a , b , eab , ga , gb) = gets-++⁻ e n (catA ns) gn
        (a′ , b′ , eab′ , ga′ , gb′) = gets-++⁻ e′ g (catA gs) gg
        la : length a ≡ length a′
        la = trans (gets-len e n ga) (trans ln (trans (sym lg) (sym (gets-len e′ g ga′))))
        (ea , eb) = split-eq a a′ la (trans (sym eab) eab′)
    in trans ga′ (trans (cong just (sym ea)) (sym ga)) , sameA-split ns gs lns lgs gb (trans gb′ (cong just (sym eb)))

  -- two sized namings of one shape have as many names
  flat-len : ∀ {sh} (a b : Nms sh) → SizedN a → SizedN b → length (flatN a) ≡ length (flatN b)
  flat-len (ea ∥ₙ oa) (eb ∥ₙ ob) (sea , soa) (seb , sob) =
    trans (length-++ (catA ea)) (trans (cong₂ _+_ (catA-len sea seb) (catA-len soa sob)) (sym (length-++ (catA eb))))

  -- ★ a configuration at other sized names reading the same words
  cfg-same : ∀ {rd e e′ sh} (src dst : Nms sh) (m : Cfg sh) {ws} → SizedN src → SizedN dst
           → gets e (flatN src) ≡ just ws → gets e′ (flatN dst) ≡ just ws → CfgN rd e src m → CfgN rd e′ dst m
  cfg-same {e = e} {E′} (se ∥ₙ so) (dE ∥ₙ dO) (es ∥ os) (sse , sso) (sde , sdo) g G′ (pe , po) =
    let (a , b , eab , ga , gb) = gets-++⁻ e (catA se) (catA so) g
        (a′ , b′ , eab′ , ga′ , gb′) = gets-++⁻ E′ (catA dE) (catA dO) G′
        la : length a ≡ length a′
        la = trans (gets-len e (catA se) ga) (trans (catA-len sse sde) (sym (gets-len E′ (catA dE) ga′)))
        (ea , eb) = split-eq a a′ la (trans (sym eab) eab′)
    in envN-same se dE es (sameA-split se dE sse sde ga (trans ga′ (cong just (sym ea)))) pe
     , stkN-same so dO os (sameA-split so dO sso sdo gb (trans gb′ (cong just (sym eb)))) po

  -- ★ a configuration moved onto distinct, sized names
  cfg-move : ∀ {rd e sh} (src dst : Nms sh) (m : Cfg sh) {ws} → SizedN src → SizedN dst → uniqN (flatN dst) ≡ true
           → gets e (flatN src) ≡ just ws → CfgN rd e src m → CfgN rd (sets e (flatN dst) ws) dst m
  cfg-move {e = e} src dst m {ws} ss sd u g c =
    cfg-same src dst m ss sd g
      (gets-sets-uniq e (flatN dst) ws u (trans (flat-len dst src sd ss) (sym (gets-len e (flatN src) g)))) c

  -- names below a counter, by component (`While.belowB`, decided on the names)
  belowB-all : ∀ c ns → belowB c ns ≡ true → All (_< c) ns
  belowB-all c []       _ = []
  belowB-all c (n ∷ ns) e =
    Data.Nat.Properties.<ᵇ⇒< n c (subst Data.Bool.Base.T (sym (∧-l (n Data.Nat.<ᵇ c) e)) tt) ∷ belowB-all c ns (∧-r (n Data.Nat.<ᵇ c) e)

  catA-below : ∀ {c} {xs : List LTy} (ns : All (λ _ → Nm) xs) → All (_< c) (catA ns) → BelowA c ns
  catA-below []       _ = tt
  catA-below (n ∷ ns) b = ++⁻ˡ n b , catA-below ns (++⁻ʳ n b)

  flat-below : ∀ {c sh} (nm : Nms sh) → All (_< c) (flatN nm) → BelowN c nm
  flat-below (en ∥ₙ on) b = catA-below en (++⁻ˡ (catA en) b) , catA-below on (++⁻ʳ (catA en) b)

  -- ★ fresh names are distinct
  freshV-uniq : ∀ n c → uniqN (proj₁ (freshV n c)) ≡ true
  freshV-uniq zero    c = refl
  freshV-uniq (suc n) c =
    cong₂ _∧_ (cong not (memN-below c (proj₁ (freshV n (suc c))) (freshV-ge n (suc c)))) (freshV-uniq n (suc c))

  belowA-cat : ∀ {c} {xs : List LTy} (ns : All (λ _ → Nm) xs) → BelowA c ns → All (_< c) (catA ns)
  belowA-cat []       _        = []
  belowA-cat (n ∷ ns) (b , bs) = ++⁺ b (belowA-cat ns bs)

  freshA-uniq : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → uniqN (catA (proj₁ (freshA ns σ))) ≡ true
  freshA-uniq []       σ = refl
  freshA-uniq (n ∷ ns) σ =
    let r = freshN (length n) σ
    in uniq-++ (proj₁ r) (catA (proj₁ (freshA ns (proj₂ r)))) (freshV-uniq (length n) (St.fresh σ)) (freshA-uniq ns (proj₂ r))
               (freshV-below (length n) (St.fresh σ)) (freshA-ge ns (proj₂ r))

  freshS-uniq : ∀ {sh} (nm : Nms sh) σ → uniqN (flatN (proj₁ (freshS nm σ))) ≡ true
  freshS-uniq (en ∥ₙ on) σ =
    let r = freshA en σ
    in uniq-++ (catA (proj₁ r)) (catA (proj₁ (freshA on (proj₂ r)))) (freshA-uniq en σ) (freshA-uniq on (proj₂ r))
               (belowA-cat (proj₁ r) (freshA-below en σ)) (freshA-ge on (proj₂ r))

  -- ★ an arm's names (`Lower.armNames`) are sized, distinct and below their builder's counter
  ArmOK : ∀ {sh} → Nms sh × St → Set
  ArmOK (nm , σ) = SizedN nm × uniqN (flatN nm) ≡ true × BelowN (St.fresh σ) nm

  fresh-ok : ∀ {sh} (nP : Nms sh) t → SizedN nP → ArmOK (freshS nP t)
  fresh-ok nP t sz = freshS-sized nP t sz , freshS-uniq nP t , freshS-below nP t

  around-ok : ∀ {sh} (nP : Nms sh) t → SizedN nP → BelowN (St.fresh t) nP
            → ∀ b → uniqN (flatN nP) ≡ b → ArmOK (if b then (nP , t) else freshS nP t)
  around-ok nP t sz bl true  u = sz , u , bl
  around-ok nP t sz bl false _ = fresh-ok nP t sz

  armNamesV-ok : ∀ {sh T} {c : Codeᴵ sh T} (v : ArmV c) (nP : Nms sh) t → SizedN nP → BelowN (St.fresh t) nP
               → ArmOK (armNamesV v nP t)
  armNamesV-ok (around _ _) nP t sz bl = around-ok nP t sz bl (uniqN (flatN nP)) refl
  armNamesV-ok (aout _ _)   nP t sz bl = fresh-ok nP t sz
  armNamesV-ok ano          nP t sz bl = fresh-ok nP t sz

  armNames-ok : ∀ {sh T} (c : Codeᴵ sh T) (nP : Nms sh) t → SizedN nP → BelowN (St.fresh t) nP → ArmOK (armNames c nP t)
  armNames-ok c = armNamesV-ok (armV c)
