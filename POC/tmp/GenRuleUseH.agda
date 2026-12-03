-- SPIKE USE SITE (SPIKE-GENERIC-SYNTAX S9c), against the HAND-WRITTEN
-- judgment: `tmp/GenRuleUseG` is this file with the import switched to the
-- rules-as-data judgment (they differ in the import and module name only).
-- Concrete programs (add, mul, exp, a tower of them) and their typings,
-- every implicit left to Agda, as a use site writes them.

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import tmp.GenRuleFrag using ( RTy; RTm; U; Nat; El; Π; lam; app; nzero; nsuc; natrec;
                                    Ctx; ∅; _▹_; here; there; module F )
open import tmp.GenRuleFrag using ( module Typing )
module tmp.GenRuleUseH where

open import tmp.GenRuleHand _≡_

pattern v0 = F.var vz
pattern v1 = F.var (vs vz)
pattern v2 = F.var (vs (vs vz))
pattern v3 = F.var (vs (vs (vs vz)))

NN : ∀ {Γ} → RTy Γ
NN = Π Nat Nat

NNN : ∀ {Γ} → RTy Γ
NNN = Π Nat (Π Nat Nat)

-- add x y = natrec x (suc ih) y
addB : ∀ {Γ} → RTm ((Γ ∙) ∙)
addB = natrec v1 (nsuc v0) v0

add : ∀ {Γ} → RTm Γ
add = lam (lam addB)

⊢add : ∀ {Γ} {G : Ctx Γ} → G ⊢ add ∷ NNN
⊢add = ⊢lam ty-Nat (⊢lam ty-Nat
         (⊢natrec ty-Nat (⊢var (there here)) (⊢nsuc (⊢var here)) (⊢var here)))

-- mul x y = natrec 0 (add x ih) y
mul : ∀ {Γ} → RTm Γ
mul = lam (lam (natrec nzero (app (app add v3) v0) v0))

⊢mul : ∀ {Γ} {G : Ctx Γ} → G ⊢ mul ∷ NNN
⊢mul = ⊢lam ty-Nat (⊢lam ty-Nat
         (⊢natrec ty-Nat ⊢nzero
           (⊢app (⊢app ⊢add (⊢var (there (there (there here))))) (⊢var here))
           (⊢var here)))

-- exp x y = natrec 1 (mul x ih) y
exp : ∀ {Γ} → RTm Γ
exp = lam (lam (natrec (nsuc nzero) (app (app mul v3) v0) v0))

⊢exp : ∀ {Γ} {G : Ctx Γ} → G ⊢ exp ∷ NNN
⊢exp = ⊢lam ty-Nat (⊢lam ty-Nat
         (⊢natrec ty-Nat (⊢nsuc ⊢nzero)
           (⊢app (⊢app ⊢mul (⊢var (there (there (there here))))) (⊢var here))
           (⊢var here)))

-- a tower: applications nested, numerals built, all at the use site
two three : ∀ {Γ} → RTm Γ
two   = nsuc (nsuc nzero)
three = nsuc two

t1 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp two) (app (app mul three) (app (app add two) three)) ∷ Nat
t1 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero)))
          (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))
                (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))

-- under binders: λ n. exp (mul n n) (add n 2)
t2 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp (app (app mul v0) v0)) (app (app add v0) two)) ∷ NN
t2 = ⊢lam ty-Nat
       (⊢app (⊢app ⊢exp (⊢app (⊢app ⊢mul (⊢var here)) (⊢var here)))
             (⊢app (⊢app ⊢add (⊢var here)) (⊢nsuc (⊢nsuc ⊢nzero))))

-- a motive that is not Nat: natrec into Π Nat (Π Nat Nat)
itB : ∀ {Γ} → RTm ((Γ ∙) ∙)
itB = natrec add v0 v0

t3 : ∀ {Γ} {G : Ctx Γ} → (G ▹ Nat) ▹ Nat ⊢ itB ∷ NNN
t3 = ⊢natrec (ty-Π ty-Nat (ty-Π ty-Nat ty-Nat)) ⊢add
       (⊢var here)
       (⊢var here)

-- SCALE: 40 towers (generated; identical in UseG/UseH)
s0 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nzero)) (app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc nzero)) (nzero))) ∷ Nat
s0 = ⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nzero)))
u0 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc nzero))) v0)) ∷ NN
u0 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s1 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc nzero)) (app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc (nsuc nzero))) (nsuc nzero))) ∷ Nat
s1 = ⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc ⊢nzero)))
u1 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u1 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s2 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc nzero))) (app (app add (nzero)) (app (app mul (nzero)) (nsuc (nsuc nzero)))) ∷ Nat
s2 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc ⊢nzero))))
u2 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nzero)) v0)) ∷ NN
u2 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nzero)) (⊢var here)))
s3 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nsuc nzero)) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s3 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u3 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc nzero)) v0)) ∷ NN
u3 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢var here)))
s4 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app exp (nsuc (nsuc nzero))) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s4 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u4 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc nzero))) v0)) ∷ NN
u4 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s5 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nzero)) (app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nzero)) (nzero))) ∷ Nat
s5 = ⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nzero)))
u5 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u5 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s6 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc nzero)) (app (app mul (nzero)) (app (app exp (nsuc nzero)) (nsuc nzero))) ∷ Nat
s6 = ⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc ⊢nzero)))
u6 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nzero)) v0)) ∷ NN
u6 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢var here)))
s7 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc nzero)) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc nzero)))) ∷ Nat
s7 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc ⊢nzero))))
u7 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc nzero)) v0)) ∷ NN
u7 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢var here)))
s8 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc (nsuc nzero))) (app (app mul (nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s8 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u8 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc nzero))) v0)) ∷ NN
u8 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s9 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app mul (nsuc (nsuc (nsuc nzero)))) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s9 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u9 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u9 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s10 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nzero)) (app (app exp (nzero)) (app (app add (nsuc (nsuc nzero))) (nzero))) ∷ Nat
s10 = ⊢app (⊢app ⊢mul (⊢nzero)) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nzero)))
u10 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nzero)) v0)) ∷ NN
u10 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢var here)))
s11 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc nzero)) (app (app add (nsuc nzero)) (app (app mul (nzero)) (nsuc nzero))) ∷ Nat
s11 = ⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc ⊢nzero)))
u11 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc nzero)) v0)) ∷ NN
u11 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢var here)))
s12 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc nzero))) (app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc nzero)) (nsuc (nsuc nzero)))) ∷ Nat
s12 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc ⊢nzero))))
u12 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc nzero))) v0)) ∷ NN
u12 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s13 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc (nsuc nzero)))) (app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s13 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u13 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u13 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s14 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app add (nzero)) (app (app mul (nzero)) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s14 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u14 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nzero)) v0)) ∷ NN
u14 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nzero)) (⊢var here)))
s15 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nzero)) (app (app mul (nsuc nzero)) (app (app exp (nsuc nzero)) (nzero))) ∷ Nat
s15 = ⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nzero)))
u15 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc nzero)) v0)) ∷ NN
u15 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢var here)))
s16 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc nzero)) (app (app exp (nsuc (nsuc nzero))) (app (app add (nsuc (nsuc nzero))) (nsuc nzero))) ∷ Nat
s16 = ⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc ⊢nzero)))
u16 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc nzero))) v0)) ∷ NN
u16 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s17 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc nzero))) (app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nzero)) (nsuc (nsuc nzero)))) ∷ Nat
s17 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc ⊢nzero))))
u17 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u17 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s18 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nzero)) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s18 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u18 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nzero)) v0)) ∷ NN
u18 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢var here)))
s19 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app exp (nsuc nzero)) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s19 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u19 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc nzero)) v0)) ∷ NN
u19 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢var here)))
s20 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nzero)) (app (app add (nsuc (nsuc nzero))) (app (app mul (nzero)) (nzero))) ∷ Nat
s20 = ⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nzero)))
u20 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc nzero))) v0)) ∷ NN
u20 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s21 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc nzero)) (app (app mul (nsuc (nsuc (nsuc nzero)))) (app (app exp (nsuc nzero)) (nsuc nzero))) ∷ Nat
s21 = ⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc ⊢nzero)))
u21 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u21 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s22 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc nzero))) (app (app exp (nzero)) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc nzero)))) ∷ Nat
s22 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc ⊢nzero))))
u22 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nzero)) v0)) ∷ NN
u22 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢var here)))
s23 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc nzero)) (app (app mul (nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s23 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u23 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc nzero)) v0)) ∷ NN
u23 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢var here)))
s24 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s24 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u24 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc nzero))) v0)) ∷ NN
u24 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s25 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nzero)) (app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc (nsuc nzero))) (nzero))) ∷ Nat
s25 = ⊢app (⊢app ⊢mul (⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nzero)))
u25 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u25 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s26 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc nzero)) (app (app add (nzero)) (app (app mul (nzero)) (nsuc nzero))) ∷ Nat
s26 = ⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc ⊢nzero)))
u26 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nzero)) v0)) ∷ NN
u26 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nzero)) (⊢var here)))
s27 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc nzero))) (app (app mul (nsuc nzero)) (app (app exp (nsuc nzero)) (nsuc (nsuc nzero)))) ∷ Nat
s27 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc ⊢nzero))))
u27 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc nzero)) v0)) ∷ NN
u27 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢var here)))
s28 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc (nsuc nzero)))) (app (app exp (nsuc (nsuc nzero))) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s28 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u28 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc nzero))) v0)) ∷ NN
u28 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s29 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nzero)) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s29 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u29 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u29 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s30 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nzero)) (app (app mul (nzero)) (app (app exp (nsuc nzero)) (nzero))) ∷ Nat
s30 = ⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nzero)))
u30 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nzero)) v0)) ∷ NN
u30 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢var here)))
s31 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc nzero)) (app (app exp (nsuc nzero)) (app (app add (nsuc (nsuc nzero))) (nsuc nzero))) ∷ Nat
s31 = ⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc ⊢nzero)))
u31 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc nzero)) v0)) ∷ NN
u31 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢var here)))
s32 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc nzero))) (app (app add (nsuc (nsuc nzero))) (app (app mul (nzero)) (nsuc (nsuc nzero)))) ∷ Nat
s32 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc ⊢nzero))))
u32 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc (nsuc nzero))) v0)) ∷ NN
u32 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s33 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc nzero)))) (app (app mul (nsuc (nsuc (nsuc nzero)))) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s33 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u33 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u33 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s34 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app exp (nzero)) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s34 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u34 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nzero)) v0)) ∷ NN
u34 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nzero)) (⊢var here)))
s35 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nzero)) (app (app add (nsuc nzero)) (app (app mul (nzero)) (nzero))) ∷ Nat
s35 = ⊢app (⊢app ⊢exp (⊢nzero)) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nzero)))
u35 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nsuc nzero)) v0)) ∷ NN
u35 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢var here)))
s36 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc nzero)) (app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc nzero)) (nsuc nzero))) ∷ Nat
s36 = ⊢app (⊢app ⊢add (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc ⊢nzero)))
u36 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc (nsuc nzero))) v0)) ∷ NN
u36 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢var here)))
s37 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app mul (nsuc (nsuc nzero))) (app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nsuc (nsuc nzero))) (nsuc (nsuc nzero)))) ∷ Nat
s37 = ⊢app (⊢app ⊢mul (⊢nsuc (⊢nsuc ⊢nzero))) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc ⊢nzero))) (⊢nsuc (⊢nsuc ⊢nzero))))
u37 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app mul v0) (app (app exp (nsuc (nsuc (nsuc nzero)))) v0)) ∷ NN
u37 = ⊢lam ty-Nat (⊢app (⊢app ⊢mul (⊢var here)) (⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢var here)))
s38 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app exp (nsuc (nsuc (nsuc nzero)))) (app (app add (nzero)) (app (app mul (nzero)) (nsuc (nsuc (nsuc nzero))))) ∷ Nat
s38 = ⊢app (⊢app ⊢exp (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))) (⊢app (⊢app ⊢add (⊢nzero)) (⊢app (⊢app ⊢mul (⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero)))))
u38 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app exp v0) (app (app add (nzero)) v0)) ∷ NN
u38 = ⊢lam ty-Nat (⊢app (⊢app ⊢exp (⊢var here)) (⊢app (⊢app ⊢add (⊢nzero)) (⊢var here)))
s39 : ∀ {Γ} {G : Ctx Γ} → G ⊢ app (app add (nsuc (nsuc (nsuc (nsuc nzero))))) (app (app mul (nsuc nzero)) (app (app exp (nsuc nzero)) (nsuc (nsuc (nsuc (nsuc nzero)))))) ∷ Nat
s39 = ⊢app (⊢app ⊢add (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢app (⊢app ⊢exp (⊢nsuc ⊢nzero)) (⊢nsuc (⊢nsuc (⊢nsuc (⊢nsuc ⊢nzero))))))
u39 : ∀ {Γ} {G : Ctx Γ} → G ⊢ lam (app (app add v0) (app (app mul (nsuc nzero)) v0)) ∷ NN
u39 = ⊢lam ty-Nat (⊢app (⊢app ⊢add (⊢var here)) (⊢app (⊢app ⊢mul (⊢nsuc ⊢nzero)) (⊢var here)))

-- INVERSION at the use site (conversion is `_≡_` here)
inv-suc : ∀ {Γ} {G : Ctx Γ} {n} → G ⊢ nsuc n ∷ Nat → G ⊢ n ∷ Nat
inv-suc (⊢nsucᵖ d)      = d
inv-suc (⊢convᵖ d refl) = inv-suc d

inv-lam : ∀ {Γ} {G : Ctx Γ} {A B t} → G ⊢ lam t ∷ Π A B → (G ▹ A) ⊢ t ∷ B
inv-lam (⊢lamᵖ a d)     = d
inv-lam (⊢convᵖ d refl) = inv-lam d
