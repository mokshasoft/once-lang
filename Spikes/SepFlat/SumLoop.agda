-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Spikes.SepFlat.SumLoop — THE ARM: the owned list sum, the hand loop (bench/cata/hand/list-common.s
-- `sumL`), proved over `Machine`: five instructions a cell (the add's operand in memory, the previous
-- cell kept, the link loaded, the test, the back edge), the consumed list spliced whole at the end
-- (`freec`). The heap is untouched in the loop BY COMPUTATION; the free is `walk-ok`.
------------------------------------------------------------------------

module SepFlat.SumLoop where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat.ListAction using (sum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import SepFlat.Machine
open St

-- the registers: the sum, the cell, the previous cell, the first cell
rA rP rV rF : ℕ
rA = 0
rP = 1
rV = 2
rF = 3

body : Code
body = addm rA rP headW ▸ mov rV rP ▸ ld rP rP linkW ▸ done

sumL : Code
sumL = imm rA 0 ▸ ifNull rP done (mov rF rP ▸ doWhile body rP (freec rF rV ▸ done))

-- one round: the state it leaves, explicitly
body-ok : ∀ n s {a c z nx} → mem s (R rA) ≡ just (int a) → mem s (R rP) ≡ just (ptr c)
        → heap s c headW ≡ just (int z) → heap s c linkW ≡ just nx
        → run n body s ≡ just (setR (setR (setR s rA (int (a + z))) rV (ptr c)) rP nx)
body-ok n s {a} {c} {z} ea ep eh el =
  trans (run-▸ n (addm rA rP headW) (mov rV rP ▸ ld rP rP linkW ▸ done) s (addm-ok s rA rP headW ea ep eh))
  (trans (run-▸ n (mov rV rP) (ld rP rP linkW ▸ done) (setR s rA (int (a + z))) (mov-ok (setR s rA (int (a + z))) rV rP ep))
         (run-▸ n (ld rP rP linkW) done (setR (setR s rA (int (a + z))) rV (ptr c)) (ld-ok (setR (setR s rA (int (a + z))) rV (ptr c)) rP rP linkW ep el)))

-- the loop's exit
record Out (s : St) (a : ℕ) (zs : List ℕ) (c : ℕ) (cs : List ℕ) (s′ : St) : Set where
  field
    acc : mem s′ (R rA) ≡ just (int (a + sum zs))
    prv : mem s′ (R rV) ≡ just (ptr (lastOf c cs))
    fst : mem s′ (R rF) ≡ mem s (R rF)
    hp  : ∀ b o → heap s′ b o ≡ heap s b o
    nbs : nb s′ ≡ nb s

loop-ok : ∀ k m s a {c} z zs cs → mem s (R rA) ≡ just (int a) → mem s (R rP) ≡ just (ptr c)
        → LSeg (heap s) (ptr c) null (z ∷ zs) (c ∷ cs)
        → Σ St λ s′ → run (suc (length zs) + m) (doWhile body rP k) s ≡ run m k s′ × Out s a (z ∷ zs) c cs s′
loop-ok k m s a z [] [] ea ep (_ , eh , _ , el , refl) =
  _ , cong (again m body rP k) (body-ok m s ea ep eh el)
    , record { acc = cong (λ t → just (int (a + t))) (sym (+-identityʳ z)) ; prv = refl ; fst = refl
             ; hp = λ _ _ → refl ; nbs = refl }
loop-ok k m s a {c} z (z′ ∷ zs) (c′ ∷ cs) ea ep (_ , eh , .(ptr c′) , el , (refl , rest)) = next (loop-ok k m s₃ (a + z) z′ zs cs refl refl (refl , rest))
  where
    s₃ = setR (setR (setR s rA (int (a + z))) rV (ptr c)) rP (ptr c′)
    next : (Σ St λ s′ → run (suc (length zs) + m) (doWhile body rP k) s₃ ≡ run m k s′ × Out s₃ (a + z) (z′ ∷ zs) c′ cs s′)
         → Σ St λ s′ → run (suc (length (z′ ∷ zs)) + m) (doWhile body rP k) s ≡ run m k s′ × Out s a (z ∷ z′ ∷ zs) c (c′ ∷ cs) s′
    next (s′ , e , o) =
      s′ , trans (cong (again (suc (length zs) + m) body rP k) (body-ok _ s ea ep eh el)) e
         , record { acc = trans (Out.acc o) (cong (λ t → just (int t)) (+-assoc a z (sum (z′ ∷ zs))))
                  ; prv = Out.prv o ; fst = Out.fst o ; hp = Out.hp o ; nbs = Out.nbs o }
loop-ok k m s a z []       (_ ∷ _) ea ep (_ , _ , _ , _ , ())
loop-ok k m s a z (_ ∷ _)  []      ea ep (_ , _ , _ , _ , ())

-- ★ THE ARM: the sum in rA; the list's blocks freed, every other block as it was
record Post (s s′ : St) (xs cs : List ℕ) : Set where
  field
    acc   : mem s′ (R rA) ≡ just (int (sum xs))
    freed : All (λ c → ∀ o → heap s′ c o ≡ nothing) cs
    kept  : ∀ b → All (λ c → ¬ (c ≡ b)) cs → ∀ o → heap s′ b o ≡ heap s b o

allOf : ∀ {P : ℕ → Set} → (∀ b → P b) → ∀ cs → All P cs
allOf f []       = []
allOf f (c ∷ cs) = f c ∷ allOf f cs

sum-ok : ∀ s {p} xs cs → mem s (R rP) ≡ just p → LSeg (heap s) p null xs cs → Distinct cs → WF s
       → Σ ℕ λ n → Σ St λ s′ → run n sumL s ≡ just s′ × Post s s′ xs cs
sum-ok s [] [] ep refl d wf =
  0 , _ , cong (λ u → choose 0 done B u (setR s rA (int 0))) ep
    , record { acc = refl ; freed = [] ; kept = λ _ _ _ → refl }
  where B = mov rF rP ▸ doWhile body rP (freec rF rV ▸ done)
sum-ok s (x ∷ xs) (c ∷ cs) ep seg@(refl , _) d wf = fin (loop-ok K 0 s₂ 0 x xs cs refl ep seg)
  where
    K  = freec rF rV ▸ done
    B  = mov rF rP ▸ doWhile body rP K
    s₁ = setR s rA (int 0)
    s₂ = setR s₁ rF (ptr c)
    n  = suc (length xs) + 0
    fin : (Σ St λ s′ → run n (doWhile body rP K) s₂ ≡ run 0 K s′ × Out s₂ 0 (x ∷ xs) c cs s′)
        → Σ ℕ λ n → Σ St λ s′ → run n sumL s ≡ just s′ × Post s s′ (x ∷ xs) (c ∷ cs)
    fin (s′ , eL , o) =
      n , st (clrs (c ∷ cs) (mem s′)) (nb s′)
        , trans (cong (λ u → choose n done B u s₁) ep)
            (trans (run-▸ n (mov rF rP) (doWhile body rP K) s₁ (mov-ok s₁ rF rP ep))
              (trans eL (run-▸ 0 (freec rF rV) done s′ (freec-ok s′ rF rV (Out.fst o) (Out.prv o) (walk-ok (nb s′) (mem s′) c cs bound d seg′)))))
        , record { acc = trans (clrs-reg (c ∷ cs) (mem s′) rA) (Out.acc o)
                 ; freed = clrs-in (c ∷ cs) (mem s′)
                 ; kept = λ b nes o′ → trans (clrs-out (c ∷ cs) (mem s′) nes o′) (Out.hp o b o′) }
      where
        seg′ = lseg-stable (x ∷ xs) (c ∷ cs) (allOf (λ b o′ → Out.hp o b o′) (c ∷ cs)) seg
        bound = subst (λ t → length (c ∷ cs) ≤ t) (sym (Out.nbs o))
                      (distinct-bound (nb s) (c ∷ cs) d (lseg-below s (x ∷ xs) (c ∷ cs) wf seg))
sum-ok s []      (_ ∷ _) ep () d wf
sum-ok s (_ ∷ _) []      ep () d wf
