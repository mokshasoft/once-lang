-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLLoop — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ THE LOOP KEEPS `VShLBase`'s RUN INVARIANT (`loop-ok`), given its
-- round's code does (the hypothesis `IH`, the mutual induction's). The
-- head and the exit are scoped by the names at the loop (`Ss = D ∷ D ∷ …`);
-- their parameters are fresh in a row (`flat-freshS`), as many as the
-- shape's words (`flat-w`); the round's dispatch (`dispK`) jumps to both
-- with their arities, known from the final list (`LoopAt`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _⊓_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLLoop (fmt : TargetNum) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LTy; _⊕t_)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; module In)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; module VBlock; VCode; jmp; brt)
open import Once.LinCore.VAlloc fmt using (memN; blockAt)
open import Once.LinCore.VCheckSound fmt using (uniqB)
open import Once.LinCore.VShScope fmt using (_⊆_; ⟨_⟩; ⊆-++ˡ)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}

-- the words of a list of types
sumW : List LTy → ℕ
sumW []       = 0
sumW (A ∷ xs) = wsz A + sumW xs

shW : Sh → ℕ
shW sh = sumW (Sh.env sh) + sumW (Sh.ops sh)

module Lp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (CIn)

  ----------------------------------------------------------------------
  -- ★ fresh names over a shape
  ----------------------------------------------------------------------

  szA-sum : ∀ {xs} {ns : All (λ _ → Nm) xs} → SzA ns → length (catA ns) ≡ sumW xs
  szA-sum {ns = []}     tt      = refl
  szA-sum {ns = n ∷ ns} (l , z) = trans (Data.List.Properties.length-++ n) (cong₂ _+_ l (szA-sum z))

  flat-w : ∀ {sh} {nm : Nms sh} → SzA (Nms.envN nm) → SzA (Nms.opdN nm) → length (flatN nm) ≡ shW sh
  flat-w {nm = e ∥ₙ o} a b = trans (Data.List.Properties.length-++ (catA e)) (cong₂ _+_ (szA-sum a) (szA-sum b))

  freshA-blks : ∀ {xs} (ns : All (λ _ → Nm) xs) σ → St.blks (proj₂ (freshA ns σ)) ≡ St.blks σ
  freshA-blks []       σ = refl
  freshA-blks (n ∷ ns) σ = freshA-blks ns (proj₂ (freshN (length n) σ))

  freshS-blks : ∀ {sh} (nm : Nms sh) σ → St.blks (proj₂ (freshS nm σ)) ≡ St.blks σ
  freshS-blks (e ∥ₙ o) σ = trans (freshA-blks o (proj₂ (freshA e σ))) (freshA-blks e σ)

  freshA-sz : ∀ {xs} {ns : All (λ _ → Nm) xs} σ → SzA ns → SzA (proj₁ (freshA ns σ))
  freshA-sz {ns = []}     σ tt      = tt
  freshA-sz {ns = n ∷ ns} σ (l , z) = trans (len-freshV (length n) (St.fresh σ)) l , freshA-sz (proj₂ (freshN (length n) σ)) z

  -- the names in a row, and the counter after them
  freshA-row : ∀ {xs} (ns : All (λ _ → Nm) xs) σ
             → catA (proj₁ (freshA ns σ)) ≡ proj₁ (freshV (length (catA ns)) (St.fresh σ))
               × St.fresh (proj₂ (freshA ns σ)) ≡ proj₂ (freshV (length (catA ns)) (St.fresh σ))
  freshA-row []       σ = refl , refl
  freshA-row (n ∷ ns) σ =
    trans (cong (proj₁ (freshV (length n) (St.fresh σ)) ++_) (proj₁ ih))
          (trans (sym (freshV-++ (length n) (length (catA ns)) (St.fresh σ))) (cong (λ m → proj₁ (freshV m (St.fresh σ))) (sym ln)))
    , trans (proj₂ ih) (trans (freshV-end (length (catA ns)) (proj₂ (freshV (length n) (St.fresh σ))))
             (trans (cong (_+ length (catA ns)) (freshV-end (length n) (St.fresh σ)))
               (trans (Data.Nat.Properties.+-assoc (St.fresh σ) (length n) (length (catA ns)))
                 (trans (cong (St.fresh σ +_) (sym ln)) (sym (freshV-end (length (n ++ catA ns)) (St.fresh σ)))))))
    where
      ih = freshA-row ns (proj₂ (freshN (length n) σ))
      ln : length (n ++ catA ns) ≡ length n + length (catA ns)
      ln = Data.List.Properties.length-++ n {catA ns}

  flat-freshS : ∀ {sh} (nm : Nms sh) σ → flatN (proj₁ (freshS nm σ)) ≡ proj₁ (freshV (length (flatN nm)) (St.fresh σ))
  flat-freshS (e ∥ₙ o) σ =
    trans (cong₂ _++_ (proj₁ (freshA-row e σ)) (trans (proj₁ (freshA-row o σ₁)) (cong (λ c → proj₁ (freshV (length (catA o)) c)) (proj₂ (freshA-row e σ)))))
          (trans (sym (freshV-++ (length (catA e)) (length (catA o)) (St.fresh σ)))
                 (cong (λ m → proj₁ (freshV m (St.fresh σ))) (sym (Data.List.Properties.length-++ (catA e)))))
    where σ₁ = proj₂ (freshA e σ)

  -- fresh names at a sized shape: in scope where they are, of the widths
  ok-freshS : ∀ {sh} (nm : Nms sh) σ D → SzA (Nms.envN nm) → SzA (Nms.opdN nm) → flatN (proj₁ (freshS nm σ)) ⊆ D → OkN D (proj₁ (freshS nm σ))
  ok-freshS (e ∥ₙ o) σ D a b s =
    cat-okA (freshA-sz σ a) (⊆-l (catA (proj₁ (freshA e σ))) s) , cat-okA (freshA-sz (proj₂ (freshA e σ)) b) (⊆-r (catA (proj₁ (freshA e σ))) s)

  sz-freshS : ∀ {sh} (nm : Nms sh) σ → SzA (Nms.envN nm) → SzA (Nms.opdN nm)
            → SzA (Nms.envN (proj₁ (freshS nm σ))) × SzA (Nms.opdN (proj₁ (freshS nm σ)))
  sz-freshS (e ∥ₙ o) σ a b = freshA-sz σ a , freshA-sz (proj₂ (freshA e σ)) b

  len-freshS : ∀ {sh} (nm : Nms sh) σ → length (flatN (proj₁ (freshS nm σ))) ≡ length (flatN nm)
  len-freshS nm σ = trans (cong length (flat-freshS nm σ)) (len-freshV (length (flatN nm)) (St.fresh σ))

  ----------------------------------------------------------------------
  -- ★ the round's dispatch
  ----------------------------------------------------------------------

  -- the loop's head and exit in the final list, of their arities, scoped by `D`
  LoopAt : ℕ → Sh → Sh → List ℕ → Wo
  LoopAt h shA shB D bs S =
    (Σ (VBlock ℕ) λ b → blockAt bs h ≡ just b × length (VBlock.params b) ≡ shW shA)
    × (Σ (VBlock ℕ) λ b → blockAt bs (suc h) ≡ just b × length (VBlock.params b) ≡ shW shB)
    × S h ⊆ D × S (suc h) ⊆ D

  ΩL : Wo → ℕ → Sh → Sh → List ℕ → Wo
  ΩL Ω h shA shB D bs S = Ω bs S × LoopAt h shA shB D bs S

  payload-len : ∀ A B (ns : List ℕ) → length ns ≡ suc (wsz A ⊔ wsz B) → length (payload A ns) ≡ wsz A
  payload-len A B ns l = trans (Data.List.Properties.length-take (wsz A) (Data.List.drop 1 ns))
                               (trans (cong (wsz A ⊓_) (trans (Data.List.Properties.length-drop 1 ns) (cong (Data.Nat._∸ 1) l)))
                                      (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m⊔n (wsz A) (wsz B))))

  payload-len′ : ∀ A B (ns : List ℕ) → length ns ≡ suc (wsz B ⊔ wsz A) → length (payload A ns) ≡ wsz A
  payload-len′ A B ns l = trans (Data.List.Properties.length-take (wsz A) (Data.List.drop 1 ns))
                                (trans (cong (wsz A ⊓_) (trans (Data.List.Properties.length-drop 1 ns) (cong (Data.Nat._∸ 1) l)))
                                       (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤n⊔m (wsz B) (wsz A))))

  payload-⊆ : ∀ A {ns D} → ns ⊆ D → payload A ns ⊆ D
  payload-⊆ A s = ⊆-take (wsz A) (⊆-drop 1 s)

  dispK-ok : ∀ {Ω D E Es A B S} h → KH (ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D) D (dispK {E} {Es} {A} {B} {S} h (suc h))
  dispK-ok {Ω} {D} {E} {Es} {A} {B} {S} h (v ∥ₙ (tn ∷ o)) σ D′ (ov , ((sT , lt) , oo)) dd =
    run-none σ refl (λ bs S′ w → gc (hd-in lt sT , (ax⊆ , ⊆-tr (proj₂ (proj₂ (proj₂ (proj₂ w)))) dd) , (ah⊆ , ⊆-tr (proj₁ (proj₂ (proj₂ (proj₂ w)))) dd))
                                    (∧-i (tgx bs S′ w) (tgh bs S′ w)) (λ _ → refl) refl refl)
    where
      ax = flatN {E ∷ Es ∣ B ∷ S} (v ∥ₙ (payload B tn ∷ o))
      ah = flatN {E ∷ Es ∣ A ∷ S} (v ∥ₙ (payload A tn ∷ o))
      ax⊆ : ax ⊆ D′
      ax⊆ = ⊆-app (okA-cat ov) (⊆-app (payload-⊆ B sT) (okA-cat oo))
      ah⊆ : ah ⊆ D′
      ah⊆ = ⊆-app (okA-cat ov) (⊆-app (payload-⊆ A sT) (okA-cat oo))
      lx : length ax ≡ shW (E ∷ Es ∣ B ∷ S)
      lx = flat-w {sh = E ∷ Es ∣ B ∷ S} {nm = v ∥ₙ (payload B tn ∷ o)} (okA-sz ov) (payload-len B A tn lt , okA-sz oo)
      lh : length ah ≡ shW (E ∷ Es ∣ A ∷ S)
      lh = flat-w {sh = E ∷ Es ∣ A ∷ S} {nm = v ∥ₙ (payload A tn ∷ o)} (okA-sz ov) (payload-len′ A B tn lt , okA-sz oo)
      tgx : ∀ bs S′ → ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D bs S′ → _
      tgx bs S′ (_ , _ , (b , eb , lb) , _) = tgt-of bs (suc h) ax eb (trans lx (sym lb))
      tgh : ∀ bs S′ → ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D bs S′ → _
      tgh bs S′ (_ , (b , eb , lb) , _) = tgt-of bs h ah eb (trans lh (sym lb))

  ----------------------------------------------------------------------
  -- ★★ THE LOOP
  ----------------------------------------------------------------------

  loop-ok : ∀ {Ω Dk D E Es A B S} {cnt : Bool} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
            (k : Kont (E ∷ Es ∣ B ∷ S)) σ
          → (IH : ∀ {Ω′ : Wo} {Dk′} nm′ (k′ : Kont (E ∷ Es ∣ (B ⊕t A) ∷ S)) σ′ D′ → OkN D′ nm′ → Dk′ ⊆ D′ → KH Ω′ Dk′ k′
                → Run Ω′ (St.blks σ′) D′ (lowC nm′ c ev k′ σ′))
          → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowI nm (loop {cnt = cnt} c) ev k σ)
  loop-ok {Ω} {Dk} {D} {E} {Es} {A} {B} {S} nm c ev k σ IH okn dk kh = run R Ss lnR efin ok
    where
      shA = E ∷ Es ∣ A ∷ S
      shB = E ∷ Es ∣ B ∷ S
      Bl = St.blks σ
      h = length Bl
      σ₁ = proj₂ (reserve σ)
      σ₂ = proj₂ (reserve σ₁)
      x = proj₁ (reserve σ₁)
      hn = proj₁ (freshS nm σ₂)
      σ₃ = proj₂ (freshS nm σ₂)
      Dh = flatN hn ++ D
      zn = sz-freshS nm σ₂ (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn))
      Hb = IH {ΩL Ω h shA shB D} {D} hn (dispK {E} {Es} {A} {B} {S} h (suc h)) σ₃ Dh
              (ok-freshS nm σ₂ Dh (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn)) (⊆-++ˡ (flatN hn)))
              (⊆-pre (flatN hn) ⊆-refl) (dispK-ok {Ω} {D} {E} {Es} {A} {B} {S} h)
      r₄ = lowC hn c ev (dispK {E} {Es} {A} {B} {S} h (suc h)) σ₃
      bh = vblock (flatN hn) (proj₁ r₄)
      σ₄ = fill h bh (proj₂ r₄)
      an = withTop {B = B} hn (replicate (wsz B) 0)
      xn = proj₁ (freshS an σ₄)
      σ₅ = proj₂ (freshS an σ₄)
      Dx = flatN xn ++ D
      zan : SzA (Nms.envN an) × SzA (Nms.opdN an)
      zan = zsz hn (proj₁ zn) (proj₂ zn)
        where
          zsz : ∀ (n : Nms shA) → SzA (Nms.envN n) → SzA (Nms.opdN n) → SzA (Nms.envN (withTop {B = B} n (replicate (wsz B) 0))) × SzA (Nms.opdN (withTop {B = B} n (replicate (wsz B) 0)))
          zsz (e ∥ₙ (a ∷ o)) ze (_ , zo) = ze , (Data.List.Properties.length-replicate (wsz B) , zo)
      Hk = kh xn σ₅ Dx (ok-freshS an σ₄ Dx (proj₁ zan) (proj₂ zan) (⊆-++ˡ (flatN xn))) (⊆-pre (flatN xn) dk)
      r₆ = k xn σ₅
      bx = vblock (flatN xn) (proj₁ r₆)
      Rb = Run.R Hb
      Rk = Run.R Hk
      R = bh ∷ bx ∷ (Rb ++ Rk)
      Ss = D ∷ D ∷ (Run.Ss Hb ++ Run.Ss Hk)
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc n)) (trans (Data.List.Properties.length-++ (Run.Ss Hb))
              (trans (cong₂ _+_ (Run.ln Hb) (Run.ln Hk)) (sym (Data.List.Properties.length-++ Rb))))
      e₁ : St.blks σ₁ ≡ Bl ++ (ph ∷ [])
      e₁ = res-fr {σ} {Bl} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ Bl ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {Bl} {ph ∷ []} e₁
      e₃ : St.blks σ₃ ≡ Bl ++ (ph ∷ ph ∷ [])
      e₃ = trans (freshS-blks nm σ₂) e₂
      eb : St.blks (proj₂ r₄) ≡ Bl ++ (ph ∷ ph ∷ Rb)
      eb = fr-then {σ₃} {proj₂ r₄} {Bl} {ph ∷ ph ∷ []} {Rb} e₃ (Run.fr Hb)
      e₄ : St.blks σ₄ ≡ Bl ++ (bh ∷ ph ∷ Rb)
      e₄ = fill-at {proj₂ r₄} {Bl} {ph ∷ ph ∷ Rb} 0 bh h eb (+0 h)
      e₅ : St.blks σ₅ ≡ Bl ++ (bh ∷ ph ∷ Rb)
      e₅ = trans (freshS-blks an σ₄) e₄
      ek : St.blks (proj₂ r₆) ≡ Bl ++ (bh ∷ ph ∷ (Rb ++ Rk))
      ek = fr-then {σ₅} {proj₂ r₆} {Bl} {bh ∷ ph ∷ Rb} {Rk} e₅ (Run.fr Hk)
      efin : St.blks (fill x bx (proj₂ r₆)) ≡ Bl ++ R
      efin = fill-at {proj₂ r₆} {Bl} {bh ∷ ph ∷ (Rb ++ Rk)} 1 bx x ek (len-fr {σ₁} {Bl} {ph ∷ []} e₁)
      lx : x ≡ suc h
      lx = trans (len-fr {σ₁} {Bl} {ph ∷ []} e₁) (+1 h)
      ok : ∀ bs S′ → Ω bs S′ → AgB bs h R → AgS S′ h Ss → GoodC bs S′ D (jmp h (flatN nm)) × GoodR bs S′ R Ss
      ok bs S′ wΩ (ebh , ebx , aR) (sh , sx , sR) =
        gc (flat-ok okn , sc-of {S = S′} sh) (tgt-of bs h (flatN nm) ebh (sym (len-freshS nm σ₂))) (λ _ → refl) refl refl
        , ((uq-h , proj₁ Gb) ∷ (uq-x , proj₁ Gk) ∷ goodR-++ (proj₂ Gb) (proj₂ Gk))
        where
          uq-h : uniqB (flatN hn) ≡ true
          uq-h = subst (λ z → uniqB z ≡ true) (sym (flat-freshS nm σ₂)) (uniq-freshV (length (flatN nm)) (St.fresh σ₂))
          uq-x : uniqB (flatN xn) ≡ true
          uq-x = subst (λ z → uniqB z ≡ true) (sym (flat-freshS an σ₄)) (uniq-freshV (length (flatN an)) (St.fresh σ₄))
          wL : ΩL Ω h shA shB D bs S′
          wL = wΩ , (bh , ebh , trans (len-freshS nm σ₂) (flat-w (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn))))
                  , (bx , ebx , flat-w (proj₁ (sz-freshS an σ₄ (proj₁ zan) (proj₂ zan))) (proj₂ (sz-freshS an σ₄ (proj₁ zan) (proj₂ zan))))
                  , sc-of {S = S′} sh , sc-of {S = S′} sx
          Gb = Run.ok Hb bs S′ wL
                 (agB-sub (bh ∷ bx ∷ []) Rb Rk (ebh , ebx , aR) refl (len-fr {σ₃} {Bl} {ph ∷ ph ∷ []} e₃))
                 (agS-sub (D ∷ D ∷ []) (Run.Ss Hb) (Run.Ss Hk) (sh , sx , sR) refl (len-fr {σ₃} {Bl} {ph ∷ ph ∷ []} e₃))
          Gk = Run.ok Hk bs S′ wΩ
                 (agB-sub (bh ∷ bx ∷ Rb) Rk [] (ebh , ebx , aR) (cong (λ z → bh ∷ bx ∷ (Rb ++ z)) (sym (Data.List.Properties.++-identityʳ Rk)))
                    (len-fr {σ₅} {Bl} {bh ∷ ph ∷ Rb} e₅))
                 (agS-sub (D ∷ D ∷ Run.Ss Hb) (Run.Ss Hk) [] (sh , sx , sR) (cong (λ z → D ∷ D ∷ (Run.Ss Hb ++ z)) (sym (Data.List.Properties.++-identityʳ (Run.Ss Hk))))
                    (trans (len-fr {σ₅} {Bl} {bh ∷ ph ∷ Rb} e₅) (cong (λ n → h + suc (suc n)) (sym (Run.ln Hb)))))
