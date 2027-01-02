-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.RunTraceMachine — the concrete machine as a machine
-- whose trace is read off by corecursion (D320, plan 0.119 §7 D4b).
--
-- `δ` is ONE step of `RunTraceCore.run-events`, read as what it shows
-- (`MachineTrace.Step`): a halted machine, a pc off the code and a failing
-- instruction end the run (`halted`); an arith block is a silent step; an
-- external call shows its events and continues where the call returns (or
-- halts there: a call with no answer; or ends `exhausted`: a callee out of memory, `ret-call`); any other instruction is a
-- silent step. The trace of the binary is `MachineTrace.Machine.trace δ`.
--
-- `ended-reaches`: a fuelled run that ENDED (`run-events … ≡ (es , just e)`)
-- is a run of `δ` that reaches `e` after the calls `es` — so its trace is the
-- finite trace of `es` and `e` (`MachineTrace.reaches-≈`). This is the bridge
-- from the fuelled correspondence to the trace.
------------------------------------------------------------------------

module Once.Arith.Backend.RunTraceMachine where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _++_; map)
open import Data.List.Properties using (map-++; ++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)
open import Data.String using (_≟_)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

open import Once.IR.Semantics.Event using (SigOpEvent; toEvent)
open import Once.Spec.Float.Dyadic using (FloatFormat)
open import Once.IR.Semantics.Out using (Out; _▹_)
import Once.Spec.Trace as ST
import Once.Arith.Backend.RunTraceCore as Core
open import Once.Adequacy.MachineTrace using (Step; silent; emit; stop; module Machine)

module RunMachine
  (F       : FloatFormat)   -- the target's float format: an event's floats are read at it
  (State   : Set)
  (Program : Set)
  (Instr   : Set)
  (Payload : Set)
  (halted        : State → Bool)
  (pc            : State → ℕ)
  (fetch         : Program → ℕ → Maybe Instr)
  (execInstr     : Program → State → Instr → Maybe State)
  (matchCall     : State → Instr → Maybe String)
  (ret-call      : List SigOpEvent → String → State → Maybe State)
  (dispatchArith : Payload → State → State)
  where

  open Core.RunTrace State Program Instr Payload halted pc fetch execInstr matchCall ret-call dispatchArith

  -- A configuration: the calls made so far (the world answers from them) and
  -- the machine state.
  Conf : Set
  Conf = List SigOpEvent × State

  module _ (ev : EvExtractor) (env : ArithEnv) (prog : Program) where

    δ-h : Bool → List SigOpEvent → State → Step Conf
    δ-f : Maybe Instr → List SigOpEvent → State → Step Conf
    δ-i : Instr → Maybe String → List SigOpEvent → State → Step Conf
    δ-s : (lbl : String) → Dec (lbl ≡ host-leave-symbol) → List SigOpEvent → State → Step Conf
    δ-x : (lbl : String) → Dec (lbl ≡ host-exhausted-symbol) → List SigOpEvent → State → Step Conf
    δ-c : String → Maybe Payload → List SigOpEvent → State → Step Conf
    δ-r : List SigOpEvent → List SigOpEvent → Maybe State → Step Conf
    δ-e : Maybe State → List SigOpEvent → Step Conf

    δ : Conf → Step Conf
    δ (h , s) = δ-h (halted s) h s

    δ-h true  h s = stop [] ST.halted
    δ-h false h s = δ-f (fetch prog (pc s)) h s
    δ-f nothing  h s = stop [] ST.halted
    δ-f (just i) h s = δ-i i (matchCall s i) h s
    δ-i i (just lbl) h s = δ-s lbl (lbl ≟ host-leave-symbol) h s
    δ-i i nothing    h s = δ-e (execInstr prog s i) h
    δ-s lbl (yes _) h s = stop [] (ST.returned tt)
    δ-s lbl (no _)  h s = δ-x lbl (lbl ≟ host-exhausted-symbol) h s
    δ-x lbl (yes _) h s = stop [] ST.exhausted
    δ-x lbl (no _)  h s = δ-c lbl (env lbl) h s
    δ-c lbl (just pl) h s = silent (h , dispatchArith pl s)
    δ-c lbl nothing   h s = δ-r (ev lbl s) (h ++ ev lbl s) (ret-call h lbl s)
    δ-r es h (just s′) = emit (map (toEvent F) es) (h , s′)
    δ-r es h nothing   = stop (map (toEvent F) es) ST.exhausted
    δ-e nothing   h = stop [] ST.halted
    δ-e (just s′) h = silent (h , s′)

    open Machine δ using (Reaches; r-silent; r-emit; r-stop)

    -- What a run shows, read as the Spec's calls.
    calls : Out → List _
    calls o = map (toEvent F) (proj₁ o)

    private
      -- One clause of `run-events` each, by its scrutinee (no `with`).
      reach   : ∀ M h s {e} → proj₂ (run-events ev env h M prog s) ≡ just e
              → Reaches (h , s) (calls (run-events ev env h M prog s)) e
      reach-h : ∀ M h s (b : Bool) → halted s ≡ b → ∀ {e}
              → proj₂ (if b then Once.IR.Semantics.Out.stop else run-events-fetch ev env h M prog s (fetch prog (pc s))) ≡ just e
              → Reaches (h , s) (calls (if b then Once.IR.Semantics.Out.stop else run-events-fetch ev env h M prog s (fetch prog (pc s)))) e
      reach-f : ∀ M h s (mi : Maybe Instr) → fetch prog (pc s) ≡ mi → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-fetch ev env h M prog s mi) ≡ just e
              → Reaches (h , s) (calls (run-events-fetch ev env h M prog s mi)) e
      reach-i : ∀ M h s i (ml : Maybe String) → matchCall s i ≡ ml → fetch prog (pc s) ≡ just i → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-instr ev env h M prog s i ml) ≡ just e
              → Reaches (h , s) (calls (run-events-instr ev env h M prog s i ml)) e
      reach-s : ∀ M h s i lbl (d : Dec (lbl ≡ host-leave-symbol)) → (lbl ≟ host-leave-symbol) ≡ d
              → matchCall s i ≡ just lbl → fetch prog (pc s) ≡ just i → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-site ev env h M prog s lbl d) ≡ just e
              → Reaches (h , s) (calls (run-events-site ev env h M prog s lbl d)) e
      reach-x : ∀ M h s i lbl (d : Dec (lbl ≡ host-exhausted-symbol)) → (lbl ≟ host-exhausted-symbol) ≡ d
              → ∀ {¬p} → (lbl ≟ host-leave-symbol) ≡ no ¬p
              → matchCall s i ≡ just lbl → fetch prog (pc s) ≡ just i → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-host ev env h M prog s lbl d) ≡ just e
              → Reaches (h , s) (calls (run-events-host ev env h M prog s lbl d)) e
      reach-c : ∀ M h s i lbl (mp : Maybe Payload) → env lbl ≡ mp → ∀ {¬p} → (lbl ≟ host-leave-symbol) ≡ no ¬p
              → ∀ {¬q} → (lbl ≟ host-exhausted-symbol) ≡ no ¬q
              → matchCall s i ≡ just lbl → fetch prog (pc s) ≡ just i
              → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-call ev env h M prog s lbl mp) ≡ just e
              → Reaches (h , s) (calls (run-events-call ev env h M prog s lbl mp)) e
      reach-r : ∀ M h h′ s es (r : Maybe State) → δ (h , s) ≡ δ-r es h′ r → ∀ {e}
              → proj₂ (run-events-ret ev env h′ M prog r) ≡ just e
              → Reaches (h , s) (calls (es ▹ run-events-ret ev env h′ M prog r)) e
      reach-e : ∀ M h s i (ms : Maybe State) → execInstr prog s i ≡ ms → matchCall s i ≡ nothing → fetch prog (pc s) ≡ just i
              → halted s ≡ false → ∀ {e}
              → proj₂ (run-events-exec ev env h M prog s ms) ≡ just e
              → Reaches (h , s) (calls (run-events-exec ev env h M prog s ms)) e

      δ≡ : ∀ h s {x} → δ (h , s) ≡ x → δ (h , s) ≡ x
      δ≡ h s q = q

      stopAt : ∀ {h s e e′} → δ (h , s) ≡ stop [] e′ → just e′ ≡ just e → Reaches (h , s) [] e
      stopAt q refl = r-stop q

    reach zero    h s ()
    reach (suc M) h s q = reach-h M h s (halted s) refl q

    reach-h M h s true  hs q = stopAt (trans (cong (λ b → δ-h b h s) hs) refl) q
    reach-h M h s false hs q = reach-f M h s (fetch prog (pc s)) refl hs q

    reach-f M h s nothing  fq hs q = stopAt (trans (cong (λ b → δ-h b h s) hs) (cong (λ m → δ-f m h s) fq)) q
    reach-f M h s (just i) fq hs q = reach-i M h s i (matchCall s i) refl fq hs q

    reach-i M h s i (just lbl) mq fq hs q = reach-s M h s i lbl (lbl ≟ host-leave-symbol) refl mq fq hs q

    reach-i M h s i nothing    mq fq hs q = reach-e M h s i (execInstr prog s i) refl mq fq hs q

    reach-s M h s i lbl (yes p) dq mq fq hs q =
      stopAt (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
             (trans (cong (λ m → δ-i i m h s) mq) (cong (λ d → δ-s lbl d h s) dq)))) q
    reach-s M h s i lbl (no ¬p) dq mq fq hs q = reach-x M h s i lbl (lbl ≟ host-exhausted-symbol) refl dq mq fq hs q

    reach-x M h s i lbl (yes p) xq dq mq fq hs q =
      stopAt (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
             (trans (cong (λ m → δ-i i m h s) mq) (trans (cong (λ d → δ-s lbl d h s) dq)
             (cong (λ d → δ-x lbl d h s) xq))))) q
    reach-x M h s i lbl (no ¬q) xq dq mq fq hs q = reach-c M h s i lbl (env lbl) refl dq xq mq fq hs q

    reach-c M h s i lbl (just pl) eq dq xq mq fq hs q =
      r-silent (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
               (trans (cong (λ m → δ-i i m h s) mq) (trans (cong (λ d → δ-s lbl d h s) dq)
               (trans (cong (λ d → δ-x lbl d h s) xq) (cong (λ m → δ-c lbl m h s) eq))))))
               (reach M h (dispatchArith pl s) q)
    reach-c M h s i lbl nothing   eq dq xq mq fq hs q =
      reach-r M h (h ++ ev lbl s) s (ev lbl s) (ret-call h lbl s)
        (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
        (trans (cong (λ m → δ-i i m h s) mq) (trans (cong (λ d → δ-s lbl d h s) dq)
        (trans (cong (λ d → δ-x lbl d h s) xq) (cong (λ m → δ-c lbl m h s) eq)))))) q

    reach-r M h h′ s es (just s′) δq {e} q =
      subst (λ vs → Reaches (h , s) vs e) (sym (map-++ (toEvent F) es (proj₁ (run-events ev env h′ M prog s′))))
            (r-emit δq (reach M h′ s′ q))
    reach-r M h h′ s es nothing   δq refl =
      subst (λ vs → Reaches (h , s) (map (toEvent F) vs) ST.exhausted) (sym (++-identityʳ es)) (r-stop δq)

    reach-e M h s i nothing   xq mq fq hs q =
      stopAt (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
             (trans (cong (λ m → δ-i i m h s) mq) (cong (λ m → δ-e m h) xq)))) q
    reach-e M h s i (just s′) xq mq fq hs q =
      r-silent (trans (cong (λ b → δ-h b h s) hs) (trans (cong (λ m → δ-f m h s) fq)
               (trans (cong (λ m → δ-i i m h s) mq) (cong (λ m → δ-e m h) xq))))
               (reach M h s′ q)

    -- THE BRIDGE: a fuelled run that ended is a run that reaches its end.
    ended-reaches : ∀ M h s {es e} → run-events ev env h M prog s ≡ (es , just e)
                  → Reaches (h , s) (map (toEvent F) es) e
    ended-reaches M h s {es} {e} q =
      subst (λ o → Reaches (h , s) (calls o) e) q (reach M h s (cong proj₂ q))

    -- plan 0.119 D5: the fuelled run IS the step machine's fuelled run
    -- (`Once.Adequacy.FuelTrace`), read as the Spec's calls.
    open import Once.Adequacy.FuelTrace using (Obs; module Fuel)
    open Fuel δ using (runN; runS)

    outObs : Out → Obs
    outObs o = calls o , proj₂ o

    runN-events : ∀ n h s → runN n (h , s) ≡ outObs (run-events ev env h n prog s)
    private
      rn-h : ∀ n h s (b : Bool) → runS n (δ-h b h s) ≡ outObs (if b then Once.IR.Semantics.Out.stop else run-events-fetch ev env h n prog s (fetch prog (pc s)))
      rn-f : ∀ n h s (mi : Maybe Instr) → runS n (δ-f mi h s) ≡ outObs (run-events-fetch ev env h n prog s mi)
      rn-i : ∀ n h s i (ml : Maybe String) → runS n (δ-i i ml h s) ≡ outObs (run-events-instr ev env h n prog s i ml)
      rn-s : ∀ n h s lbl (d : Dec (lbl ≡ host-leave-symbol)) → runS n (δ-s lbl d h s) ≡ outObs (run-events-site ev env h n prog s lbl d)
      rn-x : ∀ n h s lbl (d : Dec (lbl ≡ host-exhausted-symbol)) → runS n (δ-x lbl d h s) ≡ outObs (run-events-host ev env h n prog s lbl d)
      rn-c : ∀ n h s lbl (mp : Maybe Payload) → runS n (δ-c lbl mp h s) ≡ outObs (run-events-call ev env h n prog s lbl mp)
      rn-r : ∀ n es h (r : Maybe State) → runS n (δ-r es h r) ≡ outObs (es ▹ run-events-ret ev env h n prog r)
      rn-e : ∀ n h s (ms : Maybe State) → runS n (δ-e ms h) ≡ outObs (run-events-exec ev env h n prog s ms)
    runN-events zero    h s = refl
    runN-events (suc n) h s = rn-h n h s (halted s)
    rn-h n h s true  = refl
    rn-h n h s false = rn-f n h s (fetch prog (pc s))
    rn-f n h s nothing  = refl
    rn-f n h s (just i) = rn-i n h s i (matchCall s i)
    rn-i n h s i (just lbl) = rn-s n h s lbl (lbl ≟ host-leave-symbol)
    rn-i n h s i nothing    = rn-e n h s (execInstr prog s i)
    rn-s n h s lbl (yes _) = refl
    rn-s n h s lbl (no _)  = rn-x n h s lbl (lbl ≟ host-exhausted-symbol)
    rn-x n h s lbl (yes _) = refl
    rn-x n h s lbl (no _)  = rn-c n h s lbl (env lbl)
    rn-c n h s lbl (just pl) = runN-events n h (dispatchArith pl s)
    rn-c n h s lbl nothing   = rn-r n (ev lbl s) (h ++ ev lbl s) (ret-call h lbl s)
    rn-r n es h (just s′) =
      trans (cong (λ ob → map (toEvent F) es ++ proj₁ ob , proj₂ ob) (runN-events n h s′))
            (cong (_, proj₂ (run-events ev env h n prog s′)) (sym (map-++ (toEvent F) es (proj₁ (run-events ev env h n prog s′)))))
    rn-r n es h nothing   = cong (λ vs → map (toEvent F) vs , just ST.exhausted) (sym (++-identityʳ es))
    rn-e n h s nothing   = refl
    rn-e n h s (just s′) = runN-events n h s′
