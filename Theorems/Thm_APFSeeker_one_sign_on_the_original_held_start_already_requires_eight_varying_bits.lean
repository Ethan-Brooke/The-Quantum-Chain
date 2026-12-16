/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_one_sign_on_the_original_held_start_already_requires_eight_varying_bits
title: Eight bits from the paid first-sign questions without loading internal settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The 132 certified preparations and their original typed test words.
statement: From a single common preparation all successful observations have complete histories. The reached profiles are distinct even with the spent resources. Any faithful state-only binary encoding has width at least eight.
-/
import Theorems.Thm_APFSeeker_all_first_sign_questions_retain_the_complete_original_trial_and_spent_keys
import Theorems.Thm_APFSeeker_the_first_sign_distinguishes_132_reached_preparations

set_option autoImplicit false

namespace Seeker.Origin188

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



theorem count {T : Type} [Fintype T] (f : List (Fin 3) → T)
    (ok : ∀ u w, f u = f w → answer u = answer w) : 132 ≤ Fintype.card T := by
  obtain ⟨p,sep⟩ := many
  have inj : Function.Injective (fun i => f (p i)) := by
    intro i j h
    exact sep (ok _ _ h)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem width (n : ℕ) (f : List (Fin 3) → Fin n → Bool)
    (ok : ∀ u w, f u = f w → answer u = answer w) : 8 ≤ n := by
  have bound : 132 ≤ (2:ℕ)^n := by simpa [Fintype.card_fun] using count f ok
  have small : (2:ℕ)^7 < 2^n := lt_of_lt_of_le (by decide : (2:ℕ)^7 < 132) bound
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp small

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) s ∧ atPhase 0 s 0 ∧
      (∀ u v, let y := result s u
              let z := result y v
              Complete C hr b (prefixAt n u) y ∧
              Complete C hr b ((prefixAt n u).append (commands v)) z ∧
              z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
              charge (probeAt n u v) = keys ∧
              (InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩ ↔ answer u v = true) ∧
              (answer u v = true → Complete C hr b (probeAt n u v) z)) ∧
      (∃ p : Fin 132 → List (Fin 3),
        Function.Injective (fun i => cls C (result s (p i))) ∧
        Function.Injective (fun i => residual C (result s (p i)))) ∧
      (∀ (m : ℕ) (code : List (Fin 3) → Fin m → Bool)
          (read : (Fin m → Bool) → List (Fin 3) → Prop),
        (∀ u v, read (code u) v ↔
          InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩) → 8 ≤ m) := by
  obtain ⟨n,start⟩ := Time185.original C hc hr 0
  refine ⟨n,?_⟩
  intro b
  let s := reached 0 n.val home
  have hp : atPhase 0 s 0 := (start b).2.1.1
  have q := trial C hc hr b n hp
  refine ⟨(start b).1,beforeTests C hc hr b 0 n.val,hp,?_,?_,?_⟩
  · intro u v
    obtain ⟨a,d,g,l,o,k,r,t,_⟩ := q u v
    exact ⟨a,d,g,l,o,k,r,t⟩
  · obtain ⟨p,sep⟩ := many
    have paid : Function.Injective (fun i => residual C (result s (p i))) := by
      intro i j h
      apply sep
      funext v
      apply Bool.eq_iff_iff.mpr
      have xi := (q (p i) v).2.2.2.2.2.2.2.2
      have xj := (q (p j) v).2.2.2.2.2.2.2.2
      exact xi.symm.trans ((iff_of_eq (congrFun h _)).trans xj)
    exact ⟨p,fun _ _ e => paid (Profile186.toSpent C _ _ e),paid⟩
  · intro m code read ok
    apply width m code
    intro u w h
    funext v
    apply Bool.eq_iff_iff.mpr
    have answerAt (z : List (Fin 3)) := (ok z v).trans ((q z v).2.2.2.2.2.2.1)
    rw [← answerAt u,← answerAt w,h]

end Seeker.Origin188
