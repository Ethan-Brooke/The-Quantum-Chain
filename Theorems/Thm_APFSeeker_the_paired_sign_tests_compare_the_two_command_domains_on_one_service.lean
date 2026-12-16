/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_paired_sign_tests_compare_the_two_command_domains_on_one_service
title: Two operational domains at the same original serving cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The native turn, the original first-sign histories, both calibrated observations and the closed finite tables.
statement: The input-only pair is available by individual tests. With the additional turn, 132 labels are necessary and sufficient for all first-sign continuations.
-/
import Theorems.Thm_APFSeeker_one_sign_on_the_original_held_start_already_requires_eight_varying_bits
import Theorems.Thm_APFSeeker_all_twenty_five_labels_are_needed_without_the_turn
import Theorems.Thm_APFSeeker_132_labels_predict_every_first_sign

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



/-- The two positions have the held quarter-turn orientation. On an arbitrary
    state the turn only changes their readings. -/
theorem heldOrientation (p : Fin 4) :
    (eight (p+1) 3,eight (p+1) 7) = (!(eight p 7),eight p 3) ∧
    (op 2 (eight p) 3,op 2 (eight p) 7) = (eight (p+1) 3,eight (p+1) 7) := by
  fin_cases p <;> decide +kernel

theorem bothTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0)
    (u : List Bool) (side : Bool) :
    let r := u.map InputOnly.cmd
    let z := result (reached 0 n.val home) r
    let q := (prefixAt n r).append (readCell (.inr (j 0 (if side then 7 else 3))))
    let o := InputOnly.observation u
    let yes := if side then o.2 else o.1
    Complete C hr b (prefixAt n r) z ∧
    charge q = keys ∧ (InClass C gTwo (launch b) ⟨gTwo,q⟩ ↔ yes = true) ∧
    (yes = true → Complete C hr b q z) := by
  let r := u.map InputOnly.cmd
  let i : Fin 8 := if side then 7 else 3
  let z := result (reached 0 n.val home) r
  have start : context89 (reached 0 n.val home).2 0 = (false,eight 0) := hp
  obtain ⟨good,_,eq,_⟩ := extend C hr b _ _ _ r
    (beforeTests C hc hr b 0 n.val) (drawn 0 n.val) start
  obtain ⟨ok,yes,price⟩ := Cells151.completeRead C hr b _ z good (.inr (j 0 i))
  have hit : Cells151.bit z (.inr (j 0 i)) = run (eight 0) r i :=
    (Timed150.rawGate 0 i z).trans (congrFun (congrArg Prod.snd eq) i)
  rw [hit] at ok yes
  cases side <;> exact ⟨good,price,ok,yes⟩

theorem exactPaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    (∃ code : List (Fin 3) → Fin 132, ∃ read : Fin 132 → List (Fin 3) → Bool,
      ∀ u v, read (code u) v = true ↔
        InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩) ∧
    (∀ (T : Type) [Fintype T] (f : List (Fin 3) → T)
        (read : T → List (Fin 3) → Prop),
      (∀ u v, read (f u) v ↔ InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩) →
        132 ≤ Fintype.card T) := by
  have q (u v : List (Fin 3)) := (trial C hc hr b n hp u v).2.2.2.2.2.2.1
  constructor
  · obtain ⟨code,read,ok⟩ := upper132
    refine ⟨code,read,fun u v => ?_⟩
    rw [ok,q]
  · intro T inst f read ok
    apply count f
    intro u w h
    funext v
    apply Bool.eq_iff_iff.mpr
    have check (z : List (Fin 3)) := (ok z v).trans (q z v)
    rw [← check u,← check w,h]

end Seeker.Origin188
