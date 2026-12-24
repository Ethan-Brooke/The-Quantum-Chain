/-
name: APFVoid_After_the_contact_the_second_bank_stands_at_the_sum_of_the_two_stands_and_one_and_one_knock_of_it_is_an_advance_of_either
title: After the contact the second bank stands at the sum of the two stands and one, and one knock of it is an advance of either
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. second, actual, along, comparison: over every run of advances.
 2. gateOnly, beforeClean: before the marks are put back the room tells more than the answer.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheStandOfTheSecondBankAfterTheContact
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone

set_option autoImplicit false

noncomputable section

namespace Astra.SharedGate096

open APFPaper1.Continuation APFOne LawsOfForm

open Seeker.Dispatch (Room keys)

open OccupiedFlight (charge)

open TwoInputs096 (Phase Pair lamp ready joined answer twoHeld)

open Seeker.Keep233 (code panel)

open Seeker.Interface149 (input eight)

open Seeker.Prepare150 (atPhase)

open Seeker.Knock132 (nativeWord after)

open Seeker.Domain089 (context89)

theorem second (s : Room) (p : Pair) : (code (ready s p)).2=other p := by
  let t := ready s p
  have gate (i : Fin 2) (x : Phase) (h : atPhase i t x) (j : Fin 8) :
      value (t.2.2 (Seeker.Timed150.j i j)) = eight x j :=
    (Seeker.Timed150.rawGate _ _ _).trans (congrFun (congrArg Prod.snd h) j)
  have a : value (t.2.2 4) = eight p.1 3 := gate 0 p.1 (twoHeld s p).2.2.2.1 3
  have b : value (t.2.2 8) = eight p.1 7 := gate 0 p.1 (twoHeld s p).2.2.2.1 7
  have c : value (t.2.2 13) = eight p.2 3 := gate 1 p.2 (twoHeld s p).2.2.2.2 3
  have d : value (t.2.2 17) = eight p.2 7 := gate 1 p.2 (twoHeld s p).2.2.2.2 7
  simp only [code,panel,Seeker.Keep233.mux]
  change (if eqb (value (t.2.2 4)) (value (t.2.2 8)) then
      !(eqb (value (t.2.2 4)) (value (t.2.2 17))) else
      eqb (value (t.2.2 4)) (value (t.2.2 13))) = _
  rw [a,b,c,d]; rfl

theorem actual (s : Room) (p : Pair) :
    atPhase 1 (joined s p) (phase p) := by
  have lay := (Seeker.Keep233.layout (joined s p) (code (ready s p))
    (Seeker.Keep233.forms none (ready s p)).2).2
  have both : code (ready s p) = (lamp p, other p) :=
    Prod.ext (TwoInputs096.oldPanel _ _) (second _ _)
  unfold atPhase
  rw [lay,both]
  rcases p with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> apply Prod.ext
  all_goals rfl

theorem along (s : Room) (p : Pair) (h : List Bool) :
    atPhase 1 (displayed s p h) (phase (pos p h)) := by
  induction h with
  | nil => exact actual _ _
  | cons b bs ih =>
    have q : phase (pos p (b::bs))=phase (pos p bs)+1 := by
      cases b <;> simp [pos,stepPair,phase] <;> abel
    rw [q]; exact Seeker.Prepare150.advance _ _ _ ih

theorem comparison (s : Room) (p : Pair) (h : List Bool) :
    Executes step (Seeker.Prepare150.knocks 1 h.length) (joined s p) (displayed s p h) ∧
    charge (Seeker.Prepare150.knocks 1 h.length) ⊆ keys ∧
    context89 (displayed s p h).2 1 = context89 (joined s (pos p h)).2 1 := by
  exact ⟨Seeker.Prepare150.runs _ _ _,Seeker.Prepare150.cost _ _,
    (along _ _ _).trans (actual _ _).symm⟩

theorem gateOnly (s : Room) (p : Pair) :
    answer p = if (context89 (joined s p).2 1).2 3 then 1 else -1 := by
  have v : value ((joined s p).2.2 13)=(context89 (joined s p).2 1).2 3 :=
    Seeker.Timed150.rawGate 1 3 _
  rw [←v,(TwoInputs096.fixed s p).2.2.2]; rfl

/-- The uncleaned joint ring has a second component. The single signed
    reading therefore cannot be substituted for this earlier room. -/
theorem beforeClean (s : Room) :
    answer (1,0)=answer (1,1) ∧
    value ((joined s (1,0)).2.2 17) ≠ value ((joined s (1,1)).2.2 17) := by
  have eq (p : Pair) : value ((joined s p).2.2 17) = eight (phase p) 7 :=
    (Seeker.Timed150.rawGate 1 7 (joined s p)).trans
      (congrFun (congrArg Prod.snd (actual s p)) 7)
  rw [eq,eq]; decide +kernel

end Astra.SharedGate096
