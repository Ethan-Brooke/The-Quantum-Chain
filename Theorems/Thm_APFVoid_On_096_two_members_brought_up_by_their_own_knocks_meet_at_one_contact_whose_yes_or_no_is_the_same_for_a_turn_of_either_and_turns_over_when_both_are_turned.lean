/-
name: APFVoid_On_096_two_members_brought_up_by_their_own_knocks_meet_at_one_contact_whose_yes_or_no_is_the_same_for_a_turn_of_either_and_turns_over_when_both_are_turned
title: On 096 two members brought up by their own knocks meet at one contact whose yes or no is the same for a turn of either and turns over when both are turned
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. twoHeld, oldPanel, fixed: each bank stands where its own knocks took it, and one cell then tells of the two together.
 2. calibration, turns: the four answers, and a turn of the one against a turn of the other.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoMembersBroughtUpFromRestAndOneContactBetweenThem
import Theorems.Thm_APFVoid_The_farthest_answer_that_is_paid_for_on_each_way_gives_the_number_of_rows_and_the_signed_total_which_adds_turns_over_with_its_signs_and_takes_every_whole_number
import Definitions.Def_APFVoid_TheQuestionsAllowedAtTheEndAndWhatIsReadOfThem

set_option autoImplicit false

noncomputable section

namespace Astra.TwoInputs096

open APFPaper1.Continuation APFOne LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Prepare150 (knocks reached atPhase)

open Seeker.Interface149 (eight input)

open Seeker.Keep233 (bitAt panel code stored storeWord)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W kept)

open HeldPortGate (acted applyWire)

open APFMark.Inside (Wire twoModulators)

private theorem zero (s : Room) (i : Fin 2) : atPhase i (acted base s) 0 := by
  unfold atPhase
  apply Prod.ext
  · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl

private theorem grid (i : Fin 2) (n : ℕ) (s : Room) : (reached i n s).1=s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Knock132.gridFixed _ _).trans ih

private theorem aside (i j : Fin 2) (ne : i≠j) (n : ℕ) (s : Room) :
    Seeker.Domain089.context89 (reached j n s).2 i = Seeker.Domain089.context89 s.2 i := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Frame194.keepOther _ _ _ ne).trans ih

theorem twoHeld (s : Room) (p : Pair) :
    Executes step (prep p) s (ready s p) ∧ charge (prep p) ⊆ keys ∧ (ready s p).1=s.1 ∧
    atPhase 0 (ready s p) p.1 ∧ atPhase 1 (ready s p) p.2 := by
  have phase (x : Phase) : Seeker.Prepare150.nextPhase 0 x.val=x := by fin_cases x <;> rfl
  have go (x : Phase) (u : Room) (i : Fin 2) (h : atPhase i u 0) : atPhase i (reached i x.val u) x :=
    by
      have g := Seeker.Prepare150.go i u 0 h x.val
      rw [phase] at g
      exact g
  have fee : charge (applyWire base) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators base)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨acted base s,⟨_,⟨trivial,rfl⟩,rfl⟩,Seeker.Prepare150.runs _ _ _⟩,Seeker.Prepare150.runs _ _ _⟩,
    ?_,?_,?_,?_⟩
  · rw [prep,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset fee (Seeker.Prepare150.cost _ _)) (Seeker.Prepare150.cost _ _)
  · rw [ready,grid,grid]; rfl
  · exact (aside 0 1 (by decide) p.2.val _).trans (go p.1 _ 0 (zero s 0))
  · exact go p.2 _ 1 ((aside 1 0 (by decide) p.1.val _).trans (zero s 1))

theorem oldPanel (s : Room) (p : Pair) : (code (ready s p)).1 = lamp p := by
  let t := ready s p
  have gate (i : Fin 2) (x : Phase) (h : atPhase i t x) (j : Fin 8) :
      value (t.2.2 (Seeker.Timed150.j i j)) = eight x j :=
    (Seeker.Timed150.rawGate _ _ _).trans (congrFun (congrArg Prod.snd h) j)
  have a : value (t.2.2 4) = eight p.1 3 := gate 0 p.1 (twoHeld s p).2.2.2.1 3
  have b : value (t.2.2 8) = eight p.1 7 := gate 0 p.1 (twoHeld s p).2.2.2.1 7
  have c : value (t.2.2 13) = eight p.2 3 := gate 1 p.2 (twoHeld s p).2.2.2.2 3
  have d : value (t.2.2 17) = eight p.2 7 := gate 1 p.2 (twoHeld s p).2.2.2.2 7
  simp only [code,panel,Seeker.Keep233.mux]
  change (if matchBit (value (t.2.2 4)) (value (t.2.2 8)) then
      !(matchBit (value (t.2.2 4)) (value (t.2.2 13))) else
      !(matchBit (value (t.2.2 4)) (value (t.2.2 17)))) = _
  rw [a,b,c,d]; rfl

theorem fixed (s : Room) (p : Pair) :
    Executes step (meet p) s (joined s p) ∧ charge (meet p) ⊆ keys ∧
    (joined s p).1=s.1 ∧ value ((joined s p).2.2 13) = lamp p := by
  have h := twoHeld s p
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,_,⟨trivial,rfl⟩,rfl⟩,?_,h.2.2.1,?_⟩
  · rw [meet,charge_append]; exact Finset.union_subset h.2.1 (Seeker.Keep233.storeCost _)
  · have bit (x : Seeker.Keep233.Signs) : Seeker.Keep233.cell x 13=x.1 := by
      rcases x with ⟨a,b⟩; cases a <;> cases b <;> rfl
    exact ((Seeker.Keep233.forms none (ready s p)).2 13).trans ((bit _).trans (oldPanel s p))

theorem calibration :
    answer (0,0)=1 ∧ answer (1,0)= -1 ∧ answer (0,1)= -1 ∧ answer (1,1)= -1 := by decide +kernel

theorem turns (a b : Phase) :
    answer (a+1,b)=answer (a,b+1) ∧ answer (a+1,b+1)= -answer (a,b) ∧
    answer (a+2,b)= -answer (a,b) ∧ answer (a,b+2)= -answer (a,b) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

end Astra.TwoInputs096
