/-
name: APFVoid_Four_places_in_a_line_with_two_choices_of_the_next_meeting_at_the_fork_meet_all_four_pairs_in_just_four_steps_whichever_choice_is_made
title: Four places in a line with two choices of the next meeting at the fork meet all four pairs in just four steps whichever choice is made
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 time, quiet, used, covers, canFinish, allFour: the stop test, one step, and the end.
note: The number of places is two on each side. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPlacesInALineAndATrialAtOneEdgeOfIt
import Theorems.Thm_APFVoid_For_any_two_finite_lists_set_side_by_side_a_rule_that_lets_only_neighbours_meet_and_change_places_always_ends_and_by_then_each_of_the_one_has_met_each_of_the_other_once
import Definitions.Def_APFVoid_TwoListsInOneLineAndThePairsStillToMeet

set_option autoImplicit false

namespace Astra.Line096

open Crossings096 Crossings096.Tile

open TwoInputs096 (Phase lamp)

open JointFlight096 (Slot laps)

open JointReading096 (encounter)

open Edge

theorem time (s : Slot) : waitFor (arm s) = laps s := by
  cases s with
  | none => rfl
  | some p => simp only [arm,Option.map_some,laps]; cases lamp p <;> rfl

theorem quiet (t : Line) : stop t = true ↔ due (four t) = [] := by
  rcases t with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [four,stop,enabled,left,mate,face,due,right]

theorem used (t : Line) (i : Edge) (h : enabled t i=true) :
    (due (four t)).Perm (pair t i :: due (four (swap t i))) := by
  rcases t with ⟨a,b,c,d⟩
  cases i with
  | ab =>
    cases a <;> cases b <;> try contradiction
    exact spend [] [c,d] _ _
  | bc =>
    cases b <;> cases c <;> try contradiction
    exact spend [a] [d] _ _
  | cd =>
    cases c <;> cases d <;> try contradiction
    exact spend [a,b] [] _ _

theorem covers {t p l} (h : Pass t p l) : (due (four t)).Perm l ∧ p.length=l.length := by
  induction h with
  | finish t q => rw [(quiet t).mp q]; exact ⟨.refl _,rfl⟩
  | next t i h _ ih =>
    exact ⟨(used t i h).trans (ih.1.cons _),by simp [ih.2]⟩

theorem canFinish (t : Line) : ∃ p l, Pass t p l := by
  by_cases q : stop t=true
  · exact ⟨[],[],.finish t q⟩
  have go : ∃ i, enabled t i=true := by
    simp [stop] at q
    by_cases a : enabled t ab=true
    · exact ⟨ab,a⟩
    by_cases b : enabled t bc=true
    · exact ⟨bc,b⟩
    exact ⟨cd, by simpa [a,b] using q⟩
  obtain ⟨i,h⟩ := go
  have dec : (due (four (swap t i))).length < (due (four t)).length := by
    rw [(used t i h).length_eq,List.length_cons]; omega
  obtain ⟨p,l,k⟩ := canFinish (swap t i)
  exact ⟨_,_,.next t i h k⟩
termination_by (due (four t)).length

theorem allFour (x y z w : Seat) {p l} (h : Pass (load x y z w) p l) :
    [(x,z),(x,w),(y,z),(y,w)].Perm l ∧ p.length=4 :=
  ⟨(covers h).1,(covers h).2.trans (covers h).1.length_eq.symm⟩

end Astra.Line096
