/-
name: APFVoid_For_any_two_finite_lists_set_side_by_side_a_rule_that_lets_only_neighbours_meet_and_change_places_always_ends_and_by_then_each_of_the_one_has_met_each_of_the_other_once
title: For any two finite lists set side by side a rule that lets only neighbours meet and change places always ends, and by then each of the one has met each of the other once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. start, spend, active: the pairs still to meet, and one less at each step.
 2. exactPairs, progress, complete: every run that ends has met each pair once, and there is always one that does.
note: The rule is chosen, and not forced. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoListsInOneLineAndThePairsStillToMeet
import Theorems.Thm_APFVoid_With_both_flights_offered_at_each_place_just_one_whole_word_runs_and_a_balanced_partner_hides_every_family_of_the_other_side_in_the_finished_room
import Definitions.Def_APFVoid_TheWordsOfferedForAListOfPairs

set_option autoImplicit false

namespace Astra.Crossings096

variable {A : Type}

open Tile

theorem start (a b : List A) :
    due (a.map L ++ b.map R) = a.flatMap fun x => b.map (Prod.mk x) := by
  have rights (u : List A) : right (u.map L ++ b.map R) = b := by
    induction u with
    | nil =>
      simp only [List.map_nil,List.nil_append]
      induction b with
      | nil => rfl
      | cons y ys ih => simp [right,ih]
    | cons x xs ih => simpa only [List.map_cons,List.cons_append,right] using ih
  induction a with
  | nil =>
    simp only [List.map_nil,List.nil_append,List.flatMap_nil]
    clear rights
    induction b with
    | nil => rfl
    | cons y ys ih => exact ih
  | cons x xs ih => rw [List.map_cons,List.cons_append,due,rights,ih,List.flatMap_cons]

theorem spend (p q : List (Tile A)) (a b : A) :
    (due (p ++ L a::R b::q)).Perm ((a,b)::due (p ++ R b::L a::q)) := by
  have keep (u : List (Tile A)) : right (u ++ L a::R b::q)=right (u ++ R b::L a::q) := by
    induction u with
    | nil => rfl
    | cons s ss ih => cases s <;> simp [right,ih]
  induction p with
  | nil => exact List.Perm.refl _
  | cons s ss ih =>
    cases s with
    | R _ => exact ih
    | L x =>
      rw [List.cons_append,List.cons_append,due,due,keep]
      exact (ih.append_left _).trans List.perm_middle

theorem active (l : List (Tile A)) : openEdge l ↔ due l ≠ [] := by
  constructor
  · rintro ⟨p,q,a,b,rfl⟩ e
    have n := (spend p q a b).length_eq
    simp [e] at n
  · induction l with
    | nil => simp [due]
    | cons x xs ih =>
      intro h
      by_cases e : due xs=[]
      · cases x with
        | R _ => exact (h e).elim
        | L a =>
          have z : right xs ≠ [] := by intro hz; simp [due,hz,e] at h
          clear h e ih
          induction xs generalizing a with
          | nil => exact (z rfl).elim
          | cons y ys hy =>
            cases y with
            | R b => exact ⟨[],ys,a,b,rfl⟩
            | L c =>
              obtain ⟨p,q,u,v,hp⟩ := hy c z
              exact ⟨L a::p,q,u,v,congrArg (List.cons (L a)) hp⟩
      · obtain ⟨p,q,a,b,rfl⟩ := ih e
        exact ⟨x::p,q,a,b,rfl⟩

theorem exactPairs {l : List (Tile A)} {e} (h : Run l e) : (due l).Perm e := by
  induction h with
  | endHere h =>
    rw [active,not_not] at h
    rw [h]
  | next p q a b _ ih => exact (spend p q a b).trans (ih.cons _)

theorem progress (l : List (Tile A)) : ∃ e, Run l e := by
  by_cases h : openEdge l
  · obtain ⟨p,q,a,b,rfl⟩ := h
    have dec : (due (p++R b::L a::q)).length < (due (p++L a::R b::q)).length := by
      rw [(spend p q a b).length_eq,List.length_cons]; omega
    obtain ⟨e,k⟩ := progress (p++R b::L a::q)
    exact ⟨_,.next p q a b k⟩
  · exact ⟨[],.endHere h⟩
termination_by (due l).length

theorem complete (a b : List A) {e} (h : Run (a.map L ++ b.map R) e) :
    (a.flatMap fun x => b.map (Prod.mk x)).Perm e := by
  rw [← start]; exact exactPairs h

end Astra.Crossings096
