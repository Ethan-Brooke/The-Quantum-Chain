/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalStages
import MinimalClauses1
import MinimalClauses2
import MinimalClauses3
import MinimalClauses4
import MinimalClauses5
import MinimalFarEnd
import MinimalClosing
import MinimalFourteen
import MinimalNine

/-!
**All of it, of one page.**

One statement for the six (K1 to K5 and the closing theorem, clause for clause as the chain has them) with the nine sentences of `MinimalNine`, and one for the fourteen of `MinimalFourteen`.
All are of one page of rings, with movers that together make every exchange of them. Nothing of the chain stands under any of them: the imports are this set of files and Mathlib.
-/

set_option autoImplicit false

namespace Minimal

open Stages

/-- **the six and the nine.** One page is drawn in marks and does what the model says, whatever order the marks are redrawn in; every clause that the chain has of K1 to K5 and of the closing theorem holds of it;
and the nine sentences are true of it -/
theorem the_six_and_the_nine [Movers] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Clauses1 n ∧ Clauses2 n ∧ Clauses3 n ∧ Clauses4 m n ∧ ∀ (N : ℕ) (E : Event n), Clauses5 n N E) ∧
    ClosingClauses ∧
    (B06.Sentences1To4 B06.step B06.resource B06.calibration B06.room B06.D B06.protocols B06.J B06.actualJoint ⟨n, B06.occupant n⟩ (B06.whole n) ∧
      B06.Sentence5 B06.D B06.protocols B06.keptFrag B06.sufficient B06.uses ∧
      B06.Sentence6 B06.D B06.protocols B06.keptFrag B06.sufficient B06.uses (fun _ _ => True) ∧
      B06.Sentence7 B06.resource B06.calibration B06.keptFrag (fun _ => 1) ∧
      B06.Sentence8 B06.D B06.protocols B06.keptFrag B06.sufficient B06.uses (fun _ _ => True) ∧
      B06.Sentence9 B06.D B06.protocols B06.keptFrag B06.sufficient B06.uses (fun _ _ => True) ⟨n, B06.occupant n⟩ (B06.whole n)) :=
  ⟨⟨clauses1 n, clauses2 n, clauses3 n, clauses4 hm hn, clauses5 n⟩, closing_clauses, B06.the_nine n hn⟩

/-- **the fourteen,** each as `MinimalFourteen.lean` states it -/
theorem the_fourteen [Movers] (n d : ℕ) :
    type_of% (@r01_one_drawing_one_form _ n) ∧ type_of% (@r02_a_familys_number_is_its_members_sum n) ∧ type_of% (@r03_one_number_one_form _ n) ∧ type_of% (@r04_the_places_are_the_grid _ d) ∧
    type_of% (r05_the_fields_end (n := n) (Pt := ℕ)) ∧ type_of% (r06_the_circles_end) ∧ type_of% (@r07_the_exchange_is_the_heading_turn_and_two_crossings _ n) ∧
    type_of% (r08_own_lines_and_heading_turns_generate_every_complex_map (n := n)) ∧ type_of% (r09_K2_on_numbers n) ∧ type_of% (r10_K2_read_on_the_two_sides n) ∧
    type_of% (@r11_K1_on_tallies _ n) ∧ type_of% (r12_the_older_K5_on_two_rings) ∧ type_of% (r13_the_far_end n) ∧ type_of% (r14_the_fragment_with_its_runs n) :=
  ⟨r01_one_drawing_one_form, r02_a_familys_number_is_its_members_sum, r03_one_number_one_form, r04_the_places_are_the_grid, r05_the_fields_end, r06_the_circles_end, r07_the_exchange_is_the_heading_turn_and_two_crossings,
    r08_own_lines_and_heading_turns_generate_every_complex_map, r09_K2_on_numbers n, r10_K2_read_on_the_two_sides n, r11_K1_on_tallies, r12_the_older_K5_on_two_rings, r13_the_far_end n, r14_the_fragment_with_its_runs n⟩

/-- and there are such movers: one for each two of the rings. So all this is of a page with nothing left to supply -/
theorem on_a_page_with_a_mover_for_each_two (m n d : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    letI := aMoverForEachTwo; type_of% (the_six_and_the_nine m n hm hn) ∧ type_of% (the_fourteen n d) :=
  letI := aMoverForEachTwo; ⟨the_six_and_the_nine m n hm hn, the_fourteen n d⟩

end Minimal

#print axioms Minimal.the_six_and_the_nine
#print axioms Minimal.the_fourteen
#print axioms Minimal.on_a_page_with_a_mover_for_each_two
