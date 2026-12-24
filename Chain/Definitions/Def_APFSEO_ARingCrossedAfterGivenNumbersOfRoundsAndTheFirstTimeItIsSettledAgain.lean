/-
name: APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain
title: A ring crossed after given numbers of rounds and the first time it is settled again
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: follow, firstReturn, heldDec, returnDec, straight, reverseTiming. Two timings, one for each way round.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ACrossingAndThenAFixedNumberOfRounds
import Theorems.Thm_APFSEO_If_all_eight_gates_go_together_the_same_number_of_rounds_between_crossings_the_ring_is_ever_settled_again_at_a_crossing_exactly_when_that_number_is_four_or_more

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

def follow (z : St) : List ℕ → St
  | [] => z
  | d :: ds => follow (pulse d z) ds

/-- After each crossing inspect every gate round. The first new settled state
    must occur on the very last round of the very last interval. -/
def firstReturn (z : St) : List ℕ → Prop
  | [] => True
  | d :: ds => 0 < d ∧
      (∀ k : Fin d, held (pulse (k.val+1) z) ↔ ds = [] ∧ k.val+1 = d) ∧
      firstReturn (pulse d z) ds

instance heldDec (z : St) : Decidable (held z) := by
  unfold held
  infer_instance

instance returnDec (z : St) (ds : List ℕ) : Decidable (firstReturn z ds) :=
  match ds with
  | [] => isTrue trivial
  | d :: tail =>
    letI := returnDec (pulse d z) tail
    inferInstanceAs (Decidable (0 < d ∧
      (∀ k : Fin d, held (pulse (k.val+1) z) ↔ tail = [] ∧ k.val+1 = d) ∧
      firstReturn (pulse d z) tail))

def straight : List ℕ := [3,3,3,3,3,3,3,2,1,1,4]

def reverseTiming : List ℕ := [2,3,2,3,2,3,2,3,2,3,4]

end OwnMotion
