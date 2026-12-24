/-
name: APFSEO_TheRingsOwnSymmetryAndTheThreeKindsOfTiming
title: The rings own symmetry and the three kinds of timing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: swapG, twin, cycleAt, z0, z1, z2, z3, Returns, Forward, Backward, Retraces, secondWave. One on, one back, or its own undoing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Definitions.Def_APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain
import Theorems.Thm_APFSEO_With_the_input_crossed_again_before_the_ring_has_settled_two_timings_of_eleven_crossings_and_twenty_nine_rounds_end_one_quarter_turn_on_and_one_quarter_turn_back

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (ReEnters)

/-- The circuit automorphism (0 4)(1 5)(2 3)(6 7). -/
def swapG (x : Gates) : Gates := ![x 4,x 5,x 3,x 2,x 0,x 1,x 7,x 6]

def twin (z : St) : St := (z.1,swapG z.2)

def cycleAt (ds : List ℕ) (z : St) := follow z ds

def z0 : St := (true, ![false,false,true,false,false,true,true,false])

def z1 : St := (false,![true,false,false,true,false,false,true,false])

def z2 : St := (true, ![false,true,false,true,false,false,false,true])

def z3 : St := (false,![false,false,true,false,true,false,false,true])

/-- One and the same schedule is applied to every settled start. -/
def Returns (ds : List ℕ) : Prop :=
  ∀ z, held z → held (cycleAt ds z) ∧ (cycleAt ds z).1 = !z.1

def Forward (F : St → St) := ∀ z, held z → F z = knock z

def Backward (F : St → St) := ∀ z, held z → F z = knock (knock (knock z))

def Retraces (F : St → St) := ∀ z, held z → F (F z) = z

/-- A second re-entering distinction, sampled at every second return. -/
def secondWave (F : St → St) (z : St) :=
  ReEnters (fun n => ((F^[2*n] z).2 3))

end OwnMotion
