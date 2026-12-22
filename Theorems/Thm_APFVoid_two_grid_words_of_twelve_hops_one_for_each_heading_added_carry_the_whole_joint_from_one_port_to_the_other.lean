/-
name: APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
title: Two grid words of twelve hops, one for each heading, added, carry the whole joint from one port to the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For each heading a path of twelve hops ends at the other port on the same heading, with coefficient one.
 2. The two maps added carry the whole joint from the one port to the other, for every place of the first way, and leave
    nothing elsewhere.
 3. The sum is in the ring of field maps that the grid's words generate.
note: The adding of maps is record 207's reading of K4. The sum is not shown to be one paid word. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort

set_option autoImplicit false

namespace Astra.WordTransport093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWays (Joint2 jadd quarter)

open TwoWaysGrid (JField zeroJ swapJ madeSecondF)

open GridK4

open TheK4Target (zero4)

open Seeker.Ports093 (port93)

theorem walk (k : Fin 3) (p : V3) (h : Bool) (ss : List Bool) (v : V3 → Num4) :
    walk1 k (itinerary k p ss) (single p h v) =
      single (finish k p ss) (lastSide h ss) (fun q => carried h ss (v q)) := by
  induction ss generalizing k p h v with
  | nil => rfl
  | cons s rest ih =>
    simpa only [itinerary,walk1,hop,finish,lastSide,carried] using
      ih (k+1) (move k s p) s (fun q => coef s h (v q))

theorem paths (d h : Bool) :
    (itinerary 1 (port93 d) (headings d h)).length = 12 ∧
    finish 1 (port93 d) (headings d h) = port93 (!d) ∧
    lastSide h (headings d h) = h := by cases d <;> cases h <;> decide +kernel

theorem unitGain (d h : Bool) (x : Num4) : carried h (headings d h) x = x := by
  cases d <;> cases h <;> ext <;> simp [headings,carried,coef,quarter,nscale]

theorem word (d h : Bool) : Words2 (branch d h) :=
  ⟨port93 d,h,1,_,by rw [(paths d h).1],rfl⟩

theorem branchAt (d h : Bool) (F : JField) :
    branch d h F = exch (single (port93 (!d)) h (fun p => part h (exch F (port93 d) p))) := by
  rw [branch,the_second_ways_run_is_the_first_ways_with_the_ways_exchanged,
    the_second_ways_making_is_the_first_ways_with_the_ways_exchanged,exch_exch,made_first_is_single,
    walk,(paths d h).2.1,(paths d h).2.2]
  simp only [unitGain]

theorem generated (d : Bool) : InRing (transfer d) :=
  GenF.add (.mem (Or.inr (word d true))) (.mem (Or.inr (word d false)))

theorem transportAt (d : Bool) (F : JField) (p q : V3) :
    transfer d F p q = if q = port93 (!d) then F p (port93 d) else zeroJ := by
  by_cases hit : q = port93 (!d) <;>
    simp [transfer,fadd,branchAt,exch,single,part,hit,swapJ,jadd,nadd,zero4,zeroJ]

end Astra.WordTransport093
