/-
name: APFVoid_no_sum_of_composed_word_maps_that_close_the_clock_is_one_of_the_three_neighbour_exchanges
title: No sum of composed word maps that close the clock is one of the three neighbour exchanges
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every map in the generated ring keeps fields on the places where the second way's y + z is even.
 2. Each of the three exchanges moves a marker to an odd place. So none is in the ring.
note: The port to port map of the last rows is, since both ports are even. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_FieldsOnThePlacesWhereTheSecondWaysYPlusZIsEven
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
import Theorems.Thm_APFVoid_a_neighbour_tick_flips_the_colour_of_every_occupied_cell_so_no_run_of_such_steps_makes_a_neighbour_exchange
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Definitions.Def_APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank

set_option autoImplicit false

namespace Astra.WordExchange093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ tickFirst tickSecond madeFirstF madeSecondF swapJ)

open GridK4 (GenF Words1 Words2 walk1 walk2 fadd fneg)

open MarkGrid (ahead behind)

open InletWiring093 (near middle far right swap)

open SpatialClock093 (probe)

open WordTransport093 (InRing)

private theorem edge (k : Fin 3) (q : V3) :
    ((behind k q).y+(behind k q).z+offset k)%2 = (q.y+q.z+offset (k+1))%2 ∧
    ((ahead k q).y+(ahead k q).z+offset k)%2 = (q.y+q.z+offset (k+1))%2 := by
  fin_cases k <;> simp [behind,ahead,offset] <;> omega

private theorem secondStep {F : JField} {k : Fin 3} {d : ℤ} (h : clocked k d F) :
    clocked (k+1) d (tickSecond k F) := by
  intro p q off
  have lo := h p (behind k q) (by rwa [(edge k q).1])
  have hi := h p (ahead k q) (by rwa [(edge k q).2])
  simp [tickSecond,MarkGrid.tickField,lo,hi,MarkWorld.relay,zeroJ]

private theorem make2 {F : JField} {k : Fin 3} {d : ℤ} (h : clocked k d F) (p0 : V3) (s : Bool) :
    clocked k d (madeSecondF p0 s F) := by
  intro p q off
  by_cases eq : q=p0
  · subst q; cases s <;> simp [madeSecondF,h p p0 off,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
  · simp [madeSecondF,eq]

private theorem secondWalk (L : List (V3 × Bool)) (k : Fin 3) {d : ℤ} {F : JField}
    (h : clocked k d F) : clocked (k+Fin.ofNat 3 L.length) d (walk2 k L F) := by
  induction L generalizing k F with
  | nil => simpa [walk2] using h
  | cons x xs ih =>
    obtain ⟨p,s⟩ := x
    have next : Fin.ofNat 3 (xs.length+1) = Fin.ofNat 3 xs.length + 1 := (Fin.ofNat_add xs.length 1).symm
    simpa only [walk2,List.length_cons,next,add_assoc,add_comm (1 : Fin 3)] using
      ih (k+1) (make2 (secondStep h) p s)

private theorem firstMake {F : JField} (h : band F) (p0 : V3) (s : Bool) :
    band (madeFirstF p0 s F) := by
  intro p q off
  cases s <;> by_cases eq : p=p0 <;> simp [madeFirstF,eq,h p0 q off,TwoWays.gainFirst,zeroJ]

private theorem firstWalk (L : List (V3 × Bool)) (k : Fin 3) {F : JField} (h : band F) :
    band (walk1 k L F) := by
  induction L generalizing k F with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨p,s⟩ := x
    apply ih (k+1)
    apply firstMake _ p s
    intro u v off
    simp [tickFirst,MarkGrid.tickField,h _ v off,swapJ,MarkWorld.relay,zeroJ]

private theorem clockIff (k : Fin 3) (F : JField) : clocked k ((offset k)%2) F ↔ band F := by
  constructor <;> intro h p q off <;> apply h p q <;> omega

theorem closedBand {G : JField → JField} (gen : InRing G) {F : JField} (h : band F) : band (G F) := by
  induction gen generalizing F with
  | mem word =>
    rcases word with ⟨p,s,k,L,_,rfl⟩ | ⟨p,s,k,L,len,rfl⟩
    · exact firstWalk L k (firstMake h p s)
    · have z : Fin.ofNat 3 L.length = 0 := Fin.ext len
      have v := secondWalk L k (make2 ((clockIff k F).2 h) p s)
      rw [z,add_zero] at v
      exact (clockIff k _).1 v
  | one => exact h
  | comp _ _ ih1 ih2 => exact ih1 (ih2 h)
  | add _ _ ih1 ih2 => intro p q off; change TwoWays.jadd _ _ = _; rw [(ih1 h) p q off,(ih2 h) p q off]; rfl
  | neg _ ih => intro p q off; change TheK4Target.jneg _ = _; rw [(ih h) p q off]; rfl

private theorem probeBand (z : V3) (e : (z.y+z.z)%2=0) : band (probe z) := by
  intro p q off
  apply if_neg
  rintro ⟨_,rfl|rfl⟩
  · exact off rfl
  · exact off e

theorem adjacentExchanges :
    ¬ InRing (swap near middle) ∧ ¬ InRing (swap middle far) ∧ ¬ InRing (swap far right) := by
  refine ⟨fun g => ?_,fun g => ?_,fun g => ?_⟩
  · have h := closedBand g (probeBand middle rfl) site near (by decide +kernel)
    exact (by decide +kernel : swap near middle (probe middle) site near ≠ zeroJ) h
  · have h := closedBand g (probeBand middle rfl) site far (by decide +kernel)
    exact (by decide +kernel : swap middle far (probe middle) site far ≠ zeroJ) h
  · have h := closedBand g (probeBand right rfl) site far (by decide +kernel)
    exact (by decide +kernel : swap far right (probe right) site far ≠ zeroJ) h

end Astra.WordExchange093
