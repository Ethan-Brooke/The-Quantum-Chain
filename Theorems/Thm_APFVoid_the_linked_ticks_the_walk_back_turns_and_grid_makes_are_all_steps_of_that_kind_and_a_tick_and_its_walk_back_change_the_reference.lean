/-
name: APFVoid_the_linked_ticks_the_walk_back_turns_and_grid_makes_are_all_steps_of_that_kind_and_a_tick_and_its_walk_back_change_the_reference
title: The linked ticks, the walk back, turns and grid makes are all steps of that kind, and a tick and its walk back change the reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Ticks of either way through any links, the walk back through them, turns cell by cell and grid makes are steps of the last
    row.
 2. A tick and its walk back double the joint at every pair of places, so the home reference is changed.
note: Seeker 199 and 205 and the grid tick through links, as tested by Void. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWalkBackThroughTheSameLinksForEitherWay
import Theorems.Thm_APFVoid_a_neighbour_tick_flips_the_colour_of_every_occupied_cell_so_no_run_of_such_steps_makes_a_neighbour_exchange
import Definitions.Def_APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank

set_option autoImplicit false

namespace Astra.SpatialSuppliers093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ swapJ)

open MarkGrid (ahead behind)

open TicksBeforePair (site)

open APFSib.Links APFSib.Undoing

open SpatialClock093 (Step)

open PortFlight093 (seed)

private theorem relay0 : MarkWorld.relay Z = Z := rfl

private theorem swap0 : swapJ zeroJ = zeroJ := rfl

private theorem forwardEmpty (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Num4) (q : V3)
    (lo : f (behind k q) = Z) (hi : f (ahead k q) = Z) : tickThrough k L f q = Z := by
  simp only [tickThrough,lo,hi,relay0,iPow_zero_num]
  rfl

private theorem reverseEmpty (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Num4) (q : V3)
    (lo : f (behind k q) = Z) (hi : f (ahead k q) = Z) : tickBack k L f q = Z := by
  simp only [tickBack,atEach,stepBack,lo,hi,iPow_zero_num]
  rfl

theorem linked (F : JField) (k : Fin 3) (L : V3 → ZMod 4) :
    Step F (tickFirstThrough k L F) ∧ Step F (tickSecondThrough k L F) := by
  constructor
  · apply Step.first k
    intro p q lo hi
    unfold tickFirstThrough
    rw [forwardEmpty k L (fun x => (swapJ (F x q)).1) p (by rw [lo]; rfl) (by rw [hi]; rfl),
      forwardEmpty k L (fun x => (swapJ (F x q)).2) p (by rw [lo]; rfl) (by rw [hi]; rfl)]
    rfl
  · apply Step.second k
    intro p q lo hi
    unfold tickSecondThrough
    rw [forwardEmpty k L (fun x => (F p x).1) q (by rw [lo]; rfl) (by rw [hi]; rfl),
      forwardEmpty k L (fun x => (F p x).2) q (by rw [lo]; rfl) (by rw [hi]; rfl)]
    rfl

theorem walkedBack (F : JField) (k : Fin 3) (L : V3 → ZMod 4) :
    Step F (backFirst k L F) ∧ Step F (backSecond k L F) := by
  constructor
  · apply Step.first k
    intro p q lo hi
    unfold backFirst
    rw [reverseEmpty k L (fun x => (swapJ (F x q)).1) p (by rw [lo]; rfl) (by rw [hi]; rfl),
      reverseEmpty k L (fun x => (swapJ (F x q)).2) p (by rw [lo]; rfl) (by rw [hi]; rfl)]
    rfl
  · apply Step.second k
    intro p q lo hi
    unfold backSecond
    rw [reverseEmpty k L (fun x => (F p x).1) q (by rw [lo]; rfl) (by rw [hi]; rfl),
      reverseEmpty k L (fun x => (F p x).2) q (by rw [lo]; rfl) (by rw [hi]; rfl)]
    rfl

theorem pointControl (F : JField) (n : V3 → V3 → ZMod 4) :
    Step F (turnJointAt n F) :=
  Step.stay (fun p q empty => by simp [turnJointAt,empty,jointPow_zeroJ])

theorem gridMake (F : JField) (x : V3) (s : Bool) : Step F (TwoWaysGrid.madePairF x s F) := by
  apply Step.stay
  intro p q empty
  by_cases h : p=x ∧ q=x
  · obtain ⟨rfl,rfl⟩ := h
    simp only [TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,empty]
    cases s <;> rfl
  · simp [TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,h]

theorem roundTrip (F : JField) (k : Fin 3) (L : V3 → ZMod 4) (p q : V3) :
    backSecond k L (tickSecondThrough k L F) p q = (twice (F p q).1,twice (F p q).2) := by
  change (tickBack k L (tickThrough k L (fun x => (F p x).1)) q,
    tickBack k L (tickThrough k L (fun x => (F p x).2)) q) = _
  rw [a_tick_walked_back_after_the_tick_is_twice_the_field,
    a_tick_walked_back_after_the_tick_is_twice_the_field]
  rfl

theorem changedReference (k : Fin 3) (L : V3 → ZMod 4) :
    backSecond k L (tickSecondThrough k L seed) site site ≠ seed site site := by
  rw [roundTrip]
  decide +kernel

end Astra.SpatialSuppliers093
