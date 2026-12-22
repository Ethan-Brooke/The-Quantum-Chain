/-
name: APFVoid_a_neighbour_tick_flips_the_colour_of_every_occupied_cell_so_no_run_of_such_steps_makes_a_neighbour_exchange
title: A neighbour tick flips the colour of every occupied cell, so no run of such steps makes a neighbour exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A field on one spatial colour stays on one, under any hop of the whole field and any act cell by cell that keeps blanks blank.
 2. The field just after the inlet's relay has both colours, so no such run reaches it. Nor does one make any of the three
    exchanges, or the gather and its inverse, as field maps.
note: The two signed fields themselves have one colour, so this does not settle a shortcut. The next rows do. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort

set_option autoImplicit false

namespace Astra.SpatialClock093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open MarkGrid (ahead behind)

open Seeker.Phase126 (height)

open TicksBeforePair (site)

open InletWiring093 (near middle far left right gather meet swap pull)

open InletRelay093 (Setting route)

open PortFlight093 (seed)

private theorem neighbors (k : Fin 3) (p : V3) :
    height (behind k p) = height p - 1 ∧ height (ahead k p) = height p + 1 := by
  fin_cases k <;> constructor <;> simp [behind,ahead,height] <;> ring

theorem oneStep {F G : JField} {d : ℤ} (st : Step F G) (a : onColor d F) :
    onColor d G ∨ onColor (d+1) G := by
  cases st with
  | stay h => exact Or.inl (fun p q off => h p q (a p q off))
  | first k h =>
    right; intro p q off
    unfold color at off
    apply h p q <;> apply a <;> unfold color
    · rw [(neighbors k p).1]; omega
    · rw [(neighbors k p).2]; omega
  | second k h =>
    right; intro p q off
    unfold color at off
    apply h p q <;> apply a <;> unfold color
    · rw [(neighbors k q).1]; omega
    · rw [(neighbors k q).2]; omega

theorem finite {F G : JField} {d : ℤ} (r : Run F G) (a : onColor d F) : ∃ e, onColor e G := by
  induction r with
  | start => exact ⟨_,a⟩
  | next _ st ih =>
    obtain ⟨_,h⟩ := ih
    rcases oneStep st h with j | j <;> exact ⟨_,j⟩

theorem launch : onColor 0 seed := by
  intro p q off
  apply PortDelivery093.noHiddenPacket
  rintro ⟨rfl,rfl|rfl⟩ <;> exact off rfl

/-- Both desired endpoints return to the launch color. -/
theorem endpoint (s : Setting) : onColor 0 (route s seed) := by
  intro p q off
  rw [InletRelay093.frame s seed]
  · exact launch p q off
  · rintro ⟨rfl,rfl|rfl⟩ <;> exact off rfl

private theorem mixed {F : JField} {q : V3} (odd : color site q = 1)
    (home : F site site ≠ zeroJ) (tag : F site q ≠ zeroJ) : ¬ ∃ d, onColor d F := by
  rintro ⟨d,h⟩
  have a : color site site = d % 2 := by by_contra e; exact home (h _ _ e)
  have b : color site q = d % 2 := by by_contra e; exact tag (h _ _ e)
  rw [odd] at b
  change 0 = d % 2 at a
  omega

theorem activeCut (s : Setting) (on : s ≠ .bypass) : ¬ Run seed (atRelay s) := by
  intro r
  apply mixed (q := near) (by decide +kernel) _ _ (finite r launch)
  · cases s <;> decide +kernel
  · cases s <;> first | contradiction | decide +kernel

private theorem probeColor (z : V3) (even : color site z = 0) : onColor 0 (probe z) := by
  intro p q off
  apply if_neg
  rintro ⟨rfl,rfl|rfl⟩
  · exact off rfl
  · exact off even

private theorem fails (F G : JField) (q : V3) (a : onColor 0 F) (odd : color site q = 1)
    (home : G site site ≠ zeroJ) (tag : G site q ≠ zeroJ) : ¬ Run F G :=
  fun r => mixed odd home tag (finite r a)

/-- Each of the three named transpositions fails as a raw field operation.
    Each witness retains the occupied home while moving the other marker. -/
theorem exchanges :
    (¬ Run (probe middle) (swap near middle (probe middle))) ∧
    (¬ Run (probe middle) (swap middle far (probe middle))) ∧
    (¬ Run (probe right) (swap far right (probe right))) := by
  refine ⟨fails _ _ near (probeColor _ rfl) rfl ?_ ?_,
    fails _ _ far (probeColor _ rfl) rfl ?_ ?_,fails _ _ far (probeColor _ rfl) rfl ?_ ?_⟩ <;>
    decide +kernel

/-- Both the gather and its inverse fail on the signed goal field itself as
    inputs to the two universal field maps. -/
theorem routes (s : Setting) (on : s ≠ .bypass) :
    (¬ Run (route s seed) (pull gather (route s seed))) ∧
    (¬ Run (route s seed) (pull gather.symm (route s seed))) := by
  refine ⟨fails _ _ near (endpoint s) rfl ?_ ?_,fails _ _ far (endpoint s) rfl ?_ ?_⟩ <;>
    cases s <;> first | contradiction | decide +kernel

end Astra.SpatialClock093
