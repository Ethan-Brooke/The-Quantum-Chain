/-
name: APFVoid_if_the_isolated_reference_passes_seven_readings_every_command_that_moved_the_field_was_a_turn_so_the_second_port_stays_empty
title: If the isolated reference passes seven readings, every command that moved the field was a turn, so the second port stays empty
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Replay one list of commands on the bare reference. If its home and six places two back read right, each command that acted was
    a turn cell by cell.
 2. The same list then leaves the second port of the signal trial empty, whatever else it does.
note: For one shared list of commands. A controller that acts otherwise on the bare reference needs its own comparison. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ACommandAListOfThemAndItsRunOnAField
import Theorems.Thm_APFVoid_the_original_native_words_and_any_command_that_acts_cell_by_cell_are_among_those_commands

set_option autoImplicit false

namespace Astra.SpatialCalibration093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open TicksBeforePair (site)

open APFSib.Links

open SpatialEndpoint093 (Reference forward backward)

open InletWiring093 (right)

open PortFlight093 (seed)

/-- If the reference passes its seven spatial readings after the run, every
    spatial command in the run was a point phase. -/
theorem phaseWord (w : List Command) (B : JField) (test : Reference (execute w B)) :
    Reference B ∧ ∀ a ∈ w, ∃ g, a = .phase g := by
  induction w generalizing B with
  | nil => exact ⟨test,by simp⟩
  | cons a tail ih =>
    obtain ⟨post,rest⟩ := ih (act a B) test
    cases a with
    | phase g =>
      refine ⟨SpatialEndpoint093.phaseBefore g post,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨_,rfl⟩
      · exact rest a h
    | hop b k l => exact (SpatialEndpoint093.lastForward B b k l post).elim
    | back b k l => exact (SpatialEndpoint093.lastBack B b k l post).elim
    | make p s => exact (SpatialEndpoint093.lastPairMake B p s post).elim
    | wayMake b p s => exact (SpatialEndpoint093.lastWayMake B b p s post).elim

private theorem staysBlank (w : List Command) (F : JField)
    (phases : ∀ a ∈ w, ∃ g, a = .phase g) {p q : V3} (empty : F p q = zeroJ) :
    execute w F p q = zeroJ := by
  induction w generalizing F with
  | nil => exact empty
  | cons a tail ih =>
    obtain ⟨g,rfl⟩ := phases a List.mem_cons_self
    exact ih (act (.phase g) F) (fun a h => phases a (List.mem_cons_of_mem _ h))
      (by simp [act,turnJointAt,empty,jointPow_zeroJ])

theorem referenceSamples : Reference (Seeker.Coupling.source false) := by
  refine ⟨0,by decide +kernel,?_⟩
  intro k; fin_cases k <;> decide +kernel

/-- No restriction on the other outputs of the signal run. Even these seven
    samples of the isolated reference suffice if both fields see the same commands. -/
theorem replay (w : List Command) (cal : Reference (execute w (Seeker.Coupling.source false))) :
    execute w seed site right = zeroJ :=
  staysBlank w seed (phaseWord w _ cal).2 PortFlight093.initial.1

theorem fixedReference (w : List Command)
    (fixed : execute w (Seeker.Coupling.source false) = Seeker.Coupling.source false) :
    execute w seed site right = zeroJ :=
  replay w (by rw [fixed]; exact referenceSamples)

end Astra.SpatialCalibration093
