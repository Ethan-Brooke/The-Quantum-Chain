/-
name: APFVoid_the_same_word_shows_the_signed_contacts_on_every_starting_field_and_a_reading_that_goes_with_the_quarter_turn_cannot_blank_the_off_settings
title: The same word shows the signed contacts on every starting field, and a reading that goes with the quarter turn cannot blank the off settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One calibration and one word show the contacts on every starting field, the one with the left packet removed among them.
 2. An additive reading that goes with the quarter turn and is not nought at dial 0 is not nought at dial 1.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSettingWordWithItsContactsShownOnAnyStartingField
import Theorems.Thm_APFVoid_a_word_of_mark_acts_alone_runs_in_the_same_way_whatever_the_grid_holds_and_the_setting_words_are_such
import Definitions.Def_APFVoid_WordsOfMarkActsAloneAndARoomWithItsGridReplaced

set_option autoImplicit false

namespace Astra.SecondControl093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank send flip moved backSigns)

open Seeker.Frame194 (reading)

open OccupiedFlight (charge charge_append)

open Seeker.Return (order settled)

open PortSettings093 (tune tuned)

open PortGate093 (prepare ready)

open PortDelivery093 (start)

open InletControl093 (panel stage setting)

open KeptSign093 (controlRoom settingWord)

open SecondDisplay093 (crossed signed quadrature)

open InletRelay093 (amplitude)

theorem run (s : Room) (n k : Fin 4)
    (pre : Executes step (settingWord n k) (start s.2) (controlRoom s.2 n k)) :
    Executes step (openWord n k) s (expose s n k) := by
  let x : Room := DisplayReplay093.grid s.1 (controlRoom s.2 n k)
  have go : Executes step (settingWord n k) s x :=
    DisplayReplay093.replay (settingWord n k) (start s.2) (controlRoom s.2 n k) s.1
      (DisplayReplay093.setting n k) pre
  exact (executes_append step (settingWord n k) (send flip) s (expose s n k)).mpr
    ⟨x,go,Seeker.Relay196.sendRuns flip x⟩

/-- The same calibration and the same original word expose the signed contacts on every
    starting field. This includes the one-packet launch and a trial with that packet removed. -/
theorem independent (m : Memory) :
    ∃ n : Fin 4, ∀ (k : Fin 4) (F : TwoWaysGrid.JField),
    let s := launch m F
    let x := expose s n k
    Executes step (openWord n k) s x ∧ charge (openWord n k) ⊆ keys ∧ x.1 = s.1 ∧
    reading x = SecondDisplay093.display k ∧
    crossed (reading x) = ⟨0,0,-amplitude (setting k),quadrature k⟩ ∧
    signed (reading x) = amplitude (setting k) := by
  obtain ⟨n,h⟩ := SecondDisplay093.calibration m
  refine ⟨n,?_⟩; intro k F s x
  obtain ⟨pre,fee,_,raw⟩ := h k
  have rd : reading x = SecondDisplay093.display k :=
    (Seeker.Relay196.shown (DisplayReplay093.grid s.1 (controlRoom m n k))).1.trans raw
  refine ⟨run s n k pre,?_,rfl,rd,?_,?_⟩
  · rw [openWord,charge_append]; exact Finset.union_subset fee (Seeker.Relay196.sendCost _)
  · rw [rd]; exact SecondDisplay093.fourPhases k
  · change -(crossed (reading x)).y = _
    rw [rd,SecondDisplay093.fourPhases]; simp

/-- Keeping the full complex lower heading would pass a nonzero imaginary packet at each
    bypass setting. Any additive read commuting with a quarter turn faces the same test. -/
theorem bypassBoundary (f : APFPaper6.TurnRule3.Num4 → APFPaper6.TurnRule3.Num4)
    (turn : ∀ v, f (TwoWays.quarter v) = TwoWays.quarter (f v))
    (active : f (SecondDisplay093.display 0) ≠ ⟨0,0,0,0⟩) :
    f (SecondDisplay093.display 1) ≠ ⟨0,0,0,0⟩ := by
  have h : SecondDisplay093.display 1 = TwoWays.quarter (SecondDisplay093.display 0) := by decide +kernel
  rw [h,turn]
  intro z
  apply active
  generalize f (SecondDisplay093.display 0) = a at z ⊢
  cases a
  simp [TwoWays.quarter,APFPaper6.TurnRule3.Num4.ext_iff] at z ⊢
  tauto

end Astra.SecondControl093
