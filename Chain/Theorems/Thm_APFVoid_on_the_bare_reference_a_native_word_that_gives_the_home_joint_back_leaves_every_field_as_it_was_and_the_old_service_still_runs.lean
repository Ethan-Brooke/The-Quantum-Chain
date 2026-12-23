/-
name: APFVoid_on_the_bare_reference_a_native_word_that_gives_the_home_joint_back_leaves_every_field_as_it_was_and_the_old_service_still_runs
title: On the bare reference, a native word that gives the home joint back leaves every field as it was, and the old service still runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A word that runs from the reference alone and has the original home joint at its end acts as nothing on every field.
 2. So the second port stays empty. The six ticks run, the writer reads -4, and the original writer and keeper serve.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_with_the_left_packet_taken_away_the_mounted_copy_still_writes_and_an_independent_source_at_the_right_port_would_not
import Theorems.Thm_APFVoid_a_native_word_that_gives_the_home_reference_back_has_made_no_grid_record_and_leaves_the_same_books_on_both_signs
import Definitions.Def_APFVoid_ACandidateThatAddsTheCalculatedPacketAtTheRightPort
import Definitions.Def_APFVoid_NativeWordsWithNoGridMakeAndTwoRoomsWithEqualBooksAndMemories

set_option autoImplicit false

namespace Astra.EmptyLaunch093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ)

open FieldContinuation (terminal)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open OccupiedFlight (charge)

open FixedReference093 (home corners uniform casesFor)

open NativeReference093 (clear clearFrag)

open SecondPort093 (reference RPort)

open SecondControl093 (launch)

private theorem advance {g h : Ctx} (f : Fr g h) (x z : St g) {B A : JField}
    (unif : uniform B) (base : B site site = home) (c : clearFrag f)
    (prior : casesFor B x.1.2 A z.1.2) :
    casesFor B (act f x).1.2 A (act f z).1.2 := by
  have single {k : Ctx} (op : Fr g k) (fee : charge (Word.single op) ⊆ keys) :
      casesFor B (act op x).1.2 A (act op z).1.2 :=
    FixedReference093.along (Word.single op) x z unif base fee prior
  cases f with
  | marks => exact prior
  | knockBoth => exact single _ Seeker.Past245.spinCost
  | grid _ op =>
    cases op with
    | rd | rdPair => exact prior
    | mk | mkPair => exact False.elim c
    | tick1 | tick2 =>
      apply single
      simp [charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf]

private theorem through {g h : Ctx} (w : Word Fr g h) (x z : St g) {B A : JField}
    (unif : uniform B) (base : B site site = home) (c : clear w)
    (prior : casesFor B x.1.2 A z.1.2) :
    casesFor B (terminal w x).1.2 A (terminal w z).1.2 := by
  induction w with
  | nil => exact prior
  | cons f w ih => exact ih _ _ c.2 (advance f x z unif base c.1 prior)

/-- Recovering the raw home on the isolated reference forces the same finite word's
    spatial action to fix every input field. The comparison input need not pass any guard. -/
theorem fixesEveryField {h : Ctx} (w : Word Fr gTwo h) (m : Memory) (z : Room)
    (fixed : (terminal w (launch m reference)).1.2 site site = home) :
    (terminal w z).1.2 = z.1.2 := by
  have base : reference site site = home := by decide +kernel
  have unif : uniform reference := by
    intro p q
    change ∃ d, corners d (TwoWaysGrid.onlyAtJ site site home p q)
    by_cases c : p = site ∧ q = site
    · rw [TwoWaysGrid.onlyAtJ,if_pos c]; exact ⟨1,by unfold corners; decide +kernel⟩
    · rw [TwoWaysGrid.onlyAtJ,if_neg c]; exact ⟨0,by unfold corners; decide +kernel⟩
  have track := through w (launch m reference) z unif base
    (NativeReference093.reference w _ fixed) (A := z.1.2) (Or.inl ⟨0,rfl,rfl⟩)
  exact (FixedReference093.fixed base fixed track).2

/-- On a reached empty-left cut, the old six ticks and writer still serve. -/
theorem service (m : Memory) (w : LocalWord) {y : Room}
    (go : Executes step w (launch m reference) y) (fixed : y.1.2 site site = home) :
    y.1.2 = reference ∧ RPort y.1.2 = zeroJ ∧
    PortFlight093.writerAt 2 y.1.2 = FixedControls093.kept (-4) ∧
    Executes step Seeker.Coupling.motion y (Seeker.Lineage091.atSix91 y) ∧
    runs (TurnWriter.writer site) (Seeker.Lineage091.atSix91 y) ∧
    Executes step sameWord.val.2 y (PortDelivery093.finish y) := by
  have reached := Seeker.Pair083.reached83 w go
  have homeAt : (terminal w (launch m reference)).1.2 site site = home := by rwa [reached]
  have field := fixesEveryField w m (launch m reference) homeAt
  rw [reached] at field
  change y.1.2 = reference at field
  have value : PortFlight093.writerAt 2 y.1.2 = FixedControls093.kept (-4) := by
    rw [field]; decide_cbv
  have live : PortFlight093.writerAt 2 y.1.2 ≠ zeroJ :=
    fun e => (by decide : FixedControls093.kept (-4) ≠ zeroJ) (value.symm.trans e)
  exact ⟨field,by rw [field]; decide +kernel,value,(Seeker.Lineage091.sixRuns91 _ _).1.mpr rfl,
    live,(PortDelivery093.service 3 (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 3
      (by norm_num)) y live).1⟩

end Astra.EmptyLaunch093
