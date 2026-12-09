/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvu, 2026-11-21; not
 gated, not reviewed, not released, not built on the build machine)
name: APFPaper6_where_which_places_hold_is_recorded_a_process_that_keeps_no_record_leaves_the_same_places_holding
title: Where a process that keeps no record changes nothing that is recorded, and which places hold is read off what is recorded, a process that keeps no record leaves the same places holding, after any number of runs; and a process that changes which places hold keeps a record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 05:07 HST: "Yes", to this seat's question "Is which places hold a record
 that is kept?" (RULING_which_places_hold_is_a_record_that_is_kept_2026-11-21). FOUNDATION_INPUTS revision
 2026-11-20.2, B06, its last sentence: "A process that keeps no record changes nothing that is recorded."
 Pass 146 of this seat found by machine that the places that hold must be the same from cycle to cycle.
consumes_inputs: none. B06's last sentence is taken IN WORDS, as the named hypothesis hB06 on supplied
 data. It is not B06's declared Lean form, and its fidelity to the input is this seat's and is not
 certified.
named_hypotheses: hB06 (a process that keeps no record leaves what is recorded of every state as it was);
 hRuled (which places hold at a state is read off what is recorded of the state: the author's ruling of
 2026-11-21 05:07 HST, as this seat types it). The states, the places, what is recorded, the processes,
 which of them keep no record, and the reading are all SUPPLIED.
statement: (a_process_that_keeps_no_record_leaves_the_same_places_holding) under hB06 and hRuled, after a
 process that keeps no record a place holds exactly when it held before.
 (after_any_number_of_runs_the_same_places_hold) the same after the process is run any number of times.
 (a_process_that_changes_which_places_hold_keeps_a_record) so a process after which some place holds that
 did not, or does not that did, is not one that keeps no record.
not_claimed: that running the rule of the grid world is a process that keeps no record (this seat's
 reading since pass 77, NOT RULED); that the grid world meets hB06; that this is mass. Each theorem is a
 few lines: what it says is in its two hypotheses. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived.
-/
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFPaper6.HoldsStand

variable {State Place Rec Process : Type*}

/-- After a process that keeps no record, a place holds exactly when it held before. -/
theorem a_process_that_keeps_no_record_leaves_the_same_places_holding
    (run : Process → State → State) (keepsNoRecord : Process → Prop) (recorded : State → Rec)
    (holdsAt : State → Place → Prop) (read : Rec → Place → Prop)
    (hB06 : ∀ p, keepsNoRecord p → ∀ s, recorded (run p s) = recorded s)
    (hRuled : ∀ s x, holdsAt s x ↔ read (recorded s) x)
    (p : Process) (hp : keepsNoRecord p) (s : State) (x : Place) :
    holdsAt (run p s) x ↔ holdsAt s x := by
  rw [hRuled, hRuled, hB06 p hp s]

/-- The same after the process is run any number of times. -/
theorem after_any_number_of_runs_the_same_places_hold
    (run : Process → State → State) (keepsNoRecord : Process → Prop) (recorded : State → Rec)
    (holdsAt : State → Place → Prop) (read : Rec → Place → Prop)
    (hB06 : ∀ p, keepsNoRecord p → ∀ s, recorded (run p s) = recorded s)
    (hRuled : ∀ s x, holdsAt s x ↔ read (recorded s) x)
    (p : Process) (hp : keepsNoRecord p) (n : ℕ) (s : State) (x : Place) :
    holdsAt ((run p)^[n] s) x ↔ holdsAt s x := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact a_process_that_keeps_no_record_leaves_the_same_places_holding run keepsNoRecord recorded
      holdsAt read hB06 hRuled p hp s x

/-- A process that changes which places hold keeps a record. -/
theorem a_process_that_changes_which_places_hold_keeps_a_record
    (run : Process → State → State) (keepsNoRecord : Process → Prop) (recorded : State → Rec)
    (holdsAt : State → Place → Prop) (read : Rec → Place → Prop)
    (hB06 : ∀ p, keepsNoRecord p → ∀ s, recorded (run p s) = recorded s)
    (hRuled : ∀ s x, holdsAt s x ↔ read (recorded s) x)
    (p : Process) (s : State) (x : Place)
    (hchange : ¬ (holdsAt (run p s) x ↔ holdsAt s x)) : ¬ keepsNoRecord p := fun hp =>
  hchange (a_process_that_keeps_no_record_leaves_the_same_places_holding run keepsNoRecord recorded
    holdsAt read hB06 hRuled p hp s x)

end APFPaper6.HoldsStand
