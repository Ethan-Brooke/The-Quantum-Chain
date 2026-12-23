/-
name: APFVoid_reading_the_command_display_after_the_keeper_does_tell_the_two_signs_and_costs_no_new_address
title: Reading the command display after the keeper does tell the two signs, and costs no new address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The display question used before the service runs after the keeper on the +4 history and not on the -4 history.
 2. Its addresses are among the three original keys.
note: It reads the command still held in memory, and not the kept field. The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity

set_option autoImplicit false

namespace Astra.SettingControl093

open APFPaper1.Continuation APFPaper6 APFOne

open OccupiedFlight (charge)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open KeptSign093 KeeperBill093

open InletControl093 (command setting)

open PortGate093 (flag question inspect)

/-- This separate positive control reads the command display even after the keeper. -/
theorem retainedDisplay (m : Memory) (n k : Fin 4) :
    flag (question 0) (exitRoom m n k) = flag (question 0) (controlRoom m n k) := by
  have keep (s : Room) : flag (question 0) (PortDelivery093.finish s) = flag (question 0) s := rfl
  exact keep (entered m n k)

theorem settingFlag (x : Room) :
    command x = .like ↔ flag (question 0) x = true := by
  unfold command
  cases flag (question 0) x <;> cases flag (question 2) x <;> simp

theorem label (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, prepared m n 0 ∧ prepared m n 2 ∧
      possible (inspect 0) (exitRoom m n 0) ∧ ¬ possible (inspect 0) (exitRoom m n 2) ∧
      (∀ k : Fin 4, k=0 ∨ k=2 →
        (spent (settingWord n k) (inspect 0)).card = 5) := by
  obtain ⟨n,p,q⟩ := both m C hr
  have opened (k : Fin 4) (made : prepared m n k) :
      possible (inspect 0) (exitRoom m n k) ↔ setting k = .like := by
    have ph := made.2.2.2.2.2
    constructor
    · rintro ⟨z,go⟩
      have a := ((PortGate093.inspectIff _ _ _).mp go).1
      rw [retainedDisplay] at a
      exact ph ▸ (settingFlag _).2 a
    · intro yes
      refine ⟨_,(PortGate093.inspectIff _ _ _).2 ⟨?_,rfl⟩⟩
      rw [retainedDisplay]
      exact (settingFlag _).1 (ph.trans yes)
  refine ⟨n,p,q,(opened 0 p).2 rfl,fun z => ?_,?_⟩
  · have bad := (opened 2 q).1 z
    exact (by decide +kernel : setting 2 ≠ .like) bad
  · intro k hk
    have fee : charge (settingWord n k) ⊆ keys := by
      rcases hk with rfl | rfl
      · exact p.1
      · exact q.1
    rw [(counted _ _ fee).2,Finset.sdiff_eq_empty_iff_subset.mpr (PortGate093.inspectCost 0)]
    rfl

end Astra.SettingControl093
