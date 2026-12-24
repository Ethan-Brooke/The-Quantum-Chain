/-
name: APFVoid_Every_full_directed_run_of_one_round_gives_the_fourth_nought_when_the_later_test_is_put_before_clearing_and_a_run_opened_again_for_further_rounds_does_not
title: Every full directed run of one round gives the fourth nought when the later test is put before clearing, and a run opened again for further rounds does not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 strict, live, delivered, registered, hit, reaches, fourth, allOrders: all at the same three records.
note: So the original order of the run gives it, and the calculus as a whole does not. P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunOpenedAgainForANumberOfRoundsAndTheLaterTest
import Theorems.Thm_APFVoid_At_the_passed_stop_the_check_can_be_asked_again_at_no_change_and_one_free_exchange_of_the_cards_opens_the_line_for_a_further_run_on_the_same_load_and_the_same_records
import Definitions.Def_APFVoid_ALiveRunOfTheOriginalLineTheQuestionOfTheStopAndTheExchangeThatOpensItAgain

set_option autoImplicit false

noncomputable section

namespace Astra.ReturnPass096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Sweep096 (back path)

open Reopen096 (Live launched askStop flipWord)

open LevelTrial096 (load portsOf)

theorem strict (x y : Family) (p : List Try) :
    done x y p 0=Once096.full x y p := by
  rw [done,upto,Word.append_assoc,Sweep096.original,Once096.full]

theorem live {x y p e} (plan : Pass (input x y) p e) (n : ℕ) :
    ∃ s, Live (upto x y p n) s (back x y) (slots (visits (n+1)) x y) := by
  induction n with
  | zero =>
    obtain ⟨s,k⟩ := Reopen096.pass (launched x y) plan
    rw [show slots block x y ++ []=slots (visits 1) x y by rfl] at k
    exact ⟨s,k⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨z,k⟩ := Reopen096.pass (Reopen096.reopen (Reopen096.checked h).1) plan
    rw [show slots (visits (n+1+1)) x y=slots block x y ++ slots (visits (n+1)) x y by
      rw [visits,slots,List.map_append]; rfl]
    exact ⟨z,k⟩

theorem delivered {x y p e} (plan : Pass (input x y) p e) (n : ℕ) :
    Ends (done x y p n) (slots (visits (n+1)) x y) := by
  obtain ⟨_,h⟩ := live plan n
  exact Reopen096.close h

theorem registered {w : W} {l : List Slot} (h : Ends w l) :
    Seeker.Persistence307.paid 1 Reopen096.hr source w (finalRoom l) := by
  refine Seeker.Persistence307.budget le_rfl _ h.1 (Spent096.task (l:=l) rfl ?_ _ _) h.2
  unfold markedHere
  rw [ContactRun096.booked]
  exact Written096.initial

theorem hit {w s l} (h : Live w s (back load load) l) :
    ∃ z, Live (w.append tryA) z (back load load) (some (0,0)::l) := by
  have eq : arm (Selected096.contact a (tab s))=some true := by
    rw [h.2.2.2.2]; rfl
  exact ⟨_,Reopen096.next h ((Selected096.move _ _ _ _).mpr ⟨eq,rfl⟩)
    (Selected096.spent _ _) (Selected096.stepAt h.2.2 a)⟩

theorem reaches {p e} (plan : Pass (input load load) p e) (n : ℕ) :
    Ends (trial p n) (LevelTrial096.cells (n+1) 0) := by
  obtain ⟨_,h⟩ := live plan n
  obtain ⟨_,k⟩ := hit h
  obtain ⟨_,j⟩ := hit k
  have f := Reopen096.close j
  simp only [Word.append_assoc] at f
  exact f

theorem fourth {p e} (plan : Pass (input load load) p e) (n : ℕ) :
    blank (trial p n) ↔ n=0 := by
  have eq : portsOf (trial p n)=portsOf (LevelTrial096.padded (n+1) 0) :=
    (LevelTrial096.bindAt (reaches plan n)).trans (LevelTrial096.bindAt (LevelTrial096.spot _ _)).symm
  have k := LevelTrial096.sizes (n+1) 0
  rw [blank,eq,k.1.csSup_eq,k.2.csSup_eq]; omega

theorem allOrders {p z} (h : Executes step (Once096.full load load p) source z) :
    blank (trial p 0) ∧ ¬blank (trial p 1) ∧
    (∀ n, Seeker.Persistence307.paid 1 Reopen096.hr source (trial p n)
      (finalRoom (LevelTrial096.cells (n+1) 0))) := by
  obtain ⟨e,k,_⟩ := ((Once096.complete load load (by decide) (by decide)).2 p z h).2.2.2
  exact ⟨(fourth k 0).mpr rfl,mt (fourth k 1).mp (by decide),fun n => registered (reaches k n)⟩

end Astra.ReturnPass096
