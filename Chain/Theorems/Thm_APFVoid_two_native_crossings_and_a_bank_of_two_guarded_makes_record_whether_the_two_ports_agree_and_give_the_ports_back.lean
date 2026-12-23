/-
name: APFVoid_two_native_crossings_and_a_bank_of_two_guarded_makes_record_whether_the_two_ports_agree_and_give_the_ports_back
title: Two native crossings and a bank of two guarded makes record whether the two ports agree, and give the ports back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Each port passes a crossing with a blank heading; both outputs carry it, and nothing is kept.
 2. Put back, the through outputs are the whole field as it was.
 3. The two others meet in one register. Of two offered makes exactly one runs: one if the ports agree, the other if they are
    opposite. No sign is told to it.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes
import Theorems.Thm_APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity

set_option autoImplicit false

namespace Astra.PortComparer093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open TwoWaysGrid (JField)

open InletRecords093 (component input)

open InletRelay093 (goalField)

open Seeker.Dispatch (Room)

theorem forks (a : CPair) :
    Executes MarkWorld.step (.single (.cross 0)) (forkIn a) (forkOut a) ∧
    through a = a ∧ tap a = a ∧ MarkWorld.kf (.cross 0) = ∅ := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,?_,rfl⟩ <;> cases a <;>
    simp [through,tap,forkOut,forkIn,MarkWorld.act,MarkWorld.relay]

theorem returns (F : JField) : back F = F := by
  funext p q
  by_cases h : p=site ∧ (q=port93 false ∨ q=port93 true)
  · simp only [back,if_pos h,(forks _).2.1]; rfl
  · simp [back,h]

theorem values (b : Bool) :
    port (goalField (arm b)) false = (4,0) ∧
    port (goalField (arm b)) true = (if b then (4,0) else (-4,0)) ∧
    (split (feed (goalField (arm b)))).2 =
      (if b then ⟨8,8,0,0⟩ else ⟨0,0,8,-8⟩) := by cases b <;> decide +kernel

theorem detects (b : Bool) (F : JField) :
    (∃ z,Executes MarkWorld.step (acquire b) (feed F) z) ↔
      MarkWorld.SideOpen b (split (feed F)).2 := by
  constructor
  · rintro ⟨z,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨ok,_⟩,_⟩
    exact ok
  · intro ok
    exact ⟨_,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem classified (b s : Bool) :
    (∃ z, Executes MarkWorld.step (acquire b) (feed (goalField (arm s))) z) ↔ b=s := by
  rw [detects b,(values s).2.2]
  cases b <;> cases s <;> unfold MarkWorld.SideOpen <;> decide +kernel

theorem runs (s : Bool) (F : JField) (eq : F = goalField (arm s)) :
    Executes MarkWorld.step (acquire s) (feed F) (mark s F) := by
  have ok := (detects s _).1 ((classified s s).2 rfl)
  subst F
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem bit (s : Bool) (F : JField) : (mark s F).1 (0,false) = !s := by
  change Function.update inletBook (0,s) true (0,false) = _
  cases s <;> decide +kernel

theorem reads (s : Bool) (F : JField) :
    (∃ z,Executes MarkWorld.step (read false) (mark s F) z) ↔ s=false := by
  constructor
  · rintro ⟨_,_,⟨yes,_⟩,_⟩
    change (mark s F).1 (0,false) = true at yes
    simpa [bit] using yes
  · rintro rfl
    exact ⟨_,_,⟨by change (mark false F).1 (0,false) = true; simp [bit],rfl⟩,rfl⟩

theorem costs (b : Bool) :
    MarkWorld.resource 1 ⟨0,acquire b⟩ = {(0,b)} ∧
    MarkWorld.resource 0 ⟨0,read b⟩ = {(0,b)} := by cases b <;> decide +kernel

end Astra.PortComparer093
