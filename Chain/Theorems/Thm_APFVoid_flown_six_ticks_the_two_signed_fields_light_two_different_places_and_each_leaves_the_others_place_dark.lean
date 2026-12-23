/-
name: APFVoid_flown_six_ticks_the_two_signed_fields_light_two_different_places_and_each_leaves_the_others_place_dark
title: Flown six ticks, the two signed fields light two different places, and each leaves the other's place dark
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. After five ticks the two packets stand on the two headings of one local relay.
 2. After the sixth, agreement is live at (0,-4,0) and nought at (2,-4,0), and opposition the other way about.
 3. A make at a place is open just when that place is live. One more make steers the opposed field home, and both writes are
    not nought.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoSuppliedFieldsThePlacesTheyLightAndTheSteeredField
import Theorems.Thm_APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.NativeFringe093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madeSecondF)

open TwoWays (Joint2 gainSecond)

open TicksBeforePair (site)

open PortFlight093 (flight packet writerAt)

open InletRelay093 (goalField Setting)

/-- The two original spatial packets occupy different inputs of the same local relay on tick five. -/
theorem arrivals :
    fifth (packet false 4) site junction = (⟨4,0,0,0⟩,⟨0,-4,0,0⟩) ∧
    fifth (packet true 4) site junction = (⟨0,0,0,-4⟩,⟨0,0,-4,0⟩) ∧
    fifth (Seeker.Coupling.source false) site junction = zeroJ := by decide_cbv

theorem fringes (opp target : Bool) :
    gainSecond true (flight 2 (input opp) site (contact target)) =
      if opp = target then tag opp else zeroJ := by cases opp <;> cases target <;> decide_cbv

theorem sourceSupported (opp : Bool) : supported (input opp) := by
  intro p h q
  cases opp <;> simp [input,goalField,PortFlight093.packet,Seeker.Coupling.source,
    WriterBoundary.addField,onlyAtJ,h,CornerScalar.field,CornerScalar.joint,CornerScalar.num,
    TwoWays.cmul,TwoWays.jadd,nadd,zeroJ]

private theorem tick {F : JField} (h : supported F) (k : Fin 3) : supported (tickSecond k F) := by
  intro p hp q
  simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,h p hp,zeroJ]

theorem flew {F : JField} (h : supported F) (n : ℕ) : supported (flight n F) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [flight,Function.iterate_succ_apply']
    exact tick (tick (tick ih _) _) _

theorem singleton (q : V3) (j : Joint2) : supported (onlyAtJ site q j) := by
  intro p h r; simp [onlyAtJ,h]

theorem isolate {F : JField} (h : supported F) (q : V3) (s : Bool) :
    madeSecondF q s F = onlyAtJ site q (gainSecond s (F site q)) := by
  funext p r
  by_cases e : p=site
  · subst p; simp [madeSecondF,onlyAtJ]
  · cases s <;> simp [madeSecondF,onlyAtJ,e,h p e,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

theorem liveIff (s : Bool) (j : Joint2) : TwoWays.secondOpen s j ↔ gainSecond s j ≠ zeroJ := by
  cases s <;> simp [TwoWays.secondOpen,TwoWays.gainSecond,MarkWorld.SideOpen,MarkWorld.partOn,
    zeroJ,Num4.ext_iff] <;> tauto

theorem gate {F : JField} (h : supported F) (q : V3) (s : Bool) :
    TwoWaysGrid.openSecondAt q s F ↔ gainSecond s (F site q) ≠ zeroJ := by
  constructor
  · rintro ⟨p,hp⟩
    by_cases e : p=site
    · subst p; exact (liveIff _ _).mp hp
    · rw [h p e] at hp
      cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at hp
  · intro v; exact ⟨site,(liveIff _ _).mpr v⟩

theorem firstGate (opp target : Bool) :
    TwoWaysGrid.openSecondAt (contact target) true (flight 2 (input opp)) ↔ opp = target := by
  rw [gate (flew (sourceSupported _) _),fringes]
  cases opp <;> cases target <;> decide +kernel

theorem acquired (opp : Bool) :
    madeSecondF (contact opp) true (flight 2 (input opp)) = spot opp := by
  rw [isolate (flew (sourceSupported _) _),fringes,if_pos rfl]; rfl

theorem steering :
    TwoWaysGrid.openSecondAt bend false (flight 1 (spot true)) ∧
    madeSecondF bend false (flight 1 (spot true)) = steered := by
  have h : supported (flight 1 (spot true)) := flew (singleton _ _) 1
  have v : gainSecond false (flight 1 (spot true) site bend) = bent := by decide_cbv
  rw [gate h,isolate h,v]; exact ⟨by decide +kernel,rfl⟩

theorem writes :
    writerAt 2 (flight 2 (spot false)) = (⟨0,0,0,48⟩,⟨0,48,0,0⟩) ∧
    writerAt 2 (flight 1 steered) = (⟨0,0,0,-16⟩,⟨0,-8,0,0⟩) := by decide_cbv

end Astra.NativeFringe093
