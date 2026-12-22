/-
name: APFVoid_a_two_port_relay_mounted_at_the_inlet_gives_plus_four_nought_or_minus_four_and_leaves_every_other_cell_as_it_was
title: A two-port relay mounted at the inlet gives plus four, nought or minus four, and leaves every other cell as it was
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Each of the joint's four entries passes the integer relay with the two spatial ports as its two headings: L + iR and L - iR.
 2. From the one-packet field the settings give 4, 0 and -4 at the second port. All else, the reference included, is fixed.
 3. No phase or gain applied cell by cell fills an empty second port.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives
import Theorems.Thm_APFVoid_at_any_price_a_native_preparation_that_keeps_the_reference_leaves_the_second_port_empty_and_the_writer_shut
import Definitions.Def_APFVoid_TheTwoKindsOfFieldAWordCanReachBeforeTheWriter

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.InletRelay093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open Seeker.Dispatch (Room)

open Astra.PortFlight093

theorem singleInput (j : TwoWays.Joint2) :
    output .like j zeroJ = (j,j) ∧ output .opposed j zeroJ = (j,turnJ (turnJ j)) := by
  have keep (n : Num4) (d : Bool) : mix n ⟨0,0,0,0⟩ d = n := by
    cases d <;> apply Num4.ext <;> simp [mix,lane,MarkWorld.relay]
  cases j; simp [output,zeroJ,keep]

theorem blank (s : Setting) : output s zeroJ zeroJ = (zeroJ,zeroJ) := by
  cases s <;> decide +kernel

theorem frame (s : Setting) (F : JField) {p q : V3}
    (other : ¬ (p=site ∧ (q=port93 false ∨ q=port93 true))) : route s F p q = F p q := by
  have l : ¬ (p=site ∧ q=port93 false) := fun h => other ⟨h.1,Or.inl h.2⟩
  have r : ¬ (p=site ∧ q=port93 true) := fun h => other ⟨h.1,Or.inr h.2⟩
  simp [route,l,r]

theorem ports (s : Setting) (F : JField) :
    (route s F site (port93 false),route s F site (port93 true)) =
      output s (F site (port93 false)) (F site (port93 true)) := by
  have sep : port93 true ≠ port93 false := by decide
  simp [route,sep]

theorem sameReference (s : Setting) (F : JField) : route s F site site = F site site :=
  frame s F (by decide +kernel)

/-- The isolated home-reference field is fixed everywhere by all three settings. -/
theorem referenceField (s : Setting) : route s (Seeker.Coupling.source false) = Seeker.Coupling.source false := by
  let R := Seeker.Coupling.source false
  have l : R site (port93 false) = zeroJ := by decide +kernel
  have r : R site (port93 true) = zeroJ := by decide +kernel
  have h := ports s R
  rw [l,r,blank] at h
  funext p q
  by_cases a : p=site ∧ q=port93 false
  · obtain ⟨rfl,rfl⟩ := a; exact (congrArg Prod.fst h).trans l.symm
  by_cases b : p=site ∧ q=port93 true
  · obtain ⟨rfl,rfl⟩ := b; exact (congrArg Prod.snd h).trans r.symm
  exact frame s R (by tauto)

theorem exactField (s : Setting) : route s seed = goalField s := by
  funext p q
  by_cases l : p = site ∧ q = port93 false
  · obtain ⟨rfl,rfl⟩ := l; cases s <;> decide +kernel
  by_cases r : p = site ∧ q = port93 true
  · obtain ⟨rfl,rfl⟩ := r; cases s <;> decide +kernel
  rw [frame _ _ (by tauto)]
  simp [seed,signal,goalField,WriterBoundary.addField,packet,TwoWaysGrid.onlyAtJ,l,r,CornerScalar.field,
    CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ]

theorem reads (s : Setting) :
    (route s seed site (port93 true)).1.y = amplitude s ∧
    route s seed site (port93 false) = seed site (port93 false) ∧
    writerAt 2 (route s seed) = FixedControls093.kept (amplitude s) := by
  rw [exactField]
  cases s <;> decide_cbv

/-- Any pointwise phase or gain fixing the zero joint still returns an empty
    second port on the one-packet launch. -/
theorem localOnly (f : V3 → V3 → TwoWays.Joint2 → TwoWays.Joint2)
    (empty : f site (port93 true) zeroJ = zeroJ) :
    f site (port93 true) (seed site (port93 true)) = zeroJ :=
  (congrArg (f site (port93 true)) initial.1).trans empty

end Astra.InletRelay093
