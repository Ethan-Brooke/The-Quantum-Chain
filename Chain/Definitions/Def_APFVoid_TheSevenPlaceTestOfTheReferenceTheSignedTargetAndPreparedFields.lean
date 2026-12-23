/-
name: APFVoid_TheSevenPlaceTestOfTheReferenceTheSignedTargetAndPreparedFields
title: The seven-place test of the reference, the signed target, and prepared fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. twoBack, orient, row, forward, backward: the places two back, and one way's row and its ticks.
 2. Reference, Target: the test, and the test with a live second port. Prepared: what the commands reach.
 3. upper, lower, crossed, fourOdd, Z: parities used in the proof, and nought.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWalkBackThroughTheSameLinksForEitherWay
import Theorems.Thm_APFVoid_the_linked_ticks_the_walk_back_turns_and_grid_makes_are_all_steps_of_that_kind_and_a_tick_and_its_walk_back_change_the_reference

set_option autoImplicit false

namespace Astra.SpatialEndpoint093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ swapJ)

open TicksBeforePair (site)

open APFSib.Links APFSib.Undoing

open PortFlight093 (seed)

open InletWiring093 (right)

open InletRelay093 (Setting route)

open FixedReference093 (home)

open SpatialSuppliers093 (backFirst backSecond)

abbrev Z : Num4 := ⟨0,0,0,0⟩

def twoBack (k : Fin 3) := MarkGrid.behind k (MarkGrid.behind k site)

def orient (first : Bool) (j : TwoWays.Joint2) := if first then swapJ j else j

def row (first : Bool) (F : JField) (p : V3) : Num4 :=
  (orient first (if first then F p site else F site p)).1

def forward (first : Bool) (k : Fin 3) (L : V3 → ZMod 4) :=
  if first then tickFirstThrough k L else tickSecondThrough k L

def backward (first : Bool) (k : Fin 3) (L : V3 → ZMod 4) :=
  if first then backFirst k L else backSecond k L

/-- The original home up to its phase and the six empty two-back samples. -/
def Reference (F : JField) : Prop := ∃ n : ZMod 4, F site site = jointPow n home ∧
  ∀ k, F (twoBack k) site = zeroJ ∧ F site (twoBack k) = zeroJ

def Target (F : JField) : Prop := Reference F ∧ F site right ≠ zeroJ

def upper (a : Num4) := (a.r+a.x)%2

def lower (a : Num4) := (a.y+a.z)%2

def crossed (a : Num4) := (a.r-a.z)%2 = 0 ∧ (a.x-a.y)%2 = 0

def fourOdd (j : TwoWays.Joint2) :=
  upper j.1 = 1 ∧ lower j.1 = 1 ∧ upper j.2 = 1 ∧ lower j.2 = 1

/-- A controller can choose every command and all link phases separately
    on the realized history. Idle reads and mark operations have identity field action. -/
inductive Prepared : JField → Prop where
  | start : Prepared seed
  | phase {F : JField} : Prepared F → (g : V3 → V3 → ZMod 4) → Prepared (turnJointAt g F)
  | hop {F : JField} : Prepared F → (b : Bool) → (k : Fin 3) → (L : V3 → ZMod 4) → Prepared (forward b k L F)
  | back {F : JField} : Prepared F → (b : Bool) → (k : Fin 3) → (L : V3 → ZMod 4) → Prepared (backward b k L F)
  | make {F : JField} : Prepared F → (p : V3) → (s : Bool) → Prepared (TwoWaysGrid.madePairF p s F)
  | wayMake {F : JField} : Prepared F → (w : Bool) → (p : V3) → (s : Bool) →
      Prepared (TwoWaysGrid.madeF w p s F)

end Astra.SpatialEndpoint093
