/-
name: APFVoid_TheCasesAFieldCanBeInWithOneMoreKey
title: The cases a field can be in with one more key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. awayEven, oldPair, wayKey: entries even away from home; the writer's pair key; a single way's key.
 2. classified: the four cases.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_OneSelectedHeadingOfOneWayFlownFromHome
import Theorems.Thm_APFVoid_a_heading_made_at_home_never_comes_back_with_the_opposite_heading_there_so_it_is_not_the_home_reference

set_option autoImplicit false

namespace Astra.FourInvariant093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (JField zeroJ gainPair madeF madeFirstF madeSecondF madePairF onlyAtJ)

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys)

open Astra.FixedReference093

open Astra.FourBranch093 (branch)

/-- The four corner parities are even away from the original reference. -/
def awayEven (B : JField) := ∀ p q, ¬ (p=site ∧ q=site) → corners 0 (B p q)

local instance (a : Bool) (j : TwoWays.Joint2) : Decidable (Seeker.Phase126.axis a j) := by
  cases a <;> unfold Seeker.Phase126.axis <;> infer_instance

def oldPair := TiedGrid.pairRec (0,0) site false

def wayKey (b s : Bool) : Rec gTwo := inlE gTwo (TiedGrid.wayRec b (0,0) site s)

/-- Original clock and common turn, even field, graded field, or one selected heading
    on the only extra address. A second field follows the identical sequence of acts. -/
def classified (e : Rec gTwo) (B F A G : JField) (c : TiedGrid.Ctx) : Prop :=
    (c = (0,0) ∧ ∃ k, F = rot k B ∧ G = rot k A) ∨ evenField F ∨
    (∃ t, Seeker.Phase126.Valid t F) ∨ ∃ b s, e = wayKey b s ∧ branch b s c F

end Astra.FourInvariant093
