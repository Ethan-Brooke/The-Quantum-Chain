/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 8, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed)
name: APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed
title: Crossings as maps of the calculus: a hop's map (forward the crossing, back the crossing seen through a map of
 the calculus), a run's map (its hops done in order), a run's number (its map at one), and the turn named
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 8 (MSG 281), package sha256
 7502cfe7f1d7dbba1627472fc81885387134f3eb802affaff034150983b3bdc6, file sha256 13a95626ddf346bea24e0b73ca70b4f4ea106d0332268449dcd48b6083020762; the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master.
status: DEFINITIONS. No ruling is typed here: a run is its hops done in order, and the turn is a name.
statement: iG (the unit i); hopMap; runMap; runNum; turnOf.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false

namespace APFOccupant.Crossings

/-- The Gaussian unit `i`. -/
def iG : GaussianInt := ⟨0, 1⟩

/-- A hop's map: forward, the crossing; back, the crossing seen through `σ`. -/
def hopMap {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (σ : GaussianInt →+* GaussianInt)
    (h : L × Bool) : GaussianInt → GaussianInt :=
  if h.2 then cross h.1 else fun z => σ (cross h.1 (σ z))

/-- A run's map: its hops done in order (the last hop first applied to what arrives, as a composite). -/
def runMap {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (σ : GaussianInt →+* GaussianInt) :
    List (L × Bool) → GaussianInt → GaussianInt
  | [] => id
  | h :: w => hopMap cross σ h ∘ runMap cross σ w

/-- A run's number: its map at one. -/
def runNum {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (σ : GaussianInt →+* GaussianInt)
    (w : List (L × Bool)) : GaussianInt := runMap cross σ w 1

/-- The turn of a number: the number against its mirror, a point of the circle; one for nought. A name. -/
noncomputable def turnOf (z : GaussianInt) : Circle :=
  if h : (z : ℂ) = 0 then 1 else (Circle.ofConjDivSelf (z : ℂ) h)⁻¹

end APFOccupant.Crossings
