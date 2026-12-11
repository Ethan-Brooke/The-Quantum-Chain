/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_AWaveOfASetLength
title: A wave of a set length on the grid world's own data: a pattern that one hop on along each axis is itself multiplied on the far side by one fixed number for that axis; and the field with one on every hop
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:18 HST: "complete steps 1-5", of the next steps this seat had listed;
 the first was "Put a wave of a set length into Lean." A direction; no ruling. SUPPLIED by this seat:
 both definitions. Def_APFPaper6_AFieldOnTheHops (pass 123), whose fieldStepG is one record with a
 field on the hops; Def_APFPaper6_PlaceAsCarrier, whose h6rmul is the product from the far side.
consumes_inputs: none.
statement: IsWave wx wy wz ψ says: at every place, the pattern ψ one hop on along the first axis is
 ψ at the place times wx on the far side; one hop on along the second axis, times wy; one hop on
 along the third, times wz. oneOnEveryHop is the field that has the number one on every hop.
not_claimed: that the three multipliers have size one. BY HAND, not typed: over whole numbers a
 pattern on the whole grid with a multiplier of size more than one is the pattern that is nothing,
 since it would have to be divisible by that multiplier without end. So the waves this definition
 holds, other than nothing, are waves of a quarter turn, a half turn or no turn a hop. A wave of
 any other length needs numbers that are not whole, which the grid world does not have. That a
 wave with given multipliers exists beyond the pattern that is the same at every place. That the
 multipliers go together in either order.
-/
import Definitions.Def_APFPaper6_AFieldOnTheHops

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A wave of a set length, with one multiplier for each axis, taken from the far side. -/
def IsWave (wx wy wz : Num4) (ψ : V3 → Headings6) : Prop :=
  (∀ x : V3, ψ ⟨x.x + 1, x.y, x.z⟩ = h6rmul (ψ x) wx) ∧
    (∀ x : V3, ψ ⟨x.x, x.y + 1, x.z⟩ = h6rmul (ψ x) wy) ∧
    (∀ x : V3, ψ ⟨x.x, x.y, x.z + 1⟩ = h6rmul (ψ x) wz)

/-- The field with the number one on every hop: no field. -/
def oneOnEveryHop : V3 → Heading → Num4 := fun _ _ => ⟨1, 0, 0, 0⟩

end APFPaper6.TurnRule3
