/-
name: APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole
title: A part of a fragment, and the matrices it takes from the whole
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 PartOf: some of the states, effects and measurements of a fragment, read as the whole reads them. soundOfPart, compositeOfParts: the matrices of the whole, taken for the part, and for parts of a composite.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace APFSib.PartOfAFragment

open APFTarget

/-- `P` is a part of `F`: its states, effects and measurements are among those of `F`, with the same outcomes and weights. -/
structure PartOf (P F : Fragment) where
  st : P.St → F.St
  ef : P.Ef → F.Ef
  ms : P.Ms → F.Ms
  out : ∀ m, P.Out m ≃ F.Out (ms m)
  same_effect : ∀ m o, ef (P.effectOf m o) = F.effectOf (ms m) (out m o)
  same_weight : ∀ s x, P.weight s x = F.weight (st s) (ef x)

/-- **1. Items (i) to (iv) pass to every part,** on the same matrices. -/
def soundOfPart {P F : Fragment} (i : PartOf P F) (R : SoundRep F) : SoundRep P where
  n := R.n
  ρ := fun s => R.ρ (i.st s)
  e := fun x => R.e (i.ef x)
  effects_pos := fun x => R.effects_pos _
  states_density := fun s => R.states_density _
  meas_sum := fun m => by
    let := P.outFin m
    let := F.outFin (i.ms m)
    rw [← R.meas_sum (i.ms m)]
    simp only [i.same_effect]
    exact Fintype.sum_equiv (i.out m) _ _ fun _ => rfl
  weight_trace := fun s x => by rw [i.same_weight, R.weight_trace]

/-- **3. Item (v) passes too:** parts of the two and of what they make together. -/
def compositeOfParts {J K : Composite} (a : PartOf J.A K.A) (b : PartOf J.B K.B) (c : PartOf J.AB K.AB)
    (same : ∀ x y, c.ef (J.pairEf x y) = K.pairEf (a.ef x) (b.ef y)) (C : CompositeRep K) : CompositeRep J where
  RA := soundOfPart a C.RA
  RB := soundOfPart b C.RB
  RAB := soundOfPart c C.RAB
  V := C.V
  isometry := C.isometry
  product_effects := fun x y => by
    show C.RAB.e (c.ef (J.pairEf x y)) = _
    rw [same]; exact C.product_effects _ _

end APFSib.PartOfAFragment
