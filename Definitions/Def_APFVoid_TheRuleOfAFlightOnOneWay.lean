/-
name: APFVoid_TheRuleOfAFlightOnOneWay
title: The rule of a flight on one way
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: axis, atPort, zero, mergeRow, mergeRows, basis, extent, outside, (an instance), applyRow, applyRows, firstRows, single, evolve, flyRow, row1, row2. Of two components, step by step.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet
import Theorems.Thm_APFVoid_On_096_all_nine_preparations_reach_one_inlet_where_the_whole_field_is_that_of_none_plus_a_measured_part_for_each_bank_and_the_merge_gives_their_total_at_five_units

set_option autoImplicit false

namespace Astra.LocalKernel096

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWays (Joint2)

open TwoWaysGrid (JField zeroJ onlyAtJ swapJ)

open TicksBeforePair (site)

def axis (t : Nat) : Fin 3 := (t+1 : Nat) % 3 |> Fin.ofNat 3

def atPort : V3 := ⟨0,2,2⟩

def zero : Num4 := ⟨0,0,0,0⟩

def mergeRow (l r : Num4) : Num4 :=
  ⟨l.r-l.z,l.x+l.y,r.r+r.z,r.x-r.y⟩

def mergeRows (l r : Joint2) : Joint2 := (mergeRow l.1 r.1, mergeRow l.2 r.2)

def basis : Nat → V3 → Joint2
  | 0,p => if p=site then (⟨1,0,0,0⟩,⟨0,0,1,0⟩) else zeroJ
  | t+1,p => mergeRows (basis t (MarkGrid.behind (axis t) p)) (basis t (MarkGrid.ahead (axis t) p))

def extent : Nat → V3
  | 0 => site
  | n+1 => MarkGrid.ahead (axis n) (extent n)

def outside (e p : V3) : Prop :=
  p.x < -e.x ∨ e.x < p.x ∨ p.y < -e.y ∨ e.y < p.y ∨ p.z < -e.z ∨ e.z < p.z

instance (e p : V3) : Decidable (outside e p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

def applyRow (m : Joint2) (v : Num4) : Num4 :=
  nadd (TwoWays.cmul v.r v.x m.1) (TwoWays.cmul v.y v.z m.2)

def applyRows (m x : Joint2) : Joint2 := (applyRow m x.1,applyRow m x.2)

def firstRows (m x : Joint2) : Joint2 := swapJ (applyRows m (swapJ x))

def single (v : Num4) : V3 → Num4 := fun p => if p=site then v else zero

def evolve : Nat → (V3 → Num4) → (V3 → Num4)
  | 0,F => F
  | t+1,F => MarkGrid.tickField (axis t) (evolve t F)

def flyRow (F : V3 → Num4) := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 F))

def row1 (F : JField) (p : V3) (i : Bool) : V3 → Num4 := fun q => if i then (F p q).1 else (F p q).2

def row2 (F : JField) (q : V3) (i : Bool) : V3 → Num4 := fun p => if i then (swapJ (F p q)).1 else (swapJ (F p q)).2

end Astra.LocalKernel096
