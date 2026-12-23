/-
name: APFVoid_AWireForAnyQuestionOfTheInnerMarksAndAnyChangeOfThem
title: A wire for any question of the inner marks and any change of them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Data, data, choose, tree, formula, wire, ask, output. Built from the original marks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoListsInOneLineAndThePairsStillToMeet
import Theorems.Thm_APFVoid_For_any_two_finite_lists_set_side_by_side_a_rule_that_lets_only_neighbours_meet_and_change_places_always_ends_and_by_then_each_of_the_one_has_met_each_of_the_other_once

set_option autoImplicit false

noncomputable section

namespace Astra.NativeGuard096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W)

open OccupiedFlight (charge)

open HeldPortGate (acted)

open PortGate093 (literal flag)

abbrev Data := Fin 18 → Bool

def data (s : Room) : Data := fun j => value (s.2.2 j)

-- Specialization of Seeker 365's finite expression compiler to the 096 word.

def choose (e a b : Expr) : Expr :=
  .beside (RelativeRead.conjE e a) (RelativeRead.conjE (.cross e) b)

def tree (f : Data → Bool) : List (Fin 18) → Data → Expr
  | [],u => literal (f u)
  | i::is,u => choose (.var (2+i.val)) (tree f is (Function.update u i true))
      (tree f is (Function.update u i false))

def formula (f : Data → Bool) := tree f (List.finRange 18) (fun _ => false)

def wire (test : Data → Bool) (F : Data → Data) : Wire twoModulators.dims :=
  (fun _ => formula test,fun i => formula (fun d => F d i))

def ask (test : Data → Bool) (F : Data → Data) : W :=
  .cons (.marks (0,0) (.wire twoModulators (wire test F)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def output (test : Data → Bool) (F : Data → Data) (s : Room) := acted (wire test F) s

end Astra.NativeGuard096
