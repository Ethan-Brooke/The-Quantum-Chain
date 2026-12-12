/-
APF research tree candidate, 2026-12-11
name: APFSeeker_TheTwoLocalMarkActionsOnTheOriginalServedRoom
title: One interior crossing of each of the two modulators in the original room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the native single-cell wire of trial 123 and the original two-modulator context.
statement: Each native word crosses the same relative interior cell in its own modulator. The two ordered words apply both crossings to the original shared room.
-/
import Definitions.Def_APFSeeker_TheSingleCellResponseToTheFourthAddress

set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (twoModulators modulator Wire)
open Seeker.Dispatch (Room)

namespace Seeker.Local130

def cell (right : Bool) : Nat := if right then 11 else 2

def wire (right : Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    let v := Expr.var (twoModulators.dims.1 + 1 + j.val)
    if j.val = cell right then Expr.cross v else v)

def localWord (right : Bool) : Word Fr gTwo gTwo :=
  .single (.marks (0,0) (.wire twoModulators (wire right)))

def afterLocal (right : Bool) (s : Room) : Room :=
  (s.1,s.2.1,fun j => if j.val = cell right then Form.cross (s.2.2 j) else s.2.2 j)

def ownAction (m : APFMark.Inside.St modulator) : APFMark.Inside.St modulator :=
  (m.1,fun j => if j = 2 then Form.cross (m.2 j) else m.2 j)

def inOrder (firstRight : Bool) : Word Fr gTwo gTwo :=
  (localWord firstRight).append (localWord (!firstRight))

def finishInOrder (firstRight : Bool) (s : Room) : Room :=
  afterLocal (!firstRight) (afterLocal firstRight s)

end Seeker.Local130
