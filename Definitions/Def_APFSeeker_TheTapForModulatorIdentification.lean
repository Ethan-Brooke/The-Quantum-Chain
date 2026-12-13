/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheTapForModulatorIdentification
title: Tap in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Tap150.lean and its original source and build records.
statement: Both signs use the same physical positive read. The last wire is programmed with the listed scratch form fixed for this sector, independently of the tested interior bit.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.Tap150

open APFPaper1.Continuation APFOne APFMark.Inside LawsOfForm

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

/-- Exchange one interior form with listed cell zero; copy all other forms verbatim. -/
def swapWire (j : Fin 18) : Wire twoModulators.dims :=
  (fun i => if i = 0 then .var (2 + j.val) else .var i.val,
   fun k => if k.val = j.val then .var 0 else .var (2 + k.val))

def swapped (j : Fin 18) (s : Room) : Room :=
  (s.1, (fun i => if i = 0 then s.2.2 j else s.2.1 i,
         fun k => if k.val = j.val then s.2.1 0 else s.2.2 k))

def switchCell (j : Fin 18) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (swapWire j))

def readZero : Fr gTwo gTwo := .marks (0,0) (.read twoModulators 0)

def test (j : Fin 18) : Word Fr gTwo gTwo :=
  .cons (switchCell j) (.cons readZero (.single (switchCell j)))

/-- Replace exactly the listed scratch cell, leaving the interior and other listed cell intact. -/
def postWire (e : Expr) : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then e else .var i.val,
   fun k => .var (2 + k.val))

def post (e : Expr) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (postWire e))

def withZero (v : Form) (s : Room) : Room :=
  (s.1, (fun i => if i.val = 0 then v else s.2.1 i, s.2.2))

def signedTerm (j : Fin 18) : Bool → Expr
  | true => .var (2 + j.val)
  | false => .cross (.var (2 + j.val))

/-- Both signs use the same physical positive read. The last wire is programmed with the
listed scratch form fixed for this sector, independently of the tested interior bit. -/
def calibrated (j : Fin 18) (b : Bool) (scratch : Form) : Word Fr gTwo gTwo :=
  .cons (post (signedTerm j b)) (.cons readZero (.single (post (embed scratch))))

end Seeker.Tap150
