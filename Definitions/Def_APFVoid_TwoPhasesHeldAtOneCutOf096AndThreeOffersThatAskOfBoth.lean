/-
name: APFVoid_TwoPhasesHeldAtOneCutOf096AndThreeOffersThatAskOfBoth
title: Two phases held at one cut of 096, and three offers that ask of both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 applyWire, acted, resetWire, base, initial: a wire as a word, and the common start. gateNumber, settingWire, setting, held: the two phases set at once. count, sign: which of the three, and a phase as plus or minus one. gate, sameRail,
 question, guardWire, guardWord, screened, before: the three questions and what they leave.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth
import Theorems.Thm_APFVoid_on_096_two_choices_held_at_one_cut_on_two_rings_each_send_their_own_lap_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys

set_option autoImplicit false

noncomputable section

namespace Astra.HeldPortGate

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire drawCell sideAt cellReads)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open Seeker.Frame194 (paired)

open EmissionMultiplicity (W kept)

open HeldRoute096 (phase clean)

open PortGate093 (literal flag)

def applyWire (w : Wire twoModulators.dims) : W :=
  .single (.marks (0,0) (.wire twoModulators w))

def acted (w : Wire twoModulators.dims) (s : Room) : Room := (s.1,runWire twoModulators.dims w s.2)

def resetWire : Wire twoModulators.dims := (fun i => .var i.val,fun _ => .blank)

def base : W := (EmissionMultiplicity.serviceRun 0).append (applyWire resetWire)

def initial := acted resetWire kept

def gateNumber (j : Fin 18) : Fin 8 := ⟨(j.val % 9)-1,by omega⟩

def settingWire (a b : Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val=0 ∨ j.val=9 then .var (2+j.val)
    else literal (eight (phase (if j.val<9 then a else b)) (gateNumber j)))

def setting (a b : Bool) := applyWire (settingWire a b)

def held (a b : Bool) := acted (settingWire a b) initial

def count (a b : Bool) : Fin 3 := if a then (if b then 2 else 1) else (if b then 1 else 0)

def sign (a : Bool) : ℤ := if a then 1 else -1

def gate (k : Fin 2) (j : Fin 8) : Expr := .var (2+(Seeker.Timed150.j k j).val)

def sameRail (j : Fin 8) := RelativeRead.conjE (gate 0 j) (gate 1 j)
-- Two opposite phase gates are complementary on a held ring and both blank
-- on the genuine empty preparation.

def question (k : Fin 3) : Expr :=
  ![sameRail 3, .cross (.beside (sameRail 3) (sameRail 7)), sameRail 7] k

def guardWire (k : Fin 3) : Wire twoModulators.dims :=
  (fun _ => question k,fun _ => .blank)

def guardWord (k : Fin 3) : W :=
  .cons (.marks (0,0) (.wire twoModulators (guardWire k))) (.single (.marks (0,0) (.read twoModulators 0)))

def screened (k : Fin 3) (s : Room) := acted (guardWire k) s

def before (a b : Bool) (k : Fin 3) := (((base.append (setting a b)).append (guardWord k)).append clean)

end Astra.HeldPortGate
