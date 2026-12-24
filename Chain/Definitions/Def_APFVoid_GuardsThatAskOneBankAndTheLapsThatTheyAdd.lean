/-
name: APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd
title: Guards that ask one bank and the laps that they add
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: rail, question, copying, guard, resetListed, guarded, duration, arm, waiting, launchWord, pair, chosen, level. None, two or four, on one flight with two laps before.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_A_finished_total_keeps_a_question_of_its_own_old_port_open_through_every_paid_word_so_no_later_word_makes_it_like_another_and_one_bill_for_all_five_needs_nine_records

set_option autoImplicit false

noncomputable section

namespace Astra.LocalFlights096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open APFMark.Inside (twoModulators Wire)

open OccupiedFlight (charge charge_append)

open UnitSeats096 (Seat held val before)

open HeldPortGate (acted applyWire)

open EmissionMultiplicity (W source kept state)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open PortGate093 (flag)

open TicksBeforePair (site)

def rail (bank : Fin 2) (j : Fin 8) : Expr := .var (2+(Seeker.Timed150.j bank j).val)

def question (bank : Fin 2) (k : Seat) : Expr :=
  ![rail bank 3,.cross (.beside (rail bank 3) (rail bank 7)),rail bank 7] k

def copying (bank : Fin 2) (k : Seat) : Wire twoModulators.dims :=
  (fun _ => question bank k,fun j => .var (2+j.val))

def guard (bank : Fin 2) (k : Seat) : W :=
  .cons (.marks (0,0) (.wire twoModulators (copying bank k))) (.single (.marks (0,0) (.read twoModulators 0)))

def resetListed : Wire twoModulators.dims := (fun i => embed (kept.2.1 i),fun j => .var (2+j.val))

def guarded (bank : Fin 2) (k : Seat) := (guard bank k).append (applyWire resetListed)

def duration (k : Seat) := 2*k.val

def arm (bank : Fin 2) (k : Seat) := (guarded bank k).append (EmissionMultiplicity.run (duration k))

def waiting (a b : Seat) (n : Nat) : Room := ((state n).1,(held a b).2)

def launchWord (a b : Seat) := (before a b).append (EmissionMultiplicity.run 2)

def pair (a b l r : Seat) := ((((launchWord a b).append (arm 0 l)).append (arm 1 r)).append HeldRoute096.clean)

def chosen (a b : Seat) := pair a b a b

def level (a b : Seat) := 2 + duration a + duration b

end Astra.LocalFlights096
