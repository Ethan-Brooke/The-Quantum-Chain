/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_TheTwoReturnsAndTheTwoPortsOfTheSharedFlight
title: A common two-return preparation followed by a selected home side and two offered detectors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: A common two-return preparation followed by a selected home side and two offered detectors. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_way_projection_already_gives_the_exact_product
import Theorems.Thm_APFSeeker_the_first_registration_selects_the_unique_positive_read_at_five_keys
import Theorems.Thm_APFSeeker_a_common_native_word_cannot_copy_the_remaining_way_bit
import Theorems.Thm_APFSeeker_a_first_positive_check_preserves_both_home_tasks_and_uses_no_new_key

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

def bend : V3 := ⟨0,2,2⟩
def east : V3 := ⟨1,0,1⟩
def port (d : Bool) : V3 := ⟨if d then 2 else -2,0,2⟩
def j (a b c d : ℤ) : TwoWays.Joint2 := (⟨a,b,0,0⟩,⟨c,d,0,0⟩)
def pulse (p : V3) (v : TwoWays.Joint2) : JField :=
  fun x y => if x = p ∧ y = remote then v else zeroJ
def seed := pulse site (j 32 0 0 0)
def out := pulse bend (j 0 32 0 0)
def input (a : Bool) := pulse site (if a then j (-32) 0 0 0 else j 0 0 0 (-32))

def lap (f : JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 f))
def four (f : JField) := tickFirst 1 (lap f)
def six (f : JField) := lap (lap f)
def common := six out
def arrived (a : Bool) := six (input a)

def addr (p : V3) (a : Bool) := TiedGrid.wayRec true (0,0) p a
def key (p : V3) (a : Bool) : Rec gTwo := Sum.inl (addr p a)
def mk (p : V3) (a : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) true p a)
def rd (p : V3) (a : Bool) : Fr gTwo gTwo := .grid _ (.rd (0,0) true p a)
def get (p : V3) (a : Bool) : Word Fr gTwo gTwo := .cons (mk p a) (.single (rd p a))
def put (p : V3) (a : Bool) (s : Room) : Room := act (mk p a) s
def move (s : Room) : Room := ((s.1.1,six s.1.2),s.2)
def via := (flight.append (get bend true)).append flight
def back (s : Room) := move (put bend true (move s))

/-- The first return puts both sides at home. Use the lower one, then return again. -/
def prepare := (((early true).append via).append (get site false)).append via
def middle (m : Memory) := put site false (back (cut true m))
def source (m : Memory) := back (middle m)
def launch (a : Bool) (m : Memory) := put site a (source m)
def path (a : Bool) := (prepare.append (get site a)).append flight
def stop (a : Bool) (m : Memory) := move (launch a m)
def offer (d : Bool) := get (port d) d
def tested (a d : Bool) := (path a).append (offer d)
def result (a d : Bool) (m : Memory) := put (port d) d (stop a m)

noncomputable def seven := insert (key site false) (insert (key bend true) (five true))
noncomputable def eight (d : Bool) := insert (key (port d) d) seven

end Seeker.Relative225
