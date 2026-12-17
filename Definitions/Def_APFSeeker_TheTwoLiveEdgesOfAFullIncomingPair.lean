/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_TheTwoLiveEdgesOfAFullIncomingPair
title: The upper and lower edges and the product of the two actual modulator readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: The upper and lower edges and the product of the two actual modulator readings. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_native_product_is_consistent_with_its_own_earlier_field_and_the_entire_B06_history

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

def upper (n : ℕ) (F : JField) : Prop :=
  (∀ p q, (n : ℤ) < height q → F p q = zeroJ) ∧
  ∃ q, height q = (n : ℤ) ∧ openSecondAt q false F

def bothColumns (j : Joint2) : Prop := SideOpen true j.1 ∧ SideOpen false j.1

def shape (n m : ℕ) (F : JField) : Prop :=
  edge n (transpose F) ∧ upper n (transpose F) ∧ edge m F ∧ upper m F ∧
  (n = 0 → m = 0 → bothColumns (F site site))

/-- The numerical product is evaluated on a single trial, before the reset. -/
def measured (k : Fin 2) (s : Room) : Joint2 :=
  pairOf (native (Return.settled s).2) (native (twiceAt k s).2)

def inlet (u : Joint2) : JField := packet (onlyAtJ site site u)

def light (u : Joint2) : Prop :=
  bothColumns u ∧ SideOpen true u.2 ∧ SideOpen false u.2

/-- Record of a relation, not an added physical operation. -/
def relative (a b : Num4) : Prop :=
  a.r * b.y - a.x * b.z = a.y * b.r - a.z * b.x ∧
  a.r * b.z + a.x * b.y = a.y * b.x + a.z * b.r

end Seeker.Loader244
