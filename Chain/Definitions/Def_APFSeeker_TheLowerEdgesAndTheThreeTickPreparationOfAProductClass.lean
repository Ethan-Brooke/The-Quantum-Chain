/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_TheLowerEdgesAndTheThreeTickPreparationOfAProductClass
title: The lower occupied levels of both ways and a field calculated for the actual three ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The lower occupied levels of both ways and a field calculated for the actual three ticks. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_entire_preparation_service_and_held_knock_keep_the_original_budget_and_the_literal_source_limit_is_strict

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf secondOpen)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

/-- Transpose the two coordinates, including both internal indices. -/
def transpose (F : JField) : JField := fun p q => swapJ (F q p)

/-- There is no field below the indicated level. Some upper entry there is live. -/
def edge (n : ℕ) (F : JField) : Prop :=
  (∀ p q, height q < -(n : ℤ) → F p q = zeroJ) ∧
  ∃ q, height q = -(n : ℤ) ∧ openSecondAt q true F

/-- Mathematical preimage calculation, with a factor two to stay integral. -/
def back (a : Fin 3) (F : V3 → Num4) (q : V3) : Num4 :=
  let u := F (ahead a q)
  let v := F (behind a q)
  ⟨u.r + v.y,u.x + v.z,u.x - v.z,v.y - u.r⟩

def backRow (a : Fin 3) (F : JField) : JField := fun p q =>
  (back a (fun b => (F p b).1) q,back a (fun b => (F p b).2) q)

def packet (F : JField) : JField := backRow 1 (backRow 2 (backRow 0 F))

def prior (x : Room) : Room := ((x.1.1,packet x.1.2),x.2)

/-- The clock value is the axis just completed. -/
def travel (t : Fin 3 → JField → JField) : ℕ → Fin 3 → JField → JField
  | 0, _, F => F
  | n+1, a, F => travel t n (a+1) (t (a+1) F)

def route (n m : ℕ) (c : TiedGrid.Ctx) (F : JField) : JField :=
  travel tickSecond m c.2 (travel tickFirst n c.1 F)

def phaseOf (G F : JField) : Prop :=
  ∃ a b, unitPhase a b ∧ G = CornerScalar.field (a,b) F

end Seeker.Source242
