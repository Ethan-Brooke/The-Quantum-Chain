/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_TheAlternatingConjugationOnTheTwoIncomingWays
title: Conjugate the joint and alternate the common sign on successive pairs of height levels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Conjugate the joint and alternate the common sign on successive pairs of height levels. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerEdgesAndTheThreeTickPreparationOfAProductClass

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

/-- The same sign is used on the two equal-side entries.
The opposite sign is used on the two unequal-side entries. -/
def bar (s : Bool) (j : Joint2) : Joint2 :=
  if s then (⟨-j.1.r,j.1.x,j.1.y,-j.1.z⟩,⟨j.2.r,-j.2.x,-j.2.y,j.2.z⟩)
  else (⟨j.1.r,-j.1.x,-j.1.y,j.1.z⟩,⟨-j.2.r,j.2.x,j.2.y,-j.2.z⟩)

def stripe (d : ℤ) (p q : V3) := decide ((height p + height q - d) % 4 < 2)

def conjugate (d : ℤ) (F : JField) : JField :=
  fun p q => bar (stripe d p q) (F p q)

def partner (d : ℤ) {g : Ctx} (x : St g) : St g :=
  ((x.1.1,conjugate d x.1.2),x.2)

end Seeker.Source242
