/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_OneUnvisitedWayInTheAcceptedTwoMemberExperiment
title: Two control maps move only the count missing from every tested tally
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Two control maps move only the count missing from every tested tally. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

/-- k = 1 moves the entire count to north. k = 2 reverses the east count
and sends twice that count north. These are mathematical tests of the
extension to signed tallies. They have no claimed physical implementation. -/
def bend (k : ℤ) (t : W → ℤ) (w : W) : ℤ :=
  if w = (0,east) then t w - k * t (0,east) else
  if w = (0,north) then t w + k * t (0,east) else t w

end Seeker.Joint306
