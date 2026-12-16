/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_an_isolated_remote_cell_gives_the_exact_return_matrix_on_both_rows
title: Return to the home site from the remote cell under the second six native ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Return to the home site from the remote cell under the second six native ticks. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIntermediateSitesTheRemoteReturnAndTheRepeatedOriginalWord

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem back (J : Joint2) : six (onlyAtJ site far J) site site = rowsOf returnScale J := by
  ext <;> norm_num [six,fly,tickSecond,tickField,relay,onlyAtJ,site,far,
    ahead,behind,V3.ext_iff,zeroJ,rowsOf,returnScale] <;> ring

theorem undo (J : Joint2) : rowsOf returnScale (rowsOf swapScale J) = joint (4,0) J := by
  ext <;> simp only [rowsOf,returnScale,swapScale,joint,num,cmul] <;> ring
end

end Seeker.Relay211
