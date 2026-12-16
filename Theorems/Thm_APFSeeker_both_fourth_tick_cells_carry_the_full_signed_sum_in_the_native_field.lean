/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_both_fourth_tick_cells_carry_the_full_signed_sum_in_the_native_field
title: Fourth tick mixtures on both rows from the single original site and from the remote site
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Fourth tick mixtures on both rows from the single original site and from the remote site. Scope is the specified field readings in the original supplied world and the priced native words.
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

theorem eastFour (J : Joint2) : fourth (seed J) site east = rowsOf localMix J := by
  ext <;> norm_num [fourth,fly,tickSecond,tickField,relay,seed,onlyAtJ,site,east,
    ahead,behind,V3.ext_iff,zeroJ,rowsOf,localMix]

theorem westFour (J : Joint2) :
    fourth (seed J) site west = rowsOf partner (rowsOf localMix J) := by
  ext <;> norm_num [fourth,fly,tickSecond,tickField,relay,seed,onlyAtJ,site,west,
    ahead,behind,V3.ext_iff,zeroJ,rowsOf,localMix,partner]
theorem noUpper (J : Joint2) :
    fourth (seed J) site (ahead 2 (behind 0 far)) = zeroJ ∧
    fourth (seed J) site (ahead 2 (ahead 0 far)) = zeroJ := by
  constructor <;> ext <;> norm_num [fourth,fly,tickSecond,tickField,relay,seed,onlyAtJ,site,
    far,ahead,behind,V3.ext_iff,zeroJ]

theorem recombine (F : JField) (w : F site west = rowsOf partner (F site east))
    (a : F site (ahead 2 (behind 0 far)) = zeroJ)
    (b : F site (ahead 2 (ahead 0 far)) = zeroJ) :
    onward F site far = rowsOf localMix (F site east) := by
  have e : behind 2 (ahead 0 far) = east := rfl
  have d : behind 2 (behind 0 far) = west := rfl
  ext <;> simp [onward,tickSecond,tickField,relay,a,b,e,d,w,rowsOf,partner,localMix,zeroJ] <;> ring

theorem square (J : Joint2) : rowsOf localMix (rowsOf localMix J) = rowsOf swapScale J := by
  ext <;> simp only [rowsOf,localMix,swapScale] <;> ring

theorem remote (J : Joint2) : six (seed J) site far = rowsOf swapScale J := by
  change onward (fourth (seed J)) site far = _
  rw [recombine _ (by rw [westFour,eastFour]) (noUpper J).1 (noUpper J).2,eastFour,square]
end

end Seeker.Relay211
