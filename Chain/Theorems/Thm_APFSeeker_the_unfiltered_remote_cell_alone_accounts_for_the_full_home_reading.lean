/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_the_unfiltered_remote_cell_alone_accounts_for_the_full_home_reading
title: The complete remainder has zero net contribution at home after the second flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The complete remainder has zero net contribution at home after the second flight. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_fourth_tick_cells_carry_the_full_signed_sum_in_the_native_field
import Theorems.Thm_APFSeeker_an_isolated_remote_cell_gives_the_exact_return_matrix_on_both_rows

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

open Seeker.Profile210 (together plus2)

theorem splitField (F : JField) : together (isolate F) (rest F) = F := by
  funext p q
  by_cases h : p = site ∧ q = far
  · obtain ⟨rfl,rfl⟩ := h
    ext <;> simp [together,isolate,onlyAtJ,rest,nadd,zeroJ]
  ext <;> simp [together,isolate,onlyAtJ,rest,h,nadd,zeroJ]

theorem alone (J : Joint2) :
    six (isolate (six (seed J))) site site = joint (4,0) J := by
  rw [isolate,remote,back,undo]

theorem cancellation (J : Joint2) (h : gainPair false J = J) :
    six (rest (six (seed J))) site site = zeroJ := by
  have full : twelve (seed J) site site = joint (4,0) J := by
    have e := Before117.fullColumn 4 J site
    dsimp only at e
    rw [Reuse116.smallGains.2.2.1,h] at e
    exact e
  let F := six (seed J)
  have add : six (together (isolate F) (rest F)) site site =
      together (six (isolate F)) (six (rest F)) site site := by
    simp only [six,fly,plus2]
  rw [splitField] at add
  change twelve (seed J) site site = _ at add
  unfold together at add
  unfold F at add
  rw [full,alone] at add
  simp only [Prod.ext_iff,Num4.ext_iff,nadd] at add
  ext <;> simp only [zeroJ] <;> omega
end

end Seeker.Relay211
