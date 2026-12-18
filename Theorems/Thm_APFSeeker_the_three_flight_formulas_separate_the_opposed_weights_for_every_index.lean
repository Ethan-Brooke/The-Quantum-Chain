/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_three_flight_formulas_separate_the_opposed_weights_for_every_index
title: The weight comparison on the return coefficient formulas for all nonnegative indices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The weight comparison on the return coefficient formulas for all nonnegative indices. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedWeightsAtTheOriginalServiceEntry

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

/- Arithmetic on the column formulas of pass 263. The identification of the
coefficients with every flight is a separate calculation in the report. -/

theorem equalCase (a b : ℤ) : weight (-a) (-b) = weight a b := by
  unfold weight
  ring

theorem emptyCase (M : ℤ) (h : 0 < M) :
    weight 0 0 < weight (-(M^3)) (M^3) := by
  have u := mul_pos (pow_pos h 3) (pow_pos h 3)
  simp only [weight,neg_mul_neg,mul_zero,add_zero]
  exact add_pos u u

theorem difference (a b l : ℤ) :
    weight ((1-b)*a^3) ((-b-l)*a^3) - weight (-(a^3)) (l*a^3) =
    2*b*(b+l-1)*a^6 := by
  unfold weight
  ring

theorem heavier (d a : ℤ) (hd : 0 ≤ d) (ha : 0 < a) :
    let b := 4*(d+1)*(2*d^2+2*d+1)
    let l := 2*(d+1)*(2*d+1)
    weight (-(a^3)) (l*a^3) < weight ((1-b)*a^3) ((-b-l)*a^3) := by
  intro b l
  apply sub_pos.mp
  rw [difference]
  have hb : 0 < b := by unfold b; positivity
  have hl : 0 < l := by unfold l; positivity
  have hlb : 0 < b+l-1 := by omega
  exact mul_pos (mul_pos (mul_pos (by decide) hb) hlb) (pow_pos ha 6)

end Seeker.Balance268
