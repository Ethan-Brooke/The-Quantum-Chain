/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_extremal_first_position_is_live_and_its_five_images_are_empty
title: On each raw flight one occupied extremal first position is moved to five empty positions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: On each raw flight one occupied extremal first position is moved to five empty positions. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheExtremalPairAndTheFiveWorldTurns

set_option autoImplicit false

namespace Seeker.Persistence270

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

open Seeker.Home263 (lane combine superpose addTick)
open Seeker.FieldLap130 (singleLap)

theorem basisA (i : Bool) : ∀ p ∈ corner i :: images i,
    lanes i (lane 1 0 0 0) p = ⟨0,0,0,0⟩ := by
  cases i <;> simp only [images,List.mem_cons,List.not_mem_nil,or_false] <;>
    intro p h <;> rcases h with h|h|h|h|h|h <;> subst p <;> decide +kernel

theorem basisB (i : Bool) : ∀ p ∈ corner i :: images i,
    lanes i (lane 0 0 1 0) p = shape p i ⟨-1,0,0,0⟩ := by
  cases i <;> simp only [images,List.mem_cons,List.not_mem_nil,or_false] <;>
    intro p h <;> rcases h with h|h|h|h|h|h <;> subst p <;> decide +kernel

theorem cornerLane (a b c d : ℤ) (i : Bool) (p : V3) (hp : p ∈ corner i :: images i) :
    lanes i (lane a b c d) p = shape p i ⟨-c,-d,0,0⟩ := by
  have lin : lanes i (lane a b c d) p = combine a b c d
      (lanes i (lane 1 0 0 0) p) (lanes i (lane 0 0 1 0) p) := by
    rw [superpose a b c d]
    cases i <;> simp only [lanes,singleLap,addTick,if_true,Bool.false_eq_true,if_false]
  rw [lin,basisA i p hp,basisB i p hp]
  unfold shape
  split <;> simp [combine,num,cmul]

end Seeker.Persistence270
