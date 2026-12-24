/-
name: APFVoid_No_one_word_on_096_gives_two_loads_of_opposite_sign_their_two_counts_while_of_the_responses_offered_at_each_common_knock_just_one_can_be_run
title: No one word on 096 gives two loads of opposite sign their two counts, while of the responses offered at each common knock just one can be run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 same, impossible, plain, unique.
note: What picks the response is not said. What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_One_comparison_of_nothing_with_a_turned_pair_at_four_epsilon_settles_that_a_vacancy_advances_once_and_then_families_of_one_signed_count_have_the_same_futures_on_096
import Theorems.Thm_APFVoid_The_two_banks_on_096_are_first_back_where_they_began_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_four_knocks_with_one_gate_read_give_nought_in_all
import Definitions.Def_APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture
import Definitions.Def_APFVoid_FourCommonKnocksWithTheirResponsesAndTheVisitsThatTheyMake

set_option autoImplicit false

noncomputable section

namespace Astra.Common053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open JointReading096 (score)

open Exchange053 (word expand)

open Test053 (fits)

open Width053 (ends)

open Pulse053 (walk phase Sensor sample)

open Flight053 (aligned field)

open Return053 (liveGate)

/-- A single fixed native suffix cannot implement a signal-dependent grid
    delivery from the once-loaded inputs, even if it uses grid writes. -/
theorem same {a b c d : Family} {w : W} {l r : List Slot}
    (x : Ends ((Once096.launch a b).append w) l)
    (y : Ends ((Once096.launch c d).append w) r) :
    l.length=r.length ∧ measured 2 l=measured 2 r := by
  have f (a b : Family) (z : Room) (h : Executes step ((Once096.launch a b).append w) source z) :
      Executes step w (Once096.live a b) z := by
    obtain ⟨s,g,k⟩ := (executes_append step _ _ _ _).mp h
    rwa [(Seeker.Pair083.reached83 _ g).symm.trans
      (Seeker.Pair083.reached83 _ (Once096.once a b).1)] at k
  have e := Seeker.WordGrid138.sameGrid w
    ((Once096.once a b).2.2.1.trans (Once096.once c d).2.2.1.symm)
    (f _ _ _ x.1) (f _ _ _ y.1)
  exact (JointReading096.erased 2 four.ge l r).mp (Prod.ext e
    ((ContactRun096.booked l).trans (ContactRun096.booked r).symm))

theorem impossible (w : W) (l r : List Slot)
    (x : Ends ((Once096.launch [0] [0]).append w) l)
    (y : Ends ((Once096.launch [2] [0]).append w) r) :
    ¬(measured 2 l=score [0] [0] ∧ measured 2 r=score [2] [0]) := by
  rintro ⟨i,j⟩
  have t := i.symm.trans ((same x y).2.trans j)
  exact (by decide +kernel : score [0] [0]≠score [2] [0]) t

/-- The plain joint knock actually turns the field, and four such knocks
    on their own leave the original empty reference exactly where it was. -/
theorem plain (p : Pair) :
    Width053.ref (OriginalBoth096.bypass p 4)=2 ∧ Width053.sig (OriginalBoth096.bypass p 4)=2 := by
  obtain ⟨r,t⟩ := Width053.readout (OriginalBoth096.fullPeriod p).1
  rw [JointReading096.decoded 2 four.ge,List.map_nil,List.sum_nil,r] at t
  exact ⟨r,by simp at t;omega⟩

/-- Actual phase sensing. This is the same test for every offered delay,
    with no data supplied beyond the current held pair. -/
theorem unique (p : Pair) (f : Sensor) (k n : ℕ) (b : Option Bool) :
    InClass 1 gTwo source ⟨gTwo,(walk p f k n).append (Pulse053.pulse f k b)⟩ ↔
      b=Line096.arm (sample f (phase p (n+1))) := by
  have d : phase p (n+1)=onBoth (phase p n) := Function.iterate_succ_apply' _ _ _
  constructor
  · rintro ⟨⟨z,e⟩,_⟩
    obtain ⟨_,s,g,h,_⟩ := Pulse053.run p f k n
    obtain ⟨t,x,y⟩ := (executes_append step _ _ _ _).mp e
    rw [(Seeker.Pair083.reached83 _ x).symm.trans (Seeker.Pair083.reached83 _ g)] at y
    rw [d]
    exact Pulse053.only h y
  · intro eq
    obtain ⟨c,s,e,_⟩ := Pulse053.run p f k (n+1)
    rw [eq]
    exact (Banks096.price c _).mpr ⟨⟨_,e⟩,three.ge⟩

end Astra.Common053
