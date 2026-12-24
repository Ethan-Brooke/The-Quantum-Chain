/-
name: APFVoid_One_comparison_of_nothing_with_a_turned_pair_at_four_epsilon_settles_that_a_vacancy_advances_once_and_then_families_of_one_signed_count_have_the_same_futures_on_096
title: One comparison of nothing with a turned pair at four epsilon settles that a vacancy advances once, and then families of one signed count have the same futures on 096
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 existsOrder, scoreSame, zeros, oneTest, criterion, sufficient.
note: That this comparison must agree is not derived. What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture
import Theorems.Thm_APFVoid_Whatever_a_vacancy_advances_two_families_exchanged_on_096_give_one_signed_count_in_every_order_and_the_same_answers_at_three_epsilon_and_at_four_the_edges_tell_it
import Definitions.Def_APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList

set_option autoImplicit false

noncomputable section

namespace Astra.Test053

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

open Width053 (ref sig blanks ends sameFour fixed)

open Exchange053 (word expand)

open Line096 (Pass Try)

open Complete096 (input)

open JointReading096 (score)

theorem existsOrder (a b : Family) : ∃ u, fits a b u := Line096.canFinish _

theorem scoreSame (k : ℕ) (a b : Family) (ha : a.length≤2) (hb : b.length≤2)
    (u : List Try) (h : fits a b u) :
    (sig (word k a b u):ℤ) - ref (word k a b u) = 2 * score a b := by
  have t := (fixed ha hb h k).2.2.2
  have e : measured 2 (grid 2 2 a b)=score a b := JointReading096.pairs 2 four.ge _ _ _ _
  rw [t,e];ring

theorem zeros : measured 2 (grid 2 2 [] [0])=0 ∧ measured 2 (grid 2 2 [0,2] [0])=0 := by
  rw [JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge]
  decide +kernel

theorem oneTest (k : ℕ) {u v : List Try} (e : fits [] [0] u) (p : fits [0,2] [0] v) :
    let w := word k [] [0] u
    let z := word k [0,2] [0] v
    ref w=2+16*k ∧ ref z=10+8*k ∧ sig w=ref w ∧ sig z=ref z ∧
    point 1 w=point 1 z ∧ (point 2 w=point 2 z ↔ k=1) := by
  intro w z
  have a := ends (by decide : ([] : Family).length≤2) (by decide : ([0] : Family).length≤2) e k
  have b := ends (by decide : ([0,2] : Family).length≤2) (by decide : ([0] : Family).length≤2) p k
  have c := Width053.count k (grid 2 2 [] [0])
  have d := Width053.count k (grid 2 2 [0,2] [0])
  rw [show blanks _=4 from (rfl : blanks (grid 2 2 [] [0])=4),
      show (grid 2 2 [] [0]).length=4 from rfl] at c
  rw [show blanks _=2 from (rfl : blanks (grid 2 2 [0,2] [0])=2),
      show (grid 2 2 [0,2] [0]).length=4 from rfl] at d
  obtain ⟨r,s⟩ := Width053.readout a
  obtain ⟨i,j⟩ := Width053.readout b
  rw [Width053.value,zeros.1] at s
  rw [Width053.value,zeros.2] at j
  dsimp only [w,z]
  refine ⟨by omega,by omega,by omega,by omega,Width053.sameThree a b,?_⟩
  rw [sameFour a b,Width053.value,Width053.value,zeros.1,zeros.2]
  omega

theorem criterion (k : ℕ) : faithful k ↔ k=1 := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := existsOrder [] [0]
    obtain ⟨v,p⟩ := existsOrder [0,2] [0]
    apply (oneTest k e p).2.2.2.2.2.mp
    exact h _ _ _ _ (by decide : ([] : Family).length≤2) (by decide : ([0] : Family).length≤2)
      (by decide : ([0,2] : Family).length≤2) (by decide : ([0] : Family).length≤2)
      u v e p (by decide +kernel) 2
  · rintro rfl a b c d ha hb hc hd u v e p t C
    apply (Divide047.paid _ _ _).mpr
    have eq (l : List Slot) : expand 1 l=l := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        change Flight053.post 1 i ++ expand 1 l=_
        rw [ih];cases i <;> rfl
    have g := ends ha hb e 1
    have r := ends hc hd p 1
    rw [eq] at g r
    have z := (JointReading096.raw 2 four.ge _ _ _ _ _ _ ha hb hc hd).mpr
      (by rw [JointReading096.pairs 2 four.ge,JointReading096.pairs 2 four.ge];exact t)
    intro ctx w
    exact SameStop096.same g r z C w

theorem sufficient (k : ℕ) {u v : List Try} (e : fits [] [0] u) (p : fits [0,2] [0] v) :
    faithful k ↔ point 2 (word k [] [0] u)=point 2 (word k [0,2] [0] v) :=
  (criterion k).trans (oneTest k e p).2.2.2.2.2.symm

end Astra.Test053
