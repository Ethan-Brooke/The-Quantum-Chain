/-
name: APFVoid_To_forget_how_often_a_cancelling_block_was_put_in_and_still_tell_the_signed_values_from_nought_to_a_number_takes_just_one_word_more_than_that_number_and_so_many_are_enough
title: To forget how often a cancelling block was put in and still tell the signed values from nought to a number takes just one word more than that number, and so many are enough
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 width, signed, lower, run, bill, reached, upper.
note: The number of times has to be told from outside. The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HistoriesOfEqualWidthWithACancellingBlockPutInAgainAndTheVacantFlightThatLinesThemUp
import Theorems.Thm_APFVoid_If_one_block_of_visits_put_in_again_any_number_of_times_is_to_change_no_answer_a_controller_has_at_most_as_many_full_answers_as_it_has_tags_given_to_it_from_outside
import Definitions.Def_APFVoid_AHistoryWithABlockPutInAgainAndATagFromOutsideThatPicksTheWord

set_option autoImplicit false

noncomputable section

namespace Astra.Price052

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Watch052 (Cut accepted every recover)

open Memory052 (pad)

open Flight047 (flight)

open SameStop096 (Ends)

open Later048 (later time)

variable {N : ℕ} {M : Type} [Fintype M] {x : Tape → W}

theorem width (s : Tape) (i j : Index N) :
    (inputs s i j).length = N+s.length*j.val := by
  rw [inputs,Memory052.length,base,(Balance046.shown N (i.val:ℤ) (by omega) (by omega)).1]

theorem signed (s : Tape) (h : val s=0) (i j : Index N) : val (inputs s i j)=(i.val:ℤ) := by
  have k (n : ℕ) : val (pad s (base i) n)=(i.val:ℤ) := by
    induction n with
    | zero => exact (Balance046.shown N (i.val:ℤ) (by omega) (by omega)).2
    | succ n ih => rw [pad,together,h,zero_add,ih]
  exact k _

/-- A menu of words, chosen even with foreknowledge of the entire input.
    Equal rows must persist across the different numbers of neutral blocks.
    Different rows must still be distinguishable. -/
theorem lower (X : Cut x) {s : Tape} (hs : 0<s.length)
    (tag : Index N → Index N → M) (actOn : M → W)
    (go : ∀ i j, accepted x (actOn (tag i j)))
    (correct : ∀ i j k l, point 2 ((x (inputs s i j)).append (actOn (tag i j))) =
      point 2 ((x (inputs s k l)).append (actOn (tag k l))) ↔ i=k) :
    N+1 ≤ Fintype.card M := by
  by_contra! small
  have pick (i : Index N) :
      ∃ j, writes (actOn (tag i j)) := by
    obtain ⟨j,l,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (tag i)
      (by rw [Fintype.card_fin];exact small)
    refine ⟨j,?_⟩
    by_contra k
    have a := (correct i j i l).mpr rfl
    rw [←e] at a
    have b := (recover X (go i j) k _ _ a).1
    rw [width,width] at b
    exact n (Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel b)))
  choose j hj using pick
  obtain ⟨i,k,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => tag i (j i))
    (by rw [Fintype.card_fin];exact small)
  change tag i (j i)=tag k (j k) at e
  apply n
  apply (correct i (j i) k (j k)).mp
  rw [←e]
  exact X.wipe _ _ _ (every X (go i (j i)) []).2.1 (hj i) 2

theorem run (s : Tape) (i j : Index N) : Ends (result s i j) ((target s i j).map cell) := by
  rw [result,waitFor,target,Flight047.passage]
  have a := Flight047.coordinates (inputs s i j)
  have b := Flight047.coordinates (later (gap s j) (inputs s i j))
  unfold Flight047.height at a b
  rw [(time _ _).1,(time _ _).2] at b
  omega

theorem bill (s : Tape) (i j : Index N) :
    charge (waitFor s j)=∅ ∧ charge (result s i j)=keys ∧
    Seeker.Persistence307.paid 1 Reopen096.hr source (result s i j)
      (finalRoom ((target s i j).map cell)) :=
  ⟨(Flight047.run 0 0 _ _).2,(run s i j).2,ReturnPass096.registered (run s i j)⟩

theorem reached (s : Tape) (h : val s=0) (i j : Index N) :
    (target s i j).length=N+s.length*N ∧ val (target s i j)=(i.val:ℤ) := by
  rw [target,(time _ _).1,(time _ _).2,width,signed _ h,gap,Nat.mul_sub]
  have a := Nat.mul_le_mul_left s.length (show j.val≤N by omega)
  omega

theorem upper (s : Tape) (h : val s=0) (i j k l : Index N) :
    (point 2 (result s i j)=point 2 (result s k l) ↔ i=k) ∧
    (i=k → ∀ C, point C (result s i j)=point C (result s k l)) := by
  have eq : finalRoom ((target s i j).map cell)=finalRoom ((target s k l).map cell) ↔ i=k := by
    rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
    change ((target s i j).length=(target s k l).length ∧
      val (target s i j)=val (target s k l)) ↔ _
    rw [(reached s h i j).1,(reached s h k l).1,(reached s h i j).2,(reached s h k l).2]
    simp [Fin.ext_iff]
  refine ⟨?_,fun e C => (Divide047.paid _ _ _).mpr (fun u =>
    SameStop096.same (run s i j) (run s k l) (eq.mpr e) C u)⟩
  rw [Divide047.paid,Spent096.terminal (run s i j) (run s k l) 2 (by rw [four];norm_num),eq,four]
  simp

end Astra.Price052
