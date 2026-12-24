/-
name: APFVoid_At_four_epsilon_one_diagonal_probe_on_096_tells_the_farther_of_two_references_and_nothing_and_an_opposite_pair_pass_all_alike_just_when_a_vacancy_advances_once
title: At four epsilon one diagonal probe on 096 tells the farther of two references, and nothing and an opposite pair pass all alike just when a vacancy advances once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 top, see, refOfAgree, witness, justReference, literal.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AProbeOnTheDiagonalThatOneWordPaysForAndAnotherCannotMake
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow
import Theorems.Thm_APFVoid_One_comparison_of_nothing_with_a_turned_pair_at_four_epsilon_settles_that_a_vacancy_advances_once_and_then_families_of_one_signed_count_have_the_same_futures_on_096
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well
import Theorems.Thm_APFVoid_A_word_on_the_three_paid_keys_back_to_the_context_makes_two_histories_of_unlike_length_alike_at_four_epsilon_exactly_when_it_writes_the_grid_and_then_all_are_alike
import Definitions.Def_APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm
import Definitions.Def_APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture
import Definitions.Def_APFVoid_AProbeWithItsAnswerTheEdgeOfTheReferenceAfterAWordAndAWordThatLeavesNoDifference

set_option autoImplicit false

noncomputable section

namespace Astra.Rim054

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

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open Leak052 (test price reveals)

open RouteRim096 (level diagonal)

theorem top {u : W} {l : List Slot} (h : Ends u l) : IsGreatest (portsOf u true) (ref u) := by
  have g := (LevelTrial096.edges h).1
  rw [ref,g.csSup_eq]
  exact g

theorem see {u v : W} {l r : List Slot} (h : Ends u l) (g : Ends v r)
    (lt : ref v < ref u) : atDiagonal u v (ref u) := by
  obtain ⟨b,yes⟩ := (top h).1
  let a := diagonal (ref u)
  have no : ¬InClass 2 gTwo source ⟨gTwo,test v a b⟩ := fun e =>
    lt.not_ge ((top g).2 (show ref u ∈ portsOf v true from ⟨b,e⟩))
  have fp := price _ h.2 a b
  have fq := price _ g.2 a b
  refine ⟨b,fp,fq,?_⟩
  intro C
  refine ⟨⟨fun k => ?_,fun k => ⟨yes.1,?_⟩⟩,fun k => no ⟨k.1,?_⟩⟩
  · have bound : ((charge (test u a b)).card:NNReal) ≤ cap C gTwo := k.2
    simpa only [fp,Nat.cast_ofNat] using bound
  · change ((charge (test u a b)).card:NNReal) ≤ cap C gTwo
    rw [fp];norm_cast
  · change ((charge (test v a b)).card:NNReal) ≤ cap 2 gTwo
    rw [fq,four];norm_num

theorem refOfAgree {u v : W} {l r : List Slot} (h : Ends u l) (g : Ends v r)
    (e : agree u v) : ref u=ref v := by
  have f : portsOf u true=portsOf v true := by
    ext n
    exact exists_congr (fun q => e (diagonal n) q)
  exact (top h).unique (f.symm ▸ top g : IsGreatest (portsOf u true) (ref v))

variable {u v : List Try} (e : fits [] [0] u) (p : fits [0,2] [0] v)

include e p

theorem witness :
    atDiagonal (word 0 [0,2] [0] v) (word 0 [] [0] u) 10 ∧
    ∀ k : ℕ, 1<k → atDiagonal (word k [] [0] u) (word k [0,2] [0] v) (2+16*k) := by
  have m := fun k => ends (by decide : ([] : Family).length≤2) (by decide : ([0] : Family).length≤2) e k
  have n := fun k => ends (by decide : ([0,2] : Family).length≤2) (by decide : ([0] : Family).length≤2) p k
  constructor
  · obtain ⟨a,b,_⟩ := Test053.oneTest 0 e p
    have z := see (n 0) (m 0) (by omega)
    rw [b] at z
    exact z
  · intro k hk
    obtain ⟨a,b,_⟩ := Test053.oneTest k e p
    have z := see (m k) (n k) (by omega)
    rw [a] at z
    exact z

theorem justReference (k : ℕ) :
    agree (word k [] [0] u) (word k [0,2] [0] v) ↔ k=1 := by
  constructor
  · intro h
    have a := ends (by decide : ([] : Family).length≤2) (by decide : ([0] : Family).length≤2) e k
    have b := ends (by decide : ([0,2] : Family).length≤2) (by decide : ([0] : Family).length≤2) p k
    have c := refOfAgree a b h
    obtain ⟨i,j,_⟩ := Test053.oneTest k e p
    omega
  · intro h a b
    have r := (Test053.oneTest k e p).2.2.2.2.2.mpr h
    exact (Divide047.paid _ _ _).mp r _

theorem literal :
    ref (Once096.full [] [0] u)=18 ∧ ref (Once096.full [0,2] [0] v)=18 ∧
    ∀ C, point C (Once096.full [] [0] u)=point C (Once096.full [0,2] [0] v) := by
  rw [←Exchange053.original,←Exchange053.original]
  have h := Test053.oneTest 1 e p
  refine ⟨h.1,h.2.1,?_⟩
  exact (Test053.criterion 1).mpr rfl _ _ _ _
    (by decide : ([] : Family).length≤2) (by decide : ([0] : Family).length≤2)
    (by decide : ([0,2] : Family).length≤2) (by decide : ([0] : Family).length≤2)
    u v e p (by decide +kernel)

end Astra.Rim054
