/-
name: APFVoid_an_admission_rule_that_goes_by_the_number_of_kept_records_is_fixed_by_one_word_allowed_and_one_more_refused_and_the_original_history_shows_three
title: An admission rule that goes by the number of kept records is fixed by one word allowed and one more refused, and the original history shows three
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. originalLaws, unlimitedLaws, adjacent: for any rule that allows only what can run and goes by the count of kept records, one word allowed and one of the next count refused fix the rule for every word.
 2. physicalTrials, recover, originalInterval, realSlack: the original history keeps three and one more mark makes four. If the first is allowed and the second refused the bound is three, whatever number stands behind it from three up to
    four.
 3. originalControl: at a larger allowance the fourth is allowed and the task is served all the same.
 4. testCalibration, certifiedDecoder, decode097: four trials of one, two, three and four records, and a reader of their answers.
note: So the bound is read from trials and is not got from the task. Why the allowance is what it is, is not said. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AnAdmissionRuleThatGoesByTheNumberOfKeptRecordsAndFourTrialsThatReadItsBound
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories

set_option autoImplicit false

namespace Astra.CapacityReadback097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Chain097 (history97)

open Seeker.Five097 (packed97)

open Seeker.Derivation (flatFinish)

open Astra.SaturatedHistories (LocalWord probe record)

theorem originalLaws (G : NNReal) : Sound (InClass G gTwo) ∧ ByCount (InClass G gTwo) := by
  refine ⟨fun _ _ h => h.1, ?_⟩
  intro s t u v hu run le
  refine ⟨run,?_⟩
  exact le_trans (Nat.cast_le.mpr le : (count v : NNReal) ≤ count u) hu.2

theorem unlimitedLaws : Sound raw ∧ ByCount raw :=
  ⟨fun _ _ h => h, fun _ run _ => run⟩

/-- Two consecutive loads and one shared admission rule determine every word's
    admission. No budget variable or finiteness assumption occurs in this implication. -/
theorem adjacent {A : Profile} (sound : Sound A) (order : ByCount A)
    {s : Room} {u v : Offer} (pass : A s u) (runs : raw s v) (fail : ¬ A s v)
    (next : count v = count u + 1) (t : Room) (w : Offer) :
    A t w ↔ raw t w ∧ count w ≤ count u := by
  constructor
  · intro yes
    refine ⟨sound t w yes,?_⟩
    by_contra! higher
    exact fail (order yes runs (by omega))
  · rintro ⟨run,le⟩
    exact order pass run le

private theorem freshRuns (m : Memory) : runs freshStep (flatFinish m) := by
  refine ⟨site,?_⟩
  change TwoWays.cmul 0 (-4) (TwoWaysGrid.tiedAt site site site).1 ≠ _
  simp [TwoWaysGrid.tiedAt,TwoWaysGrid.onlyAtJ,TwoWays.singlet,TwoWays.cmul]

/-- Original full preparation/keeper and its one-record extension, with raw guards
    checked at the actual finish. The existing 097 certificate at the HIGHER setting
    supplies only execution and key identity here, never a refusal. -/
theorem physicalTrials (b : Bool) (m : Memory) (x y : D) :
    raw (start site b m) (offer (history97 x y)) ∧
    count (offer (history97 x y)) = 3 ∧
    raw (start site b m) (offer (extended x y)) ∧
    count (offer (extended x y)) = 4 := by
  have high : (1 : NNReal) ≤ 2 := by norm_num
  obtain ⟨_,_,run,_,_,keys,_⟩ := Seeker.Chain097.physical97 2 high
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 2 high) b m x y
  have extra : charge (Word.single freshStep) =
      {Sum.inl (TiedGrid.wayRec true (0,0) site true)} := by
    change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  have original : charge (history97 x y) =
      {Sum.inl (TiedGrid.pairRec (0,0) site false),Sum.inr 0,Sum.inr 1} := by
    rw [keys]
    change resource gTwo (pKeepTwo site).val = _
    rw [ServingMotion.original_records]
    decide
  refine ⟨⟨_,run⟩,?_,?_,?_⟩
  · change (charge (history97 x y)).card = 3
    rw [original]; decide
  · refine ⟨act freshStep (flatFinish (packed97 x y)),(executes_append step _ _ _ _).mpr ⟨_,run,?_⟩⟩
    exact ⟨_,⟨freshRuns (packed97 x y),rfl⟩,rfl⟩
  · change (charge ((history97 x y).append (Word.single freshStep))).card = 4
    rw [charge_append,original,extra]; decide

theorem recover {A : Profile} (sound : Sound A) (order : ByCount A)
    (b : Bool) (m : Memory) (x y : D) (obs : observations A b m x y) :
    IsGreatest (attained A (start site b m)) 3 ∧
    ∀ t w, A t w ↔ raw t w ∧ count w ≤ 3 := by
  obtain ⟨_,base,run,extra⟩ := physicalTrials b m x y
  have eq (t : Room) (w : Offer) := adjacent sound order obs.1 run obs.2
    (by omega : count (offer (extended x y)) = count (offer (history97 x y)) + 1) t w
  simp only [base] at eq
  refine ⟨⟨⟨_,obs.1,base⟩,?_⟩,eq⟩
  rintro n ⟨w,paid,rfl⟩
  exact ((eq _ w).mp paid).2

/-- The two physical observations characterize an interval of evaluated budgets.
    G is the unknown grid allowance; the two modulator units are in the total. -/
theorem originalInterval (G : NNReal) (b : Bool) (m : Memory) (x y : D) :
    observations (InClass G gTwo) b m x y ↔
      3 ≤ cap G gTwo ∧ cap G gTwo < 4 := by
  obtain ⟨run,base,raw4,extra⟩ := physicalTrials b m x y
  change (raw _ _ ∧ (count (offer (history97 x y)) : NNReal) ≤ _) ∧
    ¬ (raw _ _ ∧ (count (offer (extended x y)) : NNReal) ≤ _) ↔ _
  rw [and_iff_right run,and_iff_right raw4,base,extra]
  simp

private theorem total (G : NNReal) : cap G gTwo = G + 2 := by
  change G + ((1 + 1 : ℕ) : NNReal) = _
  norm_num

theorem realSlack (b : Bool) (m : Memory) (x y : D) :
    observations (InClass (3/2) gTwo) b m x y ∧
    ∀ t w, InClass (3/2) gTwo t w ↔ InClass 1 gTwo t w := by
  have observe (G : NNReal) (a : 1 ≤ G) (z : G < 2) :
      observations (InClass G gTwo) b m x y := by
    rw [originalInterval,total]
    refine ⟨?_,?_⟩
    · calc (3 : NNReal) = 1 + 2 := by norm_num
           _ ≤ G + 2 := by simpa only [add_comm (2 : NNReal) G,add_comm (2 : NNReal) 1]
                             using add_le_add_right a 2
    · calc G + 2 < 2 + 2 := by simpa only [add_comm (2 : NNReal) G] using add_lt_add_right z 2
           _ = 4 := by norm_num
  have one := observe 1 le_rfl (by norm_num)
  have other := observe (3/2) (by rw [le_div_iff₀ (by norm_num : (0:NNReal) < 2)]; norm_num)
    (by rw [div_lt_iff₀ (by norm_num : (0:NNReal) < 2)]; norm_num)
  refine ⟨other,fun t w => ?_⟩
  exact ((recover (originalLaws _).1 (originalLaws _).2 b m x y other).2 t w).trans
    (((recover (originalLaws _).1 (originalLaws _).2 b m x y one).2 t w).symm)

/-- Same original full task at both allowances; only the fourth-address decision differs. -/
theorem originalControl (b : Bool) (m : Memory) (x y : D) :
    observations (InClass 1 gTwo) b m x y ∧
    (∀ G : NNReal, 1 ≤ G → ∀ hr : Respects G,
      InClass G gTwo (start site b m) (offer (history97 x y)) ∧
      Seeker.Return.satisfies G hr (flatFinish (packed97 x y))) ∧
    InClass 2 gTwo (start site b m) (offer (extended x y)) := by
  refine ⟨(originalInterval _ b m x y).mpr (by rw [total]; norm_num),?_,?_⟩
  · intro G hc hr
    obtain ⟨_,_,_,ad,task,_,_⟩ := Seeker.Chain097.physical97 G hc hr b m x y
    exact ⟨ad,task⟩
  · obtain ⟨_,_,run,extra⟩ := physicalTrials b m x y
    refine ⟨run,?_⟩
    change (count (offer (extended x y)) : NNReal) ≤ cap 2 gTwo
    rw [extra,total]; norm_num

theorem testCalibration (b : Bool) (m : Memory) (x y : D) (i : Fin 4) :
    raw (start site b m) (tests x y i) ∧ count (tests x y i) = i.val + 1 := by
  have runFirst (s : Room) : ∃ z, Executes step (probe .first) s z :=
    ⟨_,_,⟨trivial,rfl⟩,rfl⟩
  have runSecond (s : Room) : ∃ z, Executes step (probe .second) s z :=
    ⟨_,_,⟨trivial,rfl⟩,rfl⟩
  obtain ⟨a,billA,e,billE⟩ := physicalTrials b m x y
  fin_cases i
  · refine ⟨runFirst _,?_⟩
    change (charge (probe .first)).card = 1
    rw [SaturatedHistories.probe_charge,Finset.card_singleton]
  · obtain ⟨z,hz⟩ := runFirst (start site b m)
    obtain ⟨t,ht⟩ := runSecond z
    refine ⟨⟨t,(executes_append step _ _ _ _).mpr ⟨_,hz,ht⟩⟩,?_⟩
    change (charge ((probe .first).append (probe .second))).card = 2
    rw [charge_append,SaturatedHistories.probe_charge,SaturatedHistories.probe_charge]
    decide
  · exact ⟨a,billA⟩
  · exact ⟨e,billE⟩

private theorem rowBorder (a : Fin 4 → Bool) : OrderedRow a → Border a := by
  have check : ∀ p q r s : Bool, OrderedRow ![p,q,r,s] → Border ![p,q,r,s] := by
    intro p q r s
    cases p <;> cases q <;> cases r <;> cases s <;> decide
  have tab : ![a 0,a 1,a 2,a 3] = a := by funext i; fin_cases i <;> rfl
  simpa only [tab] using check (a 0) (a 1) (a 2) (a 3)

/-- Any observed row at the original launch gives either the exact maximum and
    its whole-context decision rule, or an attained lower bound at the last trial. -/
theorem certifiedDecoder {A : Profile} (sound : Sound A) (order : ByCount A)
    (b : Bool) (m : Memory) (x y : D) (empty : A (start site b m) (nullWord gTwo))
    (a : Fin 4 → Bool) (read : ∀ i, a i = true ↔ A (start site b m) (tests x y i)) :
    match decode a with
    | none => 4 ∈ attained A (start site b m)
    | some n => IsGreatest (attained A (start site b m)) n ∧
        ∀ t w, A t w ↔ raw t w ∧ count w ≤ n := by
  have cal := testCalibration b m x y
  have border := rowBorder a (fun i j le yes => (read i).mpr
    (order ((read j).mp yes) (cal i).1 (by rw [(cal i).2,(cal j).2]; omega)))
  unfold Border at border
  cases result : decode a <;> rw [result] at border
  case none => exact ⟨_,(read 3).mp border,(cal 3).2⟩
  case some n =>
    obtain ⟨i,index,off,prev⟩ := border
    have low : ∃ u, A (start site b m) u ∧ count u = n := by
      rcases prev with zero | ⟨j,jval,on⟩
      · exact ⟨_,empty,zero.symm⟩
      · exact ⟨_,(read j).mp on,((cal j).2).trans jval⟩
    obtain ⟨u,yes,load⟩ := low
    have fail : ¬ A (start site b m) (tests x y i) := by
      intro h
      have on := (read i).mpr h
      simp [off] at on
    have next : count (tests x y i) = count u + 1 := by rw [(cal i).2,index,load]
    have eq := adjacent sound order yes (cal i).1 fail next
    rw [load] at eq
    refine ⟨⟨⟨_,yes,load⟩,?_⟩,eq⟩
    rintro k ⟨w,paid,rfl⟩
    exact ((eq _ w).mp paid).2

theorem decode097 {A : Profile} (sound : Sound A) (order : ByCount A)
    (b : Bool) (m : Memory) (x y : D) (obs : observations A b m x y)
    (answers : Fin 4 → Bool)
    (read : ∀ i, answers i = true ↔ A (start site b m) (tests x y i)) :
    decode answers = some 3 := by
  have eq := (recover sound order b m x y obs).2
  have answer (i : Fin 4) : answers i = true ↔ i.val + 1 ≤ 3 := by
    rw [read,eq, and_iff_right (testCalibration b m x y i).1,(testCalibration b m x y i).2]
  have row : answers = ![true,true,true,false] := by
    funext i; fin_cases i
    · exact (answer 0).mpr (by decide)
    · exact (answer 1).mpr (by decide)
    · exact (answer 2).mpr (by decide)
    · change answers 3 = false
      exact Bool.eq_false_iff.mpr (fun h => (by decide : ¬ (3 : Fin 4).val + 1 ≤ 3) ((answer 3).mp h))
  rw [row]; decide

end Astra.CapacityReadback097
