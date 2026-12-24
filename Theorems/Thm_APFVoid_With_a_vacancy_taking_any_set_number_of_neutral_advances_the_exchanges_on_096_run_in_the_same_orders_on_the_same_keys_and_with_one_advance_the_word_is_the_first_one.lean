/-
name: APFVoid_With_a_vacancy_taking_any_set_number_of_neutral_advances_the_exchanges_on_096_run_in_the_same_orders_on_the_same_keys_and_with_one_advance_the_word_is_the_first_one
title: With a vacancy taking any set number of neutral advances the exchanges on 096 run in the same orders on the same keys, and with one advance the word is the first one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 original, spent, move, follow, endpoint.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheExchangeWordOn096WithASetNumberOfNeutralAdvancesForAVacancy
import Theorems.Thm_APFVoid_On_096_a_visit_with_neutral_advances_for_a_vacancy_can_be_made_after_any_number_of_common_knocks_of_the_field_and_a_list_of_visits_is_delivered_with_no_key_added
import Definitions.Def_APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock

set_option autoImplicit false

noncomputable section

namespace Astra.Exchange053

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

open Flight053 (due post path aligned)

open Line096 (Try arm obs pair Pass permits)

open LineWire096 (tab check put finish)

open Complete096 (input)

theorem original (a b : Family) (us : List Try) : word 1 a b us=Once096.full a b us := by
  have eq (u : Try) : stepWord 1 u=ContactRun096.stepWord u := by
    have one : due 1 u.2=[u.2] := by cases u.2 <;> rfl
    rw [stepWord,one,path,path,ContactRun096.stepWord,Word.append_assoc]
    rfl
  have go : actions 1 us=MeetAll096.actions us := by
    induction us with
    | nil => rfl
    | cons u us ih => rw [actions,MeetAll096.actions,ih,eq]
  rw [word,go];rfl

theorem spent (k : ℕ) (a b : Family) (us : List Try) : charge (word k a b us)=keys := by
  have h : charge (actions k us) ⊆ keys := by
    induction us with
    | nil => exact LineWire096.endFee
    | cons u us ih =>
      rw [actions,stepWord,charge_append,charge_append,Flight053.fee,Finset.union_empty]
      exact Finset.union_subset (NativeGuard096.fee _ _) ih
  rw [word,charge_append,(Once096.once a b).2.1,Finset.union_eq_left.mpr h]

theorem move (k : ℕ) (s : Room) (l : List Slot) (h : s.1=(finalRoom l).1)
    (i : Line096.Edge) :
    let a := obs (pair (tab s) i)
    let u : Try := (i,arm a)
    ∃ t, Executes step (path (due k (arm a))) (put s u) t ∧
      tab t=Line096.swap (tab s) i ∧ t.1=(finalRoom (post k a++l)).1 := by
  intro a u
  have g := LineWire096.moves s u
  obtain ⟨t,e,f,r⟩ := Flight053.run ((Flight053.ordinary _ _).mpr (g.2.trans h)) (post k a)
  rw [Flight053.tagged] at e
  have x : data t=data (put s u) := by unfold data;rw [f]
  exact ⟨t,e,(congrArg LineWire096.unpack x).trans g.1,(Flight053.ordinary _ _).mp r⟩

theorem follow (k : ℕ) (us : List Try) (s z : Room) (l : List Slot) (h : s.1=(finalRoom l).1) :
    Executes step (actions k us) s z ↔
      ∃ e, Pass (tab s) us e ∧ z=finalRoom (expand k (e.reverse.map obs) ++ l) := by
  induction us generalizing s l with
  | nil =>
    rw [actions,LineWire096.endTest]
    have clean : (s.1,kept.2)=finalRoom l := Prod.ext h (ContactRun096.booked l).symm
    constructor
    · rintro ⟨ok,rfl⟩;exact ⟨[],.finish _ ok,clean⟩
    · rintro ⟨e,r,rfl⟩
      cases r with
      | finish _ ok => exact ⟨ok,clean.symm⟩
  | cons u us ih =>
    rcases u with ⟨i,b⟩
    obtain ⟨t,f,r,g⟩ := move k s l h i
    rw [actions,stepWord,Word.append_assoc,executes_append]
    constructor
    · rintro ⟨v,x,y⟩
      obtain ⟨a,rfl⟩ := (LineWire096.next _ _ _).mp x
      simp only [permits,Bool.and_eq_true,beq_iff_eq] at a
      obtain ⟨en,rfl⟩ := a
      obtain ⟨w,first,last⟩ := (executes_append step _ _ _ _).mp y
      rw [(Seeker.Pair083.reached83 _ first).symm.trans (Seeker.Pair083.reached83 _ f)] at last
      obtain ⟨e,p,endAt⟩ := (ih _ _ g).mp last
      rw [r] at p
      refine ⟨_,.next _ i en p,?_⟩
      simpa [expand] using endAt
    · rintro ⟨e,p,endAt⟩
      cases p with
      | next _ _ en p =>
        refine ⟨_,(LineWire096.next _ _ _).mpr ⟨by simp [permits,en],rfl⟩,
          (executes_append step _ _ _ _).mpr ⟨_,f,(ih _ _ g).mpr ?_⟩⟩
        rw [r]
        exact ⟨_,p,by simpa [expand] using endAt⟩

theorem endpoint (k : ℕ) (a b : Family) (ha : a.length≤2) (hb : b.length≤2)
    (us : List Try) (z : Room) :
    Executes step (word k a b us) source z ↔
      (∃ e, Pass (input a b) us e) ∧ z=finalRoom (expand k (grid 2 2 a b)) := by
  have o := Once096.once a b
  have f := follow k us _ z [] o.2.2.1
  rw [o.2.2.2] at f
  simp only [List.append_nil] at f
  have eq {e} (p : Pass (input a b) us e) :
      finalRoom (expand k (e.reverse.map obs))=finalRoom (expand k (grid 2 2 a b)) := by
    apply Complete096.permuted
    exact (Complete096.visits a b ha hb p).1.symm.flatMap_right _
  rw [word,executes_append]
  constructor
  · rintro ⟨v,h,g⟩
    rw [(Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ o.1)] at g
    obtain ⟨e,p,rfl⟩ := f.mp g
    exact ⟨⟨_,p⟩,eq p⟩
  · rintro ⟨⟨e,p⟩,rfl⟩
    exact ⟨_,o.1,f.mpr ⟨_,p,(eq p).symm⟩⟩

end Astra.Exchange053
