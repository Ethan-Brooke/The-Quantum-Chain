/-
name: APFVoid_makings_at_the_occupied_place_that_keep_both_opposed_outcomes_open_reuse_the_three_records_and_a_fourth_record_can_be_kept_with_the_whole_task_at_four_units
title: Makings at the occupied place that keep both opposed outcomes open reuse the three records, and a fourth record can be kept with the whole task at four units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. before, oneWay: the original end allows the two opposed outcomes, and a mark on one side leaves one of them.
 2. preserving, preservingRuns, localCeiling, localGreatest: a run of makings there leaves both open exactly when each is the pair's own making again, so no new record is kept, and three is the greatest count.
 3. fourthTask, fourthHistory, fourthFits, retained: a mark on one side is a fourth record; the occupant's whole task is still met, and it can be read back and served again, at four units.
note: So the bound of three is not forced by the task. It is forced by keeping both outcomes open there. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_MakingsAtTheOccupiedPlaceTheTwoOpposedOutcomesAndAFourthRecord
import Theorems.Thm_APFVoid_an_admission_rule_that_goes_by_the_number_of_kept_records_is_fixed_by_one_word_allowed_and_one_more_refused_and_the_original_history_shows_three
import Definitions.Def_APFVoid_AnAdmissionRuleThatGoesByTheNumberOfKeptRecordsAndFourTrialsThatReadItsBound

set_option autoImplicit false

namespace Astra.SaturationSource097

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation APFPaper6

open APFPaper6.TiedGrid (RecHere canBe allowsHere gainRec)

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Five097 (packed97)

open Seeker.Chain097 (history97)

open Seeker.Derivation (flatFinish)

open Seeker.Return (satisfies)

open Astra.CapacityReadback097 (Room)

open Astra.SaturatedHistories (LocalWord)

private theorem atFinish (m : Memory) :
    joint (flatFinish m) = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by rfl

theorem before (m : Memory) (x : Bool × Bool) :
    canBe (joint (flatFinish m)) x ↔ allowsHere (.inr false) x := by
  rw [atFinish]
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;>
    simp +decide [canBe,allowsHere,TwoWays.firstOpen,TwoWays.secondOpen,MarkWorld.SideOpen]

private theorem acted (z : Room) (r : RecHere) :
    joint (act (make r) z) = gainRec r (joint z) := by
  rcases r with ⟨w,s⟩ | u
  · cases w <;> simp [joint,make,act,TiedGrid.act,TiedGrid.made,TwoWaysGrid.madeF,
      TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,gainRec]
  · simp [joint,make,act,TiedGrid.act,TiedGrid.madePair,TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,gainRec]

theorem oneWay (m : Memory) (w s : Bool) :
    runs (make (.inl (w,s))) (flatFinish m) ∧
    ∀ x, canBe (joint (act (make (.inl (w,s))) (flatFinish m))) x ↔
      allowsHere (.inr false) x ∧ TiedGrid.readsWay w x = s := by
  constructor
  · cases w
    · refine ⟨site,?_⟩
      change TwoWays.secondOpen s (joint (flatFinish m))
      rw [atFinish]
      cases s <;> simp +decide [TwoWays.secondOpen,MarkWorld.SideOpen]
    · refine ⟨site,?_⟩
      change TwoWays.firstOpen s (joint (flatFinish m))
      rw [atFinish]
      cases s <;> simp +decide [TwoWays.firstOpen]
  · intro x
    rw [acted,TiedGrid.after_a_making_what_can_be_found_is_what_its_record_allows,before]
    cases w <;> rfl

private theorem wordField (L : List RecHere) (z t : Room) (run : Executes step (word L) z t) :
    joint t = L.foldr gainRec (joint z) := by
  induction L generalizing t with
  | nil => change z = t at run; subst t; rfl
  | cons r rs ih =>
    obtain ⟨q,h,v,⟨_,rfl⟩,rfl⟩ := (executes_append step _ _ _ _).mp run
    rw [List.foldr_cons,← ih q h,acted]

private theorem allowsBoth (r : RecHere) :
    allowsHere r (false,true) ∧ allowsHere r (true,false) ↔ r = .inr false := by
  rcases r with ⟨w,s⟩ | u
  · cases w <;> cases s <;> simp [allowsHere]
  · cases u <;> simp [allowsHere]

theorem preserving (m : Memory) (L : List RecHere) (z : Room)
    (run : Executes step (word L) (flatFinish m) z) :
    both z ↔ ∀ r ∈ L, r = .inr false := by
  have profile (x : Bool × Bool) : canBe (joint z) x ↔
      allowsHere (.inr false) x ∧ ∀ r ∈ L, allowsHere r x := by
    rw [wordField _ _ _ run,TiedGrid.after_makings_what_can_be_found_is_what_their_records_allow,before]
  constructor
  · rintro ⟨a,b⟩ r mem
    exact (allowsBoth r).mp ⟨((profile _).mp a).2 r mem,((profile _).mp b).2 r mem⟩
  · intro old
    constructor <;> apply (profile _).mpr <;>
      exact ⟨rfl,fun r h => old r h ▸ rfl⟩

/-- Repeating the old making really executes for every finite length. -/
theorem preservingRuns (m : Memory) (L : List RecHere) :
    (∃ z, Executes step (word L) (flatFinish m) z ∧ both z) ↔
      ∀ r ∈ L, r = .inr false := by
  constructor
  · rintro ⟨z,run,met⟩
    exact (preserving m L z run).mp met
  · intro old
    have reached : ∃ z, Executes step (word L) (flatFinish m) z ∧ joint z = joint (flatFinish m) := by
      induction L with
      | nil => exact ⟨_,rfl,rfl⟩
      | cons r rs ih =>
        obtain ⟨q,run,jq⟩ := ih (fun k hk => old k (List.mem_cons_of_mem _ hk))
        have eq := old r (List.mem_cons_self ..)
        subst r
        have gate : runs (make (.inr false)) q := by
          change TwoWaysGrid.gainPair false (joint q) ≠ TwoWaysGrid.zeroJ
          rw [jq,atFinish]
          decide
        refine ⟨act (make (.inr false)) q,
          (executes_append step _ _ _ _).mpr ⟨_,run,_,⟨gate,rfl⟩,rfl⟩,?_⟩
        rw [acted,jq,atFinish]
        rfl
    obtain ⟨z,run,_⟩ := reached
    exact ⟨z,run,(preserving _ _ _ run).mpr old⟩

private theorem original (b : Bool) (m : Memory) (x y : D) :
    Executes step (history97 x y) (start site b m) (flatFinish (packed97 x y)) ∧
    charge (history97 x y) = oldKeys := by
  have high : (1 : NNReal) ≤ 2 := by norm_num
  obtain ⟨_,_,run,_,_,bill,_⟩ := Seeker.Chain097.physical97 2 high
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 2 high) b m x y
  refine ⟨run,?_⟩
  rw [bill]
  change resource gTwo (pKeepTwo site).val = _
  rw [ServingMotion.original_records]
  decide

private theorem chargeOld (L : List RecHere) (h : ∀ r ∈ L, r = .inr false) :
    charge (word L) ⊆ oldKeys := by
  induction L with
  | nil => exact Finset.empty_subset _
  | cons r rs ih =>
    have eq := h r (List.mem_cons_self ..)
    subst r
    rw [word,charge_append,Finset.union_subset_iff]
    refine ⟨ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),?_⟩
    change {_} ∪ ∅ ⊆ oldKeys
    rw [Finset.union_empty]
    decide

/-- Complete history from the original launch. Any executable list of fixed-place,
    fixed-axis makings preserving the two opposed outcomes reuses the three keys. -/
theorem localCeiling (b : Bool) (m : Memory) (x y : D) (L : List RecHere)
    (z : Room) (run : Executes step (word L) (flatFinish (packed97 x y)) z) (duty : both z) :
    Executes step ((history97 x y).append (word L)) (start site b m) z ∧
    charge ((history97 x y).append (word L)) = oldKeys := by
  obtain ⟨pre,bill⟩ := original b m x y
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,pre,run⟩, by
    rw [charge_append,bill,Finset.union_eq_left.mpr (chargeOld L ((preserving _ _ _ run).mp duty))]⟩

theorem localGreatest (b : Bool) (m : Memory) (x y : D) :
    IsGreatest (preservingCounts b m x y) 3 := by
  let cut := flatFinish (packed97 x y)
  have keep : both cut :=
    ⟨(before (packed97 x y) (false,true)).mpr rfl,(before (packed97 x y) (true,false)).mpr rfl⟩
  have empty : Executes step (word []) (flatFinish (packed97 x y)) cut := rfl
  obtain ⟨run,keys⟩ := localCeiling b m x y [] cut empty keep
  have three : oldKeys.card = 3 := by decide
  refine ⟨⟨[],cut,empty,keep,run,keys ▸ three⟩,?_⟩
  rintro n ⟨L,z,ran,met,_,rfl⟩
  rw [(localCeiling b m x y L z ran met).2,three]

private theorem served (G : NNReal) (hr : Respects G) (z : Room)
    (pair : z.1.1 (TiedGrid.pairRec (0,0) site false) = true)
    (marks : ∀ i, (dMarksTwo i).val z = true) : satisfies G hr z := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d; exact pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    exact marks i

theorem originalProbe (x y : D) : extended x y true true = CapacityReadback097.extended x y := rfl

/-- The carried pair reads its old book entry. Both listed modulators are untouched.
    The original keeper can immediately run again and meet the full task. -/
theorem fourthTask (G : NNReal) (hr : Respects G) (m : Memory) (w s : Bool) :
    satisfies G hr (fourth w s m) ∧
    Executes step (pKeepTwo site).val.2 (fourth w s m) (ServingMotion.finish (fourth w s m)) ∧
    satisfies G hr (ServingMotion.finish (fourth w s m)) := by
  have lit : (fourth w s m).1.1 (TiedGrid.pairRec (0,0) site false) = true := by
    change Function.update (flatFinish m).1.1 (TiedGrid.wayRec w (0,0) site s) true
      (TiedGrid.pairRec (0,0) site false) = true
    have different : TiedGrid.pairRec (0,0) site false ≠ TiedGrid.wayRec w (0,0) site s := by
      intro h; cases h
    rw [Function.update_of_ne different]
    rfl
  exact ⟨served G hr _ lit (ServingMotion.finish_side _),
    (ServingMotion.executes_iff ..).mpr ⟨lit,rfl⟩,served G hr _ lit (ServingMotion.finish_side _)⟩

theorem fourthHistory (b : Bool) (m : Memory) (x y : D) (w s : Bool) :
    Executes step (extended x y w s) (start site b m) (fourth w s (packed97 x y)) ∧
    charge (extended x y w s) = insert (wayKey w s) oldKeys ∧
    (charge (extended x y w s)).card = 4 := by
  obtain ⟨pre,bill⟩ := original b m x y
  have single : charge (Word.single (make (.inl (w,s)))) = {wayKey w s} := by
    change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  have four : charge (extended x y w s) = insert (wayKey w s) oldKeys := by
    rw [extended,charge_append,bill,single,Finset.union_comm,Finset.singleton_union]
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,pre,_,⟨(oneWay _ _ _).1,rfl⟩,rfl⟩,four,?_⟩
  rw [four]
  cases w <;> cases s <;> decide

theorem fourthFits (G : NNReal) (b : Bool) (m : Memory) (x y : D) (w s : Bool) :
    InClass G gTwo (start site b m) ⟨gTwo,extended x y w s⟩ ↔ 4 ≤ cap G gTwo := by
  obtain ⟨run,_,bill⟩ := fourthHistory b m x y w s
  change ((∃ z, Executes step _ _ z) ∧ (((charge _).card : ℕ) : NNReal) ≤ _) ↔ _
  rw [and_iff_right (show ∃ z, Executes step _ _ z from ⟨_,run⟩),bill]
  norm_num

theorem retained (G : NNReal) (hr : Respects G) (b : Bool) (m : Memory) (x y : D) (w s : Bool) :
    let u := (extended x y w s).append (readAndKeep w s)
    let z := ServingMotion.finish (fourth w s (packed97 x y))
    Executes step u (start site b m) z ∧ satisfies G hr z ∧
    charge u = insert (wayKey w s) oldKeys ∧
    (InClass G gTwo (start site b m) ⟨gTwo,u⟩ ↔ 4 ≤ cap G gTwo) := by
  intro u z
  obtain ⟨pre,keys,four⟩ := fourthHistory b m x y w s
  obtain ⟨_,keep,met⟩ := fourthTask G hr (packed97 x y) w s
  let cut := fourth w s (packed97 x y)
  have lit : cut.1.1 (TiedGrid.wayRec w (0,0) site s) = true := by
    exact Function.update_self (TiedGrid.wayRec w (0,0) site s) true (flatFinish (packed97 x y)).1.1
  have run : Executes step u (start site b m) z :=
    (executes_append step _ _ _ _).mpr ⟨cut,pre,cut,⟨lit,rfl⟩,keep⟩
  have originalKeys : charge (pKeepTwo site).val.2 = oldKeys := by
    change resource gTwo (pKeepTwo site).val = _
    rw [ServingMotion.original_records]; decide
  have reuse : charge (readAndKeep w s) = insert (wayKey w s) oldKeys := by
    change keptFrag gTwo _ _ (.grid _ (.rd (0,0) w site s)) ∪ charge (pKeepTwo site).val.2 = _
    rw [originalKeys]
    change {wayKey w s} ∪ oldKeys = _
    rw [Finset.singleton_union]
  have cost : charge u = insert (wayKey w s) oldKeys := by
    dsimp only [u]; rw [charge_append,keys,reuse,Finset.union_self]
  refine ⟨run,met,cost,?_⟩
  change ((∃ t, Executes step u _ t) ∧ (((charge u).card : ℕ) : NNReal) ≤ _) ↔ _
  rw [and_iff_right (show ∃ t, Executes step u _ t from ⟨_,run⟩),cost,← keys,four]
  norm_num

end Astra.SaturationSource097
