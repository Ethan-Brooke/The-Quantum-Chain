/-
name: APFVoid_on_096_what_can_follow_a_history_of_two_routes_is_fixed_by_how_many_of_each_there_were_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
title: On 096, what can follow a history of two routes is fixed by how many of each there were, and a mixed pair is told from no pair at the whole three keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. supplied, prefixCost: any list of routes runs from the original source, and keeps the original three keys and no more.
 2. visible, past, counted: with room for four, every paid future agrees exactly when the two counts agree.
 3. appendCounts, additive, fixedLength: the counts add, and at one length the difference of the two is enough.
 4. homePaid, omitted: one of each and none of either have the same difference, and one question at the whole three keys is allowed after none and refused after the pair.
note: So the two settings add, and do not cancel. Calling them opposite does not give the installed sentence on a mark beside its reverse. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HistoriesOfTwoRoutesOn096TheirCountsAndTheQuestionsAskedOfThem
import Theorems.Thm_APFVoid_each_lap_of_either_of_the_two_ways_moves_the_outermost_place_it_reaches_by_one_along_the_diagonal_and_the_joint_there_is_not_blank
import Definitions.Def_APFVoid_TheOutermostPlacesTheTwoWaysReachOnTheGridAndALapOfEach

set_option autoImplicit false

noncomputable section

namespace Astra.TwoRouteCounts096

open APFPaper6 APFPaper6.TurnRule3 APFOne APFPaper1.Continuation

open TwoWaysGrid (JField zeroJ)

open Astra.RouteRim096

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Astra.EmissionMultiplicity (W kept source)

theorem legal (k : Bool) (s : Room) :
    Executes step (block k) s (advance k s) ∧ charge (block k) = ∅ := by
  cases k <;> exact ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

private theorem commuting : Function.Commute firstLap secondLap := by
  have atom (a b : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) (TwoWaysGrid.tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  exact (all 0).comp_left ((all 2).comp_left (all 1))

private theorem laterA (a b : ℕ) : advance true (room a b) = room (a+1) b := by
  simp [advance,room,field,Function.iterate_succ_apply']

private theorem laterB (a b : ℕ) : advance false (room a b) = room a (b+1) := by
  simp only [advance,room,field,Bool.false_eq_true,if_false,Function.iterate_succ_apply']
  rw [(commuting.iterate_left a) (secondLap^[b] kept.1.2)]

theorem supplied (l : List Bool) :
    Executes step (trial l) source (room (aCount l) (bCount l)) ∧ charge (trial l) = keys := by
  induction l with
  | nil => exact Astra.EmissionMultiplicity.launch 0
  | cons k l ih =>
    have h := legal k (room (aCount l) (bCount l))
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,?_⟩,?_⟩
    · cases k
      · simpa only [laterB,bCount,aCount] using h.1
      · simpa only [laterA,bCount,aCount] using h.1
    · rw [trial,charge_append,ih.2,h.2,Finset.union_empty]

theorem edge (a b : ℕ) : Rim (field a b) (diagonal a) (diagonal (-(b:ℤ))) := by
  have second (k : ℕ) : Rim (secondLap^[k] kept.1.2) (diagonal 0) (diagonal (-(k:ℤ))) := by
    induction k with
    | zero => exact start
    | succ k ih => simpa only [Nat.cast_zero,Function.iterate_succ_apply'] using secondBlock (a := 0) ih
  induction a with
  | zero => exact second b
  | succ a ih => simpa only [field,Function.iterate_succ_apply'] using firstBlock ih

theorem visible (way : Bool) (a b : ℕ) : ∃ s,
    runs (probe way (place way (count way a b)) s) (room a b) := by
  let p := diagonal (a:ℤ)
  let q := diagonal (-(b:ℤ))
  let j := field a b p q
  have non : j ≠ zeroJ := by intro h; exact (edge a b).live (congrArg contrast h)
  have first : TwoWays.firstOpen true j ∨ TwoWays.firstOpen false j := by
    by_contra! h
    apply non; exact Prod.ext (not_ne_iff.mp h.1) (not_ne_iff.mp h.2)
  have second : TwoWays.secondOpen true j ∨ TwoWays.secondOpen false j := by
    by_contra! h
    apply non
    simp [TwoWays.secondOpen,MarkWorld.SideOpen] at h
    apply Prod.ext <;> apply Num4.ext <;> tauto
  cases way
  · rcases second with h | h
    · exact ⟨true,p,h⟩
    · exact ⟨false,p,h⟩
  · rcases first with h | h
    · exact ⟨true,q,h⟩
    · exact ⟨false,q,h⟩

theorem past (way : Bool) (a b n : ℕ) (more : count way a b < n) (s : Bool) :
    ¬runs (probe way (place way n) s) (room a b) := by
  cases way with
  | true =>
    rintro ⟨v,h⟩
    change TwoWays.firstOpen s (field a b (diagonal n) v) at h
    have van := (edge a b).first (diagonal n) v (by
      change a < n at more; simp [level,diagonal]; omega)
    rw [van] at h; cases s <;> exact h rfl
  | false =>
    rintro ⟨v,h⟩
    change TwoWays.secondOpen s (field a b v (diagonal (-(n:ℤ)))) at h
    have van := (edge a b).second v (diagonal (-(n:ℤ))) (by
      change b < n at more; simp [level,diagonal]; omega)
    rw [van] at h; cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h

private theorem atCut {g : Ctx} (l : List Bool) (w : Word Fr gTwo g) :
    (∃ x, Executes step ((trial l).append w) source x) ↔
      ∃ x, Executes step w (room (aCount l) (bCount l)) x := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨v,pre,tail⟩ := (executes_append step _ _ _ _).mp h
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ (supplied l).1)
    exact ⟨x,eq ▸ tail⟩
  · rintro ⟨x,tail⟩
    exact ⟨x,(executes_append step _ _ _ _).mpr ⟨_,(supplied l).1,tail⟩⟩

theorem prefixCost (l : List Bool) : (charge (trial l)).card = 3 := by
  rw [(supplied l).2,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

theorem probeFee (l : List Bool) (w : Bool) (p : V3) (s : Bool) :
    (charge ((trial l).append (.single (probe w p s)))).card = 4 := by
  let addr := inlE gTwo (TiedGrid.wayRec w (0,0) p s)
  have fresh : addr ∉ keys := by
    change addr ∉ resource gTwo (pKeepTwo site).val; rw [ServingMotion.original_records]
    simp [addr,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  rw [charge_append,(supplied l).2]
  change (keys ∪ ({addr} ∪ ∅)).card = 4
  rw [Finset.union_empty,Finset.union_singleton,Finset.card_insert_of_notMem fresh]
  have three := prefixCost l; rw [(supplied l).2] at three; omega

theorem probePaid (C : NNReal) (l : List Bool) (w : Bool) (p : V3) (s : Bool) :
    InClass C gTwo source ⟨gTwo,(trial l).append (.single (probe w p s))⟩ ↔
    runs (probe w p s) (room (aCount l) (bCount l)) ∧ 4 ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [atCut,probeFee]
  refine and_congr_left (fun _ => ⟨?_,?_⟩)
  · rintro ⟨_,_,⟨live,_⟩,_⟩; exact live
  · intro h; exact ⟨_,_,⟨h,rfl⟩,rfl⟩

theorem counted (C : NNReal) (budget : 4 ≤ cap C gTwo) (l m : List Bool) :
    same C l m ↔ aCount l = aCount m ∧ bCount l = bCount m := by
  constructor
  · intro agree
    have bound (w : Bool) (x y : List Bool) (h : same C x y) :
        count w (aCount x) (bCount x) ≤ count w (aCount y) (bCount y) := by
      by_contra! more
      obtain ⟨s,live⟩ := visible w (aCount x) (bCount x)
      have test := h (.single (probe w (place w (count w (aCount x) (bCount x))) s))
      rw [probePaid,probePaid] at test
      exact (past _ _ _ _ more s) (test.mp ⟨live,budget⟩).1
    have reverse : same C m l := fun w => (agree w).symm
    exact ⟨le_antisymm (bound true l m agree) (bound true m l reverse),
      le_antisymm (bound false l m agree) (bound false m l reverse)⟩
  · rintro ⟨a,b⟩ g w
    change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ (_ ∧ ((charge _).card : NNReal) ≤ _)
    simp only [atCut,charge_append,(supplied l).2,(supplied m).2,a,b]

theorem appendCounts (l m : List Bool) :
    aCount (l++m) = aCount l+aCount m ∧ bCount (l++m) = bCount l+bCount m := by
  induction l with
  | nil => simp [aCount,bCount]
  | cons k l ih => cases k <;> simp [aCount,bCount,ih] <;> omega

theorem additive (l m : List Bool) : net (l++m) = net l+net m := by
  simp only [net,(appendCounts l m).1,(appendCounts l m).2,Nat.cast_add]; omega

private theorem arity (l : List Bool) : aCount l + bCount l = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => cases k <;> simp [aCount,bCount] <;> omega

theorem fixedLength (C : NNReal) (budget : 4 ≤ cap C gTwo) (l m : List Bool)
    (length : l.length = m.length) : same C l m ↔ net l = net m := by
  rw [counted C budget]; unfold net
  have a := arity l; have b := arity m; omega

theorem homeFee (l : List Bool) :
    (charge ((trial l).append (.single askHome))).card = 3 := by
  rw [charge_append,(supplied l).2,show keys = resource gTwo (pKeepTwo site).val from rfl,
    ServingMotion.original_records]
  decide +kernel

theorem homePaid (C : NNReal) (l : List Bool) :
    InClass C gTwo source ⟨gTwo,(trial l).append (.single askHome)⟩ ↔
    runs askHome (room (aCount l) (bCount l)) ∧ 3 ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [atCut,homeFee]
  refine and_congr_left (fun _ => ⟨?_,?_⟩)
  · rintro ⟨_,_,⟨h,_⟩,_⟩; exact h
  · intro h; exact ⟨_,_,⟨h,rfl⟩,rfl⟩

theorem omitted (C : NNReal) (budget : 3 ≤ cap C gTwo) :
    net [true,false] = net [] ∧
    InClass C gTwo source ⟨gTwo,(trial []).append (.single askHome)⟩ ∧
    ¬InClass C gTwo source ⟨gTwo,(trial [true,false]).append (.single askHome)⟩ := by
  rw [homePaid,homePaid]; simp only [budget,and_true]
  change (0:ℤ) = 0 ∧
    TwoWaysGrid.gainPair false (field 0 0 site site) ≠ zeroJ ∧
    ¬TwoWaysGrid.gainPair false (field 1 1 site site) ≠ zeroJ
  decide +kernel

end Astra.TwoRouteCounts096
