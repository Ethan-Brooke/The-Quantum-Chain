/-
name: APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree
title: On 096 any list of settings loaded one row after another on one flight is prepared for three units, and two lists have the same paid futures exactly when their laps agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. loaded, advance, exactRow, rowCharge, supplied, price: one offer of the nine runs for each row.
 2. future, coincide, substitute, classified: the last needs four units of capacity.
note: The delay of each setting is given, and any delays will do here. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight
import Theorems.Thm_APFVoid_One_fixed_word_makes_the_reading_at_that_port_and_brings_it_home_through_the_original_merge_at_five_units_in_all_with_the_same_records_for_all_nine_settings
import Theorems.Thm_APFVoid_The_edge_of_the_flight_gives_the_sum_against_a_fixed_four_the_preparation_costs_three_units_and_with_no_wait_for_empty_seats_opposite_pairs_match_them_only_if_none_waits
import Definitions.Def_APFVoid_AMakingAtThePortAndTheMergeAfterIt
import Definitions.Def_APFVoid_TheEdgeOfTheFlightAfterSomeLaps

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyFlight096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W source state kept)

open HeldPortGate (applyWire resetWire)

open LocalFlights096 (waiting guarded)

open UnitSeats096 (Seat setting)

theorem loaded (p : Row) (n : ℕ) :
    Executes step (loadRow p) (state n) (waiting p.1 p.2 n) := by
  have m := (EmissionMultiplicity.flightBook n).2
  have first : Executes step (applyWire resetWire) (state n) ((state n).1,HeldPortGate.initial.2) := by
    refine ⟨_,⟨trivial,rfl⟩,?_⟩
    change ((state n).1,APFMark.Inside.runWire _ resetWire (state n).2) = _
    rw [m]; rfl
  refine (executes_append step _ _ _ _).mpr ⟨_,first,?_⟩
  unfold setting
  split
  · rename_i h
    rw [waiting,h.1,h.2,UnitSeats096.blank]; rfl
  · exact ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem advance (p : Row) (n d : ℕ) :
    move91^[d] (waiting p.1 p.2 n) = waiting p.1 p.2 (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem chosenArm (f : Clock) (p : Row) (n : ℕ) (i : Fin 2) (k : Seat) (s : Room) :
    Executes step (arm f i k) (waiting p.1 p.2 n) s ↔
    k=(if i=0 then p.1 else p.2) ∧ s=waiting p.1 p.2 (n+f k) := by
  have fly := (HeldPortFlight.flight (f k) (waiting p.1 p.2 n)).1
  rw [advance] at fly
  rw [arm,executes_append]
  constructor
  · rintro ⟨_,pre,tail⟩
    obtain ⟨ok,rfl⟩ := (LocalFlights096.check _ _ _ _ _ _).mp pre
    exact ⟨ok,(Seeker.Pair083.reached83 _ tail).symm.trans (Seeker.Pair083.reached83 _ fly)⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,(LocalFlights096.check _ _ _ _ _ _).mpr ⟨ok,rfl⟩,fly⟩

theorem exactRow (f : Clock) (p q : Row) (n : ℕ) (s : Room) :
    Executes step (offer f p q) (state n) s ↔ q=p ∧ s=state (n+delay f p) := by
  have reset (d : ℕ) : Executes step HeldRoute096.clean (waiting p.1 p.2 d) (state d) := by
    have h := HeldRoute096.cleanRun (waiting p.1 p.2 d)
    change Executes step _ _ ((state d).1,kept.2) at h
    rwa [← (EmissionMultiplicity.flightBook d).2] at h
  rw [delay,← Nat.add_assoc]
  constructor
  · intro go
    obtain ⟨_,pr,cl⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨_,pl,right⟩ := (executes_append step _ _ _ _).mp pr
    obtain ⟨_,st,left⟩ := (executes_append step _ _ _ _).mp pl
    rw [(Seeker.Pair083.reached83 _ st).symm.trans (Seeker.Pair083.reached83 _ (loaded p n))] at left
    obtain ⟨a,rfl⟩ := (chosenArm _ p _ _ _ _).mp left
    obtain ⟨b,rfl⟩ := (chosenArm _ p _ _ _ _).mp right
    have eq : q=p := Prod.ext a b
    subst q
    exact ⟨rfl,(Seeker.Pair083.reached83 _ cl).symm.trans (Seeker.Pair083.reached83 _ (reset _))⟩
  · rintro ⟨eq,rfl⟩
    subst q
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,loaded _ _,(chosenArm _ p _ _ _ _).mpr ⟨rfl,rfl⟩⟩,
       (chosenArm _ p _ _ _ _).mpr ⟨rfl,rfl⟩⟩,reset _⟩

theorem rowCharge (f : Clock) (p q : Row) : charge (offer f p q) ⊆ keys := by
  have old := LocalFlights096.chargePair p.1 p.2 q.1 q.2
  simp only [LocalFlights096.pair,LocalFlights096.launchWord,UnitSeats096.before,HeldPortGate.base,
    LocalFlights096.arm,charge_append,(HeldPortFlight.flight _ kept).2,Finset.union_empty] at old
  simp only [offer,loadRow,arm,charge_append,(HeldPortFlight.flight _ kept).2,Finset.union_empty]
  intro k hk
  rw [←old]
  simp only [Finset.mem_union] at hk ⊢
  tauto

theorem supplied (f : Clock) (l : Plan) :
    Executes step (word f l) source (state (2+elapsed f l)) ∧ charge (word f l)=keys := by
  induction l with
  | nil => exact EmissionMultiplicity.launch 2
  | cons p ps ih =>
    have h : 2+elapsed f (p::ps)=2+elapsed f ps+delay f p := by
      simp [elapsed]; omega
    rw [h,word,charge_append,ih.2,Finset.union_eq_left.mpr (rowCharge f p p)]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,(exactRow _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩,rfl⟩

theorem price (f : Clock) (l : Plan) (C : NNReal) :
    InClass C gTwo source ⟨_,word f l⟩ ↔ 3 ≤ cap C gTwo := by
  have size : (charge (word f l)).card=3 := by
    rw [(supplied _ _).2,← (TwoRouteCounts096.supplied []).2]; exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [size]
  exact ⟨And.right,fun h => ⟨⟨_,(supplied _ _).1⟩,h⟩⟩

theorem future (C : NNReal) (f : Clock) (l : Plan) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(word f l).append w⟩ ↔
    (∃ y, Executes step w (state (2+elapsed f l)) y) ∧ ((keys ∪ charge w).card:NNReal) ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [charge_append,(supplied _ _).2]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,go⟩
    obtain ⟨_,pr,tail⟩ := (executes_append step _ _ _ _).mp go
    rw [(Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ (supplied f l).1)] at tail
    exact ⟨_,tail⟩
  · rintro ⟨y,go⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(supplied _ _).1,go⟩⟩

theorem coincide (C : NNReal) (f : Clock) (l r : Plan) (h : elapsed f l=elapsed f r) :
    agrees C f l r := by
  intro g w
  rw [future,future,h]

private theorem replica (n : ℕ) : Executes step (TwoRouteCounts096.trial (List.replicate n false)) source (state n) := by
  induction n with
  | zero => exact (EmissionMultiplicity.launch 0).1
  | succ n ih =>
    rw [List.replicate_succ,TwoRouteCounts096.trial]
    exact (executes_append step _ _ _ _).mpr ⟨_,ih,(TwoRouteCounts096.legal false _).1⟩

theorem substitute (f : Clock) (l : Plan) (C : NNReal) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(word f l).append w⟩ ↔
    InClass C gTwo source ⟨g,(TwoRouteCounts096.trial (route f l)).append w⟩ := by
  rw [future]
  change _ ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,(TwoRouteCounts096.supplied _).2]
  apply and_congr_left
  intro _
  have go := replica (2+elapsed f l)
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,h⟩⟩
  · rintro ⟨y,h⟩
    obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp h
    rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ go)] at tail
    exact ⟨_,tail⟩

theorem classified (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock) (l r : Plan) :
    agrees C f l r ↔ elapsed f l=elapsed f r := by
  refine ⟨?_,coincide C f l r⟩
  intro h
  have eq : TwoRouteCounts096.same C (route f l) (route f r) := by
    intro g w
    rw [← substitute,← substitute]; exact h w
  have count (n : ℕ) : TwoRouteCounts096.bCount (List.replicate n false) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,TwoRouteCounts096.bCount,ih]
  have e := ((TwoRouteCounts096.counted C ok _ _).mp eq).2
  rw [route,route,count,count] at e
  omega

end Astra.FamilyFlight096
