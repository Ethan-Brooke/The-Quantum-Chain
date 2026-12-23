/-
name: APFVoid_A_reference_flown_on_the_first_way_beside_the_signal_keeps_the_number_of_rows_and_lists_agree_in_every_paid_future_exactly_when_both_their_width_and_their_total_agree
title: A reference flown on the first way beside the signal keeps the number of rows, and lists agree in every paid future exactly when both their width and their total agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. carried, supplied, price: three units, as before.
 2. counts, tests, paidProbe, readout: twice the total is the signal less the reference.
 3. classified, add: at four units of capacity.
note: It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReferenceAndTheSignalOnTheTwoWays
import Theorems.Thm_APFVoid_If_the_three_settings_of_one_seat_can_be_told_apart_the_two_checks_have_opposite_senses_and_the_empty_wait_is_midway_so_equal_totals_at_one_width_have_all_futures_alike
import Definitions.Def_APFVoid_SettingsToldApartByPaidWords

set_option autoImplicit false

noncomputable section

namespace Astra.RailReference096

open APFPaper1.Continuation APFOne APFPaper6

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (source state W)

open TwoRouteCounts096 (trial room advance aCount bCount)

open FamilyFlight096 (Plan Row elapsed delay)

open RailPulse096 (row)

open RailLaw096 (direct)

open LocalFlights096 (duration)

open FamilyRule096 (total)

private theorem compose {u v : W} (hu : slides u) (hv : slides v) : slides (u.append v) := by
  intro s t h
  obtain ⟨a,left,right⟩ := (executes_append step _ _ _ _).mp h
  exact (executes_append step _ _ _ _).mpr ⟨_,hu s a left,hv a t right⟩

private theorem wire (a : APFMark.Inside.Wire APFMark.Inside.twoModulators.dims) :
    slides (HeldPortGate.applyWire a) := by
  rintro s t ⟨_,⟨_,rfl⟩,rfl⟩
  exact ⟨_,⟨trivial,rfl⟩,rfl⟩

private theorem commute : Function.Commute (advance true) move91 := by
  have atom (a b : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) (TwoWaysGrid.tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (TwoWaysGrid.tickFirst a) RouteRim096.secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  have both : Function.Commute RouteRim096.firstLap RouteRim096.secondLap :=
    (all 0).comp_left ((all 2).comp_left (all 1))
  intro s
  exact Prod.ext (Prod.ext rfl (both s.1.2)) rfl

private theorem flight (n : ℕ) : slides (EmissionMultiplicity.run n) := by
  intro s t h
  have old := (HeldPortFlight.flight n s).1
  rw [(Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ old),
      commute.iterate_right n s]
  exact (HeldPortFlight.flight n _).1

private theorem shiftRow (p : Row) : slides (row direct p) := by
  have load : slides (FamilyFlight096.loadRow p) := by
    apply compose (wire _)
    unfold UnitSeats096.setting
    split
    · rintro s t rfl; rfl
    · exact wire _
  have check (i : Fin 2) (j x : Bool) : slides (RailPulse096.ask i j x) := by
    rintro s t ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨yes,rfl⟩,rfl⟩
  have pulse (i : Fin 2) (j x : Bool) : slides (RailPulse096.pulse direct i j x) :=
    compose (compose (check _ _ _) (wire _)) (flight _)
  have bank (i : Fin 2) : slides (RailPulse096.bank direct p i) :=
    compose (pulse _ _ _) (pulse _ _ _)
  have clean : slides HeldRoute096.clean := by
    rintro s t ⟨_,⟨_,rfl⟩,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  exact compose (compose (compose load (bank 0)) (bank 1)) clean

theorem carried (p : Row) (n m : ℕ) :
    Executes step (row direct p) ((advance true)^[m] (state n))
      ((advance true)^[m] (state (n+delay duration p))) := by
  induction m with
  | zero =>
    have r := (RailPulse096.one direct p n).1
    rw [RailLaw096.timing] at r; exact r
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact shiftRow p _ _ ih

theorem supplied (ps : Plan) :
    Executes step (withReference ps) source (ending ps) ∧ charge (withReference ps)=keys := by
  induction ps with
  | nil =>
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,(EmissionMultiplicity.launch 2).1,
      (UnitTests096.fly 2 _).1⟩,by rw [withReference,charge_append,(EmissionMultiplicity.launch 2).2,
        (UnitTests096.fly 2 source).2,Finset.union_empty]⟩
  | cons p ps ih =>
    have a : reference (p::ps) = 4+reference ps := by simp [reference]; omega
    have b : signal (p::ps) = signal ps + delay duration p := by simp [signal,elapsed]; omega
    rw [withReference,charge_append,charge_append,ih.2,(UnitTests096.fly _ source).2,
        Finset.union_empty,Finset.union_eq_left.mpr (RailPulse096.one direct p 0).2]
    rw [ending,a,b,Function.iterate_add_apply]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,ih.1,carried _ _ _⟩,(UnitTests096.fly _ _).1⟩,rfl⟩

theorem price (ps : Plan) (C : NNReal) :
    InClass C gTwo source ⟨_,withReference ps⟩ ↔ 3≤cap C gTwo := by
  have size : (charge (withReference ps)).card = 3 := by
    rw [(supplied _).2,← (TwoRouteCounts096.supplied []).2]
    exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [size]
  exact ⟨And.right,fun h => ⟨⟨_,(supplied _).1⟩,h⟩⟩

theorem counts (l : Plan) : aCount (route l)=reference l ∧ bCount (route l)=signal l := by
  have yes (n : ℕ) : aCount (List.replicate n true)=n ∧ bCount (List.replicate n true)=0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,aCount,bCount,ih.1,ih.2]
  have no (n : ℕ) : aCount (List.replicate n false)=0 ∧ bCount (List.replicate n false)=n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,aCount,bCount,ih.1,ih.2]
  rw [route,(TwoRouteCounts096.appendCounts _ _).1,(TwoRouteCounts096.appendCounts _ _).2,
    (yes _).1,(yes _).2,(no _).1,(no _).2,Nat.add_zero,Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem matchEnd (l : Plan) : Executes step (trial (route l)) source (ending l) := by
  have go := (TwoRouteCounts096.supplied (route l)).1
  rw [(counts l).1,(counts l).2] at go
  have first (n : ℕ) : state n = room 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change move91 (state n) = _
      rw [ih]
      simp only [room,TwoRouteCounts096.field,Function.iterate_zero,id_eq,
        Function.iterate_succ_apply']
      rfl
  have both (m n : ℕ) : (advance true)^[m] (state n) = room m n := by
    induction m with
    | zero => exact first n
    | succ m ih => rw [Function.iterate_succ_apply',ih]; simp [advance,room,TwoRouteCounts096.field,Function.iterate_succ_apply']
  rw [ending,both]; exact go

theorem tests (l : Plan) (C : NNReal) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(withReference l).append w⟩ ↔
    InClass C gTwo source ⟨g,(trial (route l)).append w⟩ := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,(supplied _).2,(TwoRouteCounts096.supplied _).2]
  apply and_congr_left
  intro _
  have cut (v : W) (ok : Executes step v source (ending l)) :
      (∃ y,Executes step (v.append w) source y) ↔ ∃ y,Executes step w (ending l) y := by
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp h
      rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ ok)] at tail
      exact ⟨_,tail⟩
    · rintro ⟨y,h⟩; exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,ok,h⟩⟩
  rw [cut _ (supplied _).1,cut _ (matchEnd l)]

theorem paidProbe (l : Plan) (C : NNReal) (way : Bool) (p : APFPaper6.TurnRule3.V3) (s : Bool) :
    InClass C gTwo source ⟨gTwo,(withReference l).append (.single (TwoRouteCounts096.probe way p s))⟩ ↔
      runs (TwoRouteCounts096.probe way p s) (ending l) ∧ 4≤cap C gTwo := by
  rw [tests,TwoRouteCounts096.probePaid]
  have eq := (Seeker.Pair083.reached83 _ (TwoRouteCounts096.supplied (route l)).1).symm.trans
    (Seeker.Pair083.reached83 _ (matchEnd l))
  rw [eq]

theorem readout (l : Plan) :
    (signal l:ℤ)-reference l=2*total l := by
  have e := FamilyRule096.linear duration (by decide +kernel) l
  rw [show FamilyRule096.spacing duration=2 from rfl,show duration 1=2 from rfl] at e
  unfold signal reference; omega

theorem classified (C : NNReal) (ok : 4≤cap C gTwo) (l r : Plan) :
    same C l r ↔ l.length=r.length ∧ total l=total r := by
  have eq : same C l r ↔ TwoRouteCounts096.same C (route l) (route r) := by
    constructor
    · intro h g w; rw [← tests,← tests]; exact h w
    · intro h g w; rw [tests,tests]; exact h w
  rw [eq,TwoRouteCounts096.counted C ok,(counts l).1,(counts l).2,(counts r).1,(counts r).2]
  have a := readout l
  have b := readout r
  unfold reference at *
  omega

theorem add (l r : Plan) :
    (signal (l++r):ℤ)-reference (l++r)=(signal l-reference l:ℤ)+(signal r-reference r:ℤ) := by
  rw [readout,readout,readout]
  simp [total]; ring

end Astra.RailReference096
