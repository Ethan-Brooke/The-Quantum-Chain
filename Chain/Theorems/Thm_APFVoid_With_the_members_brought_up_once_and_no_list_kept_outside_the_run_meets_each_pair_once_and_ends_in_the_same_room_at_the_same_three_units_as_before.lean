/-
name: APFVoid_With_the_members_brought_up_once_and_no_list_kept_outside_the_run_meets_each_pair_once_and_ends_in_the_same_room_at_the_same_three_units_as_before
title: With the members brought up once and no list kept outside, the run meets each pair once and ends in the same room at the same three units as before
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 once, sameSpend, replaces, price, sameUse, complete, terminal, measured: the load, the run, and what can follow.
note: The room itself holds the members until the end. A list kept elsewhere would be a further record. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneLoadingPassAndThenTheTrials
import Theorems.Thm_APFVoid_Whatever_order_the_meetings_take_the_finished_room_is_the_same_and_so_is_every_paid_continuation_as_for_the_run_of_Void_039_with_its_list_of_pairs
import Theorems.Thm_APFVoid_Each_member_can_be_brought_up_once_by_its_own_knocks_while_the_other_bank_keeps_the_places_before_it_and_after_the_fourth_the_whole_line_stands_in_the_room
import Definitions.Def_APFVoid_TwoFamiliesPutIntoTheLineAndWhatCanFollow
import Definitions.Def_APFVoid_BringingUpOnePlaceAndSavingThoseBeforeIt

set_option autoImplicit false

noncomputable section

namespace Astra.Once096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointFlight096 (Slot route)

open JointReading096 (Family grid finalRoom J)

open Line096 MeetAll096

open Complete096 (input)

open LineWire096 (tab)

theorem once (a b : Family) :
    Executes step (launch a b) source (live a b) ∧ charge (launch a b)=keys ∧
    (live a b).1=(finalRoom []).1 ∧ tab (live a b)=input a b := by
  have h := Feed096.loaded (finalRoom []) a[0]? a[1]? b[0]? b[1]?
  have k := JointFlight096.whole []
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k.1,h.1⟩,by
    rw [launch,charge_append,k.2,Finset.union_eq_left.mpr h.2.1],h.2.2⟩

theorem sameSpend (a b : Family) (p : List Try) : charge (full a b p)=keys := by
  rw [← MeetAll096.spent (input a b) p,full,word,charge_append,charge_append,
    (once _ _).2.1,(MeetAll096.start _).2]

theorem replaces (a b : Family) (p : List Try) (z : Room) :
    Executes step (full a b p) source z ↔ Executes step (word (input a b) p) source z := by
  have k := once a b
  have q := follow p (live a b) z [] k.2.2.1
  rw [k.2.2.2] at q
  simp only [stack,List.append_nil] at q
  rw [full,executes_append,run,← q]
  constructor
  · rintro ⟨_,h,g⟩
    rwa [(Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ k.1)] at g
  · exact fun h => ⟨_,k.1,h⟩

theorem price (a b : Family) (p : List Try) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,full a b p⟩ ↔ (∃ e, Pass (input a b) p e) ∧ 3≤cap C gTwo := by
  rw [← MeetAll096.price]
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [sameSpend,spent]
  exact and_congr_left fun _ => exists_congr fun z => replaces a b p z

theorem sameUse (a b : Family) (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :
    offer a b C v ↔ Complete096.admits a b C v := by
  apply exists_congr; intro p
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,sameSpend,spent]
  apply and_congr_left; intro _
  apply exists_congr; intro z
  rw [executes_append,executes_append]
  exact exists_congr fun y => and_congr (replaces a b p y) Iff.rfl

theorem complete (a b : Family) (ha : a.length≤2) (hb : b.length≤2) :
    (∃ p, Executes step (full a b p) source (finalRoom (grid 2 2 a b))) ∧
    ∀ p z, Executes step (full a b p) source z →
    p.length=4 ∧ z=finalRoom (grid 2 2 a b) ∧ charge (full a b p)=keys ∧
    ∃ e, Pass (input a b) p e ∧
      [(a[0]?,b[0]?),(a[0]?,b[1]?),(a[1]?,b[0]?),(a[1]?,b[1]?)].Perm e := by
  constructor
  · obtain ⟨p,e,h⟩ := canFinish (input a b)
    exact ⟨p,(replaces a b p _).mpr ((Complete096.endpoint a b ha hb p _).mpr ⟨⟨_,h⟩,rfl⟩)⟩
  · intro p z h
    obtain ⟨⟨e,k⟩,eq⟩ := (Complete096.endpoint a b ha hb p z).mp ((replaces _ _ _ _).mp h)
    have t := allFour a[0]? a[1]? b[0]? b[1]? k
    exact ⟨t.2,eq,sameSpend _ _ _,e,k,t.1⟩

theorem terminal (a b : Family) (ha : a.length≤2) (hb : b.length≤2)
    (C : NNReal) (way : Bool) (pos : APFPaper6.TurnRule3.V3) (s : Bool) :
    offer a b C (.single (TwoRouteCounts096.probe way pos s)) ↔
    runs (TwoRouteCounts096.probe way pos s) (finalRoom (grid 2 2 a b)) ∧ 4≤cap C gTwo := by
  rw [sameUse,Complete096.terminal a b ha hb]

theorem measured (a b : Family) (ha : a.length≤2) (hb : b.length≤2) (C : NNReal) :
    reading a b C=J C 2 2 a b := by
  rw [← Complete096.measured a b ha hb]
  unfold reading Complete096.read
  apply congrArg RailReading096.read
  funext way; ext n
  simp only [Set.mem_ofPred_eq,sameUse]

end Astra.Once096
