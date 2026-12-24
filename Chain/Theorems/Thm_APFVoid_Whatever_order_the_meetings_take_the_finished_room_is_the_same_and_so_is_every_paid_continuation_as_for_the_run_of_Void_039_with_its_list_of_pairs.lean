/-
name: APFVoid_Whatever_order_the_meetings_take_the_finished_room_is_the_same_and_so_is_every_paid_continuation_as_for_the_run_of_Void_039_with_its_list_of_pairs
title: Whatever order the meetings take the finished room is the same, and so is every paid continuation, as for the run of Void 039 with its list of pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 permuted, seats, visits, endpoint, transfer, every, terminal, measured: the end does not tell the order.
note: Two places on each side. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoFamiliesPutIntoTheLineAndWhatCanFollow
import Theorems.Thm_APFVoid_A_finite_row_of_such_trials_with_a_stop_at_the_end_runs_exactly_when_it_is_a_full_set_of_legal_meetings_at_three_units_whatever_its_length
import Definitions.Def_APFVoid_ARowOfTrialsWithAStopTestAtTheEnd

set_option autoImplicit false

noncomputable section

namespace Astra.Complete096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open RailReference096 (ending reference signal)

open JointReading096 (finalRoom grid pad Family J)

open JointFlight096 (Slot route code)

open Line096

open MeetAll096 (word spent run)

theorem permuted {l r : List Slot} (p : l.Perm r) : finalRoom l=finalRoom r := by
  have k := p.map code
  have a : reference (l.map code)=reference (r.map code) := by rw [reference,reference,k.length_eq]
  have b : signal (l.map code)=signal (r.map code) := by
    unfold signal FamilyFlight096.elapsed
    rw [(k.map _).sum_eq]
  rw [finalRoom,finalRoom,ending,ending,a,b]

private theorem seats (a : Family) (h : a.length ≤ 2) :
    pad 2 a = [a[0]?,a[1]?] := by
  match a with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_::_ => simp at h

variable (a b : Family) (ha : a.length≤2) (hb : b.length≤2)

include ha hb

theorem visits {p e} (k : Pass (input a b) p e) :
    (grid 2 2 a b).Perm (e.reverse.map obs) ∧ p.length=4 := by
  have r := allFour a[0]? a[1]? b[0]? b[1]? k
  unfold grid
  rw [seats a ha,seats b hb]
  exact ⟨(r.1.trans (List.reverse_perm e).symm).map obs,r.2⟩

theorem endpoint (p : List Try) (z : Room) :
    Executes step (word (input a b) p) source z ↔
      (∃ e, Pass (input a b) p e) ∧ z=finalRoom (grid 2 2 a b) := by
  rw [run]
  constructor
  · rintro ⟨e,k,rfl⟩
    exact ⟨⟨e,k⟩,(permuted (visits a b ha hb k).1).symm⟩
  · rintro ⟨⟨e,k⟩,rfl⟩
    exact ⟨e,k,permuted (visits a b ha hb k).1⟩

theorem transfer (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) (p : List Try) :
    InClass C gTwo source ⟨g,(word (input a b) p).append v⟩ ↔
    (∃ e, Pass (input a b) p e) ∧
    InClass C gTwo source ⟨g,(route (grid 2 2 a b)).append v⟩ := by
  have actual := JointFlight096.whole (grid 2 2 a b)
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _ ∧ (_ ∧ ((charge _).card:NNReal) ≤ _)
  rw [charge_append,charge_append,spent,actual.2]
  constructor
  · rintro ⟨⟨z,h⟩,bill⟩
    obtain ⟨y,h₁,h₂⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨k,rfl⟩ := (endpoint a b ha hb p y).mp h₁
    exact ⟨k,⟨z,(executes_append step _ _ _ _).mpr ⟨_,actual.1,h₂⟩⟩,bill⟩
  · rintro ⟨k,⟨z,h⟩,bill⟩
    obtain ⟨y,h₁,h₂⟩ := (executes_append step _ _ _ _).mp h
    rw [(Seeker.Pair083.reached83 _ h₁).symm.trans (Seeker.Pair083.reached83 _ actual.1)] at h₂
    exact ⟨⟨z,(executes_append step _ _ _ _).mpr
      ⟨_,(endpoint a b ha hb p _).mpr ⟨k,rfl⟩,h₂⟩⟩,bill⟩

theorem every (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :
    admits a b C v ↔ InClass C gTwo source ⟨g,(route (grid 2 2 a b)).append v⟩ := by
  constructor
  · rintro ⟨p,h⟩; exact ((transfer a b ha hb C v p).mp h).2
  · intro h
    obtain ⟨p,e,k⟩ := canFinish (input a b)
    exact ⟨p,(transfer a b ha hb C v p).mpr ⟨⟨e,k⟩,h⟩⟩

theorem terminal (C : NNReal) (way : Bool) (pos : APFPaper6.TurnRule3.V3) (s : Bool) :
    admits a b C (.single (TwoRouteCounts096.probe way pos s)) ↔
    runs (TwoRouteCounts096.probe way pos s) (finalRoom (grid 2 2 a b)) ∧ 4≤cap C gTwo := by
  rw [every a b ha hb,JointReading096.paid]

theorem measured (C : NNReal) : read a b C=J C 2 2 a b := by
  unfold read J JointReading096.measured
  apply congrArg RailReading096.read
  funext way
  ext n
  simp only [Set.mem_ofPred_eq,JointReading096.observations,every a b ha hb]

end Astra.Complete096
