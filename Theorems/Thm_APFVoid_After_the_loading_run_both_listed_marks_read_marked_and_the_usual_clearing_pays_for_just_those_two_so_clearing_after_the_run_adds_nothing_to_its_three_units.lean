/-
name: APFVoid_After_the_loading_run_both_listed_marks_read_marked_and_the_usual_clearing_pays_for_just_those_two_so_clearing_after_the_run_adds_nothing_to_its_three_units
title: After the loading run both listed marks read marked and the usual clearing pays for just those two, so clearing after the run adds nothing to its three units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 last, drawn, initial, three, constantFee, cleanFee, bill, suffix: what a later word pays, by the original rule for wires.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList
import Theorems.Thm_APFVoid_A_run_that_makes_only_the_first_of_the_four_meetings_and_is_then_cleared_gives_a_sign_that_changes_at_every_common_turn_and_does_not_cancel_a_member_with_its_reverse
import Theorems.Thm_APFVoid_A_value_read_across_the_two_held_banks_goes_on_one_with_either_single_knock_after_any_run_of_them_and_four_runs_that_bring_it_back_are_still_told_apart_by_paid_questions
import Definitions.Def_APFVoid_ARunClearedAfterTheFirstMeeting
import Definitions.Def_APFVoid_RunsOfTheTwoSingleKnocksAndAValueReadAcrossBothBanks

set_option autoImplicit false

noncomputable section

namespace Astra.Written096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators runWire sideAt)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open HeldPortGate (applyWire acted)

open Once096 (live launch)

open JointReading096 (Family finalRoom)

open NativeGuard096 (data output reads)

theorem last (s : Room) (f : NativeGuard096.Data → NativeGuard096.Data) :
    markedHere (output (fun _ => true) f s) := by
  intro i
  exact reads (fun _ => true) s

theorem drawn (a b : Family) : markedHere (live a b) := by
  unfold live Feed096.ready Feed096.done
  exact last _ _

theorem initial : markedHere kept := by
  intro i
  fin_cases i <;> rfl

theorem three : calibration gTwo keys=3 := by
  rw [← Seeker.Coupling.cost.2.1]
  exact Seeker.Coupling.cost.2.2

theorem constantFee (w : Wire twoModulators.dims)
    (h : ∀ m, runWire twoModulators.dims w m=kept.2) :
    charge (applyWire w)=listed := by
  classical
  have g : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators w)=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    change i ∈ (Finset.univ.filter fun j : Fin 2 => twoModulators = twoModulators ∧
      ∃ hj : j.val < 2, (⟨j.val,hj⟩ : Fin 2) ∈ APFMark.Inside.canChangeSide twoModulators
        (runWire twoModulators.dims w))
    obtain ⟨m,hm⟩ := twoModulators.free (fun _ => false)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,i.isLt,m,?_⟩
    change sideAt _ _ i (runWire _ w m) ≠ sideAt _ _ i m
    rw [h,hm]
    change (value (kept.2.1 i) || _ ) ≠ false
    rw [initial i]
    simp
  change (APFMark.Words.keptFrag _ _ _ _).map (inrE gTwo) ∪ ∅ = listed
  rw [g,Finset.union_empty]
  rfl

theorem cleanFee : charge HeldRoute096.clean=listed := by
  suffices ∀ w : Wire twoModulators.dims, HeldRoute096.clean=applyWire w →
      charge HeldRoute096.clean=listed from by exact this _ rfl
  intro w eq
  rw [eq]
  apply constantFee
  intro m
  have go := HeldRoute096.cleanRun (kept.1,m)
  rw [eq] at go
  have later : Executes step (applyWire w) (kept.1,m) (acted w (kept.1,m)) :=
    ⟨_,⟨trivial,rfl⟩,rfl⟩
  exact congrArg Prod.snd ((Seeker.Pair083.reached83 _ later).symm.trans
    (Seeker.Pair083.reached83 _ go))

theorem bill (a b : Family) :
    calibration gTwo (charge HeldRoute096.clean)=2 ∧
    charge ((launch a b).append HeldRoute096.clean)=keys ∧
    calibration gTwo (charge ((launch a b).append HeldRoute096.clean))=3 := by
  have k := (LocalChoice096.bypass a b).2.2
  refine ⟨?_,k,by rw [k,three]⟩
  have l : listed.card=2 := by rw [listed,Finset.card_map,Finset.card_univ,Fintype.card_fin]; rfl
  rw [cleanFee,calibration,l]
  norm_num

theorem suffix {w : W} {s : Room} (h : Executes step w source s) (fee : charge w=keys)
    (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,w.append v⟩ ↔ Seeker.Cells151.residual C s ⟨g,v⟩ := by
  change ((∃ z, Executes step (w.append v) source z) ∧
    calibration gTwo (charge (w.append v)) ≤ _) ↔ _
  rw [charge_append,fee]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨z,r⟩
    obtain ⟨t,k,d⟩ := (executes_append step _ _ _ _).mp r
    rw [(Seeker.Pair083.reached83 _ k).symm.trans (Seeker.Pair083.reached83 _ h)] at d
    exact ⟨z,d⟩
  · rintro ⟨z,r⟩
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,h,r⟩⟩

end Astra.Written096
