/-
name: APFVoid_After_the_free_wire_the_load_leaves_the_same_paid_futures_as_after_the_usual_clearing_so_what_lasts_through_every_free_word_is_the_same_for_every_load
title: After the free wire the load leaves the same paid futures as after the usual clearing, so what lasts through every free word is the same for every load
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 invisible, executed, afterErase, either, constant: at three units or more.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLoadFollowedByTheFreeWireAndAReadingThatGoesByWhatCanFollow
import Theorems.Thm_APFVoid_After_the_loading_run_both_listed_marks_read_marked_and_the_usual_clearing_pays_for_just_those_two_so_clearing_after_the_run_adds_nothing_to_its_three_units
import Theorems.Thm_APFVoid_One_fixed_wire_copies_both_listed_marks_as_they_are_and_may_still_set_every_inner_mark_and_since_neither_side_can_ever_change_under_it_nothing_is_paid
import Definitions.Def_APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList
import Definitions.Def_APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes

set_option autoImplicit false

noncomputable section

namespace Astra.Unsaved096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom)

open Written096 (markedHere three drawn initial)

open Shield096 (run out clear)

theorem invisible {s : Room} (h : markedHere s) (C : NNReal) (ok : 3≤cap C gTwo) :
    Seeker.Cells151.residual C (out clear s) =
      Seeker.Cells151.residual C (s.1,kept.2) := by
  have k := Shield096.literal clear s
  apply (Seeker.Cells151.sameGrid C (out clear s) (s.1,kept.2) k.2.1 (three.le.trans ok)).mpr
  refine ⟨fun i => ?_,congrFun (Shield096.reset _ h)⟩
  rw [k.2.2]
  exact (h i).trans (initial i).symm

theorem executed (a b : Family) :
    Executes step (erase a b) source (state a b) ∧ charge (erase a b)=keys ∧
    (state a b).2.1=(live a b).2.1 ∧ charge (run clear)=∅ := by
  have k := Once096.once a b
  have h := Shield096.literal clear (live a b)
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k.1,h.1⟩,
    by rw [erase,charge_append,k.2.1,Shield096.free,Finset.union_empty],h.2.2,Shield096.free _⟩

theorem afterErase (a b : Family) (C : NNReal) (ok : 3≤cap C gTwo) {g : Ctx}
    (v : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(erase a b).append v⟩ ↔
    Seeker.Cells151.residual C (finalRoom []) ⟨g,v⟩ := by
  have h := executed a b
  have k := invisible (drawn a b) C ok
  rw [(Once096.once a b).2.2.1,← ContactRun096.booked []] at k
  rw [Written096.suffix h.1 h.2.1,state,k]

theorem either (a b : Family) (C : NNReal) (ok : 3≤cap C gTwo) {g : Ctx}
    (v : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(erase a b).append v⟩ ↔
    InClass C gTwo source ⟨g,(rem a b).append v⟩ := by
  have h := (LocalChoice096.bypass a b).2
  rw [afterErase a b C ok,rem,Written096.suffix h.1 h.2]

/-- Only one fixed zero-address continuation is needed for the exclusion. -/
theorem constant {X : Type} {F : Room → X} {C : NNReal} (ok : 3≤cap C gTwo)
    (v : Visible C F)
    (durable : ∀ a b w t, Executes step w (live a b) t → charge w=∅ → F t=F (live a b))
    (a b : Family) : F (live a b)=F (finalRoom []) := by
  have k := invisible (drawn a b) C ok
  rw [(Once096.once a b).2.2.1,← ContactRun096.booked []] at k
  exact (durable a b (run clear) _ (Shield096.literal _ _).1 (Shield096.free _)).symm.trans
    (v _ _ k)

end Astra.Unsaved096
