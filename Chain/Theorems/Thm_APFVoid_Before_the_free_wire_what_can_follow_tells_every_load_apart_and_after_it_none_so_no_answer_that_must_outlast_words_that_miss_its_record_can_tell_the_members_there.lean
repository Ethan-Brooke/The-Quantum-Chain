/-
name: APFVoid_Before_the_free_wire_what_can_follow_tells_every_load_apart_and_after_it_none_so_no_answer_that_must_outlast_words_that_miss_its_record_can_tell_the_members_there
title: Before the free wire what can follow tells every load apart and after it none, so no answer that must outlast words that miss its record can tell the members there
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 alike, fresh, noRecord, lost, before, launchPrice: at every budget, with the set of records free to go with the load.
note: It is said of this room, and not of a recorded task of B06. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_After_the_free_wire_the_load_leaves_the_same_paid_futures_as_after_the_usual_clearing_so_what_lasts_through_every_free_word_is_the_same_for_every_load
import Definitions.Def_APFVoid_TheLoadFollowedByTheFreeWireAndAReadingThatGoesByWhatCanFollow

set_option autoImplicit false

noncomputable section

namespace Astra.Durability096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Cells151 (residual)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom)

open Unsaved096 (state erase)

open Written096 (three)

/-- Lifting the spent budget is used only to establish equality of the
    execution predicates. The final claims compare the original budgets. -/
theorem alike (a b : Family) (C : NNReal) (u : WordFrom Fr gTwo) :
    InClass C gTwo (state a b) u ↔ InClass C gTwo (finalRoom []) u := by
  let bill := calibration gTwo (keys ∪ charge u.2)
  let D : NNReal := 3 + bill
  have bound : D ≤ cap D gTwo := le_add_of_nonneg_right zero_le
  have ok : 3 ≤ cap D gTwo := le_trans (le_add_of_nonneg_right zero_le) bound
  have fit : calibration gTwo (keys ∪ charge u.2) ≤ cap D gTwo :=
    le_trans (le_add_of_nonneg_left zero_le) bound
  have k := Unsaved096.invisible (Written096.drawn a b) D ok
  rw [(Once096.once a b).2.2.1,← ContactRun096.booked []] at k
  have e := congrFun k u
  have exec : (∃ z, Executes step u.2 (state a b) z) ↔
      ∃ z, Executes step u.2 (finalRoom []) z :=
    (and_iff_left fit).symm.trans ((Iff.of_eq e).trans (and_iff_left fit))
  exact and_congr exec Iff.rfl

theorem fresh (a b : Family) (C : NNReal) :
    InClass C gTwo (state a b) = InClass C gTwo (finalRoom []) :=
  funext fun u => propext (alike a b C u)

/-- This is just the instance one would need if the SAME recorded reading
    were maintained on each launch. Even its address set may depend on the load. -/
theorem noRecord {X : Type} (C : NNReal) (F : Room → X)
    (factors : ∀ s t, InClass C gTwo s = InClass C gTwo t → F s=F t)
    (r : Family → Family → Finset (Rec gTwo))
    (stays : ∀ a b w t, Executes step w (live a b) t →
      Disjoint (charge w) (r a b) → F t=F (live a b))
    (a b : Family) :
    F (live a b)=F (finalRoom []) := by
  have k := stays a b _ _ (Shield096.literal Shield096.clear (live a b)).1
    (by simp [Shield096.free])
  exact k.symm.trans (factors _ _ (fresh a b C))

/-- Any new decoder of the entire paid continuation class after the
    fixed free wire must give the same answer on all lists. -/
theorem lost {X : Type} (C : NNReal) (decode : (WordFrom Fr gTwo → Prop) → X)
    (a b d e : Family) :
    decode (InClass C gTwo (state a b)) = decode (InClass C gTwo (state d e)) := by
  rw [fresh,fresh]

theorem before (a b d e : Family) (C : NNReal) (ok : 3≤cap C gTwo) :
    residual C (live a b)=residual C (live d e) →
    Complete096.input a b=Complete096.input d e := by
  have k := Once096.once a b
  have l := Once096.once d e
  intro eq
  have dataEq : NativeGuard096.data (live a b)=NativeGuard096.data (live d e) :=
    funext ((Seeker.Cells151.sameGrid C _ _ (k.2.2.1.trans l.2.2.1.symm)
      (three.le.trans ok)).mp eq).2
  exact k.2.2.2.symm.trans ((congrArg LineWire096.unpack dataEq).trans l.2.2.2)

theorem launchPrice (a b : Family) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,erase a b⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (Unsaved096.executed a b).2.1 C).trans
    (and_iff_right ⟨_,(Unsaved096.executed a b).1⟩)

end Astra.Durability096
