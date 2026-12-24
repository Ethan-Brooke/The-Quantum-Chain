/-
name: APFVoid_Two_families_compared_again_after_each_one_common_reading_is_put_into_both_are_told_by_their_signed_counts_and_no_more_as_in_every_common_surrounding
title: Two families compared again after each one common reading is put into both are told by their signed counts and no more, as in every common surrounding
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 tests, plain, symmetry, extra, minimal, precise, all, k1.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoFamiliesComparedWithAndWithoutOneMoreCommonReading
import Theorems.Thm_APFVoid_With_the_two_gates_of_096_drawn_as_readings_of_one_ring_an_opposite_pair_and_nothing_are_one_form_by_the_comparison_of_merged_families_and_the_raw_rows_are_not
import Theorems.Thm_APFVoid_After_shortening_two_families_agree_on_every_paid_continuation_of_each_first_comparison_and_each_later_permitted_one_exactly_when_the_oriented_counts_agree_at_each_output
import Definitions.Def_APFVoid_TheTwoGateOutputsOfAPhaseOn096AsAReadingOfOneRing
import Definitions.Def_APFVoid_TheHistoryOfTestedEndsAndAllTheComparisonsOnTheShortenedHistories

set_option autoImplicit false

noncomputable section

namespace Astra.Context054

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

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open KOne050 (table adds)

variable {n : ℕ} (T : Outs n → List (Hold n))

theorem tests (o : Outs n) : Tests (seat o) o := every_reading_has_a_test o

theorem plain (P : List (Outs n)) : bill T P = table 1 T P P := by
  rw [bill,KOne050.closed]
  have id0 : (doneTo ([] : List (Hold n))) = id := by funext o; rfl
  simp [id0,follows,whatFollows,Ask050.witness,paidAt,reference,endsAfter,holdsOf]

variable (hT : ∀ o, Tests (T o) o)

include hT

theorem symmetry (o : Outs n) (P : List (Outs n)) :
    table 1 T P [o] = table 1 T [o] P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have c : APFSib.PriceOfARecord.kept p o = APFSib.PriceOfARecord.kept o p := by
      ext i
      simp [APFSib.PriceOfARecord.kept, eq_comm]
    rw [show p::P=[p]++P from rfl,(adds 1 T).tests,(adds 1 T).preps,ih,
      (adds 1 T).member,(adds 1 T).member,KOne050.one 1 T hT,KOne050.one 1 T hT,c]

theorem extra (P : List (Outs n)) (o : Outs n) :
    bill T (o::P)=bill T [o]+bill T P+2*table 1 T [o] P := by
  rw [plain,plain,plain,show o::P=[o]++P from rfl,(adds 1 T).tests,
    (adds 1 T).preps,(adds 1 T).preps,symmetry T hT o P]
  ring

theorem minimal (P Q : List (Outs n)) :
    (bill T P=bill T Q ∧ ∀ o, bill T (o::P)=bill T (o::Q)) ↔ famNum P=famNum Q := by
  constructor
  · rintro ⟨h,g⟩
    apply (Scope050.singleton 1 T one_pos hT P Q).mp
    intro o
    have k := g o
    rw [extra T hT P o,extra T hT Q o,h] at k
    linarith
  · intro h
    have eq (A B : List (Outs n)) (e : famNum A=famNum B) : bill T A=bill T B :=
      congrFun (Draw054.form T _ _ |>.mp (families_of_one_number_are_one_form T hT A B e)) _
    refine ⟨eq P Q h,fun o => eq _ _ ?_⟩
    rw [show o::P=[o]++P from rfl,show o::Q=[o]++Q from rfl,famNum_append,famNum_append,h]

theorem precise (P Q : List (Outs n)) : stable T P Q ↔ famNum P=famNum Q := by
  constructor
  · rintro ⟨a,b⟩
    apply (minimal T hT P Q).mp
    exact ⟨congrFun ((Draw054.form T _ _).mp a) _,fun o =>
      congrFun ((Draw054.form T _ _).mp (b o)) _⟩
  · intro h
    refine ⟨families_of_one_number_are_one_form T hT _ _ h,
      fun o => families_of_one_number_are_one_form T hT _ _ ?_⟩
    rw [show o::P=[o]++P from rfl,show o::Q=[o]++Q from rfl,famNum_append,famNum_append,h]

theorem all (P Q : List (Outs n)) : stable T P Q ↔
    ∀ A B, OneForm T (A++P++B) (A++Q++B) := by
  refine ⟨fun h A B => ?_,fun h => ⟨by simpa using h [] [],fun o => by simpa using h [o] []⟩⟩
  apply families_of_one_number_are_one_form T hT
  rw [famNum_append,famNum_append,famNum_append,famNum_append,(precise T hT P Q).mp h]

theorem k1 (P Q : List (Outs n)) :
    stable T P Q ↔ Scope050.looks T P Q :=
  (precise T hT P Q).trans (Scope050.exactNumber T hT P Q).symm

end Astra.Context054
