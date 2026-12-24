/-
name: APFVoid_With_no_advance_for_a_vacancy_one_fixed_trial_on_096_tells_an_opposite_pair_from_nothing_and_no_replies_to_the_permitted_questions_can_decide_that_trial
title: With no advance for a vacancy one fixed trial on 096 tells an opposite pair from nothing, and no replies to the permitted questions can decide that trial
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fixed, inhabitedValid, noneLeft, noDecoder.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ATrialThatCanBeMadeAndAllTheRepliesToThePermittedQuestions
import Theorems.Thm_APFVoid_Two_families_compared_again_after_each_one_common_reading_is_put_into_both_are_told_by_their_signed_counts_and_no_more_as_in_every_common_surrounding
import Theorems.Thm_APFVoid_At_four_epsilon_one_diagonal_probe_on_096_tells_the_farther_of_two_references_and_nothing_and_an_opposite_pair_pass_all_alike_just_when_a_vacancy_advances_once
import Definitions.Def_APFVoid_TwoFamiliesComparedWithAndWithoutOneMoreCommonReading
import Definitions.Def_APFVoid_AProbeOnTheDiagonalThatOneWordPaysForAndAnotherCannotMake

set_option autoImplicit false

noncomputable section

namespace Astra.Separator054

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

open Draw054 (draw gates)

open RouteRim096 (diagonal)

open Leak052 (test)

/-- One physical probe, chosen before either swap order. -/
theorem fixed :
    ∃ b, ∀ u v, fits [] [0] u → fits [0,2] [0] v → ∀ C,
      (live (word 0 [0,2] [0] v) b C ↔ 4≤cap C gTwo) ∧ ¬ live (word 0 [] [0] u) b C := by
  obtain ⟨s,e⟩ := Test053.existsOrder [] [0]
  obtain ⟨t,p⟩ := Test053.existsOrder [0,2] [0]
  obtain ⟨b,_,_,h⟩ := (Rim054.witness e p).1
  refine ⟨b,fun u v f g C => ?_⟩
  have E := fun {z} (m : fits [] [0] z) => ends (by decide : ([] : Family).length≤2)
    (by decide : ([0] : Family).length≤2) m 0
  have P := fun {z} (m : fits [0,2] [0] z) => ends (by decide : ([0,2] : Family).length≤2)
    (by decide : ([0] : Family).length≤2) m 0
  have l : live (word 0 [] [0] u) b C ↔ live (word 0 [] [0] s) b C :=
    SameStop096.same (E f) (E e) rfl C _
  have r : live (word 0 [0,2] [0] v) b C ↔ live (word 0 [0,2] [0] t) b C :=
    SameStop096.same (P g) (P p) rfl C _
  exact ⟨r.trans (h C).1,fun yes => (h C).2 (l.mp yes)⟩

theorem inhabitedValid : Nonempty Valid := ⟨⟨Context054.seat, Context054.tests⟩⟩

theorem noneLeft (p : Phase) : replies [p,p+2] = replies [] := by
  funext T A B
  apply (Draw054.form T.val _ _).mp
  apply (Context054.all T.val T.property (draw [p,p+2]) (draw [])).mp _ A B
  apply (Context054.precise T.val T.property _ _).mpr
  change famNum [gates p,gates (p+2)]=famNum []
  rw [Draw054.opposite]
  simp [famNum,the_reverse_reads_minus]

theorem noDecoder : ∃ b, ∀ u v, fits [] [0] u → fits [0,2] [0] v →
    ¬ ∃ D : Data → Prop,
      (D (replies []) ↔ live (word 0 [] [0] u) b 2) ∧
      (D (replies [0,2]) ↔ live (word 0 [0,2] [0] v) b 2) := by
  obtain ⟨b,f⟩ := fixed
  refine ⟨b,?_⟩
  rintro u v e p ⟨D,l,r⟩
  have h := f u v e p 2
  have same : replies [0,2]=replies [] := noneLeft 0
  rw [same] at r
  exact h.2 (l.mp (r.mpr (h.1.mpr four.ge)))

end Astra.Separator054
