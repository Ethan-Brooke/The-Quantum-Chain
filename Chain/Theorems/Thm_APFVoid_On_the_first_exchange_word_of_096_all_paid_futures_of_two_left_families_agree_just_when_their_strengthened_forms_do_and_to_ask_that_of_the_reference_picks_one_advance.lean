/-
name: APFVoid_On_the_first_exchange_word_of_096_all_paid_futures_of_two_left_families_agree_just_when_their_strengthened_forms_do_and_to_ask_that_of_the_reference_picks_one_advance
title: On the first exchange word of 096 all paid futures of two left families agree just when their strengthened forms do, and to ask that of the reference picks one advance
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 transfer, cancelled, calibrated, insufficient.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoLeftFamiliesAcceptedAlikeByEveryPartnerAndAnAdvanceThatRespectsTheStrengthenedForms
import Theorems.Thm_APFVoid_Two_families_compared_again_after_each_one_common_reading_is_put_into_both_are_told_by_their_signed_counts_and_no_more_as_in_every_common_surrounding
import Theorems.Thm_APFVoid_On_096_two_single_partners_read_the_two_signed_gate_totals_of_a_left_family_and_against_every_partner_the_signal_tells_no_more_than_those_two
import Definitions.Def_APFVoid_TwoFamiliesComparedWithAndWithoutOneMoreCommonReading
import Definitions.Def_APFVoid_TheSignedTotalOfALeftFamilyAtOneGate

set_option autoImplicit false

noncomputable section

namespace Astra.Transfer054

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

open Draw054 (gates draw)

open Context054 (stable)

open JointReading096 (score)

variable (T : Outs 1 → List (Hold 1)) (hT : ∀ o, Tests (T o) o)

include hT

theorem transfer {a c : Family} (ha : a.length≤2) (hc : c.length≤2) :
    stable T (draw a) (draw c) ↔ accepts 1 a c := by
  rw [Context054.precise T hT]
  constructor
  · intro h b hb u v e p C
    exact (Test053.criterion 1).mpr rfl a b c b ha hb hc hb u v e p
      ((Partner054.any a c).mpr h b) C
  · intro h
    apply (Partner054.two a c).mp
    have f (i : Phase) : score a [i]=score c [i] := by
      obtain ⟨u,e⟩ := Test053.existsOrder a [i]
      obtain ⟨v,p⟩ := Test053.existsOrder c [i]
      have hb : [i].length≤2 := by simp
      have y := h [i] hb u v e p 2
      rw [Exchange053.original,Exchange053.original] at y
      exact (Partner054.actual ha hb hc e p).mp y
    exact ⟨f 0,f 1⟩

theorem cancelled (p : Phase) : stable T (draw [p,p+2]) (draw []) := by
  apply (Context054.precise T hT _ _).mpr
  change famNum [gates p,gates (p+2)] = famNum []
  rw [Draw054.opposite]
  simp [famNum,the_reverse_reads_minus]

theorem calibrated (k : ℕ) : respects T k ↔ k=1 := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := Test053.existsOrder [] [0]
    obtain ⟨v,p⟩ := Test053.existsOrder [0,2] [0]
    have t := h [0,2] [] (by decide) (by decide) (cancelled T hT 0) [0] (by decide) v u p e
    exact (Rim054.justReference e p k).mp (fun a b => (t a b).symm)
  · rintro rfl a c ha hc g b hb u v e p i j
    have t := (transfer T hT ha hc).mp g b hb u v e p 2
    exact (Divide047.paid _ _ _).mp t _

theorem insufficient (k : ℕ) :
    OneForm T (draw [0]) (draw [2]) ∧
    ∀ u v, fits [0] [0] u → fits [2] [0] v →
      ref (word k [0] [0] u)=ref (word k [2] [0] v) ∧
      point 2 (word k [0] [0] u) ≠ point 2 (word k [2] [0] v) := by
  constructor
  · change OneForm T [gates 0] [gates (0+2)]
    rw [Draw054.opposite]
    exact Draw054.flip T hT _
  · intro u v e p
    have h0 : ([0] : Family).length≤2 := by decide
    have h2 : ([2] : Family).length≤2 := by decide
    have x := (Width053.fixed h0 h0 e k).2.2.1
    have y := (Width053.fixed h2 h0 p k).2.2.1
    rw [show Width053.blanks (grid 2 2 [2] [0])=Width053.blanks (grid 2 2 [0] [0]) by rfl] at y
    refine ⟨by omega,fun h => ?_⟩
    have eq := ((Width053.sameFour (ends h0 h0 e k) (ends h2 h0 p k)).mp h).2
    rw [Width053.value,Width053.value,JointReading096.decoded 2 four.ge,
      JointReading096.decoded 2 four.ge] at eq
    exact (by decide +kernel : ((grid 2 2 [0] [0]).map unit).sum ≠
      ((grid 2 2 [2] [0]).map unit).sum) eq

end Astra.Transfer054
