/-
name: APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
title: On one original service two preparations a quarter turn apart give two different certified readings and the very same paid futures at the end
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 submit, certificate, distinguishes, complete, split: the whole row at three units.
note: P11 stays counted.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies
import Theorems.Thm_APFSeeker_One_row_of_offers_makes_every_comparison_of_a_preparation_with_the_fixed_questions_and_runs_only_if_the_table_of_answers_is_the_right_one
import Theorems.Thm_APFSeeker_After_the_load_and_before_the_partner_the_same_later_word_tells_the_first_sign_and_after_the_marks_are_put_back_nothing_later_does
import Theorems.Thm_APFSeeker_One_input_and_the_same_a_quarter_turn_on_agree_against_themselves_and_differ_against_the_fixed_questions_so_no_reader_of_the_first_alone_gives_the_second
import Definitions.Def_APFSeeker_TheRowOfOffersForOnePreparationAndATableOfAnswers

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open Seeker.Guard374

open APFOne (InClass Respects)

open Astra.EmissionMultiplicity (source kept)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr in
theorem submit (j : Rd n) (p : RawBatch n) :
    InClass B gTwo source ⟨_,trial (sweep target j p)⟩ :=
  (admissible B hc hr j p target).mpr rfl

include hC hd hc hr in
theorem certificate (j : Rd n) (p : RawBatch n) :
    certified δ B j p = {panelRead j (number δ C j p)} := by
  ext a
  constructor
  · rintro ⟨T,h,rfl⟩
    exact exactRead δ C hC hd B hc hr j p T h
  · intro e
    have h := submit B hc hr j p
    exact ⟨target,h,(Set.mem_singleton_iff.mp e).trans (exactRead δ C hC hd B hc hr j p target h).symm⟩

include hC hd hc hr in
theorem distinguishes (j : Rd n) (p q : RawBatch n) :
    certified δ B j p = certified δ B j q ↔ number δ C j p = number δ C j q := by
  rw [certificate δ C hC hd B hc hr, certificate δ C hC hd B hc hr,
    Set.singleton_eq_singleton_iff, (separates j).eq_iff]

include hc hr in
theorem complete (j : Rd n) (p : RawBatch n) :
    let z := trial (sweep target j p)
    Executes APFOne.step z source kept ∧ InClass B gTwo source ⟨_,z⟩ ∧
    Seeker.Return.satisfies B hr kept ∧
    APFOne.OccupiedFlight.charge z = Seeker.Dispatch.keys ∧
    (APFOne.OccupiedFlight.charge z).card = 3 ∧
    ∀ {g : APFOne.Ctx} (u : Word APFOne.Fr gTwo g),
      InClass B gTwo source ⟨_,z.append u⟩ ↔ (∃ t, Executes APFOne.step u kept t) ∧
      ((Seeker.Dispatch.keys ∪ APFOne.OccupiedFlight.charge u).card:NNReal) ≤ cap B gTwo :=
  intact B hc hr _ ((full j p target).mpr rfl)

include hC hd hc hr in
theorem split (j : Rd n) :
    ∃ p q : RawBatch n,
      number δ C j q = Complex.I • number δ C j p ∧
      self δ j p = self δ j q ∧
      certified δ B j p ≠ certified δ B j q ∧
      InClass B gTwo source ⟨_,trial (sweep target j p)⟩ ∧
      InClass B gTwo source ⟨_,trial (sweep target j q)⟩ ∧
      ∀ {g : APFOne.Ctx} (u : Word APFOne.Fr gTwo g),
        InClass B gTwo source ⟨_,(trial (sweep target j p)).append u⟩ ↔
        InClass B gTwo source ⟨_,(trial (sweep target j q)).append u⟩ := by
  obtain ⟨p,q,_,_,rot,diag,diff⟩ := turn δ C hC hd j
  refine ⟨p,q,rot,diag,fun eq => diff ((identify δ C hC hd j p q).mpr
    ((distinguishes δ C hC hd B hc hr j p q).mp eq)),submit B hc hr j p,submit B hc hr j q,?_⟩
  intro g u
  exact cleared B hc hr _ _ ((full j p target).mpr rfl) ((full j q target).mpr rfl) u

end Seeker.Raw374
