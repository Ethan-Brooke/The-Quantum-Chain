/-
name: APFSEO_Two_runs_from_one_middle_state_on_held_rings_one_with_a_crossing_put_in_end_in_different_channels_as_read_by_whole_trials_with_their_own_bills
title: Two runs from one middle state on held rings, one with a crossing put in, end in different channels as read by whole trials with their own bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. actual_menu, draw_count, from_bill, measured: what each trial allows and costs, and what it reads.
 2. experiment, marks_instance: the two runs in any made world, and in the one built of marks.
 3. too_few: three records with any real weights could not give this table.
 4. empty_at_every_index: hold words keep no record.
note: Each entry is a trial of its own. The reference ring is supplied. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheGreatestDrawOfATrialAndTheReadingMadeOfFourBills
import Theorems.Thm_APFSEO_On_held_rings_the_greatest_draw_after_a_fixed_hold_is_one_set_its_bill_less_half_the_full_bill_is_the_score_and_four_such_bills_are_the_two_channels
import Theorems.Thm_APFSEO_On_held_rings_every_four_bit_reading_is_prepared_by_a_hold_from_one_seat_with_no_record_and_four_turns_or_two_crossings_bring_back_all_that_can_follow
import Definitions.Def_APFSEO_TheScoreReadFromABillAndTheFourReferences
import Definitions.Def_APFSEO_TheSecondRingsTurnAndTheCrossingAsHoldsOfThreeRings

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- No hold-only word creates a key at ANY index of the rebuilt record family. -/
theorem empty_at_every_index (k : ℕ) (l : List (Hold 2)) :
    keptByFragments (Rec := APFSib.HeldRingWorld.Rec) APFSib.HeldRingWorld.keptFrag
      k (after l (Word.nil 2)) = ∅ := by
  rw [kept_is_drawn,after_draws]
  rfl

theorem actual_menu (m : Made) (eps : NNReal) (C : ℕ → NNReal)
    (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g) (e : TwoRingStudy.Raw)
    (x : StM m 2) (hx : x.2 = ∅) (R : Finset (Rd 2)) :
    CtM m eps C 2 x ⟨2,testWord [toSeat e] R⟩ ↔ R ⊆ greatest e (obs m x) :=
  APFAuditor.Fixed279.exactMenu m eps C hC _ x hx R

theorem draw_count (e p : TwoRingStudy.Raw) : (greatest e p).card = alike e p :=
  what_reads_marked_at_the_end [toSeat e] e p (every_reading_has_a_test e)

theorem from_bill (eps : NNReal) : billReading eps = centered eps := by
  funext e p
  rw [billReading,bill,testWord_draws,draw_count,
    the_whole_reading_costs_two_epsilon_a_ring,centered_count]
  push_cast
  ring

theorem measured (m : Made) (eps : NNReal) (hp : 0 < eps) (x : StM m 2) :
    meter m eps x = readPair (obs m x) := by
  rw [meter,from_bill]
  exact calibrate eps hp _

/-- The full centered table cannot be supplied by the three-key real pairing,
    even if all tests and preparations are separately recoded. -/
theorem too_few (eps : NNReal) (hp : 0 < eps) (G : Fin 3 → Fin 3 → ℝ)
    (x y : Fin 4 → Fin 3 → ℝ) :
    ¬ ∀ i j, tableForm G (x i) (y j) = billReading eps (four i) (four j) := by
  intro h
  have h' : ProbeBound.Separated (fun i j => tableForm G (x i) (y j)) ((eps : ℝ)*2) := by
    intro i j
    dsimp only
    rw [h,from_bill]
    exact four_diagonal eps i j
  have nz : (eps : ℝ)*2 ≠ 0 := (mul_pos (show 0 < (eps : ℝ) from hp) (by norm_num)).ne'
  have b := ProbeBound.table_bound G x y _ nz h'
  rw [Fintype.card_fin] at b
  exact (by decide : ¬ (4 : ℕ) ≤ 3) b

/-- Two alternative continuations of one prepared midpoint. The meter is
    evaluated by separate fixed tests on identically prepared inputs. -/
theorem experiment (m : Made) (eps : NNReal) (hp : 0 < eps) :
    ∃ a b c d e : StM m 2,
      Runs m eps [fromSeat same] (seatM m 2) a ∧
      Runs m eps [turn] a b ∧ Runs m eps [turn] b c ∧
      Runs m eps [cross] b d ∧ Runs m eps [turn] d e ∧
      meter m eps a = ket0 ∧
      meter m eps b = ((1+I)/2,(1-I)/2) ∧
      meter m eps d = APFOccupant.StripForm.crossOne (meter m eps b) ∧
      Balanced (meter m eps b) ∧ Balanced (meter m eps d) ∧
      meter m eps c = ket1 ∧ meter m eps e = (-I) • ket0 := by
  obtain ⟨a,ha,va⟩ := prepare m eps same
  obtain ⟨b,hb⟩ := run m eps [turn] a ha.2.2.1
  obtain ⟨c,hc⟩ := run m eps [turn] b hb.2.2.1
  obtain ⟨d,hd⟩ := run m eps [cross] b hb.2.2.1
  obtain ⟨e,he⟩ := run m eps [turn] d hd.2.2.1
  have vb : obs m b = second (obs m a) := hb.2.2.2.1
  have vc : obs m c = second (obs m b) := hc.2.2.2.1
  have vd : obs m d = invert (obs m b) := hd.2.2.2.1
  have ve : obs m e = second (obs m d) := he.2.2.2.1
  refine ⟨a,b,c,d,e,ha,hb,hc,hd,he,?_⟩
  simp only [measured m eps hp,ve,vd,vc,vb,va]
  have bal := balanced_and_interfering second_ok second_passes
  exact ⟨endpoints.1,second_interferes.1,invert_is_crossing _,bal.1,bal.2.2.1,
    second_interferes.2⟩

/-- A concrete context built of marks. -/
theorem marks_instance (eps : NNReal) (hp : 0 < eps) :
    ∃ a b c d e : StM ofMarks 2,
      Runs ofMarks eps [fromSeat same] (seatM ofMarks 2) a ∧
      Runs ofMarks eps [turn] a b ∧ Runs ofMarks eps [turn] b c ∧
      Runs ofMarks eps [cross] b d ∧ Runs ofMarks eps [turn] d e ∧
      meter ofMarks eps a = ket0 ∧
      meter ofMarks eps b = ((1+I)/2,(1-I)/2) ∧
      meter ofMarks eps d = APFOccupant.StripForm.crossOne (meter ofMarks eps b) ∧
      Balanced (meter ofMarks eps b) ∧ Balanced (meter ofMarks eps d) ∧
      meter ofMarks eps c = ket1 ∧ meter ofMarks eps e = (-I) • ket0 :=
  experiment ofMarks eps hp

end RingExperiment
