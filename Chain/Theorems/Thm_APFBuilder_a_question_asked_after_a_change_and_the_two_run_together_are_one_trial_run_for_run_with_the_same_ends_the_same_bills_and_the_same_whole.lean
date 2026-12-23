/-
name: APFBuilder_a_question_asked_after_a_change_and_the_two_run_together_are_one_trial_run_for_run_with_the_same_ends_the_same_bills_and_the_same_whole
title: A question asked after a change and the two run together are one trial, run for run, with the same ends, the same bills and the same whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026 (builder/627 in the Closet), on the next test that Auditor 292 recommends; research under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings, a change p and a question q, on a state F.
 1, 2. the_same_ends, the_same_completed_ends: branch by branch, the runs of q on what p leaves end where the runs of the two together end, each in its place in the list,
    before their tests and after them.
 3. one_trial: the two trials leave the same completed ends, list for list, up to the order in which the branches are written.
 4. the_same_whole: the whole that each is measured against is the same amount.
 5. so_a_change_and_then_a_question_is_one_question: so numbers that are facts of the trial, `OfTheTrial`, meet the condition `runs` of row 4368's `Facts`.
 6. facts_of_the_trial_and_of_the_bills_are_the_shares: numbers are the shares of whole bills just when they are facts of the trial, are alike for states and for questions that no
    bills tell apart, and sum to one over questions asked together.
 7. it_is_still_a_condition: Auditor 292's numbers meet all but the first of these, and are no facts of the trial.
 8. the_question_begins_from_one_object: on a made occupant, a run of the change leads from a preparation to a state with no record kept. By B01's reading of an object it is one
    object with any preparation made afresh that reads the same, and whatever runs from it runs after the change's run.
 9. one_bill: the completed run is there from both, and pays the same whole bill.
note: That a number called a chance is a fact of the trial is a condition, and no input gives it. That an answer comes with a chance is not said. No probability rule is derived.
 In 4 the references are different runs that pay the same amount. In 3 the labels of the branches are not compared. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFBuilder_TheCompletedEndsThatAnEventLeavesOnAStateTheWholeItIsMeasuredAgainstAndWhatItIsForANumberToBeAFactOfTheTrial

set_option autoImplicit false

namespace APFBuilder.OneTrial

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

variable {n : ℕ}

theorem holds_of_two (w' w : List (RMove n)) : holdsOf (w' ++ w) = holdsOf w ++ holdsOf w' := by
  induction w' with
  | nil => simp [holdsOf]
  | cons k w' ih => rw [List.cons_append, holdsOf, ih, holdsOf, List.append_assoc]

theorem done_to_two (l l' : List (Hold n)) (o : Outs n) : doneTo (l ++ l') o = doneTo l' (doneTo l o) := by
  simp [doneTo, List.foldl_append]

/-- **1. The ends are the same,** each in its place: not their number alone, but the list. -/
theorem the_same_ends (S' S : Branch n) (P : List (Outs n)) : endsAfter (through S' S [[]]) P = endsAfter S' (endsAfter S P) := by
  simp only [endsAfter, through, List.map_cons, List.map_nil, List.append_nil, List.flatMap_assoc, List.map_flatMap, List.map_map,
    List.flatMap_cons, List.flatMap_nil]
  refine congrArg (S'.flatMap ·) (funext fun w' => congrArg (S.flatMap ·) (funext fun w => List.map_congr_left fun p _ => ?_))
  rw [holds_of_two, done_to_two]; rfl

/-- **2. So are the ends of the completed runs,** each with its own test. -/
theorem the_same_completed_ends (T : Outs n → List (Hold n)) (S' S : Branch n) (P : List (Outs n)) :
    completed T (through S' S [[]]) P = completed T S' (endsAfter S P) := by
  rw [completed, completed, the_same_ends]
  simp only [endsOf]
  refine congrArg (List.flatMap · (endsAfter S' (endsAfter S P))) (funext fun e => ?_)
  simp only [endsAfter, through, List.map_cons, List.map_nil, List.append_nil, List.flatMap_assoc, List.map_flatMap, List.map_map,
    List.flatMap_cons, List.flatMap_nil]
  refine congrArg (S'.flatMap ·) (funext fun w' => congrArg (S.flatMap ·) (funext fun w => List.map_congr_left fun p _ => ?_))
  rw [holds_of_two, List.append_assoc, done_to_two]; rfl

/-- **3. One trial.** An event asked of the state that another event has left, and the two run together, leave the same completed
ends: list for list, up to the order in which the branches are written. -/
theorem one_trial (T : Outs n → List (Hold n)) (E' E : Event n) (F : List (List (Outs n))) :
    (trial T (APFSib.K5OnTheOccupant.after E' E) F).Perm (trial T E' (endsKept E F)) := by
  rw [← Multiset.coe_eq_coe]
  induction F with
  | nil => rfl
  | cons P F ih =>
      have a : trial T (APFSib.K5OnTheOccupant.after E' E) (P :: F) =
          ((APFSib.K5OnTheOccupant.after E' E).map fun S => completed T S P) ++ trial T (APFSib.K5OnTheOccupant.after E' E) F := by simp [trial]
      have b : trial T E' (endsKept E (P :: F)) = trial T E' (E.map fun S => endsAfter S P) ++ trial T E' (endsKept E F) := by
        simp [trial, endsKept]
      rw [a, b, ← Multiset.coe_add, ← Multiset.coe_add, ih]
      congr 1
      have l : ((APFSib.K5OnTheOccupant.after E' E).map fun S => completed T S P) = E'.flatMap fun S' => E.map fun S => completed T S' (endsAfter S P) := by
        simp only [APFSib.K5OnTheOccupant.after, List.map_flatMap, List.map_map]
        exact congrArg (E'.flatMap ·) (funext fun S' => List.map_congr_left fun S _ => the_same_completed_ends T S' S P)
      have r : trial T E' (E.map fun S => endsAfter S P) = E.flatMap fun S => E'.map fun S' => completed T S' (endsAfter S P) := by
        simp [trial, List.flatMap_map]
      rw [l, r, ← Multiset.coe_bind, ← Multiset.coe_bind]
      simp only [← Multiset.map_coe]
      exact Multiset.bind_map_comm _ _

/-- What an event's branches pay is read off its trial. -/
theorem paid_is_read_off_the_trial (eps : ℝ) (T : Outs n → List (Hold n)) (E : Event n) (F : List (List (Outs n))) :
    (E.map fun S => paid eps T S F).sum = ((trial T E F).map (familyReading eps)).sum := by
  induction F with
  | nil => simp [paid, trial]
  | cons P F ih =>
      have t : trial T E (P :: F) = (E.map fun S => completed T S P) ++ trial T E F := by simp [trial]
      rw [t, List.map_append, List.sum_append, ← ih, List.map_map, ← List.sum_map_add]
      rfl

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

theorem share_is_of_the_trial (q : Question eps T) (F : Kept n) :
    share eps T q.N q.L q.E F.1 = ((trial T q.E F.1).map (familyReading eps)).sum / whole eps T q F := by
  rw [share, paid_is_read_off_the_trial]; rfl

include hT in
theorem whole_eq (q : Question eps T) (F : Kept n) : whole eps T q F = eps * (q.N * (q.L : ℝ) ^ 2) * (outerOf F.1).trace.re := by
  rw [whole, paid_eq eps T hT, reference_num]
  simp only [conjTranspose_smul, conjTranspose_one, star_trivial, mul_one, mul_smul_comm, trace_smul, Complex.smul_re, smul_eq_mul]
  ring

include heps hT in
/-- **4. The whole is the same too.** -/
theorem the_same_whole (p : Change eps T) (q : Question eps T) (F : Kept n) :
    whole eps T (changeThenAsk eps heps T hT p q) F = whole eps T q (changed eps heps T hT p F) := by
  have one := p.all F
  have pos : 0 < (p.N : ℝ) * paid eps T (reference n p.L) F.1 := by
    have := whole_eq eps T hT ⟨p.N, p.L, p.E, p.hN, p.hL, fun G => (p.all G).le⟩ F
    rw [whole] at this; rw [this]
    have h1 : (0 : ℝ) < p.N := by exact_mod_cast p.hN
    have h2 : (0 : ℝ) < p.L := by exact_mod_cast p.hL
    exact mul_pos (mul_pos heps (by positivity)) (outerOf_big F.2)
  rw [share, div_eq_one_iff_eq pos.ne'] at one
  -- what the change's branches pay is what the state it leaves holds
  have left : (p.E.map fun S => paid eps T S F.1).sum = eps * (outerOf (endsKept p.E F.1)).trace.re := by
    rw [outerOf_ends, trace_list_sum, List.map_map]
    have : ∀ S : Branch n, paid eps T S F.1 = eps * (runNum S * outerOf F.1 * (runNum S)ᴴ).trace.re := fun S => by
      rw [paid_eq eps T hT, trace_mul_cycle, trace_mul_comm]
    simp only [this]
    induction p.E with
    | nil => simp
    | cons S E ih => simp only [List.map_cons, List.sum_cons, ih, Complex.add_re, Function.comp]; ring
  have w := whole_eq eps T hT ⟨p.N, p.L, p.E, p.hN, p.hL, fun G => (p.all G).le⟩ F
  rw [whole] at w; simp only at w
  rw [left, w] at one
  rw [whole_eq eps T hT, whole_eq eps T hT]
  have : (outerOf (changed eps heps T hT p F).1).trace.re = p.N * (p.L : ℝ) ^ 2 * (outerOf F.1).trace.re :=
    mul_left_cancel₀ heps.ne' (by rw [show (changed eps heps T hT p F).1 = endsKept p.E F.1 from rfl, one]; ring)
  rw [this]
  show eps * (((q.N * p.N : ℕ) : ℝ) * ((q.L * p.L : ℕ) : ℝ) ^ 2) * _ = _
  push_cast; ring

/-- **5. Then to change a state and ask is to ask the two run together.** -/
theorem so_a_change_and_then_a_question_is_one_question (chance : Kept n → Question eps T → ℝ) (h : OfTheTrial eps T chance)
    (p : Change eps T) (F : Kept n) (q : Question eps T) :
    chance (changed eps heps T hT p F) q = chance F (changeThenAsk eps heps T hT p q) :=
  (h F (changed eps heps T hT p F) (changeThenAsk eps heps T hT p q) q (one_trial T q.E p.E F.1) (the_same_whole eps heps T hT p q F)).symm

/-- **6. So the chances are the shares,** when they are facts of the trial, when states and questions that no bills tell apart have the
same ones, and when over questions asked together they sum to one. And the shares are such numbers. -/
theorem facts_of_the_trial_and_of_the_bills_are_the_shares (chance : Kept n → Question eps T → ℝ) :
    (OfTheTrial eps T chance ∧
      (∀ F F' q q', (∀ r : Question eps T, share eps T r.N r.L r.E F.1 = share eps T r.N r.L r.E F'.1) →
        (∀ G : Kept n, share eps T q.N q.L q.E G.1 = share eps T q'.N q'.L q'.E G.1) → chance F q = chance F' q') ∧
      ∀ F, ∀ M : Asked eps T, ∑ o, chance F (part eps heps T hT M o) = 1) ↔
      ∀ F q, chance F q = share eps T q.N q.L q.E F.1 := by
  constructor
  · rintro ⟨a, b, c⟩
    exact (chances_that_are_facts_are_the_shares eps heps T hT chance).1
      ⟨⟨b, so_a_change_and_then_a_question_is_one_question eps heps T hT chance a⟩, c⟩
  · intro h
    obtain ⟨f, s⟩ := (chances_that_are_facts_are_the_shares eps heps T hT chance).2 h
    refine ⟨fun F F' q q' t w => ?_, f.bills, s⟩
    rw [h, h, share_is_of_the_trial, share_is_of_the_trial, w, (t.map (familyReading eps)).sum_eq]

/-- **7. It is still a condition.** For two rings there are numbers, nought or more, that sum to one over questions asked together and
are alike wherever no bills tell states and questions apart, and that are no facts of the trial (Auditor 292's numbers). -/
theorem it_is_still_a_condition (eps : ℝ) (heps : 0 < eps) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) :
    ∃ c : Kept 2 → Question eps T → ℝ, (∀ F q, 0 ≤ c F q) ∧ (∀ F (M : Asked eps T), ∑ o, c F (part eps heps T hT M o) = 1) ∧
      (∀ F F' q q', (∀ r : Question eps T, share eps T r.N r.L r.E F.1 = share eps T r.N r.L r.E F'.1) →
        (∀ G : Kept 2, share eps T q.N q.L q.E G.1 = share eps T q'.N q'.L q'.E G.1) → c F q = c F' q') ∧ ¬ OfTheTrial eps T c := by
  obtain ⟨c, h1, h2, h3, p, F, q, a, b⟩ := APFAuditor.Reset292.independent eps heps T hT
  refine ⟨c, h1, h2, h3, fun h => ?_⟩
  have := so_a_change_and_then_a_question_is_one_question eps heps T hT c h p F q
  rw [a, b] at this; exact one_ne_zero this

/-- **8. On the occupant.** Let `x` be a preparation with no record kept, and `w` a run of the change. There is the state `z` that the run
leads to. No record is kept on it, and whatever runs from `z` runs from `x` after `w`. And `z` is, by B01's reading of an object, one
object with any preparation made afresh that reads the same. So the question's part begins from one and the same object. -/
theorem the_question_begins_from_one_object (M : Made) (e : NNReal) (C : ℕ → NNReal) (w : List (RMove n)) (x : StM M n) (hx : x.2 = ∅) :
    ∃ z : StM M n, z.2 = ∅ ∧ Executes (stepM M) (APFSib.K1Experiments.after (holdsOf w) (Word.nil n)) x z ∧
      drawn (APFSib.K1Experiments.after (holdsOf w) (Word.nil n)) = ∅ ∧
      (∀ (v : Word Fr n n) (y : StM M n), Executes (stepM M) v z y → Executes (stepM M) (APFSib.K1Experiments.after (holdsOf w) v) x y) ∧
      ∀ x' : StM M n, x'.2 = ∅ → readAgainst (M.outs n x'.1) = doneTo (holdsOf w) (readAgainst (M.outs n x.1)) →
        APFB01.physicalClass (CtM M e C n) z = APFB01.physicalClass (CtM M e C n) x' := by
  obtain ⟨z, h1, h2, h3⟩ := holds_run M (holdsOf w) x hx
  exact ⟨z, h1, h3 _ z rfl, after_draws _ _, h3, fun x' h r => what_reads_alike_is_one_object M e C z x' h1 h (h2.trans r.symm)⟩

/-- **9. And each completed run pays the same whole bill,** from `x` with the two run together and from the preparation made afresh. -/
theorem one_bill (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (w' w : List (RMove n)) (t : List (Hold n)) (x x' : StM M n)
    (hx : x.2 = ∅) (hx' : x'.2 = ∅) (r : readAgainst (M.outs n x'.1) = doneTo (holdsOf w) (readAgainst (M.outs n x.1))) :
    let D := marked (doneTo (holdsOf w' ++ t) (readAgainst (M.outs n x'.1)))
    CtM M e C n x ⟨n, testWord (holdsOf (w' ++ w) ++ t) D⟩ ∧ CtM M e C n x' ⟨n, testWord (holdsOf w' ++ t) D⟩ ∧
      calibration e n (resource n ⟨n, testWord (holdsOf (w' ++ w) ++ t) D⟩) = e * D.card ∧
      calibration e n (resource n ⟨n, testWord (holdsOf w' ++ t) D⟩) = e * D.card := by
  intro D
  have a := the_completed_run M e C hC (holdsOf (w' ++ w) ++ t) x hx
  have b := the_completed_run M e C hC (holdsOf w' ++ t) x' hx'
  have s : marked (doneTo (holdsOf (w' ++ w) ++ t) (readAgainst (M.outs n x.1))) = D := by
    show _ = marked _
    rw [r, holds_of_two, List.append_assoc, done_to_two]
  rw [s] at a
  exact ⟨a.2.1, b.2.1, a.2.2, b.2.2⟩

end APFBuilder.OneTrial
