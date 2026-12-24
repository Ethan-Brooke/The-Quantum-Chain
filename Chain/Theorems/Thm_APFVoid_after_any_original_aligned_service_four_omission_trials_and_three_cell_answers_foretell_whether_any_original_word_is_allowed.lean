/-
name: APFVoid_after_any_original_aligned_service_four_omission_trials_and_three_cell_answers_foretell_whether_any_original_word_is_allowed
title: After any original aligned service, four omission trials and three cell answers foretell whether any original word is allowed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. cut_field, raw_trials, accepts_row, recover: at the predictor's cut the four trials can always run, and which of them fit gives the records kept so far, if one fits.
 2. service_readback: so for every service and every run of output turns.
 3. forecast_from_seven_answers, forecast_from_preparation: the seven answers, or the preparation itself, tell for any word, long or short and to any context, whether it is allowed on the spent history.
note: The receiver's own law and its price of three units are used. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_SevenAnswersThatForetellWhatIsAllowedAfterTheOriginalService
import Theorems.Thm_APFVoid_at_one_fixed_bound_four_parts_that_fit_by_threes_and_not_together_are_four_single_records_and_what_an_earlier_word_kept_is_read_by_leaving_each_out
import Definitions.Def_APFVoid_FourPartsAtOneFixedBoundAndTheTrialsThatLeaveOneOut

set_option autoImplicit false

namespace Astra.PredictorBoundary310

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories (pairAddress spareAddress probe probe_charge)

open Astra.Fixed097 (Label native address exceptFor)

open Seeker.Dispatch (Room keys)

open Seeker.Service097 (LocalWord)

open Seeker.Probes310 (Headings cut paid)

theorem cut_field (z : Headings) :
    ((cut z).1.2 site site).1 = ⟨0,0,0,-4⟩ := by
  change TwoWays.cmul 0 (-4) (TwoWaysGrid.tiedAt site site site).1 = _
  simp [TwoWaysGrid.tiedAt, TwoWaysGrid.onlyAtJ, TwoWays.singlet, TwoWays.cmul]

private theorem ready_cut (z : Headings) : ready (cut z) := by
  constructor
  · change decide (pairAddress = pairAddress) = true
    simp
  · change ((cut z).1.2 site site).1 ≠ _
    rw [cut_field]
    decide

private theorem one_runs (i : Label) (s : Room) (h : ready s) :
    ∃ t, Executes step (native i) s t ∧ ready t := by
  fin_cases i
  · exact ⟨_,⟨s,⟨h.1,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,h⟩
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,h⟩
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,h⟩
  · let maker : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)
    have go : runs maker s := ⟨site,h.2⟩
    refine ⟨act maker s,⟨_,⟨go,rfl⟩,rfl⟩,?_,?_⟩
    · change (Function.update s.1.1 spareAddress true) pairAddress = true
      rw [Function.update_of_ne (by decide : pairAddress ≠ spareAddress)]
      exact h.1
    · change TwoWays.firstOpen true (TwoWaysGrid.madeFirstF site true s.1.2 site site)
      simpa [TwoWaysGrid.madeFirstF,TwoWays.firstOpen,TwoWays.gainFirst] using h.2

private theorem seq_runs (xs : List Label) (s : Room) (h : ready s) :
    ∃ t, Executes step (Fixed097.word native xs) s t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons i xs ih =>
    obtain ⟨m,first,hm⟩ := one_runs i s h
    obtain ⟨t,last⟩ := ih m hm
    exact ⟨t,(executes_append step _ _ _ _).mpr ⟨m,first,last⟩⟩

theorem raw_trials (z : Headings) (i : Label) : ∃ t, Executes step (trial i) (cut z) t :=
  seq_runs (exceptFor i) _ (ready_cut z)

private theorem singleton_charge (i : Label) : charge (native i) = {address i} := by
  fin_cases i
  · exact probe_charge .pair
  · exact probe_charge .first
  · exact probe_charge .second
  · change {_} ∪ ∅ = _
    rw [Finset.union_empty]
    rfl

private theorem row_charge (i : Label) : charge (trial i) = row i :=
  Fixed097.support singleton_charge _

private theorem row_size (i : Label) : (row i).card = 3 := by fin_cases i <;> decide

private theorem pool_rows (i : Label) : row i = pool.erase (address i) := by
  fin_cases i <;> decide

private theorem capacity : cap 1 gTwo = ((3 : ℕ) : NNReal) := by
  change (1 : NNReal) + ((1 + 1 : ℕ) : NNReal) = 3
  norm_num

/-- Any launch and prefix reaching this cut. No premise supplies its records. -/
theorem accepts_row {s : Room} {w : LocalWord} {z : Headings}
    (pre : Executes step w s (cut z)) (i : Label) :
    paid 1 s w (offer i) ↔ charge w ⊆ row i := by
  obtain ⟨t,go⟩ := raw_trials z i
  have full : ∃ u, Executes step (w.append (trial i)) s u :=
    ⟨t,(executes_append step _ _ _ _).mpr ⟨_,pre,go⟩⟩
  change ((_ ∧ ((charge (w.append (trial i))).card : NNReal) ≤ cap 1 gTwo) ↔ _)
  rw [and_iff_right full,capacity,Nat.cast_le,charge_append,row_charge,← row_size i]
  constructor
  · intro bound
    have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := charge w)
      (s₂ := row i)) bound
    exact Finset.subset_union_left.trans eq.symm.subset
  · intro h
    rw [Finset.union_eq_right.mpr h]

theorem recover {s : Room} {w : LocalWord} {z : Headings}
    (pre : Executes step w s (cut z)) (oneFits : ∃ i, paid 1 s w (offer i)) :
    readKeys s w = charge w := by
  classical
  obtain ⟨j,hj⟩ := oneFits
  have inside : charge w ⊆ pool := ((accepts_row pre j).mp hj).trans
    (by rw [pool_rows]; exact Finset.erase_subset _ _)
  have rejects (i : Label) : ¬ paid 1 s w (offer i) ↔ address i ∈ charge w := by
    rw [accepts_row pre i,pool_rows]
    constructor
    · contrapose!
      exact fun absent r hr => Finset.mem_erase.mpr ⟨fun e => absent (e ▸ hr), inside hr⟩
    · intro present sub
      exact (Finset.mem_erase.mp (sub present)).1 rfl
  ext r
  constructor
  · intro hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (rejects i).mp (Finset.mem_filter.mp hi).2
  · intro hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (inside hr)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rejects i).mpr hr⟩,rfl⟩

private theorem service_keys : keys = row 3 := by
  calc
    keys = charge (SaturatedHistories.history none) :=
      congrArg (fun q : LocalWord => charge q) SaturatedHistories.baseline_is_occupant.symm
    _ = row 3 := by rw [SaturatedHistories.history_charge]; decide

open Seeker.Probes310 (word viewAt extend spin valid beginAt advance predictsEveryPaidWord)

open Seeker.RingTest (D)

open APFSib.Predictor (run)

open APFOne.FirstPairRecord (start)

/-- From every original aligned service history, including every finite list of
    independent output turns. The raw trials and their whole-prefix charges
    are evaluated before making the every-word comparison. -/
theorem service_readback (e : Bool) (m : Seeker.Contact.Memory) (p : Headings) (l : List D) :
    let s := start site e m
    let w := extend (word p) l
    let z := run spin l (viewAt p)
    (∀ i, ∃ t, Executes step (w.append (trial i)) s t) ∧
    (∀ i, paid 1 s w (offer i) ↔ i = 3) ∧
    readKeys s w = charge w ∧ readKeys s w = keys ∧
    (∀ q : WordFrom Fr gTwo, paid 1 s w q ↔
      (∃ t, Executes step q.2 (cut z) t) ∧
      calibration gTwo (readKeys s w ∪ resource gTwo q) ≤ cap 1 gTwo) ∧
    (∀ q : WordFrom Fr gTwo,
      ((∃ t, Executes step q.2 (cut z) t) ∧
        calibration gTwo (readKeys s w ∪ resource gTwo q) ≤ cap 1 gTwo) ↔
      Seeker.Probes310.menu 1 (run Seeker.Probes310.codeStep l (Seeker.Probes310.showInput p)) q) := by
  intro s w z
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have h : valid 1 hr s w z := advance le_rfl (beginAt 1 le_rfl hr e m p) l
  have answers (i : Label) : paid 1 s w (offer i) ↔ i = 3 := by
    rw [accepts_row h.1 i,h.2.1,service_keys]
    fin_cases i <;> decide
  have known := recover h.1 ⟨3,(answers 3).mpr rfl⟩
  have eq : readKeys s w = keys := known.trans h.2.1
  have future := (Seeker.Probes310.priceThree le_rfl h).2.2
  rw [← eq] at future
  refine ⟨fun i => ?_,answers,known,eq,future,fun q => ?_⟩
  · obtain ⟨t,post⟩ := raw_trials z i
    exact ⟨t,(executes_append step _ _ _ _).mpr ⟨_,h.1,post⟩⟩
  · exact (future q).symm.trans (Iff.of_eq (congrFun (predictsEveryPaidWord 1 le_rfl hr e m p l) q))

theorem forecast_from_seven_answers (e : Bool) (m : Seeker.Contact.Memory)
    (p : Headings) (l : List D) (omissions : Label → Bool) (cells : Seeker.Probes310.Code) :
    let s := start site e m
    let w := extend (word p) l
    (∀ i, omissions i = true ↔ paid 1 s w (offer i)) →
    (cells.1 = true ↔ paid 1 s w (Seeker.Probes310.offer 0)) →
    (cells.2.1 = true ↔ paid 1 s w (Seeker.Probes310.offer 4)) →
    (cells.2.2 = true ↔ paid 1 s w (Seeker.Probes310.offer 13)) →
    ∀ q : WordFrom Fr gTwo, forecast omissions cells q ↔ paid 1 s w q := by
  intro s w ho h0 h4 h13 q
  let z := run spin l (viewAt p)
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have h : valid 1 hr s w z := advance le_rfl (beginAt 1 le_rfl hr e m p) l
  have ledger : keysFromAnswers omissions = readKeys s w := by
    classical
    have neg (i : Label) : omissions i = false ↔ ¬ paid 1 s w (offer i) := by
      rw [← ho i]
      cases omissions i <;> decide
    unfold keysFromAnswers readKeys
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,neg]
  have bit (j : Seeker.Probes310.Cell) := (Seeker.Probes310.answer le_rfl h j).2.2.1
  have measured : cells = Seeker.Probes310.bits z :=
    Prod.ext (Bool.eq_iff_iff.mpr (h0.trans (bit 0)))
      (Prod.ext (Bool.eq_iff_iff.mpr (h4.trans (bit 4))) (Bool.eq_iff_iff.mpr (h13.trans (bit 13))))
  have decoded : Seeker.Probes310.decode cells = z := by
    rw [measured]
    exact Seeker.Probes310.reconstruct z
      (Seeker.Probes310.alignedRun l _ (Seeker.Probes310.prepared p))
  unfold forecast
  rw [decoded,ledger]
  exact ((service_readback e m p l).2.2.2.2.1 q).symm

/-- If the input headings and subsequent turns are specified, the predictor
    supplies the cell code directly and the service supplies the omission pattern. -/
theorem forecast_from_preparation (e : Bool) (m : Seeker.Contact.Memory)
    (p : Headings) (l : List D) (q : WordFrom Fr gTwo) :
    forecast (fun i => decide (i = 3))
      (run Seeker.Probes310.codeStep l (Seeker.Probes310.showInput p)) q ↔
      paid 1 (start site e m) (extend (word p) l) q := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have known : keysFromAnswers (fun i => decide (i = 3)) = keys := by
    rw [service_keys]
    decide
  rw [predictsEveryPaidWord 1 le_rfl hr e m p l]
  unfold forecast Seeker.Probes310.menu
  rw [known]

end Astra.PredictorBoundary310
