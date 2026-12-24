/-
name: APFSib_Runs_merged_that_are_done_and_then_taken_back_leave_so_many_times_nothing_and_some_leave_most_rings_as_they_were_and_turn_the_others
title: Runs merged that are done and then taken back leave so many times nothing and some leave most rings as they were and turn the others
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The way back, a turn, one ring turned by its own line, and copies, in lines crossed.
 Proved here: there_is_a_way_back, num_andThen, turn_eq, at_spec, at_onto, turnsOnly_keeps, kept_at, on_circle, after_knock, num_copies, num_copies_is, num_of_turn, does_the_same, after_twin, shareOne_twin, num_crossing, own_line_reads, own_lines_read, both_do.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_K2_holds_in_lines_crossed_and_runs_merged_that_nothing_tells_apart_are_those_with_one_matrix_and_a_share_of_whole_bills_is_a_state_read_on_an_effect
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
import Definitions.Def_APFSib_FormalSumsOfRunsWhatIsLostOfThemAndK2InLinesCrossed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant APFSib.DrawnOccupant Filter Topology

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

theorem there_is_a_way_back (u : DataRun n) : ∃ v : DataRun n, ∀ x : Settled' n, crossed v.lines (crossed u.lines x) = x ∧ crossed u.lines (crossed v.lines x) = x :=
  (every_run_goes_back u).imp fun _ h => h.1

theorem num_andThen (S S' : List (DataRun n)) : num (andThen S S') = num S' * num S := by rw [andThen, num_through, num_nothing, mul_one]

theorem turn_eq {L : ℕ} {S : List (DataRun n)} {S' : List (List (RMove n))} (h : num S = APFSib.K2OnTheOccupant.runNum S') : turn L S = turnOf L S' := by
  rw [turn, turnOf, h]

theorem at_spec (H : Subgroup (UN n)) (s : Seqs H) : Tendsto s.1 atTop (𝓝 (at_ H s)) := s.2.2.choose_spec

theorem at_onto (H : Subgroup (UN n)) (V : UN n) (h : V ∈ closure (H : Set (UN n))) : ∃ s : Seqs H, at_ H s = V := by
  obtain ⟨x, hx, l⟩ := mem_closure_iff_seq_limit.1 h
  exact ⟨⟨x, hx, V, l⟩, tendsto_nhds_unique (at_spec H _) l⟩

theorem turnsOnly_keeps (r : Fin n) : turnsOnly r ≤ keepsRing r := fun V ⟨z, hz⟩ => ⟨z, by rw [hz]; funext s; by_cases h : s = r <;> simp [turnOne, mulVec_diagonal, h]⟩

/-- where a settled sequence that keeps ring `r` settles, ring `r` is kept, and turned by what stands at `(r, r)` -/
theorem kept_at (r : Fin n) {H : Subgroup (UN n)} (hH : H ≤ keepsRing r) (s : Seqs H) :
    ((at_ H s : UN n) : Mt n) *ᵥ Pi.single r 1 = ((at_ H s : UN n) : Mt n) r r • Pi.single r 1 := by
  have l := tendsto_subtype_rng.1 (at_spec H s)
  funext a
  by_cases h : a = r
  · subst h; simp
  · have z : ∀ k, ((s.1 k : UN n) : Mt n) a r = 0 := fun k => by
      obtain ⟨z, hz⟩ := hH (s.2.1 k)
      simpa [h] using congrFun hz a
    have la : Tendsto (fun k => ((s.1 k : UN n) : Mt n) a r) atTop (𝓝 (((at_ H s : UN n) : Mt n) a r)) := ((continuous_apply_apply a r).tendsto _).comp l
    have : ((at_ H s : UN n) : Mt n) a r = 0 := tendsto_nhds_unique la (by simp only [z]; exact tendsto_const_nhds)
    simp [h, this]

theorem on_circle (r : Fin n) (V : UN n) (z : ℂ) (hz : (V : Mt n) *ᵥ Pi.single r 1 = z • Pi.single r 1) : z ∈ Submonoid.unitSphere ℂ := by
  have u : (V : Mt n)ᴴ * (V : Mt n) = 1 := mem_unitaryGroup_iff'.1 V.2
  have b := congrArg (fun v => star v ⬝ᵥ v) hz
  simp only [star_mulVec, star_smul, smul_dotProduct, dotProduct_smul] at b
  rw [dotProduct_mulVec, vecMul_vecMul, u, vecMul_one] at b
  simp only [Pi.star_single, star_one, dotProduct_single, Pi.single_eq_same, mul_one, smul_eq_mul] at b
  have c : Complex.normSq z = 1 := by
    have := Complex.mul_conj z
    rw [show (starRingEnd ℂ) z = star z from rfl, ← b] at this; exact_mod_cast this.symm
  show z ∈ Metric.sphere 0 1
  rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, c, Real.sqrt_one]

theorem after_knock (P : Fam n) : (after [knock n] P).map data = (P.map data).map cknock := by
  simp only [after, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
  exact List.map_congr_left fun x _ => all_once_is_the_common_knock.2 x

theorem num_copies (k : ℕ) (S : List (DataRun n)) (S' : List (List (RMove n))) (h : num S = APFSib.K2OnTheOccupant.runNum S') : num (copies' k S) = APFSib.K2OnTheOccupant.runNum (copies k S') := by
  induction k with
  | zero => simp [copies', copies, num, APFSib.K2OnTheOccupant.runNum]
  | succ k ih =>
    have a : copies' (k + 1) S = S ++ copies' k S := by simp [copies', List.replicate_succ]
    have b : copies (k + 1) S' = S' ++ copies k S' := by simp [copies, List.replicate_succ]
    rw [a, b, num_append, ih, h]; simp [APFSib.K2OnTheOccupant.runNum]

theorem num_copies_is (k : ℕ) (S : List (DataRun n)) : num (copies' k S) = (k : ℝ) • num S := by
  induction k with
  | zero => simp [copies', num]
  | succ k ih =>
    have a : copies' (k + 1) S = S ++ copies' k S := by simp [copies', List.replicate_succ]
    rw [a, num_append, ih]; push_cast; rw [add_smul, one_smul, add_comm]

theorem num_of_turn {L : ℕ} (hL : 1 ≤ L) (S : List (DataRun n)) : num S = (L : ℝ) • turn L S := by
  rw [turn, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (by omega : L ≠ 0)), one_smul]

/-- a run of crossings and a run of ring moves with one matrix do one thing to the data -/
theorem does_the_same {u : DataRun n} {w : List (RMove n)} (h : does u = ract w) (x : Settled' n) : data (crossed u.lines x) = doneTo (holdsOf w) (data x) :=
  phases_tell _ _ (by rw [u.mat_does, a_run_does_what_its_matrix_does, ← does_eq, h])

theorem after_twin {S : List (DataRun n)} {S' : List (List (RMove n))} (h : S.map does = S'.map ract) (P : Fam n) : (after S P).map data = endsAfter S' (P.map data) := by
  induction S generalizing S' with
  | nil => cases S' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons u S ih => cases S' with
    | nil => simp at h
    | cons w S' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have a : after (u :: S) P = P.map (crossed u.lines) ++ after S P := by simp [after]
      have b : endsAfter (w :: S') (P.map data) = (P.map data).map (doneTo (holdsOf w)) ++ endsAfter S' (P.map data) := by simp [endsAfter]
      rw [a, b, List.map_append, ih h.2, List.map_map, List.map_map]; congr 1
      exact List.map_congr_left fun x _ => does_the_same h.1 x

theorem shareOne_twin (hT : MarksAll T) {S : List (DataRun n)} {S' : List (List (RMove n))} (h : num S = APFSib.K2OnTheOccupant.runNum S') (L : ℕ) (P : Fam n) :
    shareOne eps T L P S = APFBuilder.AddedUp.shareAt eps (testsOf T) L (P.map data) S' := by
  rw [shareOne_eq hT]; exact share_goes_by_the_numbers eps (they_test hT) L _ (by rw [← num_eq, h])

theorem num_crossing (w : List (RMove n)) : num [crossing w] = APFSib.K2OnTheOccupant.runNum [w] := by rw [num_cons, does_crossing]; simp [num, APFSib.K2OnTheOccupant.runNum]

/-- crossing any ring's own line, the reference's among them, multiplies that ring's reading by `i` and leaves the rest -/
theorem own_line_reads (q : Fin (n + 1)) (x : Settled' n) (r : Fin (n + 1)) :
    phases (TheMoverDrawn.reads (crossed [Sum.inl q] x).1) r = (if r = q then Complex.I else 1) * phases (TheMoverDrawn.reads x.1) r := by
  have t : ∀ p : TheMoverDrawn.Out, ph (TheMoverDrawn.on p).1 (TheMoverDrawn.on p).2 = Complex.I * ph p.1 p.2 := fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [TheMoverDrawn.on, ph]
  show phases (TheMoverDrawn.reads (TheMoverDrawn.run (TheMoverDrawn.twoMovers n) [Sum.inl q] x.1)) r = _
  rw [TheMoverDrawn.reads_run _ _ x.2, TheMoverDrawn.reads_out x.1]
  show phases (TheMoverDrawn.asOuts (Function.update (TheMoverDrawn.outOf x.1) q (TheMoverDrawn.on (TheMoverDrawn.outOf x.1 q)))) r = _
  by_cases h : r = q
  · subst h; simpa [phases, TheMoverDrawn.asOuts] using t (TheMoverDrawn.outOf x.1 r)
  · simp [phases, TheMoverDrawn.asOuts, h]

/-- so crossing own lines, one after another, multiplies each ring's reading by `i` as often as its line is crossed -/
theorem own_lines_read (l : List (Fin (n + 1))) (x : Settled' n) (r : Fin (n + 1)) :
    phases (TheMoverDrawn.reads (crossed (l.map Sum.inl) x).1) r = Complex.I ^ l.count r * phases (TheMoverDrawn.reads x.1) r := by
  induction l generalizing x with
  | nil => simp [crossed, TheMoverDrawn.run]
  | cons q l ih =>
    rw [List.map_cons, show (Sum.inl q :: l.map Sum.inl : List (TheMoverDrawn.Name (n + 1) 2)) = [Sum.inl q] ++ l.map Sum.inl from rfl, crossed_append, ih, own_line_reads, List.count_cons]
    by_cases h : r = q
    · subst h; simp [pow_succ]; ring
    · have : ¬ q = r := fun e => h e.symm
      simp [h, this]

/-- the lines of the reference and of the data, crossed so many times each, on every ring's reading -/
theorem both_do (a b : ℕ) (x : Settled' n) :
    data (crossed (List.replicate a (Sum.inl 0) ++ (List.replicate b (knock n).lines).flatten) x) = readAgainst (doneTo (holdsOf (knockBoth a b)) (TheMoverDrawn.reads x.1)) := by
  show readAgainst (TheMoverDrawn.reads _) = _
  congr 1
  refine phases_tell _ _ (funext fun r => ?_)
  let l : List (Fin (n + 1)) := List.replicate a 0 ++ (List.replicate b ((List.finRange n).reverse.map Fin.succ)).flatten
  have e : (List.replicate a (Sum.inl 0) ++ (List.replicate b (knock n).lines).flatten : List (TheMoverDrawn.Name (n + 1) 2)) = l.map Sum.inl := by
    simp [l, allOnce, List.map_flatten, List.map_replicate, Function.comp_def]
  rw [e, own_lines_read, a_run_does_what_its_matrix_does, show ract (knockBoth a b) = _ from (both_knocked a b).choose_spec, mulVec_diagonal]
  congr 2
  simp only [l, List.count_append, List.count_replicate, List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  refine Fin.cases ?_ (fun r => ?_) r
  · have : List.count (0 : Fin (n + 1)) ((List.finRange n).map Fin.succ) = 0 := List.count_eq_zero.2 (by simp [Fin.succ_ne_zero])
    simp [this]
  · have : List.count r.succ ((List.finRange n).map Fin.succ) = 1 := by
      rw [List.count_map_of_injective _ _ (Fin.succ_injective n), List.count_finRange]
    simp [this, (Fin.succ_ne_zero r).symm]

end APFSib.Lines
