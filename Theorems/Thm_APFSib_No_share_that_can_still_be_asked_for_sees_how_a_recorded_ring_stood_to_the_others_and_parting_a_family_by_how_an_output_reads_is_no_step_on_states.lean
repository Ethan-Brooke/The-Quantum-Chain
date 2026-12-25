/-
name: APFSib_No_share_that_can_still_be_asked_for_sees_how_a_recorded_ring_stood_to_the_others_and_parting_a_family_by_how_an_output_reads_is_no_step_on_states
title: No share that can still be asked for sees how a recorded ring stood to the others and parting a family by how an output reads is no step on states
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What an event returns has nothing between a recorded ring and any other, if each of its runs may still be done. This is said of shares. The outputs of the other rings can still be drawn one by one and compared with the record. The bill does not part a family whose members read differently at the output.
 Proved here: runs_merged, merged_at_a_recorded, nothing_between, no_share_sees_it, tested_with_all, alike_reads, opposite_reads, ph_all, num_one, outer_one, outer_two, density_one, density_two, there_x, back_of_the_swap, the_bill_does_not_part_them, parting_by_an_output_is_no_step.
note: Sib 702, passed by Auditor 338 for the represented history of each launch. Each launch begins with nothing recorded and pays for its own record. A run is judged when it is done. The one unit more is what a record would add to a run that the strict rule does not let be done. A drawing that fails is no drawing. For a share to be read as a share, the price, N and L must be positive and the state left not nought. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyPartedByHowOneOutputReads
import Theorems.Thm_APFSib_A_record_made_on_the_way_adds_nothing_where_the_close_draws_all_that_stands_marked_and_what_goes_on_is_billed_what_was_spent_and_then_what_is_left
import Definitions.Def_APFSib_AHistoryOfRunsAndDrawingsWithItsBookAndItsBillAndTheSharesOfWholeBills

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

theorem runs_merged (S : List (Own F)) : runNum (words S) = (S.map fun u => ract u.word).sum := by simp [runNum, words, List.map_map, Function.comp_def]

/-- runs that may still be done, merged: at a recorded ring they have their number in the middle and nothing beside it -/
theorem merged_at_a_recorded (S : List (Own F)) (hS : ∀ u ∈ S, Leaves u K) {s : Fin n} (hs : ¬ Open K s) {t : Fin n} (ts : t ≠ s) : runNum (words S) s t = 0 ∧ runNum (words S) t s = 0 := by
  induction S with
  | nil => simp [words, runNum]
  | cons u S ih =>
    obtain ⟨a, b⟩ := ih fun v hv => hS v (List.mem_cons_of_mem _ hv)
    have hu := hS u (by simp)
    have e : runNum (words (u :: S)) = ract u.word + runNum (words S) := by simp [words, runNum]
    rw [e, Matrix.add_apply, Matrix.add_apply, a, b, row_of_a_recorded hu hs t, if_neg ts, column_of_a_recorded hu hs ts]; simp

/-- **4. What an event returns has nothing between a recorded ring and any other,** if each of its runs may still be done -/
theorem nothing_between (N L : ℕ) (E : List (List (Own F))) (hE : ∀ S ∈ E, ∀ u ∈ S, Leaves u K) {s : Fin n} (hs : ¬ Open K s) {t : Fin n} (ts : t ≠ s) :
    backOf N L (E.map words) s t = 0 ∧ backOf N L (E.map words) t s = 0 := by
  have one : ∀ S ∈ E, ((runNum (words S))ᴴ * runNum (words S)) s t = 0 ∧ ((runNum (words S))ᴴ * runNum (words S)) t s = 0 := fun S hS => by
    have z := fun a (h : a ≠ s) => merged_at_a_recorded S (hE S hS) hs h
    constructor
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases c : a = s
      · subst c; rw [(z t ts).1, mul_zero]
      · rw [conjTranspose_apply, (z a c).2, star_zero, zero_mul]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases c : a = s
      · subst c; rw [conjTranspose_apply, (z t ts).1, star_zero, zero_mul]
      · rw [(z a c).2, mul_zero]
  have sum : ∀ (E' : List (List (Own F))), (∀ S ∈ E', S ∈ E) → (((E'.map words).map fun S => (runNum S)ᴴ * runNum S).sum) s t = 0 ∧ (((E'.map words).map fun S => (runNum S)ᴴ * runNum S).sum) t s = 0 := fun E' => by
    induction E' with
    | nil => intro _; simp
    | cons S E' ih =>
      intro h
      obtain ⟨a, b⟩ := ih fun S' h' => h S' (List.mem_cons_of_mem _ h')
      obtain ⟨c, d⟩ := one S (h S (by simp))
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply] at a b ⊢
      rw [a, b, c, d]; simp
  obtain ⟨a, b⟩ := sum E fun _ h => h
  exact ⟨by rw [backOf, Matrix.smul_apply, a, smul_zero], by rw [backOf, Matrix.smul_apply, b, smul_zero]⟩

/-- **4. So no share that can still be asked for sees how a recorded ring stood to the others.** Take two states whose densities differ only between a recorded ring and another. Any event made of
runs that may still be done returns one share on both, whatever is charged and however it is tested -/
theorem no_share_sees_it {eps : ℝ} (he : 0 < eps) (T : Tests' F) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) (hE : ∀ S ∈ E, ∀ u ∈ S, Leaves u K) (G G' : State F)
    (d : ∀ s t, (s = t ∨ (Open K s ∧ Open K t)) → densityOf G.1 s t = densityOf G'.1 s t) : shareOf eps T N L E G.1 = shareOf eps T N L E G'.1 := by
  rw [share_is he T hN hL, share_is he T hN hL]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases c : s = t ∨ (Open K s ∧ Open K t)
  · rw [d s t c]
  · obtain ⟨st, o⟩ := not_or.1 c
    have z : backOf N L (E.map words) t s = 0 := by
      by_cases hs : Open K s
      · exact (nothing_between N L E hE (fun ht => o ⟨hs, ht⟩) (s := t) (t := s) st).1
      · exact (nothing_between N L E hE hs (Ne.symm st)).2
    rw [z, mul_zero, mul_zero]

theorem tested_with_all (all : ∀ w : List (RMove n), Has F (ract w)) (x : F.X) : Tested F x := by
  obtain ⟨w, hw⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run (n := n) (F.reads x)
  -- a run that prepares the reading, and the run that goes back
  obtain ⟨u, hu⟩ := all w
  obtain ⟨y, hy⟩ := F.every fun _ => true
  have e : F.reads (F.run u.steps y) = F.reads x := by
    refine APFSib.K2OnTheOccupant.phases_tell_all ?_
    rw [on_phases, hu, hy, ← a_run_does_what_its_matrix_does, hw]
  exact tested_by_the_reading e (goes_on u (all_marked_is_tested hy))

/-- every ring stands the one way -/
theorem alike_reads (F : Context n) : ∃ x : F.X, F.reads x = fun _ => true := F.every _

/-- the ring `s` stands the one way, and every other the opposite way -/
theorem opposite_reads (F : Context n) (s : Fin n) : ∃ x : F.X, F.reads x = fun i => decide (i.1 = s) := F.every _

theorem ph_all (s r : Fin n) : phases (fun i : Rd n => decide (i.1 = s)) r = if r = s then -1 else 1 := by
  by_cases c : r = s <;> simp [phases, ph, c]

variable {x y : Seen F} {s t : Fin n}

theorem num_one (x : Seen F) : number [x] = phases x.reads := by simp [number, famNum]

theorem outer_one (hx : x.reads = fun _ => true) : outerOf (readsOf [[x]]) = Matrix.of fun _ _ => (1 : ℂ) := by
  have a : famNum [x.reads] = fun _ => (-1 : ℂ) := by simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hx]; exact funext phases_all
  ext i j
  simp only [outerOf, readsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, a, vecMulVec_apply, Pi.star_apply, Matrix.of_apply]; simp

theorem outer_two (hx : x.reads = fun _ => true) (hy : y.reads = fun i => decide (i.1 = s)) :
    outerOf (readsOf [[x], [y]]) = Matrix.of fun i j => if (i = s ↔ j = s) then (2 : ℂ) else 0 := by
  have a : famNum [x.reads] = fun _ => (-1 : ℂ) := by simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hx]; exact funext phases_all
  have b : famNum [y.reads] = fun r => if r = s then (-1 : ℂ) else 1 := by simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hy]; exact funext (ph_all s)
  ext i j
  simp only [outerOf, readsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, a, b, vecMulVec_apply, Matrix.add_apply, Pi.star_apply, Matrix.of_apply]
  by_cases ci : i = s <;> by_cases cj : j = s <;> simp [ci, cj] <;> norm_num

theorem density_one (hx : x.reads = fun _ => true) (i j : Fin n) : densityOf [[x]] i j = (n : ℂ)⁻¹ := by
  rw [densityOf, rho, outer_one hx]; simp [Matrix.trace]

theorem density_two (hx : x.reads = fun _ => true) (hy : y.reads = fun i => decide (i.1 = s)) (i j : Fin n) : densityOf [[x], [y]] i j = if (i = s ↔ j = s) then (n : ℂ)⁻¹ else 0 := by
  rw [densityOf, rho, outer_two hx hy]
  by_cases c : (i = s ↔ j = s)
  · simp [Matrix.trace, c]; ring
  · simp [Matrix.trace, c]

theorem there_x (hx : x.reads = fun _ => true) (hn : 0 < n) : ∃ P ∈ [[x]], number P ≠ 0 :=
  ⟨[x], by simp, fun h => by have := congrFun h ⟨0, hn⟩; rw [num_one, hx] at this; rw [phases_all] at this; simp at this⟩

theorem back_of_the_swap {u : Own F} (hu : ract u.word = P (Equiv.swap s t)) :
    backOf 1 2 ([[u, nothing]].map words) = (2 : ℂ)⁻¹ • (1 + P (Equiv.swap s t)) := by
  have m : runNum (words [u, (nothing : Own F)]) = P (Equiv.swap s t) + 1 := by
    rw [runs_merged]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu, nothing_word]
  have sq : P (Equiv.swap s t) * P (Equiv.swap s t) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Equiv.swap_apply_self, Matrix.one_apply, eq_comm]
  have tr : (P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ)ᴴ = P (Equiv.swap s t) := by
    ext a b
    simp only [P, conjTranspose_apply, Matrix.of_apply]
    by_cases c : a = Equiv.swap s t b
    · have : b = Equiv.swap s t a := by rw [c, Equiv.swap_apply_self]
      rw [if_pos c, if_pos this, star_one]
    · have : b ≠ Equiv.swap s t a := fun d => c (by rw [d, Equiv.swap_apply_self])
      rw [if_neg c, if_neg this, star_zero]
  rw [backOf, List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, m, conjTranspose_add, tr, conjTranspose_one]
  have : (P (Equiv.swap s t) + 1) * (P (Equiv.swap s t) + 1) = (2 : ℂ) • (1 + P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [add_mul, mul_add, sq, mul_one, one_mul, two_smul]; abel
  rw [this, smul_smul]; congr 1; push_cast; norm_num

/-- **5. The bill doesn't part them.** Try to draw one output on the way, on every member of a family, and go on with a run that leaves it alone. Some members make the record and some don't. The
family is billed what it would have been with no record tried -/
theorem the_bill_does_not_part_them (eps : ℝ) (o : Rd n) {u : Own F} (hu : Leaves u {o}) (P : List F.X) :
    (P.map fun x => billed eps ([.draw o, .run u] ++ close) x).sum = (P.map fun x => billed eps ([.run u] ++ close) x).sum := by
  congr 1
  refine List.map_congr_left fun x _ => (a_record_on_the_way_adds_nothing eps (h := [.draw o, .run u]) ?_).2
  refine ⟨trivial, ?_, trivial⟩
  show Leaves u (if F.reads x o = true then insert o ∅ else ∅)
  by_cases c : F.reads x o = true
  · rw [if_pos c]; exact fun z i hi => hu z i (by simpa using hi)
  · rw [if_neg c]; exact fun z i hi => absurd hi (Finset.notMem_empty i)

/-- **5. And to part a family by how an output reads is no step on states.** With two rings or more there are two families that read alike, and leave different states once they are parted so -/
theorem parting_by_an_output_is_no_step (s t : Fin n) (st : s ≠ t) (b : Bool) : ∃ P P' : List (Outs n), famNum P = famNum P' ∧ rho (parted (s, b) P) ≠ rho (parted (s, b) P') := by
  let a : Outs n := fun _ => true
  let c : Outs n := fun i => decide (i.1 = s)
  let d : Outs n := fun i => !decide (i.1 = s)
  have pa : phases a = fun _ => -1 := funext phases_all
  have pc : phases c = fun r => if r = s then -1 else 1 := funext (ph_all s)
  have pd : phases d = fun r => if r = s then 1 else -1 := funext fun r => by by_cases h : r = s <;> simp [phases, ph, d, h]
  refine ⟨[a], [a, c, d], ?_, fun h => ?_⟩
  · funext r
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pa, pc, pd, Pi.add_apply, Pi.zero_apply]
    by_cases h : r = s <;> simp [h]
  · have e1 : parted (s, b) [a] = [[a], []] := by simp [parted, a]
    have e2 : parted (s, b) [a, c, d] = [[a, c], [d]] := by simp [parted, a, c, d]
    have hn : (n : ℂ) ≠ 0 := by have := s.pos; exact_mod_cast this.ne'
    have o1 : outerOf [[a], []] = Matrix.of fun _ _ => (1 : ℂ) := by
      ext i j; simp [outerOf, famNum, pa, vecMulVec_apply]
    have o2 : outerOf [[a, c], [d]] = Matrix.of fun i j => (if i = s then if j = s then 5 else -1 else if j = s then -1 else 1 : ℂ) := by
      ext i j
      simp only [outerOf, famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pa, pc, pd, add_zero, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.star_apply, Matrix.of_apply]
      by_cases hi : i = s <;> by_cases hj : j = s <;> norm_num [hi, hj]
    rw [e1, e2] at h
    have x1 := congrFun (congrFun h s) t
    have t1 : (outerOf [[a], []]).trace = n := by rw [o1]; simp [Matrix.trace]
    have pos : 0 < (outerOf [[a, c], [d]]).trace.re := by
      rw [o2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_pos (fun i _ => ?_) ⟨s, Finset.mem_univ _⟩
      by_cases hi : i = s <;> simp [hi]
    rw [rho, rho, Matrix.smul_apply, Matrix.smul_apply, t1, o1] at x1
    have x2 : outerOf [[a, c], [d]] s t = -1 := by rw [o2]; simp [st.symm]
    rw [x2] at x1
    have x3 := congrArg Complex.re x1
    simp only [Matrix.of_apply, smul_eq_mul, mul_one, Complex.natCast_re, mul_neg, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re] at x3
    have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast s.pos)
    have q := inv_pos.2 pos
    linarith

end APFSib.ItsOwnStates
