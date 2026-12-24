/-
name: APFSib_K3_holds_in_lines_crossed_with_the_way_back_the_group_of_turns_the_common_knock_as_the_rate_one_ring_turned_alone_and_what_turns_settle_to
title: K3 holds in lines crossed with the way back the group of turns the common knock as the rate one ring turned alone and what turns settle to
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A loop is runs merged that, done and then taken back, are so many times nothing. What it does, over that many, is its turn.
 Proved here: goBack_brings_back, does_goBack, num_goBack, loop_iff, loop_is, turns_eq, turns_are_a_group, onRing_is, turn_goBack, what_settles, K3_in_lines.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheWayBackOfMergedRunsALoopAndK3InLinesCrossed
import Theorems.Thm_APFSib_Runs_merged_that_are_done_and_then_taken_back_leave_so_many_times_nothing_and_some_leave_most_rings_as_they_were_and_turn_the_others
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_K2_holds_in_lines_crossed_and_runs_merged_that_nothing_tells_apart_are_those_with_one_matrix_and_a_share_of_whole_bills_is_a_state_read_on_an_effect
import Definitions.Def_APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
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

theorem goBack_brings_back (u : DataRun n) (x : Settled' n) : crossed (goBack u).lines (crossed u.lines x) = x ∧ crossed u.lines (crossed (goBack u).lines x) = x :=
  (there_is_a_way_back u).choose_spec x

/-- and so it is the adjoint -/
theorem does_goBack (u : DataRun n) : does (goBack u) = (does u)ᴴ := by
  rw [does_eq, does_eq]
  have a : u.mat * (goBack u).mat = 1 := settled_by_the_readings _ _ fun o => by
    obtain ⟨x, rfl⟩ := data_reads_anything o
    rw [← mulVec_mulVec, ← (goBack u).mat_does, ← u.mat_does, (goBack_brings_back u x).2, one_mulVec]
  have b : u.matᴴ * u.mat = 1 := ract_unitary _
  calc (goBack u).mat = u.matᴴ * u.mat * (goBack u).mat := by rw [b, one_mul]
    _ = u.matᴴ := by rw [Matrix.mul_assoc, a, mul_one]

theorem num_goBack (S : List (DataRun n)) : num (S.map goBack) = (num S)ᴴ := by
  induction S with
  | nil => simp [num]
  | cons u S ih => rw [List.map_cons, num_cons, num_cons, ih, does_goBack, conjTranspose_add]

theorem loop_iff (he : 0 < eps) (hT : MarksAll T) (L : ℕ) (S : List (DataRun n)) : Loop eps T L S ↔ 1 ≤ L ∧ (num S)ᴴ * num S = ((L : ℝ) * L) • 1 := by
  have sq : num (List.replicate (L * L) (nothing : DataRun n)) = ((L : ℝ) * L) • 1 := by
    rw [words_nothing]; ext i j; simp [Matrix.smul_apply]
  rw [Loop, same_iff he hT, same_iff he hT, num_andThen, num_andThen, num_goBack, sq]
  refine and_congr_right fun hL => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have ne : ((L : ℝ) * L) ≠ 0 := mul_self_ne_zero.2 (by exact_mod_cast (by omega : L ≠ 0))
  have a : (((L : ℝ) * L)⁻¹ • (num S)ᴴ) * num S = 1 := by rw [smul_mul_assoc, h, smul_smul, inv_mul_cancel₀ ne, one_smul]
  have b := mul_eq_one_comm.1 a
  rw [mul_smul_comm] at b
  rw [← b, smul_smul, mul_inv_cancel₀ ne, one_smul]

theorem loop_is (he : 0 < eps) (hT : MarksAll T) {L : ℕ} {S : List (DataRun n)} {S' : List (List (RMove n))} (h : num S = APFSib.K2OnTheOccupant.runNum S') : Loop eps T L S ↔ LoopNum L S' := by
  rw [loop_iff he hT, LoopNum, h]

theorem turns_eq (he : 0 < eps) (hT : MarksAll T) : turns eps T = LoopTurns n := by
  ext V
  refine ⟨fun ⟨L, S, h, e⟩ => ⟨L, words S, (loop_is he hT (num_eq S)).1 h, by rw [← turn_eq (num_eq S)]; exact e⟩, fun ⟨L, S, h, e⟩ => ?_⟩
  obtain ⟨S', hS⟩ := twin S
  exact ⟨L, S', (loop_is he hT (twin_num hS).1).2 h, by rw [turn_eq (twin_num hS).1]; exact e⟩

/-- the turns that loops make, as a group of unitary maps -/
theorem turns_are_a_group (he : 0 < eps) (hT : MarksAll T) : ∃ H : Subgroup (UN n), ∀ V : UN n, V ∈ H ↔ (V : Mt n) ∈ turns eps T :=
  ⟨loopGroup n, fun V => by rw [turns_eq he hT]; exact ⟨fun ⟨L, S, a, b⟩ => ⟨L, S, a, b.symm⟩, fun ⟨L, S, a, b⟩ => ⟨L, S, a, b.symm⟩⟩⟩

theorem onRing_is (r : Fin n) (H : Subgroup (UN n)) (hH : H ≤ keepsRing r) (s : Seqs H) :
    ((at_ H s : UN n) : Mt n) *ᵥ Pi.single r 1 = (onRing r H hH s : ℂ) • Pi.single r 1 := kept_at r hH s

theorem turn_goBack (L : ℕ) (S : List (DataRun n)) : turn L (S.map goBack) = (turn L S)ᴴ := by rw [turn, turn, num_goBack, conjTranspose_smul, star_trivial]

/-- **the circle, exactly,** and every unitary map -/
theorem what_settles (a3 : ∀ V : Mt n, V ∈ LoopTurns n ↔ ∃ V' ∈ loopGroup n, (V' : Mt n) = V)
    (f1 : ∀ r : Fin n, closure {z : ℂ | turnOne r z ∈ LoopTurns n} = Metric.sphere 0 1) (f3 : closure (LoopTurns n) = {V : Mt n | Vᴴ * V = 1})
    (c1 : ∀ (r : Fin n) (P : Fam n), shown (number P r) = signed r P) :
    let H := loopGroup n
    Nonempty ((Seqs H ⧸ (at_ H).ker) ≃* UN n) ∧
    (∀ s t : Seqs H, at_ H s = at_ H t ↔ ∀ o p : Outs n, Tendsto (fun k => table n (s.1 k : Mt n) o p - table n (t.1 k : Mt n) o p) atTop (𝓝 0)) ∧
    ∀ r : Fin n, (∃ φ : Seqs (H ⊓ keepsRing r) →* Circle, (∀ s : Seqs (H ⊓ keepsRing r), (at_ _ s : Mt n) *ᵥ (Pi.single r 1 : Fin n → ℂ) = (φ s : ℂ) • (Pi.single r 1 : Fin n → ℂ)) ∧
        Nonempty ((Seqs (H ⊓ keepsRing r) ⧸ φ.ker) ≃* specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s, s ∈ φ.ker ↔ ∀ P : Fam n, Tendsto (fun k => shown (((s.1 k : Mt n) *ᵥ number P) r)) atTop (𝓝 (signed r P))) ∧
      ∃ φ : Seqs (H ⊓ turnsOnly r) →* Circle, (∀ s, (at_ _ s : Mt n) = turnOne r (φ s)) ∧ Nonempty ((Seqs (H ⊓ turnsOnly r) ⧸ φ.ker) ≃* specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s, s ∈ φ.ker ↔ ∀ o p : Outs n, Tendsto (fun k => table n (s.1 k : Mt n) o p - table n 1 o p) atTop (𝓝 0) := by
  intro H
  have tc : ∀ o p : Outs n, Continuous fun M : Mt n => table n M o p := fun o p =>
    LinearMap.continuous_of_finiteDimensional ((LinearMap.proj p ∘ₗ LinearMap.proj o : (Outs n → Outs n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ table n)
  -- two limits are one exactly when the tables come together
  have tables : ∀ (x : ℕ → Mt n) (y : ℕ → Mt n) (V W : Mt n), Tendsto x atTop (𝓝 V) → Tendsto y atTop (𝓝 W) →
      (V = W ↔ ∀ o p : Outs n, Tendsto (fun k => table n (x k) o p - table n (y k) o p) atTop (𝓝 0)) := fun x y V W hx hy => by
    have l : ∀ o p : Outs n, Tendsto (fun k => table n (x k) o p - table n (y k) o p) atTop (𝓝 (table n V o p - table n W o p)) := fun o p =>
      (((tc o p).tendsto V).comp hx).sub (((tc o p).tendsto W).comp hy)
    refine ⟨fun h o p => ?_, fun h => the_table_tells_turns_apart (funext fun o => funext fun p => ?_)⟩
    · have := l o p; rwa [h, sub_self] at this
    · exact sub_eq_zero.1 (tendsto_nhds_unique (l o p) (h o p))
  have lim : ∀ (K : Subgroup (UN n)) (s : Seqs K), Tendsto (fun k => ((s.1 k : UN n) : Mt n)) atTop (𝓝 ((at_ K s : UN n) : Mt n)) := fun K s => tendsto_subtype_rng.1 (at_spec K s)
  -- every unitary map is where some sequence of turns settles
  have onto : Function.Surjective (at_ H) := fun V => at_onto H V (by
    have : (V : Mt n) ∈ closure (LoopTurns n) := f3 ▸ mem_unitaryGroup_iff'.1 V.2
    obtain ⟨x, hx, l⟩ := mem_closure_iff_seq_limit.1 this
    choose y hy e using fun k => (a3 (x k)).1 (hx k)
    exact mem_closure_iff_seq_limit.2 ⟨y, hy, tendsto_subtype_rng.2 (by simpa only [e] using l)⟩)
  -- and every point of the circle, for one ring turned alone
  have one : ∀ (r : Fin n) (z : Circle), ∃ s : Seqs (H ⊓ turnsOnly r), ((at_ _ s : UN n) : Mt n) = turnOne r z := fun r z => by
    have hz : (z : ℂ) ∈ closure {z : ℂ | turnOne r z ∈ LoopTurns n} := by rw [f1 r]; exact z.2
    obtain ⟨x, hx, l⟩ := mem_closure_iff_seq_limit.1 hz
    choose y hy e using fun k => (a3 _).1 (hx k)
    have cont : Continuous fun z : ℂ => (turnOne r z : Mt n) := by
      refine continuous_matrix fun i j => ?_
      by_cases h : i = j
      · subst h
        by_cases h' : i = r
        · simpa [turnOne, h'] using continuous_id'
        · simp [turnOne, h', continuous_const]
      · simp [turnOne, h, continuous_const]
    have lm : Tendsto (fun k => ((y k : UN n) : Mt n)) atTop (𝓝 (turnOne r z)) := by simp only [e]; exact (cont.tendsto _).comp l
    have un : (turnOne r z : Mt n) ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff']
      have : (turnOne r z : Mt n) ∈ closure (LoopTurns n) := mem_closure_iff_seq_limit.2 ⟨_, fun k => (a3 _).2 ⟨y k, hy k, rfl⟩, lm⟩
      rw [f3] at this; exact this
    let s : Seqs (H ⊓ turnsOnly r) := ⟨y, fun k => ⟨hy k, x k, e k⟩, ⟨_, un⟩, tendsto_subtype_rng.2 lm⟩
    exact ⟨s, tendsto_nhds_unique (lim _ s) lm⟩
  have iso : ∀ (K : Subgroup (UN n)) (φ : Seqs K →* Circle), Function.Surjective φ → Nonempty ((Seqs K ⧸ φ.ker) ≃* specialOrthogonalGroup (Fin 2) ℝ) := fun K φ h =>
    ⟨(QuotientGroup.quotientKerEquivOfSurjective φ h).trans circle_is_the_rotations⟩
  have entry : ∀ (r : Fin n) (z : ℂ), (turnOne r z : Mt n) r r = z := fun r z => by simp [turnOne]
  refine ⟨⟨QuotientGroup.quotientKerEquivOfSurjective _ onto⟩, fun s t => Subtype.ext_iff.trans (tables _ _ _ _ (lim H s) (lim H t)), fun r => ⟨?_, ?_⟩⟩
  · have le : H ⊓ keepsRing r ≤ keepsRing r := inf_le_right
    refine ⟨onRing r _ le, onRing_is r _ le, iso _ _ fun z => ?_, fun s => ?_⟩
    · obtain ⟨s, hs⟩ := one r z
      let t : Seqs (H ⊓ keepsRing r) := ⟨s.1, fun k => ⟨(s.2.1 k).1, turnsOnly_keeps r (s.2.1 k).2⟩, s.2.2⟩
      refine ⟨t, ?_⟩
      ext
      show ((at_ _ t : UN n) : Mt n) r r = z
      rw [show ((at_ _ t : UN n) : Mt n) = ((at_ _ s : UN n) : Mt n) from tendsto_nhds_unique (lim _ t) (lim _ s), hs, entry]
    · -- what a limit that keeps ring `r` does to a number, read on ring `r`
      have row : ∀ v : Fin n → ℂ, (((at_ _ s : UN n) : Mt n) *ᵥ v) r = (onRing r _ le s : ℂ) * v r := fun v => by
        obtain ⟨w, hw⟩ := (keepsRing r).inv_mem (⟨_, onRing_is r _ le s⟩ : at_ _ s ∈ keepsRing r)
        have zero : ∀ a, a ≠ r → ((at_ _ s : UN n) : Mt n) r a = 0 := fun a ha => by
          have : (((at_ _ s : UN n) : Mt n)ᴴ *ᵥ Pi.single r 1) a = (w • Pi.single r 1 : Fin n → ℂ) a := congrFun hw a
          simpa [ha] using this
        rw [mulVec, dotProduct, Finset.sum_eq_single r (fun a _ ha => by rw [zero a ha, zero_mul]) (by simp)]; rfl
      have lm : ∀ P : Fam n, Tendsto (fun k => shown ((((s.1 k : UN n) : Mt n) *ᵥ number P) r)) atTop (𝓝 (shown ((onRing r _ le s : ℂ) * number P r))) := fun P => by
        rw [← row]
        have c : Continuous fun M : Mt n => shown ((M *ᵥ number P) r) := by
          have : Continuous fun M : Mt n => (M *ᵥ number P) r := (continuous_apply r).comp (Continuous.matrix_mulVec continuous_id continuous_const)
          exact (Complex.continuous_re.comp this).sub (Complex.continuous_im.comp this)
        exact (c.tendsto _).comp (lim _ s)
      rw [MonoidHom.mem_ker]
      refine ⟨fun h P => ?_, fun h => ?_⟩
      · have := lm P; rw [h] at this; simpa [c1] using this
      · have e : ∀ P : Fam n, shown ((onRing r _ le s : ℂ) * number P r) = shown (number P r) := fun P => by rw [c1]; exact tendsto_nhds_unique (lm P) (h P)
        have h1 := e [restOf fun _ => true]
        have h2 := e [restOf fun i => !i.2]
        simp only [number_one, data_restOf, phases, ph, shown] at h1 h2
        simp at h1 h2
        ext
        apply Complex.ext
        · simp; linarith
        · simp; linarith
  · have le : H ⊓ turnsOnly r ≤ keepsRing r := inf_le_right.trans (turnsOnly_keeps r)
    have is : ∀ s : Seqs (H ⊓ turnsOnly r), ((at_ _ s : UN n) : Mt n) = turnOne r (onRing r _ le s) := fun s => by
      ext a b
      have la : Tendsto (fun k => ((s.1 k : UN n) : Mt n) a b) atTop (𝓝 (((at_ _ s : UN n) : Mt n) a b)) := ((continuous_apply_apply a b).tendsto _).comp (lim _ s)
      show _ = (turnOne r (((at_ _ s : UN n) : Mt n) r r) : Mt n) a b
      by_cases h : a = r ∧ b = r
      · obtain ⟨rfl, rfl⟩ := h; rw [entry]
      · have c : ∀ z : ℂ, (turnOne r z : Mt n) a b = (1 : Mt n) a b := fun z => by
          by_cases h' : a = b
          · subst h'; have : a ≠ r := fun e => h ⟨e, e⟩; simp [turnOne, this]
          · simp [turnOne, h']
        rw [c]
        refine tendsto_nhds_unique la ?_
        have : (fun k => ((s.1 k : UN n) : Mt n) a b) = fun _ => (1 : Mt n) a b := funext fun k => by obtain ⟨z, hz⟩ := (s.2.1 k).2; rw [hz, c]
        rw [this]; exact tendsto_const_nhds
    refine ⟨onRing r _ le, is, iso _ _ fun z => ?_, fun s => ?_⟩
    · obtain ⟨s, hs⟩ := one r z
      refine ⟨s, ?_⟩
      ext
      show ((at_ _ s : UN n) : Mt n) r r = z
      rw [hs, entry]
    · rw [MonoidHom.mem_ker, ← tables _ (fun _ => 1) _ 1 (lim _ s) tendsto_const_nhds, is s]
      refine ⟨fun h => by rw [h]; simp [turnOne], fun h => ?_⟩
      ext
      have := congrFun (congrFun h r) r
      rw [entry] at this; simpa using this

theorem K3_in_lines (he : 0 < eps) (hn : 2 ≤ n) (hT : MarksAll T) : K3 eps T := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  have ht := they_test hT
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, c, d, ⟨e1, e2⟩, ⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3⟩, h, ⟨i1, i2⟩, ⟨j1, j2, j3⟩, k, l, m⟩, ⟨n1, n2, n3, n4⟩, o, ⟨p1, p2⟩, q, rr, ss⟩ :=
    APFSib.TheMoverDrawn.K3_by_crossings ⟨eps, he.le⟩ (testsOf T) ht he hn
  have k2 := K2_in_lines he le_rfl hn hT
  have te := turns_eq (n := n) he hT
  refine
    { loops := loop_iff he hT
      there_and_back := goBack_brings_back
      a_group := ?_
      back_is := fun L S hS => ?_
      faithful := b2
      rate := fun r P => ?_
      two_counts := fun r => ?_
      one_alone_is_seen := fun r z hz L S hS hz' => ?_
      one_turn := fun L L' S S' hL hL' => ?_
      near_all := ?_
      of_one_piece := ?_
      carried_over := fun r s L S hS c hc z => ?_
      common_goes_with_all := ⟨fun z L Z hZ hL S => ?_, fun u x => ?_⟩
      the_knock := ?_
      generated := ?_
      common_turn := fun z L S hS hz => ?_
      a_table := fun L S e x => ?_
      settled := ?_
      how_fine := ⟨fun u hu N hN => ?_, fun r L S hS z hz => ?_⟩
      one_run := fun L S hS => ?_
      rate_along_loops := fun r => ?_
      reference_turned := fun L₀ L h₀ h1 z₀ z hz₀ hz A B hA hB => ?_ }
  · obtain ⟨H, hH⟩ := turns_are_a_group (n := n) he hT
    exact ⟨H, hH, fun V hV => by rw [te] at hV; obtain ⟨V', _, h⟩ := (a3 V).1 hV; exact ⟨V', h⟩⟩
  · have g := b1 L (words S) ((loop_is he hT (num_eq S)).1 hS)
    have b : turnOf L (back (words S)) = turn L (S.map goBack) := by rw [g.1, turn_goBack, turn_eq (num_eq S)]
    rw [b, ← turn_eq (num_eq S)] at g; exact g
  · have g := (c r).1 (P.map data)
    rw [signed, after_knock]
    refine ⟨g.1, g.2.1, ?_⟩
    have := g.2.2; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this; exact this
  · refine ⟨fun P Q => ?_, ?_⟩
    · simp only [signed, after_knock]; exact (c r).2.1 _ _
    · obtain ⟨p, q, h1, h2⟩ := (c r).2.2.2
      obtain ⟨x, rfl⟩ := data_reads_anything p
      obtain ⟨y, rfl⟩ := data_reads_anything q
      exact ⟨x, y, h1, by simp only [signed, after_knock]; exact h2⟩
  · obtain ⟨P, w, h⟩ := d r z hz L (words S) ((loop_is he hT (num_eq S)).1 hS) (by rw [← turn_eq (num_eq S)]; exact hz')
    obtain ⟨P', rfl⟩ := read_off P
    exact ⟨P', crossing w, by rw [shareOne_twin hT (num_crossing w), shareOne_twin hT (num_crossing w), data_after]; exact h⟩
  · rw [same_iff he hT, num_copies_is, num_copies_is, num_of_turn hL S, num_of_turn hL' S', smul_smul, smul_smul, mul_comm (L' : ℝ)]
    have ne : (L : ℝ) * L' ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : L ≠ 0)) (by exact_mod_cast (by omega : L' ≠ 0))
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ ne h⟩
  · have sec : ∀ r : Fin n, {z : ℂ | ∃ V ∈ turns eps T, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = {z | SectorTurn r z} := fun r => by
      rw [te]; ext z; exact ⟨fun ⟨V, ⟨L, S, h, e⟩, k⟩ => ⟨L, S, h, by rw [e]; exact k⟩, fun ⟨L, S, h, e⟩ => ⟨_, ⟨L, S, h, rfl⟩, e⟩⟩
    exact ⟨fun r => by rw [sec, te]; exact f1 r, by rw [te]; exact f3, f4⟩
  · have sec : ∀ r : Fin n, {z : ℂ | ∃ V ∈ turns eps T, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = {z | SectorTurn r z} := fun r => by
      rw [te]; ext z; exact ⟨fun ⟨V, ⟨L, S, h, e⟩, k⟩ => ⟨L, S, h, by rw [e]; exact k⟩, fun ⟨L, S, h, e⟩ => ⟨_, ⟨L, S, h, rfl⟩, e⟩⟩
    rw [te]; exact ⟨fun r => by rw [← te, sec]; exact g1 r, g2, g3⟩
  · have hS' := (loop_is he hT (num_eq S)).1 hS
    have b : turnOf L (back (words S)) = turn L (S.map goBack) := by rw [(b1 L _ hS').1, turn_goBack, turn_eq (num_eq S)]
    have := h r s L (words S) hS' c (by rw [← turn_eq (num_eq S)]; exact hc) z
    rwa [b, ← turn_eq (num_eq S)] at this
  · rw [same_iff he hT, num_andThen, num_andThen, num_of_turn hL Z, hZ]; simp
  · rw [all_once_is_the_common_knock.2]
    exact u.hold.knock x (crossed (knock n).lines x) (all_once_is_the_common_knock.2 x)
  · have one : reading n (MonoidAlgebra.of ℝ _ (knock n)) = Complex.I • 1 := by
      rw [MonoidAlgebra.of_apply, read_single, one_smul, does_eq]; exact all_once_is_the_common_knock.1
    have bk : reading n (MonoidAlgebra.of ℝ _ (goBack (knock n))) = -(Complex.I • 1) := by
      rw [MonoidAlgebra.of_apply, read_single, one_smul, does_goBack, does_eq, all_once_is_the_common_knock.1, conjTranspose_smul]; simp
    have lo := k2.every_matrix.2
    refine ⟨one, fun X => (lo _).1 ?_, (lo _).1 ?_, (lo _).1 ?_, fun X => ?_⟩
    · rw [map_sub, map_mul, map_mul, one]; simp
    · rw [map_add, map_mul, one, map_one]; simp [smul_smul]
    · rw [map_add, one, bk]; simp
    · rw [map_mul, one, smul_mul_assoc, one_mul]
  · rw [eq_top_iff, ← j1]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨crossing [k], by rw [does_crossing]; simp [ract]⟩
  · obtain ⟨u, v⟩ := l z L (words S) ((loop_is he hT (num_eq S)).1 hS) (by rw [← turn_eq (num_eq S)]; exact hz)
    refine ⟨fun N hN P hP Q => ?_, fun hz1 => ?_⟩
    · rw [shareOne_eq hT, shareOne_eq hT, data_after]; exact u N hN _ hP _
    · obtain ⟨o, p, h⟩ := v hz1
      obtain ⟨e, rfl⟩ := data_reads_anything o
      obtain ⟨x, rfl⟩ := data_reads_anything p
      refine ⟨e, x, ?_⟩
      rw [score_is, score_twin hT (S := reference n L) (by rw [words_nothing, num_reference])]; exact h
  · rw [turn_eq (num_eq S), score_is]; exact n1 L (words S) (data e) (data x)
  · refine ⟨loopGroup n, fun V => ?_, what_settles a3 (fun r => (f1 r).2) f3 fun r P => ?_⟩
    · rw [te]; exact ⟨fun h => (a3 V).2 ⟨V, h, rfl⟩, fun h => by obtain ⟨V', h', e⟩ := (a3 V).1 h; rwa [Subtype.ext e] at h'⟩
    · have := ((c r).1 (P.map data)).2.2; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this; exact this
  · obtain ⟨L, S, z, h1, h2, h3, h4, h5, h6⟩ := p1 u hu N hN
    obtain ⟨S', hS'⟩ := twin S
    have t := twin_num hS'
    refine ⟨L, S', z, (loop_is he hT t.1).2 h1, by rw [turn_eq t.1]; exact h2, h3, by rw [t.2]; exact h4, h5, fun w hw => ?_⟩
    have : does w ∈ S.map ract := hS' ▸ List.mem_map_of_mem hw
    obtain ⟨w', hw', e⟩ := List.mem_map.1 this
    obtain ⟨k, hk⟩ := h6 w' hw'
    exact ⟨k, by rw [← e, hk]⟩
  · have := p2 r L (words S) ((loop_is he hT (num_eq S)).1 hS) z (by rw [← turn_eq (num_eq S)]; exact hz)
    have hl : (words S).length = S.length := by simp [words]
    rwa [hl] at this
  · have hq := q L (words S) ((loop_is he hT (num_eq S)).1 hS)
    have hl : (words S).length = S.length := by simp [words]
    rw [hl] at hq
    obtain ⟨W, w1, w2, _⟩ := hq
    refine ⟨crossing W, fun x z hz => ⟨?_, ?_⟩⟩
    · rw [does_the_same (does_crossing W), hz, (w1 _).1, data_after]; rfl
    · rw [does_the_same (w := rwalkBack W) (by rw [does_goBack, does_crossing, the_adjoint_of_a_runs_matrix_is_its_walk_back]), hz, (w2 _).1]
      refine (after_twin ?_ [x]).symm
      simp only [back, words, List.map_map]
      exact List.map_congr_left fun u _ => by
        show does (goBack u) = ract (rwalkBack u.word)
        rw [does_goBack, does_eq, ← the_adjoint_of_a_runs_matrix_is_its_walk_back]; rfl
  · obtain ⟨u, v, P, Q, h1, h2, h3, h4⟩ := rr r
    refine ⟨fun k => ?_, fun P => ?_, ?_⟩
    · obtain ⟨L, S, h, e⟩ := u k; exact ⟨_, by rw [te]; exact ⟨L, S, h, rfl⟩, e⟩
    · rw [show signed r (after [knock n] P) = signedCount r ((P.map data).map cknock) from by rw [signed, after_knock]]; exact v _
    · obtain ⟨P', rfl⟩ := read_off P
      obtain ⟨Q', rfl⟩ := read_off Q
      exact ⟨P', Q', h1, h2, by rw [signed, after_knock]; exact h3, by rw [signed, after_knock]; exact h4⟩
  · rw [← ss L₀ L h₀ h1 z₀ z hz₀ hz A B hA hB]
    have cr : ∀ P : Fam n, (bothCrossed A B P).map data = (bothTurned A B (P.map fun x => TheMoverDrawn.reads x.1)).map readAgainst := fun P => by
      simp only [bothCrossed, bothTurned, List.map_flatMap, List.map_map]
      exact List.flatMap_congr fun a _ => List.flatMap_congr fun b _ => List.map_congr_left fun x _ => both_do a b x
    have mn : ∀ (k : ℕ) (P : Fam n), (many' k P).map data = times k ((P.map fun x => TheMoverDrawn.reads x.1).map readAgainst) := fun k P => by
      rw [many', times, List.map_flatten, List.map_replicate, List.map_map]; rfl
    refine ⟨fun h P E S => ?_, fun h P E S => ?_⟩
    · obtain ⟨P', hP⟩ : ∃ P' : Fam n, P'.map (fun x => TheMoverDrawn.reads x.1) = P := by
        have rd : ∀ o : Outs (n + 1), ∃ x : Settled' n, TheMoverDrawn.reads x.1 = o := TheMoverDrawn.byCrossings.every n
        choose g hg using rd
        exact ⟨P.map g, by rw [List.map_map]; exact (List.map_congr_left fun o _ => hg o).trans (List.map_id _)⟩
      obtain ⟨E', rfl⟩ := read_off E
      obtain ⟨S', hS'⟩ := twin S
      have := h P' E' S'
      rwa [score_twin hT (twin_num hS').1, score_twin hT (twin_num hS').1, cr, mn, hP] at this
    · rw [score_is, score_is, cr, mn]; exact h _ _ _

end APFSib.Lines
