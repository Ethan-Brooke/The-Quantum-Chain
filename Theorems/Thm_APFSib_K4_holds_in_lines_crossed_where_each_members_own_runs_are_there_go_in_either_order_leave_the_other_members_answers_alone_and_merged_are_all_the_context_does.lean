/-
name: APFSib_K4_holds_in_lines_crossed_where_each_members_own_runs_are_there_go_in_either_order_leave_the_other_members_answers_alone_and_merged_are_all_the_context_does
title: K4 holds in lines crossed where each members own runs are there go in either order leave the other members answers alone and merged are all the context does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A form with m times n data rings is read as two members. The two are members of one context.
 Proved here: famNum_cons', famNum_app, famNum_with, famNum_pairs_is, pairs_settle, first_there, second_there, one_matrix_one_deed, first_iff, second_iff, num_firsts, num_seconds, runNum_firsts, runNum_seconds, K4_in_lines.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARunAtTheFirstMemberAndAtTheSecondAndK4InLinesCrossed
import Theorems.Thm_APFSib_Runs_merged_that_are_done_and_then_taken_back_leave_so_many_times_nothing_and_some_leave_most_rings_as_they_were_and_turn_the_others
import Theorems.Thm_APFSib_K3_holds_in_lines_crossed_with_the_way_back_the_group_of_turns_the_common_knock_as_the_rate_one_ring_turned_alone_and_what_turns_settle_to
import Definitions.Def_APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
import Definitions.Def_APFSib_TheWayBackOfMergedRunsALoopAndK3InLinesCrossed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.DrawnOccupant

variable {m n : ℕ} {eps : ℝ}

theorem famNum_cons' {k : ℕ} (o : Outs k) (L : List (Outs k)) : famNum (o :: L) = phases o + famNum L := by simp [famNum]

theorem famNum_app {k : ℕ} (L L' : List (Outs k)) : famNum (L ++ L') = famNum L + famNum L' := by simp [famNum]

theorem famNum_with (a : Outs m) (G : List (Outs n)) (i : Fin m) (j : Fin n) : famNum (G.map (across a)) (ringAt (i, j)) = phases a i * famNum G j := by
  induction G with
  | nil => simp [famNum]
  | cons b G ih => rw [List.map_cons, famNum_cons', famNum_cons', Pi.add_apply, Pi.add_apply, a_pair_reads_the_product, ih, mul_add]

/-- a family of pairs has the product of the two numbers -/
theorem famNum_pairs_is (F : List (Outs m)) (G : List (Outs n)) (i : Fin m) (j : Fin n) : famNum (pairs F G) (ringAt (i, j)) = famNum F i * famNum G j := by
  induction F with
  | nil => simp [pairs, famNum]
  | cons a F ih =>
    have e : pairs (a :: F) G = G.map (across a) ++ pairs F G := by simp [pairs]
    rw [e, famNum_app, famNum_cons', Pi.add_apply, Pi.add_apply, famNum_with, ih, add_mul]

/-- a matrix is settled by what it does to pairs -/
theorem pairs_settle (X Y : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (h : ∀ (a : Outs m) (b : Outs n), X *ᵥ phases (across a b) = Y *ᵥ phases (across a b)) : X = Y := by
  have fam : ∀ (F : List (Outs m)) (G : List (Outs n)), X *ᵥ famNum (pairs F G) = Y *ᵥ famNum (pairs F G) := fun F G => by
    have l : ∀ L : List (Outs (m * n)), (∀ o ∈ L, ∃ a b, o = across a b) → X *ᵥ famNum L = Y *ᵥ famNum L := fun L => by
      induction L with
      | nil => intro _; simp [famNum]
      | cons o L ih =>
        intro H
        obtain ⟨a, b, rfl⟩ := H o (by simp)
        rw [famNum_cons', mulVec_add, mulVec_add, h, ih fun o ho => H o (by simp [ho])]
    refine l _ fun o ho => ?_
    obtain ⟨a, _, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ho
    exact ⟨a, b, rfl⟩
  ext c r
  obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective r
  have e : famNum (pairs ((alone i).map data) ((alone j).map data)) = Pi.single (ringAt (i, j)) (4 : ℂ) := by
    funext q
    obtain ⟨⟨i', j'⟩, rfl⟩ := ringAt.surjective q
    rw [famNum_pairs_is, show famNum ((alone i).map data) = Pi.single i (-2) from number_alone i, show famNum ((alone j).map data) = Pi.single j (-2) from number_alone j]
    by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [h1, h2]
    norm_num
  have := congrFun (fam ((alone i).map data) ((alone j).map data)) c
  rw [e] at this
  simpa [mulVec, dotProduct_single] using this

theorem first_there (u : DataRun m) : AtFirst (n := n) u (crossing (firstRun n u.word)) ∧ does (crossing (firstRun n u.word)) = inFirst n (does u) := by
  refine ⟨fun x y z h => ?_, by rw [does_crossing, (a_members_run_in_the_context u.word ([] : List (RMove n))).1, does_eq]; rfl⟩
  rw [does_the_same (does_crossing _), h, ((the_members_runs_on_a_pair u.word ([] : List (RMove n))).1 _ _).1, ← u.does]

theorem second_there (v : DataRun n) : AtSecond (m := m) v (crossing (secondRun m v.word)) ∧ does (crossing (secondRun m v.word)) = inSecond m (does v) := by
  refine ⟨fun x y z h => ?_, by rw [does_crossing, (a_members_run_in_the_context ([] : List (RMove m)) v.word).2, does_eq]; rfl⟩
  rw [does_the_same (does_crossing _), h, ((the_members_runs_on_a_pair ([] : List (RMove m)) v.word).1 _ _).2, ← v.does]

/-- runs with one matrix do one thing to the data -/
theorem one_matrix_one_deed {u v : DataRun n} (h : does u = does v) (x : Settled' n) : data (crossed u.lines x) = data (crossed v.lines x) :=
  phases_tell _ _ (by rw [u.mat_does, v.mat_does, ← does_eq, ← does_eq, h])

theorem first_iff (u : DataRun m) (Uo : DataRun (m * n)) : AtFirst u Uo ↔ does Uo = inFirst n (does u) := by
  obtain ⟨a, b⟩ := first_there (n := n) u
  refine ⟨fun h => ?_, fun h x y z k => ?_⟩
  · rw [← b]
    refine pairs_settle _ _ fun p q => ?_
    obtain ⟨x, rfl⟩ := data_reads_anything p
    obtain ⟨y, rfl⟩ := data_reads_anything q
    obtain ⟨z, hz⟩ := data_reads_anything (across (data x) (data y))
    rw [← hz, does_eq, does_eq, ← DataRun.mat_does, ← DataRun.mat_does, h x y z hz, a x y z hz]
  · rw [one_matrix_one_deed (h.trans b.symm), a x y z k]

theorem second_iff (v : DataRun n) (V : DataRun (m * n)) : AtSecond v V ↔ does V = inSecond m (does v) := by
  obtain ⟨a, b⟩ := second_there (m := m) v
  refine ⟨fun h => ?_, fun h x y z k => ?_⟩
  · rw [← b]
    refine pairs_settle _ _ fun p q => ?_
    obtain ⟨x, rfl⟩ := data_reads_anything p
    obtain ⟨y, rfl⟩ := data_reads_anything q
    obtain ⟨z, hz⟩ := data_reads_anything (across (data x) (data y))
    rw [← hz, does_eq, does_eq, ← DataRun.mat_does, ← DataRun.mat_does, h x y z hz, a x y z hz]
  · rw [one_matrix_one_deed (h.trans b.symm), a x y z k]

theorem num_firsts {S : List (DataRun m)} {Z : List (DataRun (m * n))} (h : List.Forall₂ AtFirst S Z) : num Z = inFirst n (num S) := by
  induction h with
  | nil => simp [num]
  | cons a _ ih => rw [num_cons, num_cons, ih, map_add, (first_iff _ _).1 a]

theorem num_seconds {S : List (DataRun n)} {Z : List (DataRun (m * n))} (h : List.Forall₂ AtSecond S Z) : num Z = inSecond m (num S) := by
  induction h with
  | nil => simp [num]
  | cons a _ ih => rw [num_cons, num_cons, ih, map_add, (second_iff _ _).1 a]

theorem runNum_firsts (S : List (List (RMove m))) : APFSib.K2OnTheOccupant.runNum (S.map (firstRun n)) = inFirst n (APFSib.K2OnTheOccupant.runNum S) := by
  induction S with
  | nil => simp [APFSib.K2OnTheOccupant.runNum]
  | cons w S ih => 
    have c : ∀ (k : ℕ) (w : List (RMove k)) S, APFSib.K2OnTheOccupant.runNum (w :: S) = ract w + APFSib.K2OnTheOccupant.runNum S := fun k w S => by simp [APFSib.K2OnTheOccupant.runNum]
    rw [List.map_cons, c, c, ih, map_add, (a_members_run_in_the_context w ([] : List (RMove n))).1]

theorem runNum_seconds (S : List (List (RMove n))) : APFSib.K2OnTheOccupant.runNum (S.map (secondRun m)) = inSecond m (APFSib.K2OnTheOccupant.runNum S) := by
  induction S with
  | nil => simp [APFSib.K2OnTheOccupant.runNum]
  | cons w S ih => 
    have c : ∀ (k : ℕ) (w : List (RMove k)) S, APFSib.K2OnTheOccupant.runNum (w :: S) = ract w + APFSib.K2OnTheOccupant.runNum S := fun k w S => by simp [APFSib.K2OnTheOccupant.runNum]
    rw [List.map_cons, c, c, ih, map_add, (a_members_run_in_the_context ([] : List (RMove m)) w).2]

theorem K4_in_lines (he : 0 < eps) (hm : 2 ≤ m) (hn : 2 ≤ n) {C : ℝ} (hC : eps * (2 * (m * n : ℕ)) ≤ C) {T₁ : Outs m → DataRun m} (h₁ : MarksAll T₁) {T₂ : Outs n → DataRun n} (h₂ : MarksAll T₂)
    {T : Outs (m * n) → DataRun (m * n)} (hT : MarksAll T) : K4 m n eps C T₁ T₂ T := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2⟩, ⟨d1, d2, d3, d4⟩, ⟨⟨e1, e2⟩, e3, e4⟩, ⟨f1, f2⟩, g, ⟨h1, h2'⟩, i1, i2⟩ :=
    APFSib.TheMoverDrawn.K4_by_crossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he hm hn (testsOf T₁) (they_test h₁) (testsOf T₂) (they_test h₂) (testsOf T) (they_test hT)
  have mn : 2 ≤ m * n := le_trans hm (Nat.le_mul_of_pos_right m (by omega))
  have kn : ∀ k : ℕ, does (knock k) = Complex.I • 1 := fun k => (does_eq _).trans all_once_is_the_common_knock.1
  have no : ∀ k : ℕ, does (nothing : DataRun k) = 1 := fun k => (does_eq _).trans mat_nothing.1
  have order : ∀ (u : DataRun m) (v : DataRun n) (Uo V : DataRun (m * n)), AtFirst u Uo → AtSecond v V → ∀ z : Settled' (m * n), data (crossed Uo.lines (crossed V.lines z)) = data (crossed V.lines (crossed Uo.lines z)) := fun u v Uo V hU hV z => by
    refine phases_tell _ _ ?_
    rw [Uo.mat_does, V.mat_does, V.mat_does, Uo.mat_does, mulVec_mulVec, mulVec_mulVec, ← does_eq, ← does_eq, (first_iff u Uo).1 hU, (second_iff v V).1 hV, (c1 _ _).eq]
  have goes : ∀ (w : DataRun (m * n)) (z z' : Settled' (m * n)), data z = data z' → data (crossed w.lines z) = data (crossed w.lines z') := fun w z z' h => by rw [w.does, w.does, h]
  have mk : ∀ z z' : Settled' (m * n), data z = data z' → marks z = marks z' := fun z z' h => by simp [marks, h]
  refine
    { there := ⟨fun x y => data_reads_anything _, fun u => ⟨_, (first_there u).1⟩, fun v => ⟨_, (second_there v).1⟩⟩
      is_beside_one := ⟨first_iff, second_iff⟩
      told_as_alone := ⟨fun S S' Z Z' hS hS' => ?_, fun S S' Z Z' hS hS' => ?_⟩
      taken_back := ⟨fun u Uo h => ?_, fun v V h => ?_⟩
      nothing_is_nothing := ⟨(first_iff _ _).2 (by rw [no, no, d1]), (second_iff _ _).2 (by rw [no, no, d2])⟩
      one_knock := ⟨(first_iff _ _).2 (by rw [kn, kn, e1]), (second_iff _ _).2 (by rw [kn, kn, e2])⟩
      either_order := order
      everything := ⟨?_, fun Z => ?_⟩
      one_bill := fun u v Uo V w hU hV z => ?_
      as_if_alone := ⟨fun L F G Q hQ hG S Z h => ?_, fun L F G Q hQ hF S Z h => ?_⟩
      no_word_across := ⟨fun L Q v V S Z hV h => ?_, fun L Q u Uo S Z hU h => ?_⟩ }
  · rw [same_iff he h₁, same_iff he hT, num_firsts hS, num_firsts hS', b1.eq_iff]
  · rw [same_iff he h₂, same_iff he hT, num_seconds hS, num_seconds hS', b2.eq_iff]
  · rw [first_iff, does_goBack, does_goBack, (first_iff u Uo).1 h, b3]
  · rw [second_iff, does_goBack, does_goBack, (second_iff v V).1 h, b4]
  · rw [eq_top_iff, ← f1]
    refine Algebra.adjoin_le ?_
    have al : ∀ (k : ℕ) (f : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (A : Subalgebra ℝ (Matrix (Fin (m * n)) (Fin (m * n)) ℂ)),
        Algebra.adjoin ℝ (Set.range (does (n := k))) = ⊤ → (∀ u : DataRun k, f (does u) ∈ A) → ∀ X, f X ∈ A := fun k f A top hf X => by
      have hX : X ∈ Algebra.adjoin ℝ (Set.range (does (n := k))) := top ▸ Algebra.mem_top
      induction hX using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨u, rfl⟩ := hx; exact hf u
      | algebraMap r =>
        have : f (algebraMap ℝ _ r) = algebraMap ℝ _ r := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_one]
        rw [this]; exact A.algebraMap_mem r
      | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
    rintro _ (⟨X, rfl⟩ | ⟨X, rfl⟩)
    · exact al m (inFirst n) _ (K3_in_lines he hm h₁).generated (fun u => Algebra.subset_adjoin (.inl ⟨u, _, (first_there u).1, (first_there u).2⟩)) X
    · exact al n (inSecond m) _ (K3_in_lines he hn h₂).generated (fun v => Algebra.subset_adjoin (.inr ⟨v, _, (second_there v).1, (second_there v).2⟩)) X
  · obtain ⟨S, hS, e⟩ := f2 Z
    have go : ∀ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w w', s = firstRun n w ++ secondRun m w') →
        ∃ S' : List (DataRun (m * n)), (∀ s ∈ S', ∃ (u : DataRun m) (v : DataRun n) (Uo V : DataRun (m * n)), AtFirst u Uo ∧ AtSecond v V ∧ s = V.andThen Uo) ∧ num S' = APFSib.K2OnTheOccupant.runNum S := fun S => by
      induction S with
      | nil => exact fun _ => ⟨[], by simp, by simp [num, APFSib.K2OnTheOccupant.runNum]⟩
      | cons s S ih =>
        intro H
        obtain ⟨S', h1, h2⟩ := ih fun s hs => H s (by simp [hs])
        obtain ⟨w, w', rfl⟩ := H s (by simp)
        obtain ⟨Uo, hU⟩ := (⟨_, (first_there (n := n) (crossing w)).1⟩ : ∃ Uo : DataRun (m * n), AtFirst (crossing w) Uo)
        obtain ⟨V, hV⟩ := (⟨_, (second_there (m := m) (crossing w')).1⟩ : ∃ V : DataRun (m * n), AtSecond (crossing w') V)
        refine ⟨V.andThen Uo :: S', fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.1 hs with rfl | hs
          · exact ⟨_, _, Uo, V, hU, hV, rfl⟩
          · exact h1 s hs
        · have c : APFSib.K2OnTheOccupant.runNum ((firstRun n w ++ secondRun m w') :: S) = ract (firstRun n w ++ secondRun m w') + APFSib.K2OnTheOccupant.runNum S := by simp [APFSib.K2OnTheOccupant.runNum]
          rw [num_cons, h2, c, does_andThen, (first_iff _ _).1 hU, (second_iff _ _).1 hV, does_crossing, does_crossing, APFSib.K2Readout.ract_append, a1, a2]
    obtain ⟨S', h1, h2⟩ := go S hS
    exact ⟨S', h1, h2.trans e⟩
  · have o := goes w _ _ (order u v Uo V hU hV z)
    have k := mk _ _ o
    have g : ∀ (ρ : Rule (m * n)) (us : List (DataRun (m * n))), ∃ t, Goes ρ (trial us z) (z, ∅) t := fun ρ us => by obtain ⟨K, h⟩ := a_trial_goes ρ us z; exact ⟨_, h⟩
    have d : drawnIn (trial [V, Uo, w] z) = drawnIn (trial [Uo, V, w] z) := by rw [drawn_in_a_trial, drawn_in_a_trial]; exact k
    exact ⟨fun ρ => ⟨g ρ _, g ρ _⟩, d, by rw [billOf, billOf, d], fun w' => (no_bill_is_more he.le _).trans (by exact_mod_cast hC)⟩
  · rw [shareOne_twin hT (S' := (words S).map (firstRun n)) (by rw [num_firsts h, runNum_firsts, num_eq]), hQ, shareOne_eq h₁]
    exact h1 L _ _ hG _
  · rw [shareOne_twin hT (S' := (words S).map (secondRun m)) (by rw [num_seconds h, runNum_seconds, num_eq]), hQ, shareOne_eq h₂]
    exact h2' L _ _ hF _
  · have e : (after [V] Q).map data = (Q.map data).map (doneTo (holdsOf (secondRun m v.word))) := by
      rw [after_twin (S' := [secondRun m v.word]) (by simp [(second_iff v V).1 hV, a2, does_eq, DataRun.mat])]; simp [endsAfter]
    rw [shareOne_twin hT (S' := (words S).map (firstRun n)) (by rw [num_firsts h, runNum_firsts, num_eq]), shareOne_twin hT (S' := (words S).map (firstRun n)) (by rw [num_firsts h, runNum_firsts, num_eq]), e]
    exact i1 L _ _ _
  · have e : (after [Uo] Q).map data = (Q.map data).map (doneTo (holdsOf (firstRun n u.word))) := by
      rw [after_twin (S' := [firstRun n u.word]) (by simp [(first_iff u Uo).1 hU, a1, does_eq, DataRun.mat])]; simp [endsAfter]
    rw [shareOne_twin hT (S' := (words S).map (secondRun m)) (by rw [num_seconds h, runNum_seconds, num_eq]), shareOne_twin hT (S' := (words S).map (secondRun m)) (by rw [num_seconds h, runNum_seconds, num_eq]), e]
    exact i2 L _ _ _

end APFSib.Lines
