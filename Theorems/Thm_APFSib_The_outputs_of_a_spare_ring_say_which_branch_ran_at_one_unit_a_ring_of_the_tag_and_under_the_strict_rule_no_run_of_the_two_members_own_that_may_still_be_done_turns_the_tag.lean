/-
name: APFSib_The_outputs_of_a_spare_ring_say_which_branch_ran_at_one_unit_a_ring_of_the_tag_and_under_the_strict_rule_no_run_of_the_two_members_own_that_may_still_be_done_turns_the_tag
title: The outputs of a spare ring say which branch ran at one unit a ring of the tag and under the strict rule no run of the two members own that may still be done turns the tag
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The tag is turned by half turns only, and the other member keeps one ring spare. Before the record a run of the tag can tell the branches together from the branches kept apart. After it no run that may still be done can, where the pair has the two members' own runs for steps.
 Proved here: one_of_two, the_record_costs_the_same, what_is_drawn_says_which, runs_of_the_two, entry, the_tag_stays, drawn_it_stays, at_it_adds, a_branch_leaves, own_apart, together_or_apart, unrecorded_they_can_meet, sgn_is, signs_apart, halfTurns_do, tags_there_are.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways
import Theorems.Thm_APFSib_Write_on_a_second_member_which_branch_was_run_and_bring_the_branches_together_and_on_the_prepared_pair_every_share_is_what_it_is_for_the_branches_kept_apart
import Definitions.Def_APFSib_BranchesEachWithItsTurnOfASecondMemberCalledTheTagAndAllOfThemBroughtTogetherAsOne

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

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

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

theorem one_of_two {a : Outs m} {x : Outs n} (ha : Halves a) {r : Fin n} (hr : Sideways x r) (i : Fin m) : across a x (ringAt (i, r), false) ≠ across a x (ringAt (i, r), true) := by
  have e := a_pair_reads_the_product a x i r
  have h1 := ha i
  revert e hr
  simp only [phases, Sideways, h1]
  generalize across a x (ringAt (i, r), false) = p
  generalize across a x (ringAt (i, r), true) = q
  generalize a (i, true) = u
  generalize x (r, false) = v
  generalize x (r, true) = w
  cases p <;> cases q <;> cases u <;> cases v <;> cases w <;> simp [ph, Complex.ext_iff]

/-- **1. In every branch the record costs the same:** one unit for each ring of the tag -/
theorem the_record_costs_the_same (eps : ℝ) {a : Seen A} {x : Seen F} (ha : Halves a.reads) {r : Fin n} (hr : Sideways x.reads r) {z : Seen C} (hz : z.reads = across a.reads x.reads) :
    billed eps (drawing (ofRing m r)) z.1 = eps * m := by
  rw [billed, reach_drawing]
  congr 1
  rw [Finset.empty_union]
  have := one_of_two ha hr
  have hz' : C.reads z.1 = across a.reads x.reads := hz
  rw [hz']
  have e : ((ofRing m r).filter fun p => across a.reads x.reads p = true).card = (Finset.univ : Finset (Fin m)).card := by
    refine (Finset.card_bij (fun i _ => (ringAt (i, r), !across a.reads x.reads (ringAt (i, r), false))) ?_ ?_ ?_).symm
    · intro i _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have := this i
      show across a.reads x.reads (ringAt (i, r), !across a.reads x.reads (ringAt (i, r), false)) = true
      cases h : across a.reads x.reads (ringAt (i, r), false)
      · cases h' : across a.reads x.reads (ringAt (i, r), true)
        · exact absurd (h.trans h'.symm) this
        · exact h'
      · exact h
    · intro i _ i' _ h
      have := ringAt.injective (Prod.mk.inj h).1
      exact (Prod.mk.inj this).1
    · intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨p, d⟩ := p
      obtain ⟨⟨i, r'⟩, rfl⟩ := ringAt.surjective p
      have hr' : r' = r := by
        have := (Finset.mem_filter.1 p1).2
        rwa [Equiv.symm_apply_apply] at this
      subst hr'
      refine ⟨i, Finset.mem_univ _, Prod.ext rfl ?_⟩
      have := this i
      show (!across a.reads x.reads (ringAt (i, r'), false)) = d
      cases d
      · simpa using p2
      · cases h : across a.reads x.reads (ringAt (i, r'), false)
        · rfl
        · exact absurd (h.trans p2.symm) this
  rw [e, Finset.card_univ, Fintype.card_fin]

/-- **and what is drawn says which branch,** whatever the member and the run -/
theorem what_is_drawn_says_which (hm : 0 < m) (t : Tags A c) {j j' : Fin c} {x y : Seen F} {z w : Seen C} (hz : z.reads = across (t.at j).reads x.reads) (hw : w.reads = across (t.at j').reads y.reads)
    (r : Fin n) (h : (reach (drawing (ofRing m r)) (z.1, ∅)).2 = (reach (drawing (ofRing m r)) (w.1, ∅)).2) : j = j' := by
  rw [reach_drawing, reach_drawing, Finset.empty_union, Finset.empty_union] at h
  have bit : ∀ i d, z.reads (ringAt (i, r), d) = w.reads (ringAt (i, r), d) := fun i d => by
    have e := Finset.ext_iff.1 h (ringAt (i, r), d)
    have q : ((ringAt (i, r), d) : Rd (m * n)) ∈ ofRing m r := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩
    simp only [Finset.mem_filter, q, true_and] at e
    exact Bool.eq_iff_iff.2 e
  refine alike_only_if_one hm t (u := phases x.reads r) (v := phases y.reads r) (ph_ne _ _) fun i => ?_
  rw [← a_pair_reads_the_product, ← a_pair_reads_the_product, ← hz, ← hw]
  simp only [phases, bit]

theorem runs_of_the_two (l : List (Own A ⊕ Own F)) : ∃ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), ∀ z : (sideBySide A F).X,
    phases ((sideBySide A F).reads ((sideBySide A F).run l z)) = (inFirst n X * inSecond m Y) *ᵥ phases ((sideBySide A F).reads z) := by
  have com : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), inSecond m Y * inFirst n X = inFirst n X * inSecond m Y := fun X Y => by
    ext p q
    obtain ⟨⟨i, r⟩, rfl⟩ := ringAt.surjective p
    obtain ⟨⟨i', r'⟩, rfl⟩ := ringAt.surjective q
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp ringAt, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [inFirst, inSecond, kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
    ring
  induction l with
  | nil => exact ⟨1, 1, fun z => by rw [map_one, map_one, one_mul, one_mulVec]; rfl⟩
  | cons s l ih =>
    obtain ⟨X, Y, h⟩ := ih
    have step : ∀ z : (sideBySide A F).X, (sideBySide A F).run (s :: l) z = (sideBySide A F).run l ((sideBySide A F).does s z) := fun z => List.foldl_cons ..
    cases s with
    | inl u =>
      refine ⟨X * ract u.word, Y, fun z => ?_⟩
      refine (congrArg (fun x => phases ((sideBySide A F).reads x)) (step z)).trans ((h _).trans ?_)
      have d : phases ((sideBySide A F).reads ((sideBySide A F).does (Sum.inl u) z)) = ract (firstRun n u.word) *ᵥ phases ((sideBySide A F).reads z) := a_run_does_what_its_matrix_does _ _
      rw [d, (a_members_run_in_the_context u.word ([] : List (RMove n))).1, mulVec_mulVec, map_mul, Matrix.mul_assoc, com, ← Matrix.mul_assoc]
    | inr v =>
      refine ⟨X, Y * ract v.word, fun z => ?_⟩
      refine (congrArg (fun x => phases ((sideBySide A F).reads x)) (step z)).trans ((h _).trans ?_)
      have d : phases ((sideBySide A F).reads ((sideBySide A F).does (Sum.inr v) z)) = ract (secondRun m v.word) *ᵥ phases ((sideBySide A F).reads z) := a_run_does_what_its_matrix_does _ _
      rw [d, (a_members_run_in_the_context ([] : List (RMove m)) v.word).2, mulVec_mulVec, map_mul, Matrix.mul_assoc]

theorem entry (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) (i i' : Fin m) (r r' : Fin n) : (inFirst n X * inSecond m Y) (ringAt (i, r)) (ringAt (i', r')) = X i i' * Y r r' := by
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
  simp [inFirst, inSecond, kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **2. Once the spare ring is drawn, no run that may still be done turns the tag.** The pair has the two members' own runs for its steps, in any order and number, and something of the spare ring is
recorded beside each ring of the tag. Then what a run does is done to the other member alone -/
theorem the_tag_stays {K : Finset (Rd (m * n))} {r : Fin n} (hK : ∀ i : Fin m, ¬ Open K (ringAt (i, r))) (Uo : Own (sideBySide A F)) (h : Leaves Uo K) :
    ∃ W : Matrix (Fin n) (Fin n) ℂ, ract Uo.word = inSecond m W := by
  obtain ⟨X, Y, e⟩ := runs_of_the_two Uo.steps
  have same : ract Uo.word = inFirst n X * inSecond m Y := by
    refine settled_by_the_readings _ _ fun o => ?_
    exact (on_phases Uo (o : (sideBySide A F).X)).symm.trans (e o)
  have row : ∀ i i' r', X i i' * Y r r' = if ringAt (i', r') = ringAt (i, r) then 1 else 0 := fun i i' r' => by
    rw [← entry, ← same]; exact row_of_a_recorded h (hK i) _
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨i₀⟩ := hm
    have d : ∀ i, X i i * Y r r = 1 := fun i => by rw [row, if_pos rfl]
    have y0 : Y r r ≠ 0 := fun z => by have := d i₀; rw [z, mul_zero] at this; exact zero_ne_one this
    have off : ∀ i i', i ≠ i' → X i i' = 0 := fun i i' ne => by
      have := row i i' r
      rw [if_neg fun q => ne (Prod.mk.inj (ringAt.injective q)).1.symm] at this
      exact (mul_eq_zero.1 this).resolve_right y0
    have X1 : X = (Y r r)⁻¹ • 1 := by
      ext i i'
      by_cases q : i = i'
      · subst q; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; exact eq_inv_of_mul_eq_one_left (d i)
      · rw [off i i' q, Matrix.smul_apply, Matrix.one_apply_ne q, smul_zero]
    exact ⟨(Y r r)⁻¹ • Y, by rw [same, X1, map_smul, map_one, map_smul, smul_mul_assoc, one_mul]⟩
  · refine ⟨0, ?_⟩
    ext p q
    obtain ⟨⟨i, _⟩, rfl⟩ := ringAt.surjective p
    exact absurd ⟨i⟩ hm

/-- what is drawn has something at each ring of the tag. So the strict rule, laid on it, keeps the tag -/
theorem drawn_it_stays {a : Seen A} {x : Seen F} (ha : Halves a.reads) {r : Fin n} (hr : Sideways x.reads r) {z : Seen (sideBySide A F)} (hz : z.reads = across a.reads x.reads) (Uo : Own (sideBySide A F))
    (h : Leaves Uo (reach (drawing (ofRing m r)) (z.1, ∅)).2) : ∃ W : Matrix (Fin n) (Fin n) ℂ, ract Uo.word = inSecond m W := by
  refine the_tag_stays (r := r) (fun i op => ?_) Uo h
  rw [reach_drawing, Finset.empty_union] at op
  have hz' : (sideBySide A F).reads z.1 = across a.reads x.reads := hz
  have no : ∀ d, across a.reads x.reads (ringAt (i, r), d) = false := fun d => by
    have := op d
    rw [Finset.mem_filter] at this
    by_contra c
    refine this ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    show (sideBySide A F).reads z.1 (ringAt (i, r), d) = true
    rw [hz']; simpa using c
  exact one_of_two ha hr i ((no false).trans (no true).symm)

theorem at_it_adds (t : Tags A c) (W : Matrix (Fin n) (Fin n) ℂ) (w : Fin c → Fin n → ℂ) (v : Fin (m * n) → ℂ) (h : ∀ i r, v (ringAt (i, r)) = ∑ j, phases (t.at j).reads i * w j r) (i : Fin m) (r : Fin n) :
    (inSecond m W *ᵥ v) (ringAt (i, r)) = ∑ j, phases (t.at j).reads i * (W *ᵥ w j) r := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
  simp only [inSecond, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_eq_single i (fun a _ ne => by simp [ne.symm]) (fun q => absurd (Finset.mem_univ _) q)]
  simp only [if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r' _ => by ring

theorem a_branch_leaves (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) (t : Tags A c) (j : Fin c) (S : List (Own F)) (P : List (Seen F)) :
    Left t j (after (withTag b (t.turn j) S) (P.map (beside b hA t.start))) := ⟨_, fun i r => number_with_tag b hA _ S _ P i r⟩

theorem own_apart (eps : ℝ) (t : Tags A c) (T : Tests' C) (Q : Fin c → List (Seen C)) (hQ : ∀ j, Left t j (Q j)) (S : List (Own C)) (hS : ∃ W, runNum (words S) = inSecond m W) :
    own eps T S (List.flatten (List.ofFn Q)) = ((List.ofFn Q).map fun P => own eps T S P).sum := by
  obtain ⟨W, hW⟩ := hS
  choose w hw using hQ
  have fl : number (List.flatten (List.ofFn Q)) = ∑ j, number (Q j) := by
    have : ∀ l : List (List (Seen C)), number l.flatten = (l.map number).sum := fun l => by
      induction l with
      | nil => simp [number_nil]
      | cons a l ih => rw [List.flatten_cons, number_app, ih, List.map_cons, List.sum_cons]
    rw [this, List.map_ofFn, List.sum_ofFn]; rfl
  have all : ∀ i r, number (List.flatten (List.ofFn Q)) (ringAt (i, r)) = ∑ j, phases (t.at j).reads i * w j r := fun i r => by
    rw [fl, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ => hw j i r
  have each : ∀ j i r, number (Q j) (ringAt (i, r)) = ∑ j', phases (t.at j').reads i * (if j' = j then w j else 0) r := fun j i r => by
    rw [hw, Finset.sum_eq_single j (fun j' _ ne => by rw [if_neg ne]; simp) (fun q => absurd (Finset.mem_univ _) q), if_pos rfl]
  rw [own_is_size, number_after, hW, sizes_add t _ _ (at_it_adds t W w _ all), List.map_ofFn, List.sum_ofFn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, own_is_size, number_after, hW, sizes_add t _ _ (at_it_adds t W _ _ (each j)), Finset.sum_eq_single j (fun j' _ ne => by rw [if_neg ne]; simp [size]) (fun q => absurd (Finset.mem_univ _) q), if_pos rfl]

/-- **3. After the record it makes no difference if the branches are brought together or kept apart.** Every event made of runs that may still be done returns one share on both -/
theorem together_or_apart {K : Finset (Rd (m * n))} {r : Fin n} (hK : ∀ i : Fin m, ¬ Open K (ringAt (i, r))) (t : Tags A c) (Q : Fin c → List (Seen (sideBySide A F))) (hQ : ∀ j, Left t j (Q j))
    (E : List (List (Own (sideBySide A F)))) (hE : ∀ S ∈ E, ∀ Uo ∈ S, Leaves Uo K) (eps : ℝ) (T : Tests' (sideBySide A F)) (N L : ℕ) :
    shareOf eps T N L E [List.flatten (List.ofFn Q)] = shareOf eps T N L E (List.ofFn Q) := by
  have merged : ∀ S : List (Own (sideBySide A F)), (∀ Uo ∈ S, Leaves Uo K) → ∃ W, runNum (words S) = inSecond m W := fun S => by
    induction S with
    | nil => exact fun _ => ⟨0, by simp [words, runNum]⟩
    | cons Uo S ih =>
      intro h
      obtain ⟨W, hW⟩ := ih fun V hV => h V (List.mem_cons_of_mem _ hV)
      obtain ⟨W', hW'⟩ := the_tag_stays hK Uo (h Uo (by simp))
      exact ⟨W' + W, by rw [show runNum (words (Uo :: S)) = ract Uo.word + runNum (words S) by simp [words, runNum], hW, hW', map_add]⟩
  have one : ∀ S : List (Own (sideBySide A F)), (∀ Uo ∈ S, Leaves Uo K) → ([List.flatten (List.ofFn Q)].map fun P => own eps T S P).sum = ((List.ofFn Q).map fun P => own eps T S P).sum := fun S h => by
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact own_apart eps t T Q hQ S (merged S h)
  have still : ∀ Uo ∈ List.replicate L (nothing : Own (sideBySide A F)), Leaves Uo K := fun Uo hU => by rw [List.eq_of_mem_replicate hU]; exact fun _ _ _ => rfl
  rw [shareOf, shareOf, one _ still]
  congr 2
  exact List.map_congr_left fun S hS => one S (hE S hS)

/-- **4. With nothing recorded, a run of the tag's own can bring them together again.** Two branches that did the same to the member and turned the tag two ways: the first not at all, and the second
by a turn that is undone when done twice. Merge that turn with doing nothing. On the two together it returns the whole. On the two kept apart it returns half -/
theorem unrecorded_they_can_meet {eps : ℝ} (he : eps ≠ 0) (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) (hm : 0 < m) (t : Tags A 2) (h0 : (t.at 0).reads = t.start.reads)
    (h1 : (Seen.go (t.turn 1) (t.at 1)).reads = t.start.reads) (P : List (Seen F)) (hP : size (number P) ≠ 0) (T : Tests' C) :
    let Q : Fin 2 → List (Seen C) := fun j => P.map (beside b hA (t.at j))
    shareOf eps T 1 2 [[nothing, atTag b (t.turn 1)]] [Q 0 ++ Q 1] = 1 ∧ shareOf eps T 1 2 [[nothing, atTag b (t.turn 1)]] [Q 0, Q 1] = 1 / 2 := by
  intro Q
  have q0 : ∀ i r, number (Q 0) (ringAt (i, r)) = phases (t.at 0).reads i * number P r := number_beside _ _ P (all_beside b hA _ P)
  have q1 : ∀ i r, number (Q 1) (ringAt (i, r)) = phases (t.at 1).reads i * number P r := number_beside _ _ P (all_beside b hA _ P)
  have go : ∀ (a : Seen A) i r, number ((P.map (beside b hA a)).map (Seen.go (atTag b (t.turn 1)))) (ringAt (i, r)) = phases (Seen.go (t.turn 1) a).reads i * number P r := fun a i r => by
    refine number_beside (Seen.go (t.turn 1) a) _ P ?_ i r
    clear hP q0 q1 Q
    induction P with
    | nil => exact .nil
    | cons x P ih => exact .cons (go_tag b (t.turn 1) a x _ (beside_reads b hA a x)) ih
  have g0 : ∀ i r, number ((Q 0).map (Seen.go (atTag b (t.turn 1)))) (ringAt (i, r)) = phases (t.at 1).reads i * number P r := fun i r => by
    rw [go (t.at 0) i r, go_reads, h0, ← go_reads]; rfl
  have g1 : ∀ i r, number ((Q 1).map (Seen.go (atTag b (t.turn 1)))) (ringAt (i, r)) = phases (t.at 0).reads i * number P r := fun i r => by rw [go (t.at 1) i r, h1, ← h0]
  have two : ∀ R : List (Seen C), number (after [nothing, atTag b (t.turn 1)] R) = number R + number (R.map (Seen.go (atTag b (t.turn 1)))) := fun R => by
    have : after [nothing, atTag b (t.turn 1)] R = R ++ R.map (Seen.go (atTag b (t.turn 1))) := by
      rw [after, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]; congr 1
      exact (List.map_congr_left fun x _ => rfl).trans (List.map_id R)
    rw [this, number_app]
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have scale : ∀ (u : ℂ) (v : Fin n → ℂ), size (u • v) = Complex.normSq u * size v := fun u v => by
    rw [size, size, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.re_ofReal_mul]
    congr 2; rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have ap : ∀ (R : List (Seen C)) (u v : ℂ), (∀ i r, number R (ringAt (i, r)) = u * (phases (t.at 0).reads i * number P r) + v * (phases (t.at 1).reads i * number P r)) →
      size (number R) = m * ((Complex.normSq u + Complex.normSq v) * size (number P)) := fun R u v h => by
    rw [sizes_add t (fun j => (if j = 0 then u else v) • number P) _ fun i r => by
      rw [h, Fin.sum_univ_two]; simp only [Pi.smul_apply, smul_eq_mul, if_true, Fin.isValue, one_ne_zero, if_false]; ring]
    rw [Fin.sum_univ_two, scale, scale]; simp only [if_true, Fin.isValue, one_ne_zero, if_false]; ring
  have a00 : ∀ L, own eps T (List.replicate L nothing) (Q 0) = eps * (m * ((L : ℝ) ^ 2 * size (number P))) := fun L => by
    rw [own_is_size, ap _ (L : ℂ) 0 fun i r => by rw [number_still, Pi.smul_apply, q0, smul_eq_mul]; ring]
    simp [Complex.normSq_natCast]; ring_nf; simp
  have a11 : ∀ L, own eps T (List.replicate L nothing) (Q 1) = eps * (m * ((L : ℝ) ^ 2 * size (number P))) := fun L => by
    rw [own_is_size, ap _ 0 (L : ℂ) fun i r => by rw [number_still, Pi.smul_apply, q1, smul_eq_mul]; ring]
    simp [Complex.normSq_natCast]; ring_nf; simp
  have a01 : ∀ L, own eps T (List.replicate L nothing) (Q 0 ++ Q 1) = eps * (m * (2 * (L : ℝ) ^ 2 * size (number P))) := fun L => by
    rw [own_is_size, ap _ (L : ℂ) (L : ℂ) fun i r => by rw [number_still, Pi.smul_apply, number_app, Pi.add_apply, q0, q1, smul_eq_mul]; ring]
    simp [Complex.normSq_natCast]; ring_nf; simp
  have b0 : own eps T [nothing, atTag b (t.turn 1)] (Q 0) = eps * (m * (2 * size (number P))) := by
    rw [own_is_size, ap _ 1 1 fun i r => by rw [two, Pi.add_apply, q0, g0]; ring]; simp; ring_nf; simp
  have b1 : own eps T [nothing, atTag b (t.turn 1)] (Q 1) = eps * (m * (2 * size (number P))) := by
    rw [own_is_size, ap _ 1 1 fun i r => by rw [two, Pi.add_apply, q1, g1]; ring]; simp; ring_nf; simp
  have b01 : own eps T [nothing, atTag b (t.turn 1)] (Q 0 ++ Q 1) = eps * (m * (8 * size (number P))) := by
    rw [own_is_size, ap _ 2 2 fun i r => by rw [two, Pi.add_apply, List.map_append, number_app, number_app, Pi.add_apply, Pi.add_apply, q0, q1, g0, g1]; ring]
    norm_num [Complex.normSq_ofNat]
  constructor
  · rw [shareOf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b01, a01]
    push_cast; field_simp; norm_num
  · rw [shareOf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, b0, b1, a00, a11]
    push_cast; field_simp

theorem sgn_is {p : ℕ} (u x : Fin p → Bool) : sgn u x = 1 ∨ sgn u x = -1 := by
  unfold sgn
  refine Finset.prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun q _ => ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · by_cases h : (u q && x q) = true
    · rw [if_pos h]; exact Or.inr rfl
    · rw [if_neg h]; exact Or.inl rfl

/-- two different strings of signs have nothing in common -/
theorem signs_apart {p : ℕ} {u u' : Fin p → Bool} (h : u ≠ u') : ∑ x : Fin p → Bool, sgn u x * sgn u' x = 0 := by
  let g : (q : Fin p) → Bool → ℤ := fun q d => (if (u q && d) = true then (-1 : ℤ) else 1) * if (u' q && d) = true then -1 else 1
  have e : ∀ x : Fin p → Bool, sgn u x * sgn u' x = ∏ q, g q (x q) := fun x => by rw [sgn, sgn, ← Finset.prod_mul_distrib]
  refine (Finset.sum_congr rfl fun x _ => e x).trans ((Fintype.prod_sum g).symm.trans ?_)
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  simp only [g]
  revert hq
  generalize u q = a
  generalize u' q = d
  cases a <;> cases d <;> simp

theorem halfTurns_do (l : List (Fin m)) (hl : l.Nodup) (v : Fin m → ℂ) : ract (halfTurns l) *ᵥ v = fun i => (if i ∈ l then -1 else 1) * v i := by
  induction l with
  | nil => simp [halfTurns, ract]
  | cons k l ih =>
    have e : ract (halfTurns (k :: l)) = D k * (D k * ract (halfTurns l)) := rfl
    have nk := (List.nodup_cons.1 hl).1
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, ih (List.nodup_cons.1 hl).2]
    funext i
    simp only [D, mulVec_diagonal]
    by_cases h : i = k
    · subst h
      simp only [Function.update_self, List.mem_cons, true_or, if_true, nk, if_false]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    · simp only [Function.update_of_ne h, Pi.one_apply, one_mul, List.mem_cons, h, false_or]

/-- **5. There are such tags,** for as many branches as the tag has rings, if the rings number a power of two and every hold there is is one of the tag's own. They are turned by half turns only.
One branch leaves the tag as it was, and each turn done twice brings it back -/
theorem tags_there_are {p : ℕ} (hm : m = 2 ^ p) (all : ∀ w : List (RMove m), Has A (ract w)) :
    ∃ t : Tags A m, (∀ j, Halves (t.at j).reads) ∧ (∀ j, (Seen.go (t.turn j) (t.at j)).reads = t.start.reads) ∧ ∃ j₀, (t.at j₀).reads = t.start.reads := by
  classical
  let f : Fin m ≃ (Fin p → Bool) := Fintype.equivOfCardEq (by simp [hm])
  obtain ⟨x, hx⟩ := A.every fun _ => true
  let a : Seen A := ⟨x, all_marked_is_tested hx⟩
  have ha : phases a.reads = fun _ => -1 := by
    have : a.reads = fun _ => true := hx
    rw [this]; exact funext phases_all
  let odd : Fin m → Finset (Fin m) := fun j => Finset.univ.filter fun i => sgn (f j) (f i) = -1
  choose u hu using fun j => all (halfTurns (odd j).toList)
  have sg : ∀ j i, (if i ∈ (odd j).toList then (-1 : ℂ) else 1) = ((sgn (f j) (f i) : ℤ) : ℂ) := fun j i => by
    have : i ∈ (odd j).toList ↔ sgn (f j) (f i) = -1 := by simp [odd]
    rcases sgn_is (f j) (f i) with h | h
    · rw [if_neg (by rw [this, h]; decide), h]; simp
    · rw [if_pos (this.2 h), h]; simp
  have go : ∀ j (z : Seen A), phases (Seen.go (u j) z).reads = fun i => ((sgn (f j) (f i) : ℤ) : ℂ) * phases z.reads i := fun j z => by
    have := on_phases (u j) z.1
    rw [hu, halfTurns_do _ (Finset.nodup_toList _)] at this
    refine this.trans (funext fun i => ?_)
    rw [sg]; rfl
  have sq : ∀ j i, ((sgn (f j) (f i) : ℤ) : ℂ) * ((sgn (f j) (f i) : ℤ) : ℂ) = 1 := fun j i => by
    rcases sgn_is (f j) (f i) with h | h <;> rw [h] <;> norm_num
  let t : Tags A m := ⟨a, u, fun j j' ne => by
    rw [go, go, ha, dotProduct]
    have : ∀ i, star (fun i => ((sgn (f j) (f i) : ℤ) : ℂ) * (fun _ => (-1 : ℂ)) i) i * (((sgn (f j') (f i) : ℤ) : ℂ) * (fun _ => (-1 : ℂ)) i) = ((sgn (f j) (f i) * sgn (f j') (f i) : ℤ) : ℂ) := fun i => by
      simp [Pi.star_apply]
    simp only [this]
    rw [← Int.cast_sum, Equiv.sum_comp f fun x => sgn (f j) x * sgn (f j') x, signs_apart fun h => ne (f.injective h), Int.cast_zero]⟩
  have t_at : ∀ j, phases (t.at j).reads = fun i => ((sgn (f j) (f i) : ℤ) : ℂ) * -1 := fun j => by
    rw [show (t.at j) = Seen.go (u j) a from rfl, go, ha]
  refine ⟨t, fun j i => ?_, fun j => ?_, f.symm fun _ => false, ?_⟩
  · have e := congrFun (t_at j) i
    simp only [phases] at e
    revert e
    generalize (t.at j).reads (i, false) = b
    generalize (t.at j).reads (i, true) = d
    rcases sgn_is (f j) (f i) with h | h <;> rw [h] <;> cases b <;> cases d <;> simp [ph, Complex.ext_iff]
  · apply APFSib.K2OnTheOccupant.phases_tell_all
    rw [show Seen.go (t.turn j) (t.at j) = Seen.go (u j) (t.at j) from rfl, go, t_at]
    funext i
    rw [← mul_assoc, sq, one_mul, show t.start = a from rfl, ha]
  · apply APFSib.K2OnTheOccupant.phases_tell_all
    rw [t_at, show t.start = a from rfl, ha]
    funext i
    rw [Equiv.apply_symm_apply]
    simp [sgn]

end APFSib.ItsOwnStates.BranchTag
