/-
name: APFSib_in_that_world_the_free_steps_are_P2s_holds_K1s_typed_form_holds_of_its_occupant_every_run_is_run_by_holds_for_nothing_and_a_spare_ring_costs_two_epsilon
title: In that world the free steps are P2's holds, K1's typed form holds of its occupant, every run is run by holds for nothing, and a spare ring costs two epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The free steps are P2's holds: each rearranges the listed outputs, respects the common knock, keeps no record, and has a reverse.
    Every rearrangement that respects the common knock is one.
 2. K1's table is epsilon for an output with itself and nought for two, and the holds keep it. With n rings read against one more,
    every condition of the first row holds of the occupant, and so does its conclusion.
 3. Every run of knocks and exchanges is run by holds, at no cost, and the tested readings at its end are its numbers.
 4. A ring more disturbs nothing: every word still runs, with the same records. Reading everything with it costs exactly 2 epsilon
    more. Which ring is read against is a name.
note: In this world only. That there is a context of n + 1 rings for every n is a feature of the world; no installed sentence says so. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheBookOfThatWorldAHoldWithOneRingLeftAloneAndARingThatStandsBy
import Theorems.Thm_APFSib_the_world_of_held_rings_meets_B06s_nine_sentences_with_an_occupant_that_draws_every_listed_output_in_any_context_of_two_rings_or_more
import Definitions.Def_APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1sTableOfOwnRecords Matrix

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem a_rearrangement_that_respects_the_common_knock_is_a_hold {n : ℕ} (π : Equiv.Perm (Fin n × Bool))
    (s : Fin n × Bool → Bool) (h : Respects (rearr π s)) : ∃ k : Hold n, ∀ o, k.act o = rearr π s o := by
  obtain ⟨σ, b, c, e⟩ := (respects_iff π s).1 h
  exact ⟨⟨σ, b, c⟩, fun o => (e o).symm⟩

theorem every_hold_has_a_reverse_that_is_a_hold {n : ℕ} (h : Hold n) :
    ∃ k : Hold n, (∀ o, k.act (h.act o) = o) ∧ ∀ o, h.act (k.act o) = o := by
  obtain ⟨π, s, e⟩ := mono_is_rearr h.σ h.b h.c
  have e' : ∀ o, h.act o = rearr π s o := fun o => (e o).symm
  have l : ∀ o : Outs n, rearr π⁻¹ (fun p => s (π⁻¹ p)) (rearr π s o) = o := fun o => by
    funext p; simp [rearr]
  have r : ∀ o : Outs n, rearr π s (rearr π⁻¹ (fun p => s (π⁻¹ p)) o) = o := fun o => by
    funext p; simp [rearr]
  have hs : Respects (rearr π⁻¹ fun p => s (π⁻¹ p)) := fun o => by
    have inj : Function.Injective (rearr (n := n) π s) := fun a b hab => by rw [← l a, ← l b, hab]
    apply inj
    rw [r]
    have := holds_respect_the_common_knock h (rearr π⁻¹ (fun p => s (π⁻¹ p)) o)
    rw [e', e', r] at this
    exact this.symm
  obtain ⟨k, hk⟩ := a_rearrangement_that_respects_the_common_knock_is_a_hold _ _ hs
  exact ⟨k, fun o => by rw [hk, e', l], fun o => by rw [hk, e', r]⟩

/-- **3. The free steps of this world are the holds of P2.** Each rearranges the listed outputs, turned over or not;
respects the common knock; keeps no record; and has a reverse that is itself a hold and runs back from where it came.
Every rearrangement that respects the common knock is one of them; and the common knock is one, and always runs. -/
theorem the_free_steps_are_P2s_holds (g : ℕ) :
    (∀ h : Hold (g + 1), (∃ π s, ∀ o, h.act o = rearr π s o) ∧ Respects h.act ∧
      (∀ k, keptFrag k g g (Fr.hold h) = ∅) ∧
      ∃ h' : Hold (g + 1), ∀ x y, step g g (Fr.hold h) x y → step g g (Fr.hold h') y x) ∧
    (∀ π s, Respects (rearr (n := g + 1) π s) → ∃ h : Hold (g + 1), ∀ o, h.act o = rearr π s o) ∧
    ∃ h : Hold (g + 1), (∀ o, h.act o = cknock o) ∧ ∀ x : St g, step g g (Fr.hold h) x (cknock x.1, x.2) := by
  refine ⟨fun h => ⟨?_, holds_respect_the_common_knock h, fun _ => rfl, ?_⟩,
    a_rearrangement_that_respects_the_common_knock_is_a_hold, ?_⟩
  · obtain ⟨π, s, e⟩ := mono_is_rearr h.σ h.b h.c
    exact ⟨π, s, fun o => (e o).symm⟩
  · obtain ⟨k, hk, _⟩ := every_hold_has_a_reverse_that_is_a_hold h
    refine ⟨k, fun x y ⟨hy, hr⟩ => ⟨?_, fun o ho => ?_⟩⟩
    · rw [hy]; exact Prod.ext (hk x.1).symm rfl
    · rw [hy] at ho; exact (hr o ho).symm
  · have e : ∀ o : Outs (g + 1), (⟨1, fun _ => true, fun _ => true⟩ : Hold (g + 1)).act o = cknock o := fun o => by
      funext p; obtain ⟨r, b⟩ := p
      cases b <;> simp [Hold.act, mono, cknock]
    exact ⟨_, e, fun x => ⟨by rw [e], fun o _ => congrFun (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1 o⟩⟩

theorem what_the_outputs_need {g : ℕ} (T : Finset (Rd g)) :
    sourceNeeds (kept g) (sufficient eps C hC g) (uses eps C hC g) (T.image (tk eps C hC g)) = ↑(T.image recOf) := by
  ext a
  constructor
  · intro h
    have := h (pr g (drawAll T.toList)) fun t ht => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ht
      refine (draws_iff eps C hC _ _).2 ?_
      show nm eps C hC _ ∈ drawn (drawAll _)
      rw [nm_tk, drawn_drawAll, Finset.toList_toFinset]; exact ho
    change a ∈ (↑(keptByFragments (Rec := Rec) keptFrag g (drawAll T.toList)) : Set (ℕ × Bool)) at this
    rwa [kept_is_drawn, drawn_drawAll, Finset.toList_toFinset] at this
  · intro h p hp
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    have := (draws_iff eps C hC p _).1 (hp _ (Finset.mem_image_of_mem _ ho))
    rw [nm_tk] at this
    exact (kept_iff p o).2 this

/-- **4. K1's table is `epsilon` for an output with itself and nought for two,** on any book that holds the needs. -/
theorem K1s_table_in_this_world (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) (o o' : Rd g) :
    partyScore (fun _ : ↥B => (eps : ℝ)) (outKeeps (kept g) (sufficient eps C hC g) (uses eps C hC g) (tk eps C hC g) B)
      o o' = if o = o' then (eps : ℝ) else 0 := by
  have inB : ∀ o : Rd g, recOf o ∈ B := fun o => hB (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  refine K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _ (fun o => ⟨recOf o, inB o⟩)
    (fun a b h => recOf_injective (congrArg Subtype.val h)) (fun o a => ?_) o o'
  rw [party_iff]
  simp only [what_the_outputs_need, Finset.mem_coe]
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Subtype.ext e.symm
    · exact absurd (Finset.mem_image.2 ⟨q, hq, e⟩) h2
  · rintro rfl
    exact ⟨∅, by simp, by simp⟩

theorem the_holds_keep_K1s_table (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) :
    HoldsKeep (partyScore (fun _ : ↥B => (eps : ℝ))
      (outKeeps (kept g) (sufficient eps C hC g) (uses eps C hC g) (tk eps C hC g) B)) :=
  ⟨fun _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_table_in_this_world eps C hC g B hB) _ _,
    fun _ _ _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_table_in_this_world eps C hC g B hB) _ _⟩

/-- **5. K1 on this world's occupant, with nothing left over.** In the context of `n + 1` held rings, `n` at least one:
every condition of the general theorem holds of the occupant, and so, on its own protocol's records, does K1. -/
theorem K1_on_this_worlds_occupant (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) :
    let out := tk eps C hC n
    (∀ i (x : St n), (out i).1 (APFB01.physicalClass (Ct eps C n) x) = readAgainst x.1 i) ∧
      (∀ i, out i ∈ (occupant eps C hC n).carried) ∧
      (∀ i, JointByTheTie (fun (q : Fin (n + 1) × Bool) (x : St n) => x.1 q) allowsMarked (occupant eps C hC n).carried
        {(0, false), (0, true), (i.1.succ, false), (i.1.succ, true)}
        (fun x => (out i).1 (APFB01.physicalClass (Ct eps C n) x))) ∧
      ∃ k : ℕ, 1 ≤ k ∧ (eps : ℝ) * (2 * n * k : ℕ) ≤ C n ∧
        let K := keptByFragments (Rec := Rec) keptFrag n (whole n).val.2
        let F := recordForm (fun _ : ↥K => (eps : ℝ))
          (partyMark (outKeeps (kept n) (sufficient eps C hC n) (uses eps C hC n) out K))
        (∀ x y : St n, F (phases fun i => (out i).1 (APFB01.physicalClass (Ct eps C n) x))
            (phases fun i => (out i).1 (APFB01.physicalClass (Ct eps C n) y)) =
          (eps : ℝ) * k * score (phases (readAgainst x.1)) (phases (readAgainst y.1))) ∧
        MeetsK1 F ((eps : ℝ) * k) := by
  obtain ⟨_, h5, _, h7, h8⟩ := this_world_meets_B06 eps C hC heps n hn
  have key := K1_on_an_occupant_of_B06 step resource (calibration eps) C (D eps C hC) protocols (J eps C hC)
    (actualJoint eps C hC) keptFrag (sufficient eps C hC) (uses eps C hC) (fun _ _ => True) (fun _ => (eps : ℝ)) h5 h7 h8
    ⟨n, occupant eps C hC n⟩ (whole n) (sentences_1_to_4 eps C hC n hn) (sentence_9 eps C hC n) n Prod.fst
    (each_context_is_held_rings eps C hC n) (tk eps C hC n) (fun _ => false)
    (fun i x h0 h1 => by
      rw [Bool.xor_false]; exact (read_against_one_more_ring_the_common_knock_changes_nothing x.1).2.2 h0 h1 i)
    (fun _ => trivial) (fun t _ => Finset.mem_image.2 ⟨nm eps C hC t, Finset.mem_univ _, tk_nm eps C hC t⟩)
    (fun i => ⟨(place fun _ => false, ∅), congrFun (every_combination_is_held fun _ => false) i⟩) (book n)
    (fun T => by
      show sourceNeeds (kept n) (sufficient eps C hC n) (uses eps C hC n) (T.image (tk eps C hC n)) ⊆ _
      rw [what_the_outputs_need]
      exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_univ T)))
    (the_holds_keep_K1s_table eps C hC n (book n) subset_rfl)
  simp only [Bool.xor_false] at key
  exact key

/-- **6. Such a hold acts on the outputs as read just as it acts on outputs.** -/
theorem a_lifted_hold_acts_on_the_readings {n : ℕ} (h : Hold n) (o : Outs (n + 1)) :
    readAgainst ((lift h).act o) = h.act (readAgainst o) := by
  funext p
  obtain ⟨r, x⟩ := p
  have z : ∀ b, (lift h).act o (0, b) = o (0, b) := fun b => by simp [Hold.act, lift, mono]
  have s : ∀ b, (lift h).act o (r.succ, b) = xor (o ((h.σ r).succ, xor b (h.b r))) (xor (h.c r) (b && h.b r)) := fun b => by
    simp [Hold.act, lift, mono]
  simp only [readAgainst, z, s]
  simp only [Hold.act, mono, readAgainst]
  cases hb : h.b r <;> cases h.c r <;> cases o (0, false) <;> cases o (0, true) <;>
    cases h1 : o ((h.σ r).succ, false) <;> cases h2 : o ((h.σ r).succ, true) <;> cases x <;> simp [against, h1, h2]

theorem every_move_is_a_hold {n : ℕ} (m : RMove n) : ∃ h : Hold n, ∀ o, phases (h.act o) = rmat m *ᵥ phases o := by
  cases m with
  | knock k => exact ⟨⟨1, fun r => decide (r = k), fun r => decide (r = k)⟩, fun o => by
      rw [Hold.act, phases_mono, diag_P_one_knock]; rfl⟩
  | exch σ => exact ⟨⟨σ, fun _ => false, fun _ => false⟩, fun o => by
      rw [Hold.act, phases_mono, diag_P_exch]; rfl⟩

theorem runs_join {g : ℕ} : ∀ (V W : Word Fr g g) (x y z : St g), Executes step V x y → Executes step W y z →
    ∃ Un : Word Fr g g, Executes step Un x z ∧ drawn Un = drawn V ∪ drawn W := by
  have key : ∀ {a b : ℕ} (V : Word Fr a b) (e : a = b) (W : Word Fr b b) (x : St a) (y z : St b),
      Executes step V x y → Executes step W y z →
      ∃ Un : Word Fr a b, Executes step Un x z ∧ drawn Un = drawn V ∪ e ▸ drawn W := by
    intro a b V
    induction V with
    | nil a => intro e W x y z hV hW; have hV : x = y := hV; subst hV; exact ⟨W, hW, by simp [drawn]⟩
    | cons f V ih =>
        intro e W x y z hV hW
        obtain ⟨u, hf, hu⟩ := hV
        cases f with
        | hold h =>
            obtain ⟨Un, h1, h2⟩ := ih e W u y z hu hW
            exact ⟨Word.cons (Fr.hold h) Un, ⟨u, hf, h1⟩, by simp [drawn, h2]⟩
        | draw o =>
            obtain ⟨Un, h1, h2⟩ := ih e W u y z hu hW
            exact ⟨Word.cons (Fr.draw o) Un, ⟨u, hf, h1⟩, by simp [drawn, h2, Finset.insert_union]⟩
  intro V W x y z hV hW
  exact key V rfl W x y z hV hW

/-- **7. Every completed word of K1 runs here for nothing, and the tested readings at its end are its numbers.** From
any state with no record kept, for any run `w` of knocks and exchanges of the `n` rings read, some word of holds runs,
draws nothing and costs nothing, and at its end the numbers read by the tested outputs are the run's matrix on the
numbers read at the start. -/
theorem every_run_is_run_by_holds_and_read_at_its_end (n : ℕ) (w : List (RMove n)) (x : St n) (hx : x.2 = ∅) :
    ∃ (W : Word Fr n n) (y : St n), Executes step W x y ∧ drawn W = ∅ ∧
      calibration eps n (resource n ⟨n, W⟩) = 0 ∧ y.2 = ∅ ∧
      phases (fun i => (tk eps C hC n i).1 (APFB01.physicalClass (Ct eps C n) y)) =
        ract w *ᵥ phases (fun i => (tk eps C hC n i).1 (APFB01.physicalClass (Ct eps C n) x)) := by
  induction w with
  | nil => exact ⟨Word.nil n, x, rfl, rfl, by rw [bill]; simp [drawn], hx, by simp [ract]⟩
  | cons m w ih =>
      obtain ⟨W, y, hW, hd, _, hy, e⟩ := ih
      obtain ⟨h, hh⟩ := every_move_is_a_hold m
      obtain ⟨Un, hU, hdU⟩ := runs_join W (Word.cons (Fr.hold (lift h)) (Word.nil n)) x y ((lift h).act y.1, y.2) hW
        ⟨_, ⟨rfl, fun o ho => by rw [hy] at ho; exact absurd ho (Finset.notMem_empty o)⟩, rfl⟩
      have d0 : drawn Un = ∅ := by rw [hdU, hd]; rfl
      refine ⟨Un, _, hU, d0, by rw [bill, d0]; simp, hy, ?_⟩
      simp only [tk_reads] at e ⊢
      change phases (readAgainst ((lift h).act y.1)) = _
      rw [a_lifted_hold_acts_on_the_readings, hh, ract, ← Matrix.mulVec_mulVec]
      exact congrArg (rmat m *ᵥ ·) e

theorem old_readings_are_as_before {g : ℕ} (s : Bool → Bool) (x : St g) (o : Rd g) :
    readAgainst (joined s x).1 (o.1.castSucc, o.2) = readAgainst x.1 o := by
  have a : ∀ b, (joined s x).1 (0, b) = x.1 (0, b) := fun b => by
    show Fin.lastCases (motive := fun _ => Bool) (s b) (fun r => x.1 (r, b)) (0 : Fin (g + 2)) = _
    rw [show (0 : Fin (g + 2)) = Fin.castSucc 0 from rfl, Fin.lastCases_castSucc]
  have c : ∀ b, (joined s x).1 (o.1.castSucc.succ, b) = x.1 (o.1.succ, b) := fun b => by
    show Fin.lastCases (motive := fun _ => Bool) (s b) (fun r => x.1 (r, b)) o.1.castSucc.succ = _
    rw [Fin.succ_castSucc, Fin.lastCases_castSucc]
  simp only [readAgainst, a, c]

theorem a_hold_beside_a_ring_that_stands_by {g : ℕ} (h : Hold (g + 1)) (s : Bool → Bool) (x : St g) :
    (liftLast h).act (joined s x).1 = (joined s (h.act x.1, x.2)).1 := by
  funext p
  obtain ⟨r, b⟩ := p
  refine Fin.lastCases ?_ (fun r => ?_) r <;> simp [Hold.act, liftLast, mono, joined]

/-- **8. Joining a ring disturbs nothing.** Every word that ran still runs with the new ring standing by, from the same
state to the same state; it keeps the very same records, so it costs the same; and every old reading is as it was. -/
theorem joining_a_ring_disturbs_nothing : ∀ {g h : ℕ} (w : Word Fr g h) (s : Bool → Bool) (x : St g) (y : St h),
    Executes step w x y → Executes step (standBy w) (joined s x) (joined s y)
  | _, _, Word.nil _, s, x, y, e => by
      have e : x = y := e
      subst e; rfl
  | _, _, Word.cons (Fr.hold h) w, s, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨joined s z, ⟨?_, fun q hq => ?_⟩, joining_a_ring_disturbs_nothing w s z y hw⟩
      · rw [hz]
        exact Prod.ext (a_hold_beside_a_ring_that_stands_by h s x).symm rfl
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
        rw [old_readings_are_as_before, old_readings_are_as_before]
        exact hk o ho
  | _, _, Word.cons (Fr.draw o) w, s, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨joined s z, ⟨?_, ?_⟩, joining_a_ring_disturbs_nothing w s z y hw⟩
      · rw [hz]; simp [joined, Finset.image_insert]
      · rw [old_readings_are_as_before]; exact hk

theorem the_word_beside_keeps_the_same_records : ∀ {g h : ℕ} (k : ℕ) (w : Word Fr g h),
    keptByFragments (Rec := Rec) keptFrag k (standBy w) = keptByFragments (Rec := Rec) keptFrag k w
  | _, _, _, Word.nil _ => rfl
  | _, _, k, Word.cons (Fr.hold h) w => by
      simp only [standBy, keptByFragments, keptFrag, the_word_beside_keeps_the_same_records k w]
  | _, _, k, Word.cons (Fr.draw o) w => by
      simp only [standBy, keptByFragments, keptFrag, the_word_beside_keeps_the_same_records k w]
      rfl

/-- **9. What the spare ring costs.** Reading everything with one ring more costs exactly `2 epsilon` more, and that is
inside the budget exactly when the capacity has room for it. -/
theorem the_spare_ring_costs_two_epsilon (g : ℕ) :
    calibration eps (g + 1) (resource (g + 1) (whole (g + 1)).val) =
        calibration eps g (resource g (whole g).val) + 2 * eps ∧
      (Ct eps C (g + 1) (seat (g + 1)) (whole (g + 1)).val ↔
        calibration eps g (resource g (whole g).val) + 2 * eps ≤ C (g + 1)) := by
  have e : calibration eps (g + 1) (resource (g + 1) (whole (g + 1)).val) =
      calibration eps g (resource g (whole g).val) + 2 * eps := by
    rw [the_whole_reading_costs_two_epsilon_a_ring, the_whole_reading_costs_two_epsilon_a_ring]
    push_cast; ring
  refine ⟨e, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← e]; exact h.2
  · obtain ⟨y, hy, _⟩ := drawAll_runs (Finset.univ : Finset (Rd (g + 1))).toList (seat (g + 1))
      (fun o _ => congrFun (every_combination_is_held fun _ => true) o)
    exact ⟨⟨y, hy⟩, by rw [e]; exact h⟩

/-- **10. Which ring is read against is a name.** For any hold, taken as a renaming of the rings, two states read alike
against ring 0 before it exactly when they read alike after it. So it is the same to read the others against the new
ring as against the old ring 0. -/
theorem which_ring_is_read_against_is_a_name {n : ℕ} (h : Hold (n + 1)) (o o' : Outs (n + 1)) :
    readAgainst (h.act o) = readAgainst (h.act o') ↔ readAgainst o = readAgainst o' := by
  have one : ∀ (h : Hold (n + 1)) (o o' : Outs (n + 1)), readAgainst o = readAgainst o' →
      readAgainst (h.act o) = readAgainst (h.act o') := by
    intro h o o' e
    obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state o
    obtain ⟨m', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state o'
    have it : ∀ (m : ℕ) (o : Outs (n + 1)), readAgainst (h.act (cknock^[m] o)) = readAgainst (h.act o) := by
      intro m
      induction m with
      | zero => intro o; rfl
      | succ m ih => intro o; rw [Function.iterate_succ_apply, ih, holds_respect_the_common_knock,
          (read_against_one_more_ring_the_common_knock_changes_nothing _).1]
    have same : cknock^[m] o = cknock^[m'] o' := by
      funext p
      obtain ⟨r, b⟩ := p
      refine Fin.cases ?_ (fun r => ?_) r
      · cases b
        · rw [a0, b0]
        · rw [a1, b1]
      · have u := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m] o)).2.2 a0 a1 (r, b)
        have v := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m'] o')).2.2 b0 b1 (r, b)
        rw [reading_after_any_common_knocks] at u v
        rw [← u, ← v, e]
    rw [← it m o, ← it m' o', same]
  refine ⟨fun e => ?_, one h o o'⟩
  obtain ⟨k, hk, _⟩ := every_hold_has_a_reverse_that_is_a_hold h
  have := one k _ _ e
  rwa [hk, hk] at this

end APFSib.HeldRingWorld
