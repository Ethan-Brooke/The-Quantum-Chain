/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_the_one_worlds_protocols_one_record_each_every_record_drawn_and_a_protocol_that_draws_nothing
title: In the one world a paired protocol keeps its grid part's records and its marks part's, no distinction of one half reads like one of the other, each distinction has one record and a record reads one distinction, so one record each holds, every record kept is drawn, and in every context some protocol draws nothing
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 19:11 and 19:24 Pacific time: "Excellent - proceed. Let’s take
 time along the way to identify more cross ties between the worlds that we can use to make it more robust";
 "Ok proceed then". Directions. No ruling.
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld, with the distinctions and
 source data of Def_APFOne_TheDistinctionsOfTheOneWorld and Def_APFOne_TheSourceDataOfTheOneWorld. Nothing is
 derived from the inputs. The clause on use is met by fiat, as in both worlds.
statement: in words.
 1. What a word followed by another keeps is what each keeps.
 2. A paired protocol keeps the grid part's records, on the grid side, and the marks part's, on the marks
    side.
 3. A grid reading and a marks side are never the same distinction.
 4. A distinction has one record that reads it, and a record reads one distinction.
 5. One record each holds in every context.
 6. Every record a protocol keeps is the record of something it draws.
 7. In every context the protocol of nothing on either half draws exactly nothing.
 8. Every word's bill is one unit a record it keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step
import Theorems.Thm_APFPaper6_the_world_with_the_tie_meets_the_reduced_B06_with_the_bill_said_of_processes
import Theorems.Thm_APFMark_the_world_of_marks_in_word_form_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_the_alignment_shown_being_the_modulators_one_place

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1. What a word followed by another keeps is what each keeps. -/
theorem what_a_word_then_another_keeps (g0 : Ctx) {h k l : Ctx} (w : Word Fr h k) (u : Word Fr k l) :
    keptByFragments (Rec := Rec) keptFrag g0 (w.append u) =
      keptByFragments (Rec := Rec) keptFrag g0 w ∪ keptByFragments (Rec := Rec) keptFrag g0 u := by
  induction w with
  | nil g => simp [Word.append, keptByFragments]
  | cons f w ih => simp only [Word.append, keptByFragments, ih, Finset.union_assoc]

/-- 2. A paired protocol keeps its grid part's records and its marks part's. -/
theorem what_a_paired_word_keeps (a : GCtx) (b : MCtx) (p : WordFrom APFPaper6.TiedGrid.Fr a)
    (q : WordFrom APFMark.Words.Fr b) :
    keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord p q).2 =
      (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag a p.2).map
          (inlE (a, b)) ∪
        (keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag b q.2).map
          (inrE (a, b)) := by
  show keptByFragments (Rec := Rec) keptFrag (a, b) ((liftGrid b p.2).append (liftMarks p.1 q.2)) = _
  rw [what_a_word_then_another_keeps, a_carried_grid_word_keeps_what_it_keeps_alone,
    a_carried_marks_word_keeps_what_it_keeps_alone]

theorem gridSide_eq (g : Ctx) (d : APFPaper6.TiedGrid.Dn) (x : St g) :
    gridSide g d x = x.1.1 (APFPaper6.TiedGrid.recOfDn g.1 d) :=
  APFPaper6.TiedGrid.a_reading_is_of_its_record g.1 d x.1

/-- 3. A grid reading and a marks side are never the same distinction. -/
theorem a_grid_reading_is_never_a_marks_side (g : Ctx) (d : APFPaper6.TiedGrid.Dn)
    (i : Fin (g.2.dims.1 + 1)) : gridSide g d ≠ marksSide g i := by
  intro h
  obtain ⟨z, hz⟩ := g.2.free (fun _ => false)
  have e := congrFun h (((fun _ => true), zeroField), z)
  rw [gridSide_eq] at e
  have e2 : marksSide g i (((fun _ => true), zeroField), z) = false := hz i
  rw [e2] at e
  exact Bool.noConfusion e

theorem grid_records_apart (g : Ctx) (d d' : APFPaper6.TiedGrid.Dn) (h : gridSide g d = gridSide g d') :
    APFPaper6.TiedGrid.recOfDn g.1 d = APFPaper6.TiedGrid.recOfDn g.1 d' := by
  obtain ⟨z, _⟩ := g.2.free (fun _ => false)
  have e := congrFun h
    (((fun r => decide (r = APFPaper6.TiedGrid.recOfDn g.1 d)), zeroField), z)
  rw [gridSide_eq, gridSide_eq] at e
  simp only [decide_true] at e
  exact (of_decide_eq_true e.symm).symm

theorem marks_places_apart (g : Ctx) (i i' : Fin (g.2.dims.1 + 1)) (h : marksSide g i = marksSide g i') :
    i = i' := by
  obtain ⟨z, hz⟩ := g.2.free (fun j => decide (j = i))
  have e := congrFun h (((fun _ => false), zeroField), z)
  have e1 : marksSide g i (((fun _ => false), zeroField), z) = decide (i = i) := hz i
  have e2 : marksSide g i' (((fun _ => false), zeroField), z) = decide (i' = i) := hz i'
  rw [e1, e2] at e
  simp only [decide_true] at e
  exact (of_decide_eq_true e.symm).symm

/-- 4a. A distinction has one record that reads it. -/
theorem a_distinction_has_one_record (g : Ctx) (r r' : Rec g) (D : St g → Bool)
    (h : Reads g r D) (h' : Reads g r' D) : r = r' := by
  rcases h with ⟨d, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rcases h' with ⟨d', e, rfl⟩ | ⟨i', e, rfl⟩
  · rw [grid_records_apart g d d' e]
  · exact absurd e (a_grid_reading_is_never_a_marks_side g d i')
  · exact absurd e.symm (a_grid_reading_is_never_a_marks_side g d' i)
  · rw [marks_places_apart g i i' e]

/-- 4b. A record reads one distinction. -/
theorem a_record_reads_one_distinction (g : Ctx) (r : Rec g) (D D' : St g → Bool)
    (h : Reads g r D) (h' : Reads g r D') : D = D' := by
  rcases h with ⟨d, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rcases h' with ⟨d', rfl, e⟩ | ⟨i', rfl, e⟩
  · funext x
    rw [gridSide_eq, gridSide_eq, Sum.inl_injective e]
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · rw [Sum.inr_injective e]

theorem every_distinction_has_a_record (g : Ctx) (D : Dist g) : ∃ r, Reads g r D.val := by
  rcases D.property with ⟨d, h⟩ | ⟨i, h⟩
  · exact ⟨_, Or.inl ⟨d, h, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨i, h, rfl⟩⟩

/-- 5. One record each. -/
theorem one_record_each_in_the_one_world (g : Ctx) :
    APFPaper1.Source.OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun D => {r | Reads g r D.val}, fun p D => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, ⟨r, hr, hR⟩, _⟩ r' hr'
    rw [a_distinction_has_one_record g r' r D.val hr' hR]
    exact hs hr
  · intro h
    obtain ⟨r, hR⟩ := every_distinction_has_a_record g D
    exact ⟨maint g p, fun _ hx => hx, ⟨r, h hR, hR⟩, trivial⟩

/-- 6. Every record a protocol keeps is drawn. -/
theorem every_record_kept_in_the_one_world_is_drawn (g : Ctx) :
    APFPaper1.Source.EveryRecordIsDrawn (maint g) (suff g) (uses g) (fun _ => True) := by
  intro p r hr
  have key : ∃ D : Dist g, Reads g r D.val := by
    rcases g with ⟨a, b⟩
    obtain ⟨w, pg, hpg, pm, _, rfl⟩ := p
    have hr' : r ∈ keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord pg pm).2 := hr
    rw [what_a_paired_word_keeps] at hr'
    rcases Finset.mem_union.mp hr' with h1 | h1
    · obtain ⟨rg, hrg, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨d, rfl⟩ := hpg rg hrg
      exact ⟨⟨gridSide (a, b) d, Or.inl ⟨d, rfl⟩⟩, Or.inl ⟨d, rfl, rfl⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
      exact ⟨⟨marksSide (a, b) i, Or.inr ⟨i, rfl⟩⟩, Or.inr ⟨i, rfl, rfl⟩⟩
  obtain ⟨D, hD⟩ := key
  refine ⟨{D}, Finset.singleton_nonempty _, fun _ _ => trivial, ?_, ?_⟩
  · intro D' hD'
    rw [Finset.mem_singleton.mp hD']
    exact ⟨maint g p, fun _ hx => hx, ⟨r, hr, hD⟩, trivial⟩
  · intro q hq
    obtain ⟨sigma, hs, ⟨r', hr', hR'⟩, _⟩ := hq D (Finset.mem_singleton_self _)
    rw [a_distinction_has_one_record g r r' D.val hD hR']
    exact hs hr'

theorem the_protocol_of_nothing_maintains_nothing (g : Ctx) : maint g (pNoneOne g) = ∅ := by
  rcases g with ⟨a, b⟩
  have hm := APFMark.Words.the_protocol_of_no_place_maintains_nothing b
  show ↑(keptByFragments (Rec := Rec) keptFrag (a, b) (pairWord (APFPaper6.TiedGrid.pNone a).val
      (APFMark.Words.pOf b (APFMark.Inside.marksAt b ∅)).val).2) = (∅ : Set (Rec (a, b)))
  rw [what_a_paired_word_keeps]
  have hm' : keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag b
      (APFMark.Words.pOf b (APFMark.Inside.marksAt b ∅)).val.2 = ∅ :=
    Finset.coe_eq_empty.mp hm
  rw [hm']
  simp [APFPaper6.TiedGrid.pNone, keptByFragments]

/-- 7. In every context the protocol of nothing draws exactly nothing. -/
theorem the_protocol_of_nothing_draws_exactly_nothing (g : Ctx) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True) (pNoneOne g) ∅ := by
  refine ⟨fun d hd => absurd hd (Finset.notMem_empty d), ?_⟩
  rintro D _ ⟨sigma, hs, ⟨r, hr, _⟩, _⟩
  have h := hs hr
  rw [the_protocol_of_nothing_maintains_nothing] at h
  exact absurd h (Set.notMem_empty _)

/-- 8. Every word's bill is one unit a record it keeps. -/
theorem every_word_of_the_one_world_bills_one_unit_a_record (g : Ctx)
    (w : WordFrom Fr g) :
    ((calibration g (resource g w) : NNReal) : ℝ) =
      1 * ((keptByFragments (Rec := Rec) keptFrag g w.2).card : ℝ) := by
  simp [calibration, resource]

end APFOne
