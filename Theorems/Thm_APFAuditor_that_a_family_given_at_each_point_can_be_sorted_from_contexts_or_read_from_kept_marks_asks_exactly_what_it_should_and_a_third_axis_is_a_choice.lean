/-
name: APFAuditor_that_a_family_given_at_each_point_can_be_sorted_from_contexts_or_read_from_kept_marks_asks_exactly_what_it_should_and_a_third_axis_is_a_choice
title: That a family given at each point can be sorted from contexts, or read from kept marks, asks exactly what it should, and a third axis is a choice
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 247, 21 December 2026, Closet auditor/247, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. windows: families at points come from finite windows of contexts exactly when their members are contexts.
 2. sameMarks, noSingleLabel: a family is read from the kept marks exactly when points with the same marks have the same family; and one mark cannot tell two points.
 3. onHeld: the turn of a family needs only that its own entries are held.
 4. actualDirections, twoPicks: the grid has three directions; and to name a third for each two can be done in two ways.
note: It qualifies builder 584. A label is not a physical axis. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_NamingAThirdDirectionForEachTwo
import Theorems.Thm_APFBuilder_contexts_sorted_by_their_kept_marks_give_the_fields_end_and_where_a_record_can_still_be_made_objects_no_record_tells_apart_are_one
import Definitions.Def_APFBuilder_ContextsSortedByTheirKeptMarksAndARecordThatCanStillBeMade

set_option autoImplicit false

namespace Auditor247

open APFOccupant.AnyRings APFSib.NoRepeats APFPaper5.K1.SideAndRing

open Builder.CallsAsReadings584

variable {n : ℕ} {Pt : Type*} [DecidableEq Pt]

/-- Leave both the family FF and the meaning of context fixed. Even new point
    labels in each finite window require exactly the old coverage premise. -/
theorem windows (FF : Pt → SetFamily n) (IsCtx : CtxN n → Prop) :
    (∀ p, ∀ c ∈ FF p, IsCtx c) ↔
    ∀ S : Finset Pt, ∃ W : Finset (Pt × CtxN n),
      (∀ x ∈ W, IsCtx x.2) ∧ ∀ p ∈ S, heldAt id W p = FF p := by
  constructor
  · intro cover S
    obtain ⟨W,hW,ok⟩ := every_field_of_families_is_sorted FF S
    exact ⟨W, fun x hx => cover x.1 _ (hW x hx),ok⟩
  · intro windows p c hc
    obtain ⟨W,hW,ok⟩ := windows {p}
    rw [← ok p (Finset.mem_singleton_self p)] at hc
    exact a_sorted_family_is_of_contexts id W IsCtx hW p c hc

/-- For a fixed mark observation, representing the already assigned family
    by that observation has an additional, exact condition. -/
theorem sameMarks {X M : Type*} (kept : X → M) (FF : X → SetFamily n) :
    (∃ G : M → SetFamily n, ∀ x, G (kept x) = FF x) ↔
    ∀ x y, kept x = kept y → FF x = FF y := by
  classical
  constructor
  · rintro ⟨G,ok⟩ x y eq
    rw [← ok x,← ok y,eq]
  · intro h
    refine ⟨fun m => if hm : ∃ x, kept x = m then FF hm.choose else ∅,?_⟩
    intro x
    have hx : ∃ y, kept y = kept x := ⟨x,rfl⟩
    simp only [dif_pos hx]
    exact h _ _ hx.choose_spec

/-- No extra marks may be manufactured. On one fixed mark alphabet with
    one mark, putting the same nonempty family at both Bool points fails. -/
theorem noSingleLabel (c : CtxN n) :
    ¬ ∃ (tell : Unit → Bool) (W : Finset (Unit × CtxN n)),
      ∀ p, heldAt tell W p = {c} := by
  rintro ⟨tell,W,h⟩
  have ht : ∀ p, tell () = p := by
    intro p
    have hc : c ∈ heldAt tell W p := by rw [h]; simp
    obtain ⟨d,hd,_⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hd).2
  exact Bool.false_ne_true ((ht false).symm.trans (ht true))

omit [DecidableEq Pt] in
/-- A legitimate restricted restatement. Directly consume heldness of the
    actual entries. No claim that membership in a physical family supplies it. -/
theorem onHeld (FF : Pt → SetFamily n)
    (hh : ∀ p, ∀ c ∈ FF p, ∀ k, held (c k)) (p : Pt) :
    numN (setDrawingKnocked (FF p)) = fun k => ⟨0,1⟩ * numN (setDrawing (FF p)) k :=
  one_family_of_contexts_knocked (fun c => ∀ k, held (c k)) (fun _ h => h) _ (hh p)

open APFPaper6.TurnRule3 APFTwoG.MarkGrid

/-- Three distinct spatial displacements really occur on the supplied K4 domain. -/
theorem actualDirections (p : V3) : Function.Injective (fun k : Fin 3 => ahead k p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ahead] at h ⊢

theorem twoPicks : third (fun i j => 0 - i - j) ∧ ¬ third (fun i _ => i) := by
  unfold third
  decide

end Auditor247
