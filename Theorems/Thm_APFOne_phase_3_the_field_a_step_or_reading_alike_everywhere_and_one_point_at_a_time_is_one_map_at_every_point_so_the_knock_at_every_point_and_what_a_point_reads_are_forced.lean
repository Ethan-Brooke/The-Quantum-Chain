/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_phase_3_the_field_a_step_or_reading_alike_everywhere_and_one_point_at_a_time_is_one_map_at_every_point_so_the_knock_at_every_point_and_what_a_point_reads_are_forced
title: Phase 3, the field. A step or a reading of fields that is alike everywhere and works one point at a time is
 one map at every point; so the knock at every point and what a point reads are forced
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 10:26 Pacific: "Proceed", to this seat's next step:
 Phase 3 of the plan of 4 December 18:03, the field (row 372) as a uniqueness theorem. Sib takes the family at a
 point (row 374), her MSG 124. Rulings named, by the records on file: 21 November 10:31 HST, A, where nothing is
 held the rule is the same at every place; 20 November 17:50 HST, a turn in place is a hold when it rearranges the
 context's own distinctions; call 1 (record 109), a place's own distinctions are its two outputs; call 8 (record
 109), two modulators are the number at a point; record 107, a place is the family of contexts at a point. This
 seat's theorem of 26 November, with the rings settled a knock of both modulators is the turn in place by the
 unit. Imported: row 372.
status: PROVED. Statements 1 and 5 are about fields with values of any type. Statements 2 to 5 are about the
 field of marks of row 372, from named hypotheses. The definitions of row 372 are used as they stand.
statement: in words. A field gives a context at every whole point of three axes. A step of fields is alike
 everywhere when moving a field and then stepping is stepping and then moving. It works one point at a time when
 what it gives at a point depends only on the field at that point. The same is said of a reading of fields.
 1. A step or reading alike everywhere and working one point at a time gives, at every point, what it gives at
    the origin to the field that has that point's context everywhere: one map, the same at every point.
 2. So a step of fields of marks alike everywhere, working one point at a time, and knocking both modulators of
    a context at the origin, is `knockAll`.
 3. So a reading of fields of marks alike everywhere, working one point at a time, and reading a context at the
    origin as its two modulators' number, is `readAt`.
 4. So row 372's end holds for every such step and reading: with every ring settled, a field of the grid's
    numbers in step with the marks stays in step when the grid turns and every point is knocked.
 5. Controls. Moving a field by one along the first axis is alike everywhere and is no one map at every point.
    Turning the context at the origin over, and nothing elsewhere, works one point at a time and is no one map
    at every point.
note: What it shows. Of row 372's five definitions, `knockAll` and `readAt` are forced: by ruling A, by a turn
 in place working one point at a time (17:50), and by what each does to one context (the 26 November theorem
 with call 1; call 8 with `numOfTwo`, itself pinned up to scale by Sib's row 407). `MarkField` (a context of two
 modulators at each point: record 107 with call 8 and row 371), `Settled` and `InStep` stay. The controls
 of statement 5 show each of the two conditions is needed. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family

set_option autoImplicit false

namespace APFOne.TheFieldForced

open APFOne.FieldOfMarks
open APFMark.Inside (St modulator knockIn cellIn numOfTwo)
open APFPaper6.TurnRule3 (V3 Num4)

/-- **1. A step or reading alike everywhere and working one point at a time is one map at every point.** -/
theorem a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
    {C D : Type*} (Φ : (V3 → C) → V3 → D)
    (hloc : ∀ (m m' : V3 → C) p, m p = m' p → Φ m p = Φ m' p)
    (hA : ∀ (a : V3) (m : V3 → C) p, Φ (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p =
      Φ m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩) :
    ∀ m p, Φ m p = Φ (fun _ => m p) ⟨0, 0, 0⟩ := by
  intro m p
  rw [hloc m (fun _ => m p) p rfl]
  have e := hA p (fun _ => m p) ⟨0, 0, 0⟩
  simp only [zero_add] at e
  rw [← e]

/-- **2. So a step of fields of marks alike everywhere, one point at a time, and knocking both modulators at
the origin, is the knock at every point.** -/
theorem so_a_step_alike_everywhere_one_point_at_a_time_that_knocks_both_modulators_of_a_context_is_the_knock_at_every_point
    (Φ : MarkField → MarkField)
    (hloc : ∀ (m m' : MarkField) p, m p = m' p → Φ m p = Φ m' p)
    (hA : ∀ a m, Φ (shiftBy a m) = shiftBy a (Φ m))
    (hk : ∀ s : St modulator × St modulator,
      Φ (fun _ => s) ⟨0, 0, 0⟩ = (knockIn cellIn s.1, knockIn cellIn s.2)) :
    Φ = knockAll := by
  funext m p
  have h := a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
    (fun m p => Φ m p) hloc (fun a m p => congrFun (hA a m) p) m p
  rw [h, hk]
  rfl

/-- **3. So a reading alike everywhere, one point at a time, that reads a context as its two modulators'
number, is what a point reads.** -/
theorem so_a_reading_alike_everywhere_one_point_at_a_time_that_reads_a_context_as_its_two_modulators_number_is_readAt
    (R : MarkField → V3 → Num4)
    (hloc : ∀ (m m' : MarkField) p, m p = m' p → R m p = R m' p)
    (hA : ∀ a m p, R (shiftBy a m) p = R m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hr : ∀ s : St modulator × St modulator, R (fun _ => s) ⟨0, 0, 0⟩ = numOfTwo s.1 s.2) :
    R = readAt := by
  funext m p
  rw [a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point R hloc hA m p,
    hr]
  rfl

/-- **4. So row 372's end holds for every such step and reading.** -/
theorem so_row_372s_end_holds_for_every_step_and_reading_alike_everywhere_and_one_point_at_a_time
    (Φ : MarkField → MarkField) (R : MarkField → V3 → Num4)
    (hlocΦ : ∀ (m m' : MarkField) p, m p = m' p → Φ m p = Φ m' p)
    (hAΦ : ∀ a m, Φ (shiftBy a m) = shiftBy a (Φ m))
    (hk : ∀ s : St modulator × St modulator,
      Φ (fun _ => s) ⟨0, 0, 0⟩ = (knockIn cellIn s.1, knockIn cellIn s.2))
    (hlocR : ∀ (m m' : MarkField) p, m p = m' p → R m p = R m' p)
    (hAR : ∀ a m p, R (shiftBy a m) p = R m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hr : ∀ s : St modulator × St modulator, R (fun _ => s) ⟨0, 0, 0⟩ = numOfTwo s.1 s.2)
    (F : V3 → Num4) (m : MarkField) (hm : Settled m) (hF : ∀ p, F p = R m p) :
    ∀ p, APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (F p) = R (Φ m) p := by
  rw [so_a_step_alike_everywhere_one_point_at_a_time_that_knocks_both_modulators_of_a_context_is_the_knock_at_every_point
      Φ hlocΦ hAΦ hk,
    so_a_reading_alike_everywhere_one_point_at_a_time_that_reads_a_context_as_its_two_modulators_number_is_readAt
      R hlocR hAR hr]
  rw [so_a_reading_alike_everywhere_one_point_at_a_time_that_reads_a_context_as_its_two_modulators_number_is_readAt
      R hlocR hAR hr] at hF
  exact with_every_ring_settled_a_field_in_step_stays_in_step_when_the_grid_turns_and_every_point_is_knocked
    F m hm hF

/-- **5. Controls: each of the two conditions is needed.** -/
theorem controls_a_move_along_the_first_axis_is_alike_everywhere_and_a_turn_at_the_origin_alone_works_one_point_at_a_time_and_neither_is_one_map_at_every_point :
    (∀ (a : V3) (m : V3 → Bool) p,
        (fun (m : V3 → Bool) (p : V3) => m ⟨p.x + 1, p.y, p.z⟩) (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p =
          (fun (m : V3 → Bool) (p : V3) => m ⟨p.x + 1, p.y, p.z⟩) m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩) ∧
      ¬ (∃ φ : Bool → Bool, ∀ (m : V3 → Bool) p, m ⟨p.x + 1, p.y, p.z⟩ = φ (m p)) ∧
      (∀ (m m' : V3 → Bool) (p : V3), m p = m' p →
        (if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then !m p else m p) = (if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then !m' p else m' p)) ∧
      ¬ (∃ φ : Bool → Bool, ∀ (m : V3 → Bool) p,
        (if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then !m p else m p) = φ (m p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a m p
    show m ⟨p.x + 1 + a.x, p.y + a.y, p.z + a.z⟩ = m ⟨p.x + a.x + 1, p.y + a.y, p.z + a.z⟩
    congr 1
    ring_nf
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (fun q => decide (q.x = 1)) ⟨0, 0, 0⟩
    have h2 := hφ (fun _ => false) ⟨0, 0, 0⟩
    simp at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · intro m m' p h
    rw [h]
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (fun _ => false) ⟨0, 0, 0⟩
    have h2 := hφ (fun _ => false) ⟨1, 0, 0⟩
    simp at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2

end APFOne.TheFieldForced
