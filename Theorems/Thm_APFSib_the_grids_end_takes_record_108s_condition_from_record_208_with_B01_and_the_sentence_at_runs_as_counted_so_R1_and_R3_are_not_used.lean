/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_grids_end_takes_record_108s_condition_from_record_208_with_B01_and_the_sentence_at_runs_as_counted_so_R1_and_R3_are_not_used
title: The grid's end takes record 108's condition from record 208, with B01 and the sentence at runs as counted, so
 R1 and R3 are not used
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 07:50 Pacific: "Start with one and get as far as you can on all open items",
 item one of Sib's list of 07:46: make record 211's swap cost less than the Auditor's walk of 9 to 12.
status: PROVED (standard axioms).
statement: in words.
 1. (The grid's end.) Row 877's end, with its own B01 (hB01) and its own sentence at runs (hOM), both said of any
    records as they are counted, and with record 108's condition (hnp) not assumed but given by record 208: a place
    keeps one drawing of marks, and a hop draws its axis mark forward or its twin back onto it (row 1583,
    statement 3). The places the runs reach are the grid of d axes, the start at nought, each hop a unit step. No
    record is said to read what a place keeps (R1's identification), and none to read a mark's oriented
    multiplicity (R3).
 2. The same with the occupant's quarter turns as the axis marks: the world does not wrap, and the places are the
    grid of three axes.
 3. What a run's end keeps at an axis mark is what the start keeps there plus the run's count along that axis.
 4. On the places the runs reach, two places keep the same marks exactly when they are one place; equally, they
    agree on every record of a mark's oriented multiplicity exactly when they are one place. So row 1583's hB01,
    the one premise R1 and R3 were used for, is a theorem on the reached places from B01, the sentence at runs and
    record 208.
 5. Row 1583's premises give these: with records read from what a place keeps, its B01 is hB01 and the sentence at
    runs holds. So row 1583's end is the case of statement 1 where the records are those of R1 and R3.
 6. (A world that wraps.) B01 and the sentence at runs do not give record 108's condition: on one axis, a world of
    two places where each hop goes to the other place meets both, and a run of two forward hops comes back with
    count two. So record 208, or record 108, does work in statement 1.
note: What it rests on, beyond the calculus: B01 and the sentence at runs (oriented multiplicity said of records),
 both among BASIS 58's nine, in the form row 877 already takes them; record 208, as `keep` and `hkeep` (record 208's
 own words: "its place is read from the oriented count of the marks kept"); and that the axis marks are distinct and
 none is another's twin, a theorem for the occupant's units (row 1574, statement 5). Whether `keep`, a place's one
 drawing of kept marks, is record 208's alone or also R1's is the Auditor's to read. If 208's alone, record 211's
 swap would take the count from 9 to 10 with record 108 discharged; if R1 is charged for it too, to 11. R3 is not
 used either way. Not shown: that record 208 follows from the nine; that these places are record 107's (record 212
 rules that reading); anything of record 107. Research packet, Closet; not a count change. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_world_does_not_wrap_a_place_keeps_one_drawing_of_marks_so_a_run_back_to_the_start_has_count_nought_and_the_grids_end_holds_without_record_108s_premise
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFOriented APFSib.MobiusOccupant.GridRuns APFOne.PlacesFromMarks APFSib.TheWorldDoesNotWrap

namespace APFSib.TheGridsEndFromRecord208

/-- **1. The grid's end from B01, the sentence at runs and record 208.** Row 877's `hB01` and `hOM` as they are
counted; record 108's `hnp` given by what a place keeps and how a hop draws onto it. -/
theorem the_grids_end_from_B01_the_sentence_at_runs_and_record_208
    {P X ι : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p)) :
    (∀ w, reach w = o → cnt w = 0) ∧
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 :=
  ⟨the_world_does_not_wrap tw ax hinj hnt hop o reach cnt hr0 hrs h0 hs keep hkeep,
    APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A hop o reach cnt hr0 hrs h0 hs
      ρ hB01 hOM (the_world_does_not_wrap tw ax hinj hnt hop o reach cnt hr0 hrs h0 hs keep hkeep)⟩

open scoped Classical in
/-- **2.** With the occupant's quarter turns as the axis marks: the world does not wrap, and the places the runs
reach are the grid of three axes. -/
theorem with_the_occupants_quarter_turns_the_grid_of_three_axes_from_B01_the_sentence_at_runs_and_record_208
    {P ι : Type*}
    (hop : Fin 3 × Bool → P → P) (o : P) (reach : List (Fin 3 × Bool) → P)
    (cnt : List (Fin 3 × Bool) → Fin 3 → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (keep : P → Drawing Turn)
    (hkeep : ∀ (g : Fin 3 × Bool) (p : P), keep (hop g p) = markHop twin axisMark g (keep p)) :
    (∀ w, reach w = o → cnt w = 0) ∧
      ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin 3 → ℤ), e ⟨o, [], hr0⟩ = 0 := by
  have hu := the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns
  obtain ⟨hnp, e, he0, -, -⟩ := the_grids_end_from_B01_the_sentence_at_runs_and_record_208 twin axisMark hu.1
    hu.2.1 hop o reach cnt hr0 hrs h0 hs ρ hB01 hOM keep hkeep
  exact ⟨hnp, e, he0⟩

/-- **3.** What a run's end keeps at an axis mark is what the start keeps there plus the run's count along that
axis. -/
theorem what_a_runs_end_keeps_at_an_axis_mark {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j) (m₀ : Drawing X)
    (w : List (Fin d × Bool)) (i : Fin d) :
    (w.foldr (markHop tw ax) m₀) (ax i) = m₀ (ax i) + omult hopBack (runDrawing w) (i, true) := by
  rw [a_runs_end_is_the_start_plus_its_count]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [omult, once, hnt i i]
  · intro j _ hji
    have h1 : ax i ≠ ax j := fun h => hji (hinj h).symm
    simp [omult, once, h1, hnt i j]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **4a.** On the places the runs reach, two places keep the same marks exactly when they are one place. -/
theorem on_the_places_reached_what_a_place_keeps_tells_places_apart
    {P X ι : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (w w' : List (Fin d × Bool)) :
    keep (reach w) = keep (reach w') ↔ reach w = reach w' := by
  constructor
  · intro h
    have hc : (fun i => omult hopBack (runDrawing w) (i, true)) =
        fun i => omult hopBack (runDrawing w') (i, true) := by
      funext i
      have hx := congrFun h (ax i)
      rw [what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w,
        what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w',
        what_a_runs_end_keeps_at_an_axis_mark tw ax hinj hnt,
        what_a_runs_end_keeps_at_an_axis_mark tw ax hinj hnt] at hx
      linarith
    have hom := (one_oriented_multiplicity_exactly_when_one_forward_count w w').2 hc
    exact hB01 _ _ (fun k => hOM k w w' hom)
  · intro h
    rw [h]

/-- **4b.** The same, said of records of a mark's oriented multiplicity: row 1583's `hB01` on the reached places,
by theorem. -/
theorem on_the_places_reached_records_of_what_is_kept_tell_places_apart
    {P X ι : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (w w' : List (Fin d × Bool)) :
    (∀ k : X × ℤ, markRecord k (keep (reach w)) = markRecord k (keep (reach w'))) ↔ reach w = reach w' := by
  rw [← on_the_places_reached_what_a_place_keeps_tells_places_apart tw ax hinj hnt hop o reach hr0 hrs ρ hB01
    hOM keep hkeep w w']
  constructor
  · intro h
    funext x
    have hx := h (x, keep (reach w) x)
    simp only [markRecord, decide_true] at hx
    exact (of_decide_eq_true hx.symm).symm
  · intro h k
    rw [h]

/-- **5.** Row 1583's premises give these: with records read from what a place keeps, row 1583's `hB01` is B01,
and the sentence at runs holds. So row 1583's end is the case of statement 1 with R1 and R3's records. -/
theorem row_1583s_premises_give_B01_and_the_sentence_at_runs
    {P X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (hB01 : ∀ p q : P, (∀ k : X × ℤ, markRecord k (keep p) = markRecord k (keep q)) → p = q) :
    ∃ ρ : X × ℤ → P → Bool, (∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q) ∧
      ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
        ρ k (reach w) = ρ k (reach w') :=
  ⟨fun k p => markRecord k (keep p), hB01, fun k w w' hom => by
    show markRecord k (keep (reach w)) = markRecord k (keep (reach w'))
    rw [what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w,
      what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w']
    congr 1
    funext x
    rw [a_runs_end_is_the_start_plus_its_count, a_runs_end_is_the_start_plus_its_count, hom]⟩

/-- On one axis, a world of two places where each hop goes to the other: where a run ends is the parity of its
count. -/
theorem on_two_places_a_runs_end_is_the_parity_of_its_count (w : List (Fin 1 × Bool)) :
    w.foldr (fun (_ : Fin 1 × Bool) (p : Bool) => !p) false =
      decide (Odd (omult hopBack (runDrawing w) ((0 : Fin 1), true))) := by
  induction w with
  | nil => simp [omult, runDrawing, hopBack]
  | cons h w ih =>
    have hc := congrFun (forward_count_cons h w) (0 : Fin 1)
    rw [Pi.add_apply] at hc
    simp only [List.foldr_cons, ih]
    rw [hc]
    obtain ⟨j, s⟩ := h
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    cases s <;> simp [Int.odd_add, parity_simps] <;> simp [← Int.not_even_iff_odd]

/-- **6. A world that wraps.** On one axis, with two places and each hop going to the other place, B01 and the
sentence at runs hold, yet a run of two forward hops comes back to the start with count two. So B01 and the
sentence at runs do not give record 108's condition. -/
theorem B01_and_the_sentence_at_runs_do_not_give_record_108s_condition :
    let hop : Fin 1 × Bool → Bool → Bool := fun _ p => !p
    let reach : List (Fin 1 × Bool) → Bool := fun w => w.foldr hop false
    let cnt : List (Fin 1 × Bool) → Fin 1 → ℤ := fun w i => omult hopBack (runDrawing w) (i, true)
    let ρ : Unit → Bool → Bool := fun _ p => p
    (∀ p q : Bool, (∀ k, ρ k p = ρ k q) → p = q) ∧
    (∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w')) ∧
    (∀ (h : Fin 1 × Bool) (w : List (Fin 1 × Bool)), reach (h :: w) = hop h (reach w)) ∧
    reach [((0 : Fin 1), true), ((0 : Fin 1), true)] = reach [] ∧
    cnt [((0 : Fin 1), true), ((0 : Fin 1), true)] ≠ 0 := by
  intro hop reach cnt ρ
  refine ⟨fun p q h => h (), fun _ w w' hom => ?_, fun _ _ => rfl, rfl, ?_⟩
  · show reach w = reach w'
    simp only [reach, hop]
    rw [on_two_places_a_runs_end_is_the_parity_of_its_count, on_two_places_a_runs_end_is_the_parity_of_its_count,
      hom]
  · intro h
    have h2 := congrFun h 0
    simp [cnt, omult, runDrawing, hopBack] at h2

end APFSib.TheGridsEndFromRecord208
