/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 719; research, record 196)
name: APFOne_the_grids_end_with_an_edge_the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid_a_horizon_by_length_gives_a_bounded_piece_and_a_ring_wider_than_twice_it_meets_it
title: The grid's end with an edge: the places that runs which can be made reach sit one to one in the grid; a
 horizon by length gives a bounded piece of it, and a ring wider than twice the horizon meets it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 09:27 Pacific: "YES", to this seat's offer to type row 877 with an
 edge. Built on row 877 (Sib, the grid's end without ruling A) and on the oriented-multiplicity test at counts.
status: PROVED (standard axioms).
statement: in words. Some runs can be made and some cannot (a run that can be made, less its last hop, can be
 made). B01 and the sentence at runs are said of runs that can be made. Record 108's condition is said with an
 edge: two runs that can be made and end at one place have one count.
 1. (The grid's end with an edge.) Then the places such runs reach sit one to one in the grid of d axes: the
    start at nought, the end of each run at its count, each hop a unit step along its axis. Every point the map
    reaches is the count of a run that can be made, and no other.
 2. (Nothing is lost.) Row 877's premises, every run made, give the edge condition for every run, and row 877's
    map sends each run's end to its count.
 3. A run's count is at most its length along each axis.
 4. (A horizon by length.) On the points of the grid, with runs of at most N hops, every premise of 1 holds; and a
    point N + 1 steps along an axis is no place.
 5. (A ring beyond its horizon.) A ring of n places, with runs of at most N hops and 2N less than n, meets every
    premise of 1. With every run made, the same ring fails the edge condition, and so fails row 877's.
note: What it shows. Record 108 has a third way besides "no period" and "a finite world that closes on itself":
 a world finite by an edge that runs cannot pass. There nothing comes back with a count, and the grid holds as a
 bounded piece of itself (4). A world that does close on itself, but further round than any run can go, meets the
 same end (5); from inside, the two cannot be told apart. Which runs can be made is a premise here: that each hop
 keeps a record and capacity bounds the records a run keeps is this seat's reading (the definitions' note), not a
 theorem. Not de Sitter space: the grid world has no expansion. Research row: not an installed count change (record
 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWithAnEdgeRunsThatCanBeMadeTheCountOfARunAndAWorldWhereRunsAreBoundedInLength
import Theorems.Thm_APFSib_the_grids_end_holds_without_ruling_A_the_rule_at_each_place_is_named_by_no_other_premise_and_not_in_the_conclusion_so_its_premise_does_no_work
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFOriented APFOriented.Test

namespace APFOne.GridWithAnEdge

/-- Equal counts give equal oriented multiplicities of the runs' drawings. -/
theorem equal_counts_give_equal_oriented_multiplicities {d : ℕ}
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (w w' : List (Fin d × Bool)) (hc : cnt w = cnt w') :
    omult hopBack (runDrawing w) = omult hopBack (runDrawing w') := by
  funext ⟨i, b⟩
  have e1 := a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w i
  have e2 := a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w' i
  have ec := congrFun hc i
  cases b
  · simp only [omult, hopBack, Bool.not_false, Bool.not_true] at e1 e2 ⊢
    linarith
  · rw [← e1, ← e2, ec]

/-- **1. The grid's end with an edge.** -/
theorem the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid {P ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w)
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', Made w → Made w' → omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hedge : ∀ w w', Made w → Made w' → reach w = reach w' → cnt w = cnt w') :
    ∃ e : {p : P // ∃ w, Made w ∧ reach w = p} → (Fin d → ℤ), Function.Injective e ∧
      e ⟨o, [], hM0, hr0⟩ = 0 ∧
      (∀ w (hw : Made w), e ⟨reach w, w, hw, rfl⟩ = cnt w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        e ⟨hop h (reach w), h :: w, hw, hrs h w⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + e ⟨reach w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, e p = v) ↔ ∃ w, Made w ∧ cnt w = v := by
  classical
  let e : {p : P // ∃ w, Made w ∧ reach w = p} → (Fin d → ℤ) := fun p => cnt p.2.choose
  have he : ∀ w (hw : Made w) (p : {p : P // ∃ w, Made w ∧ reach w = p}), p.1 = reach w → e p = cnt w := by
    intro w hw p hp
    have hs' := p.2.choose_spec
    exact hedge _ _ hs'.1 hw (hs'.2.trans hp)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    have hp := p.2.choose_spec
    have hq := q.2.choose_spec
    have hom := equal_counts_give_equal_oriented_multiplicities cnt h0 hs _ _ hpq
    apply Subtype.ext
    rw [← hp.2, ← hq.2]
    exact hB01 _ _ (fun k => hOM k _ _ hp.1 hq.1 hom)
  · rw [he [] hM0 _ hr0.symm, h0]
  · intro w hw
    exact he w hw _ rfl
  · intro h w hw
    rw [he (h :: w) hw _ (hrs h w).symm, he w (hMt h w hw) _ rfl, hs]
  · intro v
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.2.choose, p.2.choose_spec.1, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨reach w, w, hw, rfl⟩, he w hw _ rfl⟩

/-- **2. Nothing is lost:** row 877's premises, every run made, give the edge condition for every run, and row
877's map sends each run's end to its count. -/
theorem the_grids_end_gives_the_edge_condition {P ι : Type*} {d : ℕ}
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
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∀ w w', reach w = reach w' → cnt w = cnt w' := by
  obtain ⟨e, he0, he1, he2⟩ :=
    APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A hop o reach cnt hr0 hrs
      h0 hs ρ hB01 hOM hnp
  have key : ∀ w, e ⟨reach w, w, rfl⟩ = cnt w := by
    intro w
    induction w with
    | nil =>
      have : (⟨reach [], [], rfl⟩ : {p : P // ∃ w, reach w = p}) = ⟨o, [], hr0⟩ := Subtype.ext hr0
      rw [this, he0, h0]
    | cons h w ih =>
      obtain ⟨i, b⟩ := h
      rw [hs]
      cases b
      · rw [he2 i ⟨reach w, w, rfl⟩ ⟨reach ((i, false) :: w), (i, false) :: w, rfl⟩ (hrs _ _), ih]
        simp only [Bool.false_eq_true, if_false]
        abel
      · rw [he1 i ⟨reach w, w, rfl⟩ ⟨reach ((i, true) :: w), (i, true) :: w, rfl⟩ (hrs _ _), ih]
        simp only [if_true]
        abel
  intro w w' hw
  have : (⟨reach w, w, rfl⟩ : {p : P // ∃ w, reach w = p}) = ⟨reach w', w', rfl⟩ := Subtype.ext hw
  rw [← key w, ← key w', this]

/-- 3. The count of a run is the definition's: `runCount` meets row 877's two clauses. -/
theorem run_count_clauses {d : ℕ} :
    runCount ([] : List (Fin d × Bool)) = 0 ∧
      ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
        runCount (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + runCount w :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **3. A run's count is at most its length along each axis.** -/
theorem a_runs_count_is_at_most_its_length {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) :
    -(w.length : ℤ) ≤ runCount w i ∧ runCount w i ≤ w.length := by
  induction w with
  | nil => simp [runCount]
  | cons h w ih =>
    obtain ⟨j, b⟩ := h
    simp only [runCount, List.length_cons, Nat.cast_add, Nat.cast_one, Pi.add_apply]
    by_cases hj : j = i
    · subst hj
      cases b <;> simp <;> constructor <;> linarith [ih.1, ih.2]
    · have hji : i ≠ j := fun e => hj e.symm
      cases b <;> simp [hji] <;> constructor <;> linarith [ih.1, ih.2]

/-- **4. A horizon by length.** On the points of the grid, with runs of at most `N` hops, every premise of 1
holds. -/
theorem a_horizon_by_length_meets_the_grids_end_with_an_edge {d : ℕ} (N : ℕ) :
    (∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), runCount (h :: w) = countHop h (runCount w)) ∧
      Bounded N ([] : List (Fin d × Bool)) ∧
      (∀ (h : Fin d × Bool) w, Bounded N (h :: w) → Bounded N w) ∧
      (∀ p q : Fin d → ℤ, (∀ k, coordRecord k p = coordRecord k q) → p = q) ∧
      (∀ (k : Fin d × ℤ) (w w' : List (Fin d × Bool)), Bounded N w → Bounded N w' →
        omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
          coordRecord k (runCount w) = coordRecord k (runCount w')) ∧
      ∀ w w' : List (Fin d × Bool), Bounded N w → Bounded N w' → runCount w = runCount w' →
        runCount w = runCount w' := by
  refine ⟨fun _ _ => rfl, Nat.zero_le N, fun _ _ hw => le_trans (Nat.le_succ _) hw, ?_, ?_,
    fun _ _ _ _ h => h⟩
  · intro p q h
    funext i
    have := h (i, p i)
    simp only [coordRecord, decide_true] at this
    exact (of_decide_eq_true this.symm).symm
  · intro k w w' _ _ hom
    have hc : runCount w = runCount w' := by
      funext i
      rw [a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing runCount rfl (fun _ _ => rfl) w i,
        a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing runCount rfl (fun _ _ => rfl) w' i,
        hom]
    rw [hc]

/-- **4. A point `N + 1` steps along an axis is no place:** no run of at most `N` hops reaches it. -/
theorem beyond_the_horizon_a_point_is_no_place {d : ℕ} (N : ℕ) (i : Fin d) :
    ∀ w : List (Fin d × Bool), Bounded N w → runCount w ≠ Pi.single i ((N : ℤ) + 1) := by
  intro w hw he
  have h1 := (a_runs_count_is_at_most_its_length w i).2
  have h2 := congrFun he i
  simp only [Pi.single_eq_same] at h2
  have h3 : (w.length : ℤ) ≤ N := by exact_mod_cast hw
  linarith

/-- **5. A ring beyond its horizon.** A ring of `n` places, runs of at most `N` hops, `2N < n`: two runs that
end at one place have one count. -/
theorem a_ring_wider_than_twice_the_horizon_meets_the_edge_condition (n N : ℕ) (hn : 2 * N < n) :
    ∀ w w' : List (Fin 1 × Bool), Bounded N w → Bounded N w' →
      ((runCount w 0 : ℤ) : ZMod n) = ((runCount w' 0 : ℤ) : ZMod n) → runCount w = runCount w' := by
  intro w w' hw hw' he
  have a1 := a_runs_count_is_at_most_its_length w 0
  have a2 := a_runs_count_is_at_most_its_length w' 0
  have b1 : (w.length : ℤ) ≤ N := by exact_mod_cast hw
  have b2 : (w'.length : ℤ) ≤ N := by exact_mod_cast hw'
  have hn' : (2 * N : ℤ) < n := by exact_mod_cast hn
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  obtain ⟨c, hc⟩ := he
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (n : ℤ) * c ≤ -(n : ℤ) := by nlinarith
      linarith [a1.1, a1.2, a2.1, a2.2]
    · have : (n : ℤ) ≤ (n : ℤ) * c := by nlinarith
      linarith [a1.1, a1.2, a2.1, a2.2]
  subst hc0
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  linarith

/-- 5. On the ring, the end of a run is its count round the ring, and the hop is one place round. -/
theorem on_the_ring_a_runs_end_is_its_count (n : ℕ) (h : Fin 1 × Bool) (w : List (Fin 1 × Bool)) :
    ((runCount (h :: w) 0 : ℤ) : ZMod n) = ringHop n h ((runCount w 0 : ℤ) : ZMod n) := by
  obtain ⟨j, b⟩ := h
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  cases b <;> simp [runCount, ringHop] <;> ring

/-- 5. The ring's records tell its places apart, and its runs read them through oriented multiplicity. -/
theorem the_rings_records_meet_B01_and_the_sentence (n : ℕ) :
    (∀ p q : ZMod n, (∀ k, ringRecord n k p = ringRecord n k q) → p = q) ∧
      ∀ k, ∀ w w' : List (Fin 1 × Bool), omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
        ringRecord n k ((runCount w 0 : ℤ) : ZMod n) = ringRecord n k ((runCount w' 0 : ℤ) : ZMod n) := by
  refine ⟨fun p q h => ?_, fun k w w' hom => ?_⟩
  · have := h p
    simp only [ringRecord, decide_true] at this
    exact (of_decide_eq_true this.symm).symm
  · rw [a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing runCount rfl (fun _ _ => rfl) w 0,
      a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing runCount rfl (fun _ _ => rfl) w' 0, hom]

/-- 5. With every run made, the ring fails the edge condition: `n` hops forward come back to the start with
count `n`. -/
theorem with_every_run_made_the_ring_fails_the_edge_condition (n : ℕ) (hn : 0 < n) :
    ¬ ∀ w w' : List (Fin 1 × Bool),
      ((runCount w 0 : ℤ) : ZMod n) = ((runCount w' 0 : ℤ) : ZMod n) → runCount w = runCount w' := by
  intro H
  have hrep : ∀ m : ℕ, runCount (List.replicate m ((0 : Fin 1), true)) 0 = m := by
    intro m
    induction m with
    | zero => simp [runCount]
    | succ m ih => simp [List.replicate_succ, runCount, ih]; ring
  have := congrFun (H (List.replicate n ((0 : Fin 1), true)) [] (by rw [hrep]; simp [runCount])) 0
  rw [hrep] at this
  simp [runCount] at this
  omega

end APFOne.GridWithAnEdge
