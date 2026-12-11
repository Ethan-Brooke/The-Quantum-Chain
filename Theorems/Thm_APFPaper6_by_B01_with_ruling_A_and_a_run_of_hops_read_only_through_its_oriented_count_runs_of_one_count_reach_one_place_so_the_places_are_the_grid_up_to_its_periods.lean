/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods
title: By B01, with ruling A and a run of hops read only through its oriented count, runs of one count reach one
 place; so the places are the grid, up to its periods
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 16:56 Pacific: "Derive it", of the sentence row
 370 rests on: a place is told apart from another only by the oriented count of the hops to it. A direction;
 not a ruling. Input used: B01 at revision 2026-11-28.1, "A physical object is its admissible continuation
 profile. Physical facts are fixed by that structure.", read here as: two places that no record tells apart
 are one place. Rulings used, by the records on file: 21 November 10:31 HST, A, where nothing is held the rule
 is the same at every place; 20 November 13:52 and 14:04 HST, a way's number is exactly what a count can read
 of it, now or later, and nothing more; record 107, a place is the family of contexts at a point, joined to
 its neighbours by ways; 18 November 15:39, a family is contexts joined by ways. The sign: rows 368 and 369.
 Imported: row 370 (pass 371).
status: PROVED, for any number of axes, from named hypotheses. (hB01) records that agree on two places make
 them one: B01 as read. (hA) what is at a place is the same at every place: ruling A, said of where nothing is
 held. (hkind) a record that bears on places reads what is at a place, or reads a run of hops to it through the
 run's oriented count and nothing more: this seat's reading of 13:52 said of runs of hops, with record 107.
 (hconn) every place is reached from one place by a run of hops: record 107 with 15:39. (hr0, hrc, hc0, hcc)
 what a run reaches and what it counts, hop by hop. Statement 6 adds (hnp): no run with a count other than
 nought comes back to where it began. That is not derived; statement 7 shows it is needed.
statement: in words.
 1. (two_runs_of_one_oriented_count_reach_one_place) Two runs of hops with one oriented count reach one place.
 2. (so_hops_commute_at_every_place) So hops along any two headings commute, at every place.
 3. (so_a_hop_and_its_way_back_return) And a hop and the hop to the other side of its axis come back.
 4. (every_whole_point_is_the_count_of_some_run) Every whole point is the count of some run.
 5. (so_the_places_are_the_whole_points_less_the_periods) There is a map from the whole points onto the
    places, taking nought to the start and each unit step to a hop, under which two points give one place
    exactly when their difference gives the start: the places are the grid less its periods.
 6. (so_where_no_run_with_a_count_comes_back_the_places_are_the_grid) Where no run with a count other than
    nought comes back, the places are the grid, one to one, each hop a unit step: the sentence of row 370.
 7. (control_a_closed_world_of_five_places_meets_every_premise_and_has_a_period) Control: five places round a
    ring meet every premise of statement 5, and five hops forward come back with count five.
note: What it shows. The sentence of row 370 is two halves. One half, runs of one count reach one place, is
 derived: from B01 as read, ruling A, and a run of hops read through its oriented count and nothing more.
 Hops commuting, the flatness of the grid, comes with it. The other half, places reached by runs of different
 count are different, is whether the world closes on itself. The premises do not settle it (statement 7): it is
 a matter of the whole, not of any place. Where it holds the places are the grid (statement 6), which is row
 370's conclusion. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_where_a_place_is_fixed_by_the_oriented_count_of_the_hops_to_it_the_places_are_the_grid_and_its_hops_commute_without_orientation_or_that_count_they_need_not_be
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFPaper6.GridFromRecords

/-- **1. Two runs of hops with one oriented count reach one place.** -/
theorem two_runs_of_one_oriented_count_reach_one_place {P C ι : Type*} {d : ℕ}
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkind : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)))
    (w w' : List (Fin d × Bool)) (h : cnt w = cnt w') : reach w = reach w' := by
  apply hB01
  intro k
  rcases hkind k with ⟨l, hl⟩ | ⟨f, hf⟩
  · rw [hl, hl, hA]
  · rw [hf, hf, h]

/-- **2. So hops along any two headings commute, at every place.** -/
theorem so_hops_commute_at_every_place {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p, ∃ w, reach w = p)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkind : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)))
    (h k : Fin d × Bool) (p : P) : hop h (hop k p) = hop k (hop h p) := by
  obtain ⟨w, rfl⟩ := hconn p
  simp only [← hrc]
  apply two_runs_of_one_oriented_count_reach_one_place reach cnt ρ ctx hB01 hA hkind
  rw [hcc, hcc, hcc, hcc]
  abel

/-- **3. And a hop and its way back come back.** -/
theorem so_a_hop_and_its_way_back_return {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p, ∃ w, reach w = p)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkind : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)))
    (i : Fin d) (p : P) :
    hop (i, false) (hop (i, true) p) = p ∧ hop (i, true) (hop (i, false) p) = p := by
  obtain ⟨w, rfl⟩ := hconn p
  simp only [← hrc]
  constructor <;> apply two_runs_of_one_oriented_count_reach_one_place reach cnt ρ ctx hB01 hA hkind <;>
    simp [hcc]

/-- **4. Every whole point is the count of some run.** -/
theorem every_whole_point_is_the_count_of_some_run {d : ℕ}
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (v : Fin d → ℤ) : ∃ w, cnt w = v := by
  have hT : ∀ i w, cnt ((i, true) :: w) = Pi.single i 1 + cnt w := fun i w => by simp [hcc]
  have hF : ∀ i w, cnt ((i, false) :: w) = -Pi.single i 1 + cnt w := fun i w => by simp [hcc]
  have up : ∀ (i : Fin d) (n : ℤ) (u : Fin d → ℤ), (∃ w, cnt w = u) → ∃ w, cnt w = u + Pi.single i n := by
    intro i n
    induction n using Int.induction_on with
    | zero => intro u hu; simpa using hu
    | succ m ih =>
      intro u hu
      obtain ⟨w, hw⟩ := ih u hu
      exact ⟨(i, true) :: w, by rw [hT, hw, Pi.single_add]; abel⟩
    | pred m ih =>
      intro u hu
      obtain ⟨w, hw⟩ := ih u hu
      exact ⟨(i, false) :: w, by rw [hF, hw, Pi.single_sub]; abel⟩
  have hs : ∀ s : Finset (Fin d), ∃ w, cnt w = ∑ i ∈ s, Pi.single i (v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [hc0]⟩
    | insert a s ha ih =>
      obtain ⟨w, hw⟩ := up a (v a) _ ih
      exact ⟨w, by rw [hw, Finset.sum_insert ha, add_comm]⟩
  obtain ⟨w, hw⟩ := hs Finset.univ
  exact ⟨w, by rw [hw, Finset.univ_sum_single]⟩

/-- **5. The places are the whole points less the periods.** -/
theorem so_the_places_are_the_whole_points_less_the_periods {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hr0 : reach [] = o) (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p, ∃ w, reach w = p)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkind : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w))) :
    ∃ φ : (Fin d → ℤ) → P, Function.Surjective φ ∧ φ 0 = o ∧ (∀ w, φ (cnt w) = reach w) ∧
      (∀ i v, φ (v + Pi.single i 1) = hop (i, true) (φ v)) ∧
      (∀ i v, φ (v - Pi.single i 1) = hop (i, false) (φ v)) ∧
      (∀ u v, φ u = φ v ↔ φ (u - v) = o) := by
  have one := two_runs_of_one_oriented_count_reach_one_place reach cnt ρ ctx hB01 hA hkind
  have ex := every_whole_point_is_the_count_of_some_run cnt hc0 hcc
  obtain ⟨φ, hφdef⟩ : ∃ φ : (Fin d → ℤ) → P, ∀ v, φ v = reach (Classical.choose (ex v)) :=
    ⟨fun v => reach (Classical.choose (ex v)), fun _ => rfl⟩
  have hφ : ∀ w, φ (cnt w) = reach w := fun w => by
    rw [hφdef]; exact one _ _ (Classical.choose_spec (ex (cnt w)))
  have happ : ∀ c x, reach (c ++ x) = c.foldr hop (reach x) := by
    intro c x
    induction c with
    | nil => rfl
    | cons h c ih => rw [List.cons_append, hrc, ih, List.foldr_cons]
  have hcnt : ∀ c x, cnt (c ++ x) = cnt c + cnt x := by
    intro c x
    induction c with
    | nil => rw [List.nil_append, hc0, zero_add]
    | cons h c ih => rw [List.cons_append, hcc, hcc, ih, add_assoc]
  have h0 : φ 0 = o := by rw [← hc0, hφ, hr0]
  refine ⟨φ, fun p => ?_, h0, hφ, fun i v => ?_, fun i v => ?_, fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := hconn p
    exact ⟨cnt w, hφ w⟩
  · obtain ⟨w, rfl⟩ := ex v
    have e : cnt w + Pi.single i 1 = cnt ((i, true) :: w) := by simp [hcc, add_comm]
    rw [e, hφ, hφ, hrc]
  · obtain ⟨w, rfl⟩ := ex v
    have e : cnt w - Pi.single i 1 = cnt ((i, false) :: w) := by
      simp [hcc, sub_eq_add_neg, add_comm]
    rw [e, hφ, hφ, hrc]
  · obtain ⟨c, hc⟩ := ex (-v)
    obtain ⟨x, rfl⟩ := ex u
    obtain ⟨y, rfl⟩ := ex v
    have e1 : cnt x - cnt y = cnt (c ++ x) := by rw [hcnt, hc]; abel
    have e2 : (0 : Fin d → ℤ) = cnt (c ++ y) := by rw [hcnt, hc]; abel
    rw [e1, hφ, happ, ← hφ x, h, hφ, ← happ, ← hφ, ← e2, h0]
  · obtain ⟨b, hb⟩ := ex v
    obtain ⟨a, ha⟩ := ex (u - v)
    have e1 : u = cnt (b ++ a) := by rw [hcnt, hb, ha]; abel
    rw [e1, hφ, happ, ← hφ a, ha, h, ← hr0, ← happ, List.append_nil, ← hφ, hb]

/-- **6. Where no run with a count comes back, the places are the grid.** -/
theorem so_where_no_run_with_a_count_comes_back_the_places_are_the_grid {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hr0 : reach [] = o) (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p, ∃ w, reach w = p)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkind : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : P ≃ (Fin d → ℤ), e o = 0 ∧ (∀ i p, e (hop (i, true) p) = e p + Pi.single i 1) ∧
      (∀ i p, e (hop (i, false) p) = e p - Pi.single i 1) := by
  obtain ⟨φ, hsurj, h0, hφ, hup, hdown, hiff⟩ :=
    so_the_places_are_the_whole_points_less_the_periods hop o reach cnt hr0 hrc hc0 hcc hconn ρ ctx hB01 hA
      hkind
  have hinj : Function.Injective φ := by
    intro u v huv
    have hz := (hiff u v).1 huv
    obtain ⟨w, hw⟩ := every_whole_point_is_the_count_of_some_run cnt hc0 hcc (u - v)
    rw [← hw, hφ] at hz
    have hw0 := hnp w hz
    rw [hw] at hw0
    exact sub_eq_zero.mp hw0
  obtain ⟨E, hE⟩ : ∃ E : (Fin d → ℤ) ≃ P, ∀ v, E v = φ v :=
    ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  refine ⟨E.symm, ?_, fun i p => ?_, fun i p => ?_⟩
  · rw [Equiv.symm_apply_eq, hE]
    exact h0.symm
  · obtain ⟨v, rfl⟩ := hsurj p
    rw [← hup, ← hE, ← hE, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := hsurj p
    rw [← hdown, ← hE, ← hE, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **7. Control: five places round a ring meet every premise and have a period.** -/
theorem control_a_closed_world_of_five_places_meets_every_premise_and_has_a_period :
    let hop : Fin 1 × Bool → ZMod 5 → ZMod 5 := fun h p => if h.2 then p + 1 else p - 1
    let reach : List (Fin 1 × Bool) → ZMod 5 := fun w => w.foldr hop 0
    let cnt : List (Fin 1 × Bool) → Fin 1 → ℤ :=
      fun w => (w.map (fun h => if h.2 then Pi.single h.1 1 else -Pi.single h.1 1)).sum
    (∀ h w, reach (h :: w) = hop h (reach w)) ∧
      (∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      reach [] = 0 ∧ cnt [] = 0 ∧ (∀ p, ∃ w, reach w = p) ∧
      (∀ p q : ZMod 5, (∀ k : ZMod 5, decide (p = k) = decide (q = k)) → p = q) ∧
      (∀ k : ZMod 5, ∃ f : (Fin 1 → ℤ) → Bool, ∀ w, decide (reach w = k) = f (cnt w)) ∧
      reach (List.replicate 5 (0, true)) = 0 ∧ cnt (List.replicate 5 (0, true)) ≠ 0 := by
  intro hop reach cnt
  have hrc : ∀ h w, reach (h :: w) = hop h (reach w) := fun h w => rfl
  have hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w := by
    intro h w
    simp [cnt]
  have hcast : ∀ w, reach w = ((cnt w 0 : ℤ) : ZMod 5) := by
    intro w
    induction w with
    | nil => simp [reach, cnt]
    | cons h w ih =>
      rw [hrc, hcc, ih]
      obtain ⟨i, s⟩ := h
      fin_cases i
      cases s <;> simp [hop] <;> ring
  refine ⟨hrc, hcc, rfl, by simp [cnt], fun p => ?_, fun p q h => ?_,
    fun k => ⟨fun v => decide (((v 0 : ℤ) : ZMod 5) = k), fun w => by rw [hcast]⟩, by decide, ?_⟩
  · fin_cases p
    exacts [⟨[], rfl⟩, ⟨[(0, true)], rfl⟩, ⟨[(0, true), (0, true)], rfl⟩,
      ⟨[(0, false), (0, false)], rfl⟩, ⟨[(0, false)], rfl⟩]
  · simpa using h q
  · intro h
    have e := congrFun h 0
    simp [cnt] at e

end APFPaper6.GridFromRecords
