/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_each_premise_at_the_six_ends_is_needed_with_any_one_left_out_its_end_does_not_hold_so_none_follows_from_the_rest_and_the_grids_end_needs_that_no_run_with_a_count_comes_back
title: Each premise at the six ends is needed: with any one left out, its end does not hold. So none follows from the
 rest at its end, and the grid's end needs as well that no run with a count comes back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 16:38 Pacific: "continue to work with sib". A direction;
 not a ruling. This seat's MSG 101 claimed the task: is each of the six premises needed, and does any follow from
 the others. The six ends are those of BASIS version 15: row 415, statements 5 to 8; row 371, statement 6; row 376,
 statement 3. Each statement here is the end as typed, with one hypothesis left out, and says it does not hold.
 Grounds of the hypotheses, as BASIS version 5 lists them and the records on file give them: B01, as call 7 reads
 it; counts one and two ways at a time by tables the knock keeps, call 6 with call 11; the sign, record 104 with
 calls 2 and 3; ruling A; call 4; call 5; every ring at a place is held, call 26 (record 120); no run with a count
 other than nought comes back, left open by record 108. Row 371, statement 7 (five places round a ring) is used
 for statement 7 here. K3's control (the agreement is kept by the knock) is used for statement 13.
status: PROVED. No definition is added. Every world is written out in its statement's proof.
statement: in words.
 1. Where a hop and its way back land on one place, no coordinate counts the hops.
 2. Where a run with a count other than nought comes back to where it began, no coordinate counts the hops.
 3 to 7. The grid's end (row 371, statement 6) does not hold with any one of these left out: B01; ruling A; call 4
    (a run of hops is read only through its oriented count); call 5 (every place is reached); no run with a count
    comes back.
 8 and 9. The end of one tally (row 415, statement 5) does not hold with B01 left out, or with its counts left out.
 10 to 13. The end of one number (row 415, statement 7) does not hold with any one of these left out: B01; its
    counts; that the knock keeps the tables; the sign.
 14 and 15. The field's end (row 415, statement 8) does not hold with "every ring is held" left out, or with "in
    step" left out.
note: What it shows. At each end, no hypothesis follows from the rest: were one to follow, the end with it left
 out would hold. The worlds are small. For 3 to 5, a line where a hop and its way back both go up; for 6, the whole
 line and one place no run reaches; for 7, five places round a ring; for 8 to 11, two contexts in the two orders;
 for 12, a table the reverse turns over in its first place that the knock does not keep, with three contexts
 against one; for 13, the agreement, with a context and its crossed twin against no context; for 14, two blank
 rings; for 15, no family and the number one. Statement 2 is the general form of what 7 uses. A CORRECTION OF
 THIS SEAT'S BASIS PAGES. From version 4 on they say "6 premises at the ends". The grid's end carries a further
 hypothesis, that no run with a count comes back, open by record 108; versions 1 to 3 named it, later ones dropped
 it. Statement 7 shows it is needed. The field's end carries "every ring is held", whose ground is call 26, and
 "in step", which is what the end is about. WHAT IT DOES NOT SHOW. That the hypotheses of each end hold together
 in some world: not typed here. That any premise is true, or forced by the inputs. Statements 2 and 6 of row 415
 and row 376's end have no hypothesis, so nothing is left out of them. The grid's end's four hypotheses that say
 how reach and the count are built are definitions put as hypotheses; none is left out here. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFOne.PremisesAtTheEnds

open APFOne.FamilyOnTheRing APFSib.UnitWays APFPaper5.K1.SideAndRing APFPaper6.TurnRule3 APFMark.Inside

/-- **1. Where a hop and its way back land on one place, no coordinate counts the hops.** -/
theorem where_a_hop_and_its_way_back_land_on_one_place_no_coordinate_counts_the_hops {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (i : Fin d) (p : P) (h : hop (i, true) p = hop (i, false) p) :
    ¬ ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  rintro ⟨e, -, h1, h2⟩
  have h3 : e p + Pi.single i (1 : ℤ) = e p - Pi.single i 1 := by
    rw [← h1 i p, ← h2 i p, h]
  have h4 := congrFun h3 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at h4
  omega

/-- **2. Where a run with a count other than nought comes back, no coordinate counts the hops.** -/
theorem where_a_run_with_a_count_comes_back_no_coordinate_counts_the_hops {P : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrc : ∀ h w, reach (h :: w) = hop h (reach w)) (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (w : List (Fin d × Bool)) (hw : reach w = o) (hn : cnt w ≠ 0) :
    ¬ ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  rintro ⟨e, he, h1, h2⟩
  have key : ∀ v, e (reach v) = cnt v := by
    intro v
    induction v with
    | nil => rw [hr0, hc0, he]
    | cons h v ih =>
      rw [hrc, hcc]
      obtain ⟨i, s⟩ := h
      cases s
      · rw [h2, ih]; simp [sub_eq_add_neg, add_comm]
      · rw [h1, ih]; simp [add_comm]
  exact hn (by rw [← key, hw, he])

/-- **3. The grid's end with B01 left out does not hold.** A line of places where a hop and its way back both go
up meets every other hypothesis. -/
theorem the_grids_end_with_B01_left_out_does_not_hold :
    ¬ ∀ (P C ι : Type) (d : ℕ) (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
      (cnt : List (Fin d × Bool) → Fin d → ℤ),
      reach [] = o → (∀ h w, reach (h :: w) = hop h (reach w)) → cnt [] = 0 →
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) →
      (∀ p, ∃ w, reach w = p) →
      ∀ (ρ : ι → P → Bool) (ctx : P → C),
      (∀ p q, ctx p = ctx q) →
      (∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨ ∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) →
      (∀ w, reach w = o → cnt w = 0) →
      ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
        ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  intro h
  refine where_a_hop_and_its_way_back_land_on_one_place_no_coordinate_counts_the_hops
    (fun (_ : Fin 1 × Bool) (p : ℕ) => p + 1) 0 0 0 rfl ?_
  exact h ℕ Unit Empty 1 (fun _ p => p + 1) 0 (fun w => w.length)
    (fun w => w.foldr (fun h acc => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + acc) 0)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun p => ⟨List.replicate p (0, true), List.length_replicate⟩)
    (fun k => k.elim) (fun _ => ()) (fun _ _ => rfl) (fun k => k.elim)
    (fun w hw => by rw [List.eq_nil_of_length_eq_zero hw]; rfl)

/-- **4. The grid's end with ruling A left out does not hold.** The same line, where each place has a context of
its own and the records read the context. -/
theorem the_grids_end_with_ruling_A_left_out_does_not_hold :
    ¬ ∀ (P C ι : Type) (d : ℕ) (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
      (cnt : List (Fin d × Bool) → Fin d → ℤ),
      reach [] = o → (∀ h w, reach (h :: w) = hop h (reach w)) → cnt [] = 0 →
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) →
      (∀ p, ∃ w, reach w = p) →
      ∀ (ρ : ι → P → Bool) (ctx : P → C),
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) →
      (∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨ ∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) →
      (∀ w, reach w = o → cnt w = 0) →
      ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
        ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  intro h
  refine where_a_hop_and_its_way_back_land_on_one_place_no_coordinate_counts_the_hops
    (fun (_ : Fin 1 × Bool) (p : ℕ) => p + 1) 0 0 0 rfl ?_
  exact h ℕ ℕ ℕ 1 (fun _ p => p + 1) 0 (fun w => w.length)
    (fun w => w.foldr (fun h acc => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + acc) 0)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun p => ⟨List.replicate p (0, true), List.length_replicate⟩)
    (fun k p => decide (p = k)) id (fun p q hpq => by simpa [eq_comm] using hpq q)
    (fun k => Or.inl ⟨fun c => decide (c = k), fun _ => rfl⟩)
    (fun w hw => by rw [List.eq_nil_of_length_eq_zero hw]; rfl)

/-- **5. The grid's end with call 4 left out does not hold.** The same line, one context everywhere, and records
that read the place itself. -/
theorem the_grids_end_with_call_4_left_out_does_not_hold :
    ¬ ∀ (P C ι : Type) (d : ℕ) (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
      (cnt : List (Fin d × Bool) → Fin d → ℤ),
      reach [] = o → (∀ h w, reach (h :: w) = hop h (reach w)) → cnt [] = 0 →
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) →
      (∀ p, ∃ w, reach w = p) →
      ∀ (ρ : ι → P → Bool) (ctx : P → C),
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) →
      (∀ p q, ctx p = ctx q) →
      (∀ w, reach w = o → cnt w = 0) →
      ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
        ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  intro h
  refine where_a_hop_and_its_way_back_land_on_one_place_no_coordinate_counts_the_hops
    (fun (_ : Fin 1 × Bool) (p : ℕ) => p + 1) 0 0 0 rfl ?_
  exact h ℕ Unit ℕ 1 (fun _ p => p + 1) 0 (fun w => w.length)
    (fun w => w.foldr (fun h acc => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + acc) 0)
    rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun p => ⟨List.replicate p (0, true), List.length_replicate⟩)
    (fun k p => decide (p = k)) (fun _ => ()) (fun p q hpq => by simpa [eq_comm] using hpq q)
    (fun _ _ => rfl)
    (fun w hw => by rw [List.eq_nil_of_length_eq_zero hw]; rfl)

/-- **6. The grid's end with call 5 left out does not hold.** The whole line, and one place no run reaches, where
every hop stays. -/
theorem the_grids_end_with_call_5_left_out_does_not_hold :
    ¬ ∀ (P C ι : Type) (d : ℕ) (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
      (cnt : List (Fin d × Bool) → Fin d → ℤ),
      reach [] = o → (∀ h w, reach (h :: w) = hop h (reach w)) → cnt [] = 0 →
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) →
      ∀ (ρ : ι → P → Bool) (ctx : P → C),
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) →
      (∀ p q, ctx p = ctx q) →
      (∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨ ∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) →
      (∀ w, reach w = o → cnt w = 0) →
      ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
        ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  intro h
  let hop : Fin 1 × Bool → Option ℤ → Option ℤ := fun h p => p.map (fun n => if h.2 then n + 1 else n - 1)
  let reach : List (Fin 1 × Bool) → Option ℤ := fun w => w.foldr hop (some 0)
  let cnt : List (Fin 1 × Bool) → Fin 1 → ℤ :=
    fun w => w.foldr (fun h acc => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + acc) 0
  have hcast : ∀ w, reach w = some (cnt w 0) := by
    intro w
    induction w with
    | nil => rfl
    | cons h w ih =>
      show hop h (reach w) = some (cnt (h :: w) 0)
      rw [ih]
      obtain ⟨i, s⟩ := h
      fin_cases i
      cases s <;> simp [hop, cnt] <;> ring
  refine where_a_hop_and_its_way_back_land_on_one_place_no_coordinate_counts_the_hops hop (some 0) 0 none rfl ?_
  refine h (Option ℤ) Unit (Option ℤ) 1 hop (some 0) reach cnt rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun k p => decide (p = k)) (fun _ => ()) (fun p q hpq => by simpa [eq_comm] using hpq q) (fun _ _ => rfl)
    (fun k => Or.inr ⟨fun c => decide (some (c 0) = k), fun w => by rw [hcast]⟩) ?_
  intro w hw
  rw [hcast] at hw
  funext i
  fin_cases i
  simpa using hw

/-- **7. The grid's end with "no run with a count comes back" left out does not hold.** Row 371's five places
round a ring (statement 7 there) meet every other hypothesis. -/
theorem the_grids_end_with_no_run_coming_back_left_out_does_not_hold :
    ¬ ∀ (P C ι : Type) (d : ℕ) (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
      (cnt : List (Fin d × Bool) → Fin d → ℤ),
      reach [] = o → (∀ h w, reach (h :: w) = hop h (reach w)) → cnt [] = 0 →
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) →
      (∀ p, ∃ w, reach w = p) →
      ∀ (ρ : ι → P → Bool) (ctx : P → C),
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) →
      (∀ p q, ctx p = ctx q) →
      (∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨ ∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) →
      ∃ e : P → (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
        ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 := by
  intro h
  obtain ⟨hrc, hcc, hr0, hc0, hconn, hB01, hkind, hper, hcount⟩ :=
    APFPaper6.GridFromRecords.control_a_closed_world_of_five_places_meets_every_premise_and_has_a_period
  have hE := h (ZMod 5) Unit (ZMod 5) 1 (fun h p => if h.2 = true then p + 1 else p - 1) 0
    (fun w => w.foldr (fun h p => if h.2 = true then p + 1 else p - 1) 0)
    (fun w => (w.map (fun h => if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1)).sum)
    hr0 hrc hc0 hcc hconn (fun k p => decide (p = k)) (fun _ => ()) hB01 (fun _ _ => rfl)
    (fun k => Or.inr (hkind k))
  exact where_a_run_with_a_count_comes_back_no_coordinate_counts_the_hops
    (fun h p => if h.2 = true then p + 1 else p - 1) 0
    (fun w => w.foldr (fun h p => if h.2 = true then p + 1 else p - 1) 0)
    (fun w => (w.map (fun h => if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1)).sum)
    hr0 hrc hc0 hcc _ hper hcount hE

/-- **8. The end of one tally with B01 left out does not hold.** Two families of the same two contexts in the two
orders hold one tally and are two lists. -/
theorem the_end_of_one_tally_with_B01_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam', tallyOf fam = tallyOf fam' → obj fam = obj fam' := by
  intro h
  have hne : ([((false, fun _ => false), (false, fun _ => false)), ((false, fun _ => true), (false, fun _ => true))] : Family) ≠
      [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => false), (false, fun _ => false))] := by
    intro hl
    have := congrArg (fun c : Ctx2 => c.1.2 3) (List.cons.inj hl).1
    simp at this
  exact hne (h Family Empty id (fun k => k.elim) (fun k => k.elim) _ _
    (by simp only [tallyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact add_comm _ _))

/-- **9. The end of one tally with its counts left out does not hold.** Records that read the list itself. -/
theorem the_end_of_one_tally_with_its_counts_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') →
      ∀ fam fam', tallyOf fam = tallyOf fam' → obj fam = obj fam' := by
  intro h
  have hne : ([((false, fun _ => false), (false, fun _ => false)), ((false, fun _ => true), (false, fun _ => true))] : Family) ≠
      [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => false), (false, fun _ => false))] := by
    intro hl
    have := congrArg (fun c : Ctx2 => c.1.2 3) (List.cons.inj hl).1
    simp at this
  exact hne (h Family Family id (fun k o => decide (o = k)) (fun o o' ho => by simpa [eq_comm] using ho o') _ _
    (by simp only [tallyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact add_comm _ _))

/-- **10. The end of one number with B01 left out does not hold.** -/
theorem the_end_of_one_number_with_B01_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam', numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam' := by
  intro h
  have hne : ([((false, fun _ => false), (false, fun _ => false)), ((false, fun _ => true), (false, fun _ => true))] : Family) ≠
      [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => false), (false, fun _ => false))] := by
    intro hl
    have := congrArg (fun c : Ctx2 => c.1.2 3) (List.cons.inj hl).1
    simp at this
  exact hne (h Family Empty id (fun k => k.elim) (fun k => k.elim) _ _
    (congrArg numT (by
      simp only [tallyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact add_comm _ _)))

/-- **11. The end of one number with its counts left out does not hold.** -/
theorem the_end_of_one_number_with_its_counts_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') →
      ∀ fam fam', numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam' := by
  intro h
  have hne : ([((false, fun _ => false), (false, fun _ => false)), ((false, fun _ => true), (false, fun _ => true))] : Family) ≠
      [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => false), (false, fun _ => false))] := by
    intro hl
    have := congrArg (fun c : Ctx2 => c.1.2 3) (List.cons.inj hl).1
    simp at this
  exact hne (h Family Family id (fun k o => decide (o = k)) (fun o o' ho => by simpa [eq_comm] using ho o') _ _
    (congrArg numT (by
      simp only [tallyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact add_comm _ _)))

/-- **12. The end of one number with "tables the knock keeps" left out does not hold.** A table the reverse turns
over in its first place, that the knock does not keep, tells two families of one number apart. -/
theorem the_end_of_one_number_with_tables_the_knock_keeps_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') →
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (oppU w) w' = -P w w') ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam', numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam' := by
  intro h
  have hs : ∀ w w' : UWay, signZ (oppU w).2.1 * (if w' = (true, true, true) then 1 else 0) =
      -(signZ w.2.1 * (if w' = (true, true, true) then 1 else 0)) := by
    intro w w'
    obtain ⟨a, b, c⟩ := w
    cases b <;> by_cases hw : w' = (true, true, true) <;> simp [oppU, signZ, hw]
  have := h ℤ ℤ (countTwo fun w w' => signZ w.2.1 * (if w' = (true, true, true) then 1 else 0))
    (fun k o => decide (o = k)) (fun o o' ho => by simpa [eq_comm] using ho o')
    (fun k => ⟨fun w w' => signZ w.2.1 * (if w' = (true, true, true) then 1 else 0), fun _ => 0,
      fun _ b => decide (b = k), hs, fun _ => rfl⟩)
    [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => true), (false, fun _ => true)),
      ((false, fun _ => false), (false, fun _ => false))]
    [((false, fun _ => true), (false, fun _ => true))] (by ext <;> decide)
  revert this
  decide

/-- **13. The end of one number with the sign left out does not hold.** The agreement is kept by the knock, and
tells a family whose ways cancel from the empty family. -/
theorem the_end_of_one_number_with_the_sign_left_out_does_not_hold :
    ¬ ∀ (O ι : Type) (obj : Family → O) (ρ : ι → O → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') →
      (∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
        (∀ w w', P (knockU w) (knockU w') = P w w') ∧
        ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) →
      ∀ fam fam', numT (tallyOf fam) = numT (tallyOf fam') → obj fam = obj fam' := by
  intro h
  have := h ℤ ℤ (countTwo agreeU) (fun k o => decide (o = k)) (fun o o' ho => by simpa [eq_comm] using ho o')
    (fun k => ⟨agreeU, fun _ => 0, fun _ b => decide (b = k),
      APFPaper5.K3.CountsReadOnlyTheNumber.control_the_agreement_is_kept_by_the_common_knock_and_the_reverse_does_not_turn_it_over.1,
      fun _ => rfl⟩)
    [((false, fun _ => true), (false, fun _ => true)), ((false, fun _ => false), (false, fun _ => false))]
    [] (by ext <;> decide)
  revert this
  decide

/-- **14. The field's end with "every ring is held" left out does not hold.** A family of one context of two
blank rings, side unturned, at every point. -/
theorem the_fields_end_with_held_rings_left_out_does_not_hold :
    ¬ ∀ (F : V3 → Num4) (FF : FamilyField),
      (∀ p, F p = numT (tallyOf (FF p))) →
      ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ (F p) = numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2))) := by
  intro h
  have := congrArg Num4.r (h (fun _ => numT (tallyOf [((false, fun _ => false), (false, fun _ => false))]))
    (fun _ => [((false, fun _ => false), (false, fun _ => false))]) (fun _ => rfl) ⟨0, 0, 0⟩)
  revert this
  decide

/-- **15. The field's end with "in step" left out does not hold.** No family anywhere, and the number one at every
point. -/
theorem the_fields_end_with_in_step_left_out_does_not_hold :
    ¬ ∀ (F : V3 → Num4) (FF : FamilyField),
      (∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) →
      ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ (F p) = numT (tallyOf ((FF p).map fun c => (knock c.1, knock c.2))) := by
  intro h
  have := congrArg Num4.x (h (fun _ => ⟨1, 0, 0, 0⟩) (fun _ => []) (fun _ c hc => absurd hc List.not_mem_nil)
    ⟨0, 0, 0⟩)
  revert this
  decide

end APFOne.PremisesAtTheEnds
