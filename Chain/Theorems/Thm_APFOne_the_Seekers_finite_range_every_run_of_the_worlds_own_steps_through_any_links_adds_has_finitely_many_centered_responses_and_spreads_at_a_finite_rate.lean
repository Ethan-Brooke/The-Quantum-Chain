/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_Seekers_finite_range_every_run_of_the_worlds_own_steps_through_any_links_adds_has_finitely_many_centered_responses_and_spreads_at_a_finite_rate
title: The Seeker's finite range, in tree form. An additive integer reading of whole fields reads only a bounded
 ball; a rule by axis that adds and has finitely many kinds of response has a band, so a rate of spread; and every run
 of the world's own steps through any links adds, has finitely many centered responses, and spreads at a finite rate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:14 Pacific: "yes, proceed as advised", to this seat's
 question whether to retype the Seeker's installed56 into the tree. A direction. The Seeker's 055 (count55, end55,
 expand55, descent55, finite55; scalar55, centered55, uniform55; triangle55, propagate55, general55) and 056
 (combine56, factor56, shift56, tick56, except56, prefix56, word56, installed56), built at this seat and matched
 (audits K55 and L56 equal his). Their statements and proofs are carried, with the changes named in the definition
 file beside this one, and with the rate said for every schedule of axes. His theorems that use W-04 (key55,
 periodic55, repeat55, nativeRate55, actual55, joined55) are not carried.
status: PROVED, of the definitions on file. Row 492 supplies that every run adds (every_run_adds). Nothing here uses
 W-04 or any choice of links.
statement: in words.
 1. (finite55) An integer reading of whole fields that adds reads only the places of size R or less, for some R,
    whatever size w is used: integers are slender. (count55, end55, expand55, descent55 are its steps.)
 2. (scalar55, centered55) So a rule that adds reads, at a place, only a bounded ball around it.
 3. (uniform55) A rule by axis that adds, and whose centered responses fall into finitely many kinds, has one band.
 4. (triangle55, propagate55, general55) A band gives a rate of spread: after n steps on any schedule, a place reads
    only places at distance R times n or less.
 5. (word56, installed56) Every run of the world's own steps (row 492), through any links, adds, has finitely many
    centered responses, and spreads at a finite rate.
note: Beside the chain. It gives no period, no cell and no one rate for all words (the Seeker's 056), so it does not
 bear on the tube form. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheSeekersFiniteRangeTheTaxicabRadiusAFieldsSumAdditiveReadingsAStepByAxisRunOnASchedulePlaceCenteredResponsesAndARateOfSpread
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying

namespace APFOne.SeekersFiniteRange

theorem count55 (h : (V3 → Num4) → ℤ) (a : additive h) (n : ℕ) (f : V3 → Num4) :
    h (fun p => many n (f p)) = n * h f := by
  induction n with
  | zero =>
    have e := a (fun _ => ⟨0, 0, 0, 0⟩) (fun _ => ⟨0, 0, 0, 0⟩)
    change h (fun _ => ⟨0, 0, 0, 0⟩) = _ at e
    change h (fun _ => ⟨0, 0, 0, 0⟩) = (↑(0:ℕ) : ℤ) * h f
    omega
  | succ n ih =>
    change h (addF f (fun p => many n (f p))) = _
    rw [a, ih, Nat.cast_succ]
    ring

theorem end55 (u : ℕ → V3 → Num4) (c : ℕ → ℕ) (p : V3) (d n : ℕ)
    (h : u (n + d) p = ⟨0, 0, 0, 0⟩) :
    tower u c p (d + 1) n = tower u c p d n := by
  induction d generalizing n with
  | zero =>
    have z (k : ℕ) : many k ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [many, ih]; simp [add4]
    rw [tower, tower, tower, z]
    change u n p = ⟨0, 0, 0, 0⟩ at h
    rw [h]; simp [add4]
  | succ d ih =>
    have t := ih (n + 1) (by rwa [show n + 1 + d = n + (d + 1) by omega])
    rw [tower, t]
    rfl

theorem expand55 (w : V3 → ℕ) (u : ℕ → V3 → Num4) (c : ℕ → ℕ)
    (h : ∀ n p, w p ≤ n → u n p = ⟨0, 0, 0, 0⟩) (n : ℕ) :
    series w u c n = addF (u n) (fun p => many (c n) (series w u c (n + 1) p)) := by
  funext p
  exact (end55 u c p (w p) n (h _ _ (by omega))).symm

theorem descent55 (a b : ℤ) (e : a ≠ 0) :
    a + (2 * |a| + 2) * b ≠ 0 ∧ (b ≠ 0 → |b| < |a + (2 * |a| + 2) * b|) := by
  by_cases h : b = 0
  · simp [h, e]
  have q : (1:ℤ) ≤ |b| := by rw [abs_eq_max_neg]; omega
  have t : |(2 * |a| + 2) * b| = (2 * |a| + 2) * |b| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2 * |a| + 2)]
  have g := abs_sub_le (a + (2 * |a| + 2) * b) 0 a
  rw [add_sub_cancel_left, sub_zero, zero_sub, abs_neg, t] at g
  have strong : |b| < |a + (2 * |a| + 2) * b| := by
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) (sub_nonneg.mpr q)]
  exact ⟨fun bad => by rw [bad, abs_zero] at strong; omega, fun _ => strong⟩

/-- 1. **Integers are slender.** An additive integer reading of whole fields reads only a bounded ball. -/
theorem finite55 (w : V3 → ℕ) (h : (V3 → Num4) → ℤ) (a : additive h) :
    ∃ R : ℕ, ∀ F : V3 → Num4, (∀ p, w p ≤ R → F p = ⟨0, 0, 0, 0⟩) → h F = 0 := by
  by_contra! no
  choose u hu ne using no
  let c (n : ℕ) := 2 * (h (u n)).natAbs + 2
  let v (n : ℕ) := h (series w u c n)
  have eq (n : ℕ) : v n = h (u n) + (2 * |h (u n)| + 2) * v (n + 1) := by
    unfold v
    rw [expand55 w u c hu n, a, count55 h a]
    simp [c]
  have nz (n : ℕ) : v n ≠ 0 := (eq n).symm ▸ (descent55 _ (v (n + 1)) (ne n)).1
  have drop (n : ℕ) : |v (n + 1)| < |v n| := by
    rw [eq n]
    exact (descent55 _ _ (ne n)).2 (nz _)
  have bound (n : ℕ) : (n:ℤ) + |v n| ≤ |v 0| := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; have := drop n; omega
  have t := bound ((v 0).natAbs + 1)
  rw [Nat.cast_succ, Int.natCast_natAbs] at t
  have := abs_nonneg (v ((v 0).natAbs + 1))
  omega

theorem scalar55 (h : (V3 → Num4) → ℤ) (a : additive h) :
    ∃ R : ℕ, ∀ F G : V3 → Num4, (∀ q, radius q ≤ (R:ℤ) → F q = G q) → h F = h G := by
  obtain ⟨R, t⟩ := finite55 (fun q => (radius q).natAbs) h a
  refine ⟨R, ?_⟩
  intro F G e
  let H : V3 → Num4 := fun q => ⟨(F q).r - (G q).r, (F q).x - (G q).x, (F q).y - (G q).y, (F q).z - (G q).z⟩
  have z : h H = 0 := by
    apply t
    intro q l
    have r : radius q ≤ (R:ℤ) := by
      exact le_trans (le_abs_self _) (by rw [← Int.natCast_natAbs]; exact_mod_cast l)
    simp [H, e q r]
  have v : addF H G = F := by
    funext q
    simp [addF, H, add4]
  rw [← v, a, z, zero_add]

/-- 2. **A rule that adds reads, at a place, only a bounded ball around it.** -/
theorem centered55 (D : Fin 3 → (V3 → Num4) → V3 → Num4) (a : adds D) (k : Fin 3) (p : V3) :
    ∃ R : ℕ, ∀ F G : V3 → Num4, (∀ q, radius q ≤ (R:ℤ) → F q = G q) →
      coords D k p F = coords D k p G := by
  have h (i : Fin 4) : additive (fun F => entry i (coords D k p F)) := by
    intro F G
    change entry i (D k (addF (fun q => F (diff q p)) (fun q => G (diff q p))) p) = _
    rw [a]
    fin_cases i <;> rfl
  choose r hr using fun i => scalar55 _ (h i)
  obtain ⟨R, u⟩ := (Set.finite_range r).bddAbove
  refine ⟨R, ?_⟩
  intro F G e
  have b (i : Fin 4) := hr i F G (fun q l => e q
    (le_trans l (by exact_mod_cast (show r i ≤ R from u (Set.mem_range_self i)))))
  exact Num4.ext (b 0) (b 1) (b 2) (b 3)

/-- 3. **Finitely many kinds of response give one band.** -/
theorem uniform55 {A : Type} [Finite A] (D : Fin 3 → (V3 → Num4) → V3 → Num4) (a : adds D)
    (key : Fin 3 → V3 → A)
    (rep : ∀ k p l q, key k p = key l q → coords D k p = coords D l q) :
    ∃ R, band D R := by
  let keys' : (Fin 3 × V3) → A := fun i => key i.1 i.2
  let S := Set.range keys'
  have witness (i : S) : ∃ z, keys' z = i.val := i.property
  choose z hz using witness
  choose r hr using fun i => centered55 D a (z i).1 (z i).2
  obtain ⟨R, u⟩ := (Set.finite_range r).bddAbove
  refine ⟨R, ?_⟩
  intro k p F G e
  let i : S := ⟨key k p, Set.mem_range_self (k, p)⟩
  have b := hr i (fun q => F (plus q p)) (fun q => G (plus q p))
  rw [rep _ _ k p (hz i)] at b
  have t : ∀ q, diff (plus q p) p = q := by intro q; simp [diff, plus]
  have s := b (by
    intro q v
    apply e
    rw [dist, t]
    exact le_trans v (by exact_mod_cast (show r i ≤ R from u (Set.mem_range_self i))))
  simpa [coords, plus, diff] using s

theorem triangle55 (p q r : V3) : dist p r ≤ dist p q + dist q r := by
  simp only [dist, radius, diff]
  linarith [abs_sub_le p.x q.x r.x, abs_sub_le p.y q.y r.y, abs_sub_le p.z q.z r.z]

/-- 4. **A band gives a rate of spread, on every schedule.** -/
theorem propagate55 (D : Fin 3 → (V3 → Num4) → V3 → Num4) (R : ℕ) (b : band D R) : rate D R := by
  intro σ F G n p
  induction n generalizing p with
  | zero =>
    intro h
    exact h p (by simp [dist, radius, diff])
  | succ n ih =>
    intro h
    rw [evolve, evolve]
    apply b
    intro q u
    apply ih
    intro r v
    apply h
    rw [Nat.cast_succ, mul_add, mul_one]
    exact le_trans (triangle55 r q p) (add_le_add v u)

theorem general55 {A : Type} [Finite A] (D : Fin 3 → (V3 → Num4) → V3 → Num4) (a : adds D)
    (key : Fin 3 → V3 → A)
    (rep : ∀ k p l q, key k p = key l q → coords D k p = coords D l q) :
    ∃ R, rate D R := by
  obtain ⟨R, b⟩ := uniform55 D a key rep
  exact ⟨R, propagate55 D R b⟩

theorem combine56 {α β : Type} (f : V3 → α) (g : V3 → β)
    (a : (Set.range f).Finite) (b : (Set.range g).Finite) :
    (Set.range (fun p => (f p, g p))).Finite := by
  apply (a.prod b).subset
  rintro _ ⟨p, rfl⟩
  exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩

theorem factor56 {α β : Type} (key : V3 → α) (f : V3 → β)
    (a : (Set.range key).Finite) (e : ∀ p q, key p = key q → f p = f q) :
    (Set.range f).Finite := by
  let s := Set.range key
  have w (i : s) : ∃ p, key p = i.val := i.property
  choose z hz using w
  have : Finite s := a
  apply (Set.finite_range (fun i : s => f (z i))).subset
  rintro _ ⟨p, rfl⟩
  let i : s := ⟨key p, Set.mem_range_self _⟩
  exact ⟨i, e _ _ (hz i)⟩

theorem shift56 (D : (V3 → Num4) → V3 → Num4) (p t : V3) (F : V3 → Num4) :
    D (fun x => F (diff x p)) t = cen D t (fun x => F (plus x (diff t p))) := by
  have a (x : V3) : plus (diff x t) (diff t p) = diff x p := by
    simp [plus, diff]
  simp only [cen, a]

theorem tick56 (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (D : (V3 → Num4) → V3 → Num4) (h : repeats D) :
    repeats (fun F => tickThrough k (L k) (D F)) := by
  have aux (t : V3 → V3) : (Set.range (fun p => cen D (t p))).Finite := by
    apply Set.Finite.subset h
    rintro _ ⟨p, rfl⟩
    exact Set.mem_range_self _
  apply factor56 (fun p => ((L k (behind k p), L k p), (cen D (behind k p), cen D (ahead k p))))
    _ (combine56 _ _ (Set.toFinite _) (combine56 _ _ (aux _) (aux _)))
  intro p q e
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨u, v⟩, a, b⟩ := e
  funext F
  have same (x y : V3) (c : cen D x = cen D y) (d : diff x p = diff y q) :
      D (fun t => F (diff t p)) x = D (fun t => F (diff t q)) y := by
    rw [shift56 D p x F, shift56 D q y F, c, d]
  have l := same _ _ a (by fin_cases k <;> simp [diff, behind])
  have r := same _ _ b (by fin_cases k <;> simp [diff, ahead])
  simp only [cen, tickThrough, u, v, l, r]

theorem except56 (D E : (V3 → Num4) → V3 → Num4) (h : repeats D) (q : V3)
    (r : ∀ F p, p ≠ q → E F p = D F p) : repeats E := by
  unfold repeats at *
  apply (h.insert (cen E q)).subset
  rintro _ ⟨p, rfl⟩
  by_cases e : p = q
  · subst p
    exact Or.inl rfl
  · exact Or.inr ⟨p, funext fun F => (r _ p e).symm⟩

theorem prefix56 (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (D : (V3 → Num4) → V3 → Num4)
    (h : repeats D) : repeats (fun F => runW L l (D F)) := by
  induction l generalizing D with
  | nil => exact h
  | cons st l ih =>
    cases st with
    | tick k => exact ih _ (tick56 L k D h)
    | make q s =>
      apply ih (fun F => makeW q s (D F))
      apply except56 (fun _ _ => ⟨0, 0, 0, 0⟩) _ _ q
      · intro F p e
        simp [makeW, onlyAt, e]
      · unfold repeats cen
        exact Set.finite_range_const
    | knock =>
      apply ih (fun F p => iTurn (D F p))
      exact Set.Finite.image (fun f : (V3 → Num4) → Num4 => fun F => iTurn (f F)) h |>.subset (by
        rintro _ ⟨p, rfl⟩
        exact ⟨cen D p, Set.mem_range_self _, rfl⟩)
    | knockAt q =>
      apply ih (fun F => knockAtW q (D F))
      apply except56 D _ h q
      intro F p e
      have a : ¬ (p.x = q.x ∧ p.y = q.y ∧ p.z = q.z) := by
        cases p; cases q; simp_all
      simp [knockAtW, a]

theorem word56 (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) : repeats (runW L l) := by
  apply prefix56 L l id
  unfold repeats cen
  simp only [id_eq, diff, sub_self]
  exact Set.finite_range_const

/-- 5. **Every run of the world's own steps, through any links, adds, has finitely many centered responses, and
spreads at a finite rate.** -/
theorem installed56 (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) :
    adds (fun _ => runW L l) ∧ repeats (runW L l) ∧ ∃ R, rate (fun _ => runW L l) R := by
  have a : adds (fun _ => runW L l) := fun _ => every_run_adds L l
  have h := word56 L l
  have : Finite (Set.range (cen (runW L l))) := h
  refine ⟨a, h, general55 _ a (fun _ p => (⟨cen (runW L l) p, Set.mem_range_self _⟩ :
    Set.range (cen (runW L l)))) ?_⟩
  intro k p j q e
  exact congrArg Subtype.val e

end APFOne.SeekersFiniteRange
