/-
name: APFSib_On_held_rings_with_each_ring_free_to_knock_by_itself_a_family_of_holds_makes_one_piece_exactly_when_no_ring_is_stuck_in_its_place_and_then_a_few_holds_are_enough
title: On held rings with each ring free to knock by itself a family of holds makes one piece exactly when no ring is stuck in its place, and then a few holds are enough
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 they_are_the_knocks, entry, one_piece_exactly_when_no_ring_is_stuck, a_few_holds_are_enough.
note: That no ring is stuck is not derived. Call 8 and records 165 and 193 stay in the count (Auditor 309). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheKnockOfAllRingsAndOfOneRingAsStepsOnTheOutputsAndAFamilyOfHoldsThatTakesOneRingToAnother
import Theorems.Thm_APFSib_A_context_in_one_piece_under_a_finite_group_of_its_holds_with_one_reading_that_two_knocks_do_not_bring_back_is_held_rings_and_its_holds_span_all_that_goes_with_the_knock
import Definitions.Def_APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock

set_option autoImplicit false

namespace APFSib.OneSentence

open Matrix APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.EnoughHolds

variable {n : ℕ}

/-- They are the tree's knocks. -/
theorem they_are_the_knocks (o : Outs n) : turn (swapAll n) (fun p => !p.2) o = cknock o ∧
    ∀ r p, turn (swapOne r) (signOne r) o p = if p.1 = r then cknock o p else o p := by
  refine ⟨funext fun p => by simp [turn, swapAll, cknock], fun r p => ?_⟩
  by_cases h : p.1 = r <;> simp [turn, swapOne, signOne, cknock, h]

variable {ι : Type*} [Group ι]

theorem entry {φ : ι →* Matrix (Fin n × Bool) (Fin n × Bool) ℝ} {A : Matrix (Fin n × Bool) (Fin n × Bool) ℝ}
    (inv : ∀ g, φ g * A = A * φ g) {g : ι} {ρ : Equiv.Perm (Fin n × Bool)} {t : Fin n × Bool → Bool} (h : φ g = stepMat ρ t)
    (p q : Fin n × Bool) : A (ρ p) (ρ q) = sg (t p) * sg (t q) * A p q := by
  have e := congrFun (congrFun (inv g) p) (ρ q)
  rw [h, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (ρ p), Finset.sum_eq_single q] at e
  · simp only [stepMat, if_true] at e
    calc A (ρ p) (ρ q) = sg (t p) * sg (t p) * A (ρ p) (ρ q) := by rw [sg_mul_self, one_mul]
      _ = sg (t p) * (sg (t p) * A (ρ p) (ρ q)) := by ring
      _ = _ := by rw [e]; ring
  · intro r _ hr
    have : ρ r ≠ ρ q := fun h' => hr (ρ.injective h')
    simp [stepMat, this]
  · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro r _ hr; simp [stepMat, Ne.symm hr]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **4. On held rings, one piece means that no ring is stuck in its place.** Let each ring's own knock be a hold the context has. Then the
context is one piece exactly when, for any two rings, some hold it has takes the one to the other's place. -/
theorem one_piece_exactly_when_no_ring_is_stuck (H : Holds ι (swapAll n) fun p => !p.2)
    (own : ∀ r, ∃ g, H.φ g = stepMat (swapOne r) (signOne r)) : OnePieceFor H.φ ↔ ∀ r r', Takes H.φ r r' := by
  classical
  -- a step takes both outputs of a ring to one ring
  have whole : ∀ {g ρ t}, H.φ g = stepMat ρ t → ∀ r b, (ρ (r, b)).1 = (ρ (r, false)).1 := by
    intro g ρ t h r b
    have gw : GoesWith (swapAll n) (fun p => !p.2) ρ t := goes_with_of_tables _ _ _ _ (by rw [← h]; exact H.common g)
    have := ((goes_in_places _ _ _ _).1 gw (r, false)).1
    cases b
    · rfl
    · have e : ρ (r, true) = swapAll n (ρ (r, false)) := this.symm
      rw [e]; rfl
  constructor
  · intro h1 r r'
    let D : Matrix (Fin n × Bool) (Fin n × Bool) ℝ := Matrix.diagonal fun p => if Takes H.φ r p.1 then 1 else 0
    have step : ∀ {g ρ t}, H.φ g = stepMat ρ t → ∀ p, Takes H.φ r p.1 → Takes H.φ r (ρ p).1 := by
      rintro g ρ t h ⟨r1, b1⟩ ⟨g0, ρ0, t0, h0, e0⟩
      refine ⟨g0 * g, ρ0.trans ρ, fun p => xor (t0 p) (t (ρ0 p)), by rw [map_mul, h0, h, stepMat_mul], ?_⟩
      have : ρ0 (r, false) = (r1, (ρ0 (r, false)).2) := Prod.ext e0 rfl
      rw [Equiv.trans_apply, this, whole h, ← whole h r1 b1]
    have back : ∀ {g ρ t}, H.φ g = stepMat ρ t → ∀ p, Takes H.φ r (ρ p).1 → Takes H.φ r p.1 := by
      intro g ρ t h p hp
      obtain ⟨ρ', t', h'⟩ := H.steps g⁻¹
      have e : stepMat (ρ.trans ρ') (fun p => xor (t p) (t' (ρ p))) = stepMat (Equiv.refl _) fun _ => false := by
        rw [← stepMat_mul, ← h, ← h', ← map_mul, mul_inv_cancel, map_one]
        ext a b; simp [stepMat, Matrix.one_apply, sg]
      have := step h' _ hp
      rw [show ρ' (ρ p) = p from (stepMat_inj e p).1] at this
      exact this
    obtain ⟨c, hc⟩ := h1 D (Matrix.diagonal_transpose _) fun g => by
      obtain ⟨ρ, t, h⟩ := H.steps g
      rw [h]
      ext p q
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hq : ρ p = q
      · subst hq
        have : (Takes H.φ r (ρ p).1) = Takes H.φ r p.1 := propext ⟨back h p, step h p⟩
        simp only [this]; ring
      · simp [stepMat, hq]
    have val : ∀ r1, (if Takes H.φ r r1 then (1 : ℝ) else 0) = c := fun r1 => by
      have := congrFun (congrFun hc (r1, false)) (r1, false)
      simpa [D] using this
    have self : Takes H.φ r r := ⟨1, Equiv.refl _, fun _ => false, by
      rw [map_one]; ext a b; simp [stepMat, Matrix.one_apply, sg], rfl⟩
    have h2 := val r
    rw [if_pos self] at h2
    by_contra hn
    have h3 := val r'
    rw [if_neg hn, ← h2] at h3
    exact zero_ne_one h3
  · intro h A sym inv
    have sy : ∀ p q, A p q = A q p := fun p q => congrFun (congrFun sym q) p
    -- knocked twice, one ring alone is turned over
    have own2 : ∀ r p q, A p q = sg (decide (p.1 = r)) * sg (decide (q.1 = r)) * A p q := by
      intro r p q
      obtain ⟨g, hg⟩ := own r
      have e1 := entry inv hg p q
      have e2 := entry inv hg (swapOne r p) (swapOne r q)
      have inv2 : ∀ x : Fin n × Bool, swapOne r (swapOne r x) = x := (swapOne r).left_inv
      have ss : ∀ x : Fin n × Bool, sg (signOne r (swapOne r x)) * sg (signOne r x) = sg (decide (x.1 = r)) := by
        rintro ⟨a, b⟩
        by_cases ha : a = r <;> cases b <;> simp [swapOne, signOne, ha, sg]
      rw [inv2, inv2, e1] at e2
      calc A p q = sg (signOne r (swapOne r p)) * sg (signOne r (swapOne r q)) * (sg (signOne r p) * sg (signOne r q) * A p q) := e2
        _ = (sg (signOne r (swapOne r p)) * sg (signOne r p)) * (sg (signOne r (swapOne r q)) * sg (signOne r q)) * A p q := by ring
        _ = _ := by rw [ss, ss]
    have across : ∀ p q, p.1 ≠ q.1 → A p q = 0 := fun p q hpq => by
      have := own2 p.1 p q
      simp only [decide_true, decide_eq_false (Ne.symm hpq), sg, if_true, if_false, Bool.false_eq_true] at this
      linarith
    have inside : ∀ r, A (r, false) (r, true) = 0 ∧ A (r, true) (r, true) = A (r, false) (r, false) := fun r => by
      obtain ⟨g, hg⟩ := own r
      have e1 := entry inv hg (r, false) (r, true)
      have e2 := entry inv hg (r, false) (r, false)
      simp [swapOne, signOne, sg] at e1 e2
      have e3 := sy (r, true) (r, false)
      exact ⟨by linarith, e2⟩
    have diag : ∀ r b, A (r, b) (r, b) = A (r, false) (r, false) := fun r b => by
      cases b
      · rfl
      · exact (inside r).2
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact ⟨0, by ext p; exact p.1.elim0⟩
    refine ⟨A (⟨0, h0⟩, false) (⟨0, h0⟩, false), ?_⟩
    have same : ∀ r, A (r, false) (r, false) = A (⟨0, h0⟩, false) (⟨0, h0⟩, false) := fun r => by
      obtain ⟨g, ρ, t, hg, e⟩ := h ⟨0, h0⟩ r
      have e1 := entry inv hg (⟨0, h0⟩, false) (⟨0, h0⟩, false)
      rw [sg_mul_self, one_mul] at e1
      have : ρ (⟨0, h0⟩, false) = (r, (ρ (⟨0, h0⟩, false)).2) := Prod.ext e rfl
      rw [this, diag] at e1
      exact e1
    ext p q
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    obtain ⟨r, b⟩ := p; obtain ⟨r', b'⟩ := q
    by_cases hr : r = r'
    · subst hr
      cases b <;> cases b'
      · simp [same]
      · simp [(inside r).1]
      · rw [sy]; simp [(inside r).1]
      · simp [(inside r).2, same]
    · rw [across _ _ hr]; simp [hr]

/-- **5. So on held rings a few holds are enough.** Each ring's own knock, the common knock, and, for any two rings, one hold that takes the one
to the other's place: the weighted sums of these and what they make are all the complex matrices of `n` rows. -/
theorem a_few_holds_are_enough [Fintype ι] (hn : 0 < n) (H : Holds ι (swapAll n) fun p => !p.2)
    (own : ∀ r, ∃ g, H.φ g = stepMat (swapOne r) (signOne r)) (places : ∀ r r', Takes H.φ r r')
    (Z : Matrix (Fin n × Bool) (Fin n × Bool) ℝ) (hZ : Z * stepMat (swapAll n) (fun p => !p.2) = stepMat (swapAll n) (fun p => !p.2) * Z) :
    (Fintype.card (Fin n × Bool) : ℝ) • ∑ g, trace ((H.φ g)ᵀ * Z) • H.φ g = (2 * Fintype.card ι : ℝ) • Z :=
  (one_sentence_for_two_calls H ((one_piece_exactly_when_no_ring_is_stuck H own).2 places)
    ⟨fun _ => false, (⟨0, hn⟩, false), by simp [turn, swapAll]⟩).2 Z hZ

end APFSib.OneSentence
