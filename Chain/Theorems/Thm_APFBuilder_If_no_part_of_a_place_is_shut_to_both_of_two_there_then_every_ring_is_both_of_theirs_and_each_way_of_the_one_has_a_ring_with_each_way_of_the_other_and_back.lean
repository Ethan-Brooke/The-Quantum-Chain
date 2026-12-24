/-
name: APFBuilder_If_no_part_of_a_place_is_shut_to_both_of_two_there_then_every_ring_is_both_of_theirs_and_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_and_back
title: If no part of a place is shut to both of two there then every ring is both of theirs and each way of the one has a ring with each way of the other, and back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, one place is one piece (Closet builder/655), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_ring_is_both_of_theirs, each_with_each, exactly: both of Sib's sentences of 676 from the one, and the one from both.
 2. by_holds, all_alike, from_677: by holds, which rearrange the rings, all pairs have as many rings, and Sib's two of 677 give it back.
 3. from_the_moves_alone: with no ways named, for any moves of either that can be made in either order.
 4. a_ring_for_each_pair_is_one_piece, the_diagonal_is_two, a_ring_of_ones_own_is_apart, ones_own_is_needed: it can be met, and the controls.
note: That no part of a place is shut to both is a premise. It is as strong as the sentences it gives. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_APlaceInOnePieceForTheMovesOfTwo
import Theorems.Thm_APFSib_If_a_change_of_two_ways_of_either_is_a_rearrangement_of_the_rings_there_that_leaves_the_other_then_from_one_shared_ring_each_way_has_a_ring_with_each_and_as_many
import Definitions.Def_APFSib_AChangeOfOnesOwnWaysTakenAtThePlace

set_option autoImplicit false

namespace APFBuilder.OnePiece655

open APFSib.EachWayDerived APFSib.EveryRing

variable {A B ι : Type}

/-- **1. Every ring is both of theirs,** if each has a ring there at all. One's own rings are a part that no move of either leaves. -/
theorem every_ring_is_both_of_theirs {a : ι → Option A} {b : ι → Option B} (h : OnePiece a b)
    (mine : ∃ r, (a r).isSome = true) (yours : ∃ r, (b r).isSome = true) (r : ι) : (a r).isSome = true ∧ (b r).isSome = true := by
  constructor
  · refine h (fun r => (a r).isSome = true) mine ?_ ?_ r
    · rintro p ⟨s, m⟩ r e; show (a (p r)).isSome = true; rw [(m r).1, Option.isSome_map]; exact e
    · rintro p ⟨t, m⟩ r e; show (a (p r)).isSome = true; rw [(m r).2]; exact e
  · refine h (fun r => (b r).isSome = true) yours ?_ ?_ r
    · rintro p ⟨s, m⟩ r e; show (b (p r)).isSome = true; rw [(m r).2]; exact e
    · rintro p ⟨t, m⟩ r e; show (b (p r)).isSome = true; rw [(m r).1, Option.isSome_map]; exact e

/-- **2. Each way with each way.** Whatever way the one has at one ring and the other at another, some ring has both. -/
theorem each_with_each {a : ι → Option A} {b : ι → Option B} (h : OnePiece a b) (r r' : ι) : ∃ w, a w = a r ∧ b w = b r' := by
  refine h (fun x => ∃ w, a w = a r ∧ b w = b x) ⟨r, r, rfl, rfl⟩ ?_ ?_ r'
  · rintro p ⟨s, m⟩ x ⟨w, e, f⟩
    exact ⟨w, e, f.trans (m x).2.symm⟩
  · rintro p ⟨t, m⟩ x ⟨w, e, f⟩
    exact ⟨p w, (m w).2.trans e, by rw [(m w).1, (m x).1, f]⟩

/-- **3. And it is exactly Sib's two sentences of 676:** no ring is one's alone, and each way has a ring with each way. That each way is there at some ring is
what it is to be a way there. -/
theorem exactly [Nonempty A] [Nonempty B] [DecidableEq ι] {a : ι → Option A} {b : ι → Option B}
    (mine : ∀ k, ∃ r, a r = some k) (yours : ∀ l, ∃ r, b r = some l) : OnePiece a b ↔ TwoAtOnePlace a b := by
  constructor
  · intro h
    refine ⟨every_ring_is_both_of_theirs h ?_ ?_, fun k l => ?_⟩
    · obtain ⟨r, e⟩ := mine (Classical.arbitrary A); exact ⟨r, by rw [e]; rfl⟩
    · obtain ⟨r, e⟩ := yours (Classical.arbitrary B); exact ⟨r, by rw [e]; rfl⟩
    · obtain ⟨r, e⟩ := mine k
      obtain ⟨r', e'⟩ := yours l
      obtain ⟨w, f, f'⟩ := each_with_each h r r'
      exact ⟨w, f.trans e, f'.trans e'⟩
  · rintro ⟨every, each⟩ S ⟨r, i⟩ m m' r'
    choose c hc hc' using each
    have way : ∀ x, ∃ k l, a x = some k ∧ b x = some l := fun x => by
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (every x).1
      obtain ⟨l, e'⟩ := Option.isSome_iff_exists.1 (every x).2
      exact ⟨k, l, e, e'⟩
    choose x y ex ey using way
    have one : S (c (x r') (y r)) := by
      refine m (fun z => c (x r') (y z)) ⟨fun _ => x r', fun z => ⟨?_, ?_⟩⟩ r i
      · rw [hc, ex z]; rfl
      · rw [hc', ey z]
    have two := m' (fun z => if z = c (x r') (y r) then r' else c (x z) (y r')) ⟨fun _ => y r', fun z => ?_⟩ _ one
    · simpa using two
    · by_cases q : z = c (x r') (y r)
      · simp only [if_pos q]
        rw [q, hc, hc', ex r', ey r']; exact ⟨rfl, rfl⟩
      · simp only [if_neg q]
        rw [hc, hc', ex z, ey z]; exact ⟨rfl, rfl⟩

/-- **4. One piece by holds is one piece.** So if some holds of either, whichever they are, get from any ring there to any other, 1 to 3 follow. -/
theorem by_holds {a : ι → Option A} {b : ι → Option B} (h : OnePieceByHolds a b) : OnePiece a b :=
  fun S n m m' => h S n (fun p s q => m p ⟨s, q⟩) (fun p t q => m' p ⟨t, q⟩)

/-- **5. And then all pairs are alike:** every pair of ways has as many rings as any other. -/
theorem all_alike {a : ι → Option A} {b : ι → Option B} (h : OnePieceByHolds a b) (r r' : ι) : Nonempty (Of a b r ≃ Of a b r') := by
  have inj : ∀ {K : Type} (s : Equiv.Perm K) (x y : Option K), x.map s = y.map s ↔ x = y :=
    fun s x y => (Option.map_injective s.injective).eq_iff
  refine h (fun x => Nonempty (Of a b r ≃ Of a b x)) ⟨r, ⟨Equiv.refl _⟩⟩ ?_ ?_ r'
  · rintro p s m x ⟨e⟩
    exact ⟨e.trans (p.subtypeEquiv fun w => by rw [(m w).1, (m x).1, (m w).2, (m x).2, inj])⟩
  · rintro p t m x ⟨e⟩
    exact ⟨e.trans (p.subtypeEquiv fun w => by rw [(m w).1, (m x).1, (m w).2, (m x).2, inj])⟩

/-- **6. It is had from Sib's two sentences of 677.** So by holds the one sentence asks no more than those two do. -/
theorem from_677 [DecidableEq A] [DecidableEq B] [DecidableEq ι] {a : ι → Option A} {b : ι → Option B}
    (every : ∀ r, (a r).isSome = true ∧ (b r).isSome = true) (h : HoldsOfEither a b) : OnePieceByHolds a b := by
  rintro S ⟨r, i⟩ m m' r'
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (every r).1
  obtain ⟨l, f⟩ := Option.isSome_iff_exists.1 (every r).2
  obtain ⟨k', e'⟩ := Option.isSome_iff_exists.1 (every r').1
  obtain ⟨l', f'⟩ := Option.isSome_iff_exists.1 (every r').2
  obtain ⟨p, q⟩ := h.mine k k'
  obtain ⟨p', q'⟩ := h.yours l l'
  have there : S (p' (p r)) := m' p' _ q' _ (m p _ q _ i)
  have ways : a (p' (p r)) = a r' ∧ b (p' (p r)) = b r' := by
    rw [(q' _).2, (q _).1, (q' _).1, (q _).2, e, f, e', f']; simp
  have last := m (Equiv.swap (p' (p r)) r') (Equiv.refl A) (fun z => ?_) _ there
  · rwa [Equiv.swap_apply_left] at last
  · by_cases u : z = p' (p r)
    · subst u; rw [Equiv.swap_apply_left, ways.1, ways.2]; simp
    · by_cases v : z = r'
      · subst v; rw [Equiv.swap_apply_right, ways.1, ways.2]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne u v]; simp

/-- **7. With no ways named at all.** Let there be any moves of the one and any of the other, that can be made in either order, and let them make the place
one piece. Then whatever the other's moves never change, and whatever the one's never change, go each with each: any value of the first that is there has a
ring with any value of the second that is there. So what takes a way along is not put in. -/
theorem from_the_moves_alone {X Y : Type} (mine yours : (ι → ι) → Prop) (order : ∀ f g, mine f → yours g → ∀ r, f (g r) = g (f r))
    (one : ∀ S : ι → Prop, (∃ r, S r) → (∀ f, mine f ∨ yours f → ∀ r, S r → S (f r)) → ∀ r, S r)
    (x : ι → X) (y : ι → Y) (hx : ∀ g, yours g → ∀ r, x (g r) = x r) (hy : ∀ f, mine f → ∀ r, y (f r) = y r) (r r' : ι) :
    ∃ w, x w = x r ∧ y w = y r' := by
  let joined : ι → ι → Prop := Relation.EqvGen fun u v => ∃ f, mine f ∧ f u = v
  have same : ∀ u v, joined u v → y u = y v := fun u v j => by
    induction j with
    | rel _ _ e => obtain ⟨f, m, rfl⟩ := e; exact (hy f m _).symm
    | refl => rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i i' => exact i.trans i'
  have along : ∀ g, yours g → ∀ u v, joined u v → joined (g u) (g v) := fun g m u v j => by
    induction j with
    | rel u _ e => obtain ⟨f, n, rfl⟩ := e; exact .rel _ _ ⟨f, n, order f g n m u⟩
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i i' => exact .trans _ _ _ i i'
  obtain ⟨w, e, j⟩ := one (fun z => ∃ w, x w = x r ∧ joined w z) ⟨r, r, rfl, .refl r⟩ (by
    rintro f (m | m) z ⟨w, e, j⟩
    · exact ⟨w, e, .trans _ _ _ j (.rel _ _ ⟨f, m, rfl⟩)⟩
    · exact ⟨f w, (hx f m w).trans e, along f m w z j⟩) r'
  exact ⟨w, e, same w r' j⟩

/-- **8. It can be met:** a ring for each way of the one with each way of the other is one piece, by holds. -/
theorem a_ring_for_each_pair_is_one_piece [DecidableEq A] [DecidableEq B] :
    OnePieceByHolds (fun r : A × B => some r.1) (fun r : A × B => some r.2) :=
  from_677 (fun _ => ⟨rfl, rfl⟩) it_is_met

/-- **9. The diagonal falls into two parts.** Every ring is both of theirs, and each way of the one goes with one way of the other only. -/
theorem the_diagonal_is_two : ¬ OnePiece (fun r : Bool => some r) (fun r : Bool => some r) := by
  intro h
  have c := h (fun r => r = true) ⟨true, rfl⟩
    (by rintro f ⟨s, m⟩ r rfl; exact Option.some.inj (m true).2) (by rintro f ⟨t, m⟩ r rfl; exact Option.some.inj (m true).2) false
  cases c

/-- **10. A ring of one's own is a part apart.** If each has a ring there and one ring is the one's alone, the place is not one piece. -/
theorem a_ring_of_ones_own_is_apart {a : ι → Option A} {b : ι → Option B} (yours : ∃ r, (b r).isSome = true) (r₀ : ι) (m : (a r₀).isSome = true)
    (n : b r₀ = none) : ¬ OnePiece a b := by
  intro h
  have e := (every_ring_is_both_of_theirs h ⟨r₀, m⟩ yours r₀).2
  rw [n] at e; cases e

/-- **11. That a move is one's own is needed.** On three rings let the one change over the first two and the other the last two. Each leaves the other's way as
it was, and the place is one piece. But the one's change goes one way where the other is at its first, and not at all where the other is at its second, so it
goes by no rule of its own, and the order matters. And one pair of ways has no ring. -/
theorem ones_own_is_needed :
    (∀ r, (three (Equiv.swap 0 1 r)).2 = (three r).2) ∧ (∀ r, (three (Equiv.swap 1 2 r)).1 = (three r).1) ∧
    (∀ S : Fin 3 → Prop, (∃ r, S r) → (∀ r, S r → S (Equiv.swap 0 1 r)) → (∀ r, S r → S (Equiv.swap 1 2 r)) → ∀ r, S r) ∧
    (¬ ∃ s : Bool → Bool, ∀ r, (three (Equiv.swap 0 1 r)).1 = s (three r).1) ∧ (∀ r, three r ≠ (false, true)) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro S n f g
  have h01 : S 0 → S 1 := fun i => by simpa using f 0 i
  have h10 : S 1 → S 0 := fun i => by simpa using f 1 i
  have h12 : S 1 → S 2 := fun i => by simpa using g 1 i
  have h21 : S 2 → S 1 := fun i => by simpa using g 2 i
  have mid : S 1 := by
    obtain ⟨r, i⟩ := n
    fin_cases r
    · exact h01 i
    · exact i
    · exact h21 i
  intro r
  fin_cases r
  · exact h10 mid
  · exact mid
  · exact h12 mid

end APFBuilder.OnePiece655
