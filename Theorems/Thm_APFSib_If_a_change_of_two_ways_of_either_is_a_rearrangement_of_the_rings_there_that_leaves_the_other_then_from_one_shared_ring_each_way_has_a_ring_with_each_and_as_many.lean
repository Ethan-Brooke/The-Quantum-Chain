/-
name: APFSib_If_a_change_of_two_ways_of_either_is_a_rearrangement_of_the_rings_there_that_leaves_the_other_then_from_one_shared_ring_each_way_has_a_ring_with_each_and_as_many
title: If a change of two ways of either is a rearrangement of the rings there that leaves the other then from one shared ring each way has a ring with each, and as many
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 each_with_each, two_at_one_place, all_alike, the_diagonal_is_shut_out, it_is_met, but_not_every_ring.
note: That each change of two ways is such a rearrangement is a premise (Auditor 305). P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AChangeOfOnesOwnWaysTakenAtThePlace
import Theorems.Thm_APFSib_Two_at_one_place_in_that_sense_are_two_members_of_one_context_and_where_no_two_rings_are_of_the_same_two_ways_the_rings_are_the_pairs_of_ways

set_option autoImplicit false

namespace APFSib.EachWayDerived

open APFSib.EveryRing

variable {A B ι : Type}

/-- **1. Each way has a ring with each way.** From one ring that is both of theirs, and holds. If I can change my way while you stay where you are, the place
has a ring for what comes of it. -/
theorem each_with_each [DecidableEq A] [DecidableEq B] {a : ι → Option A} {b : ι → Option B} (h : HoldsOfEither a b) {r : ι} {k₀ : A} {l₀ : B}
    (e : a r = some k₀) (e' : b r = some l₀) (k : A) (l : B) : ∃ r', a r' = some k ∧ b r' = some l := by
  obtain ⟨p, m⟩ := h.mine k₀ k
  obtain ⟨p', m'⟩ := h.yours l₀ l
  refine ⟨p' (p r), ?_, ?_⟩
  · rw [(m' _).2, (m _).1, e]; simp
  · rw [(m' _).1, (m _).2, e']; simp

/-- **2. So two at one place, whole, from two sentences:** every ring there is both of theirs, and a hold of either is a hold of what they hold. That there is
a ring there at all is that something is held. -/
theorem two_at_one_place [DecidableEq A] [DecidableEq B] [Nonempty ι] {a : ι → Option A} {b : ι → Option B}
    (every : ∀ r, (a r).isSome = true ∧ (b r).isSome = true) (h : HoldsOfEither a b) : TwoAtOnePlace a b := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  obtain ⟨k₀, e⟩ := Option.isSome_iff_exists.1 (every r).1
  obtain ⟨l₀, e'⟩ := Option.isSome_iff_exists.1 (every r).2
  exact ⟨every, each_with_each h e e'⟩

/-- **3. And all alike:** every pair of ways has as many rings as any other. -/
theorem all_alike [DecidableEq A] [DecidableEq B] {a : ι → Option A} {b : ι → Option B} (h : HoldsOfEither a b) (k k' : A) (l l' : B) :
    Nonempty ({r // a r = some k ∧ b r = some l} ≃ {r // a r = some k' ∧ b r = some l'}) := by
  obtain ⟨p, m⟩ := h.mine k k'
  obtain ⟨p', m'⟩ := h.yours l l'
  have sw : ∀ o : Option A, o.map (Equiv.swap k k') = some k' ↔ o = some k := by
    rintro (_ | x)
    · simp
    · simp only [Option.map_some, Option.some_inj]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have sw' : ∀ o : Option B, o.map (Equiv.swap l l') = some l' ↔ o = some l := by
    rintro (_ | x)
    · simp
    · simp only [Option.map_some, Option.some_inj]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  refine ⟨(p.trans p').subtypeEquiv fun r => ?_⟩
  show _ ↔ a (p' (p r)) = some k' ∧ b (p' (p r)) = some l'
  rw [(m' _).2, (m _).1, (m' _).1, (m _).2, sw, sw']

/-- **4. Control: the diagonal.** Every ring is both of theirs and each way has a ring, but each way of mine has a ring with one way of yours only. There my
change-over is no hold of what they hold: I cannot change while you stay. -/
theorem the_diagonal_is_shut_out :
    (∀ r : Bool, ((fun r => some r) r : Option Bool).isSome = true) ∧ ¬ TakenByTheOne (fun r : Bool => some r) (fun r : Bool => some r) (Equiv.swap true false) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨p, m⟩
  have h := (m true).1.symm.trans (m true).2
  simp at h

/-- **5. It can be met:** on a ring for each pair, every hold of either is a hold of the whole. -/
theorem it_is_met [DecidableEq A] [DecidableEq B] : HoldsOfEither (fun r : A × B => some r.1) (fun r : A × B => some r.2) :=
  ⟨fun k k' => ⟨(Equiv.swap k k').prodCongr (Equiv.refl B), fun _ => ⟨rfl, rfl⟩⟩, fun l l' => ⟨(Equiv.refl A).prodCongr (Equiv.swap l l'), fun _ => ⟨rfl, rfl⟩⟩⟩

/-- **6. It does not give the other sentence.** A ring of mine alone for each of my ways may stand beside the pairs, and holds of either are still holds of the whole. -/
theorem but_not_every_ring [DecidableEq A] [DecidableEq B] [Nonempty A] :
    ∃ (a : (A × B) ⊕ A → Option A) (b : (A × B) ⊕ A → Option B), HoldsOfEither a b ∧ ∃ r, (a r).isSome = true ∧ b r = none := by
  refine ⟨Sum.elim (fun r => some r.1) some, Sum.elim (fun r => some r.2) (fun _ => none), ⟨fun k k' => ?_, fun l l' => ?_⟩, ?_⟩
  · refine ⟨Equiv.sumCongr ((Equiv.swap k k').prodCongr (Equiv.refl B)) (Equiv.swap k k'), ?_⟩
    rintro (r | r) <;> exact ⟨rfl, rfl⟩
  · refine ⟨Equiv.sumCongr ((Equiv.refl A).prodCongr (Equiv.swap l l')) (Equiv.refl A), ?_⟩
    rintro (r | r) <;> exact ⟨rfl, rfl⟩
  · obtain ⟨k⟩ := ‹Nonempty A›
    exact ⟨Sum.inr k, rfl, rfl⟩

end APFSib.EachWayDerived
