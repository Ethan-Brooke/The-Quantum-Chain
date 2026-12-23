/-
name: APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
title: If what stands between two occupants is rings that tell of both, each is a ring that both own, and it takes the one turn of either the same way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the ring between two from the sentences on a hold and on the raw form (Closet builder/651), 23 December 2026, 15:20. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_turn_leaves_the_rest, what_it_changes_is_its_own, what_stands_between_is_both_ones: a hold rearranges rings of its own context, so a ring that tells of both is in both.
 2. the_same_way_round, two_orientations_give_the_mirror: on such a ring the two turns agree just when the two have one orientation.
 3. owners_never_change, it_takes_the_step_of_either, a_turn_of_either_is_the_same, no_ring_is_the_mirror, P10_of_what_stands_between: records 247, 248 and 263 of rings, and both sentences of P10 of them.
 4. the_rest_stay, nowhere_else: what is told in no ring of mine is told in no ring at the place.
 5. without_h, of_a_turn_and_not_of_any_hold, a_ring_of_ones_own_lets_the_mirror_in: what each thing does.
 6. apart_is_how_they_stand, one_ring_together_and_all_are, but_a_hold_of_two_rings_shows: a stronger reading of "in any party", and why it is not taken.
note: It rests on three installed sentences, on a hold of a context, on a context being held rings, and on the one orientation of the raw form, and on readings of two words: a turn of an occupant is the common knock of its context, and what stands between two
 is rings that tell of both. That two occupants at one place hold any ring together is not shown. The adding of an actual family is a premise. P10 stays counted, once, and the classing is the Auditor's.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether

set_option autoImplicit false

namespace APFBuilder.TheCommonKnock651

open APFSib.TheCalculussRing APFSib.PutTogether APFSib.Proposition APFSib.WhoseRing APFAuditor.Paths300

variable {ι : Type}

theorem at_a_ring (K : ι → Bool) (q : Rings ι) (r : ι) : turn K q r = if K r then knock (q r) else q r := rfl

theorem a_turn_leaves_the_rest (way : Bool) (K : ι → Bool) : OfItsOwnRings K (turnAs way K) := fun q r e => by simp [turnAs, e]

/-- **1. A ring that some hold of mine changes is a ring of mine.** -/
theorem what_it_changes_is_its_own {K : ι → Bool} {g : Rings ι → Rings ι} (h : OfItsOwnRings K g) {q : Rings ι} {r : ι} (c : g q r ≠ q r) :
    K r = true := by
  rcases e : K r with _ | _
  · exact absurd (h q r e) c
  · rfl

/-- **2. A ring that stands between two is a ring that both own** (record 264, of rings). It stands between them if it tells of both: some hold of mine changes it, and
some hold of yours changes it. -/
theorem what_stands_between_is_both_ones {mine yours : ι → Bool} {g g' : Rings ι → Rings ι} (h : OfItsOwnRings mine g) (h' : OfItsOwnRings yours g')
    {r : ι} {q q' : Rings ι} (c : g q r ≠ q r) (c' : g' q' r ≠ q' r) : mine r = true ∧ yours r = true :=
  ⟨what_it_changes_is_its_own h c, what_it_changes_is_its_own h' c'⟩

/-- **3. It goes the same way round with either exactly when the two have one orientation.** -/
theorem the_same_way_round {mine yours : ι → Bool} {r : ι} (b : mine r = true ∧ yours r = true) (w w' : Bool) (q : Rings ι) :
    turnAs w mine q r = turnAs w' yours q r ↔ w = w' := by
  have k : ∀ (w w' : Bool) (s : Stand), quarter w s = quarter w' s ↔ w = w' := by decide
  simp only [turnAs, b.1, b.2, if_true]
  exact k w w' (q r)

/-- **and if the two had opposite orientations it would be the mirror:** my turn, and then yours, and the ring is back. So (o) is needed. -/
theorem two_orientations_give_the_mirror {mine yours : ι → Bool} {r : ι} (b : mine r = true ∧ yours r = true) (w : Bool) (q : Rings ι) :
    turnAs (!w) yours (turnAs w mine q) r = q r := by
  have k : ∀ (w : Bool) (s : Stand), quarter (!w) (quarter w s) = s := by decide
  simp only [turnAs, b.1, b.2, if_true]
  exact k w (q r)

/-- **4. Whose ring it is does not change, and each takes its owner's step** (records 247 and 263). -/
theorem owners_never_change (mine yours : ι → Bool) (q : Rings ι) (r : ι) : Whose (mine r) (yours r) (fun h => run mine yours q h r) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **5. What stands between takes the one step of either** (record 248). -/
theorem it_takes_the_step_of_either {mine yours : ι → Bool} {r : ι} (b : mine r = true ∧ yours r = true) (q : Rings ι) :
    turn mine q r = knock (q r) ∧ turn yours q r = knock (q r) := by simp [at_a_ring, b.1, b.2]

/-- **6. P10's second sentence, of the rings between, for any reader of them.** -/
theorem a_turn_of_either_is_the_same {X : Type} (mine yours : ι → Bool) (read : ({r // mine r = true ∧ yours r = true} → Stand) → X) (q : Rings ι) :
    read (fun r => turn mine q r) = read (fun r => turn yours q r) :=
  congrArg read (funext fun r => (it_takes_the_step_of_either r.2 q).1.trans (it_takes_the_step_of_either r.2 q).2.symm)

/-- **7. The mirror is no ring at the place:** none goes one on with me and one back with you. -/
theorem no_ring_is_the_mirror (mine yours : ι → Bool) (r : ι) (q : Rings ι) : ¬ (turn mine q r = knock (q r) ∧ knock (turn yours q r) = q r) := by
  have k : ∀ (a b : Bool) (s : Stand), ¬ ((if a then knock s else s) = knock s ∧ knock (if b then knock s else s) = s) := by decide
  exact k (mine r) (yours r) (q r)

section

open APFSib.ThisIsAdditivity APFSib.HoldTogether

variable {G : Type} [AddCommGroup G] {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- **8. P10, both sentences, of what stands between two.** `A`: what is read of one of mine with one of yours, after any run of turns, is read of the rings
between them, all at once and in any way. `a`, `b`: marks side by side add for each of the two, and a mark beside its reverse leaves nothing for one of
them. That the rings are both ones', and turn once with either, is not asked. -/
theorem P10_of_what_stands_between (t₂ : ∀ g : G, g + g = 0 → g = 0) (J : Family V₀ → Family V₁ → G)
    (A : ∀ k l, ∃ (n : ℕ) (mine yours : Fin n → Bool) (q : Rings (Fin n)) (read : ({r // mine r = true ∧ yours r = true} → Stand) → G),
      ∀ h, read (fun r => run mine yours q h r) = J {(k, (pos h).1)} {(l, (pos h).2)})
    (a : ∀ t, Adds fun s => J s t) (b : ∀ s, Sums (J s)) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k, rest)} {(l, rest)} +
      (number s k * number t l).im • J {(k, (true, false))} {(l, rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t := by
  refine P10_from_together t₂ J (fun k l => ?_) a b
  obtain ⟨n, mine, yours, q, read, e⟩ := A k l
  let f := Fintype.equivFin {r : Fin n // mine r = true ∧ yours r = true}
  refine ⟨_, fun i h => run mine yours q h (f.symm i).1, fun s => read fun r => s (f r), fun i => ?_, fun h => ?_⟩
  · have w := owners_never_change mine yours q (f.symm i).1
    rw [(f.symm i).2.1, (f.symm i).2.2] at w; exact w
  · rw [← e h]
    refine congrArg read (funext fun r => ?_)
    simp

end

theorem the_rest_stay {K : ι → Bool} {q p : Rings ι} (t : Holds K q p) : ∀ r, K r = false → p r = q r := by
  induction t with
  | nothing => exact fun _ _ => rfl
  | more g h _ ih => exact fun r e => (h _ r e).trans (ih r e)

/-- **9. What is told in no ring of mine is told in no ring at all.** Bring me up in two ways from one start, by any holds of mine. If the rings of
mine do not tell the two apart, no ring at the place does: not one of yours, and not one that we hold together, for that is a ring of mine. -/
theorem nowhere_else {K : ι → Bool} {q p p' : Rings ι} (t : Holds K q p) (t' : Holds K q p') (same : ∀ r, K r = true → p r = p' r) : p = p' := by
  funext r
  rcases e : K r with _ | _
  · exact (the_rest_stay t r e).trans (the_rest_stay t' r e).symm
  · exact same r e

/-- **10. A hold that may change a ring not of its context lets the mirror in,** on a ring that is mine alone. So (h) is needed. -/
theorem without_h : ∃ (mine yours : Unit → Bool) (g : Rings Unit → Rings Unit), yours () = false ∧ ¬ OfItsOwnRings yours g ∧
    ∀ q, g (turn mine q) () = q () := by
  refine ⟨fun _ => true, fun _ => false, fun q _ => quarter false (q ()), rfl, fun h => ?_, fun q => ?_⟩
  · exact absurd (h (fun _ => rest) () rfl) (by decide)
  · exact (by decide : ∀ s : Stand, quarter false (knock s) = s) (q ())

/-- **11. It is said of a turn, and not of any hold.** Three knocks of a ring are a hold of it too (record 179), and with your three for my one the ring is back. -/
theorem of_a_turn_and_not_of_any_hold : ∃ g : Rings Unit → Rings Unit, OfItsOwnRings (fun _ => true) g ∧ ∀ q, g (turn (fun _ => true) q) () = q () :=
  ⟨fun q _ => knock (knock (knock (q ()))), fun _ _ e => Bool.noConfusion e, fun q => (by decide : ∀ s : Stand, knock (knock (knock (knock s))) = s) (q ())⟩

/-- **12. A ring held together and a ring of one's own, read at once, give the mirror.** So P10 is had of what stands between the two, and not of every reading of
all that is there. The first ring is both ones', the second is yours alone. -/
theorem a_ring_of_ones_own_lets_the_mirror_in :
    ∃ read : Stand → Stand → GaussianInt, ∀ h : Hist, let z := run (fun r : Bool => r) (fun _ => true) (fun _ => rest) h
      read (z true) (z false) = num (pos h).1 * star (num (pos h).2) := by
  refine ⟨fun w r => num w * star (num r) * star (num r), fun h => ?_⟩
  have a : ∀ h : Hist, run (fun r : Bool => r) (fun _ => true) (fun _ => rest) h true = on (pos h).1 (pos h).2 ∧
      run (fun r : Bool => r) (fun _ => true) (fun _ => rest) h false = (pos h).2 := by
    have k₁ : ∀ x y : Stand, knock (on x y) = on (knock x) y := by decide
    have k₂ : ∀ x y : Stand, knock (on x y) = on x (knock y) := by decide
    intro h
    induction h with
    | nil => exact ⟨by decide, rfl⟩
    | cons c h ih =>
      cases c
      · exact ⟨(congrArg knock ih.1).trans (k₂ _ _), congrArg knock ih.2⟩
      · exact ⟨(congrArg knock ih.1).trans (k₁ _ _), ih.2⟩
  show num _ * star (num _) * star (num _) = _
  rw [(a h).1, (a h).2]
  generalize (pos h).1 = x
  generalize (pos h).2 = y
  revert x y; decide

theorem apart_is_how_they_stand : (∀ p s : Stand, on s (apart p s) = p) ∧ ∀ p s : Stand, apart (knock p) (knock s) = apart p s := by decide

/-- **13. Read so, two who hold one ring together hold every ring together,** and a turn of the one is the very same act as a turn of the other. -/
theorem one_ring_together_and_all_are {mine yours : ι → Bool} (a : DoesNotShow (turn mine) yours) (b : DoesNotShow (turn yours) mine) (w : ι)
    (m : mine w = true) (y : yours w = true) : mine = yours ∧ turn mine = turn yours := by
  have k : ∀ (a b : Bool) (p s : Stand), apart (if a then knock p else p) (if b then knock s else s) = apart p s ↔ a = b := by decide
  have h : mine = yours := by
    funext r
    rcases e : mine r with _ | _ <;> rcases e' : yours r with _ | _
    · rfl
    · have := (k (mine r) (mine w) rest rest).1 (a (fun _ => rest) r w e' y)
      rw [e, m] at this; exact absurd this (by decide)
    · have := (k (yours r) (yours w) rest rest).1 (b (fun _ => rest) r w e m)
      rw [e', y] at this; exact absurd this (by decide)
    · rfl
  exact ⟨h, by rw [h]⟩

/-- **14. But a hold of record 193 shows so in the very context it is a hold of:** turn over one of its two rings and not the other. So the reading is not taken. -/
theorem but_a_hold_of_two_rings_shows : ∃ g : Rings Bool → Rings Bool, OfItsOwnRings (fun _ => true) g ∧ (∀ q, g (turn (fun _ => true) q) = turn (fun _ => true) (g q)) ∧
    (∀ q, g (g q) = q) ∧ ¬ DoesNotShow g (fun _ => true) := by
  refine ⟨fun q r => if r then knock (knock (q r)) else q r, fun _ _ e => Bool.noConfusion e, fun q => ?_, fun q => ?_, fun h => ?_⟩
  · funext r; cases r <;> rfl
  · funext r; cases r
    · rfl
    · exact (by decide : ∀ s : Stand, knock (knock (knock (knock s))) = s) (q true)
  · exact absurd (h (fun _ => rest) true false rfl rfl) (by decide)

end APFBuilder.TheCommonKnock651
