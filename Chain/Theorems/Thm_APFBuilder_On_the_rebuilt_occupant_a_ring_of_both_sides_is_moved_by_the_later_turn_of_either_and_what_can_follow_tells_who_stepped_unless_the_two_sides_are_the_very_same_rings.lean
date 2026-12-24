/-
name: APFBuilder_On_the_rebuilt_occupant_a_ring_of_both_sides_is_moved_by_the_later_turn_of_either_and_what_can_follow_tells_who_stepped_unless_the_two_sides_are_the_very_same_rings
title: On the rebuilt occupant a ring of both sides is moved by the later turn of either, and what can follow tells who stepped unless the two sides are the very same rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, a ring that both sides turn on the rebuilt occupant (Closet builder/653), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_side_turns_its_own, it_runs, they_stand_so: a turn of a side is a hold of the context, and every run of such turns runs.
 2. both_later_turns_move_it: after any run of turns, and to the same place.
 3. what_is_read_goes_on, nothing_is_kept, one_reading_is_paid_once: turns are free, and one reading against ring 0 is paid once.
 4. who_stepped_is_told_unless_they_are_one, no_record_of_who_iff_one: the object left goes by the number of turns alone exactly when the two sides are one set of rings.
 5. both_kinds_are_there: two different sides with a ring in common, and two sides that are one.
note: A side is a set of rings of one context, by name. That two occupants at one place are two such sides with a ring in common is not shown. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ATurnOfASideAsAHoldOfTheContextAndARunOfTurnsOfEitherSide
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt

set_option autoImplicit false

namespace APFBuilder.ARingBothTurn653

open APFPaper1.Continuation APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings

open APFBuilder.TheCommonKnock651 APFSib.PutTogether APFSib.TheCalculussRing APFAuditor.Paths300

/-- **1. That hold is builder 651's turn,** on the outputs of the rings. -/
theorem a_side_turns_its_own {n : ℕ} (K : Fin n → Bool) (o : Outs n) : stands ((side K).act o) = turn K (stands o) := by
  funext r
  have k : ∀ (c a b : Bool), ((xor (if c then b else a) (xor c (false && c)), xor (if c then a else b) (xor c (true && c))) : Bool × Bool) =
      if c then APFSib.Proposition.knock (a, b) else (a, b) := by decide
  have e := k (K r) (o (r, false)) (o (r, true))
  rw [at_a_ring]
  refine Eq.trans ?_ e
  show ((xor (o (r, xor false (K r))) (xor (K r) (false && K r)), xor (o (r, xor true (K r))) (xor (K r) (true && K r))) : Bool × Bool) = _
  generalize K r = c
  cases c <;> rfl

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) {g : ℕ}

/-- **2. Every run of turns of either side runs, and draws nothing.** -/
theorem it_runs (mine yours : Fin (g + 1) → Bool) (x : m.X g) : ∀ h : Hist, Executes (stepM m) (steps mine yours h) (x, ∅) (after m mine yours x h, ∅)
  | [] => rfl
  | true :: h => (executes_append _ _ _ _ _).2 ⟨_, it_runs mine yours x h, _, ⟨rfl, fun _ e => absurd e (Finset.notMem_empty _)⟩, rfl⟩
  | false :: h => (executes_append _ _ _ _ _).2 ⟨_, it_runs mine yours x h, _, ⟨rfl, fun _ e => absurd e (Finset.notMem_empty _)⟩, rfl⟩

/-- **3. The rings then stand as builder 651 has them.** -/
theorem they_stand_so (mine yours : Fin (g + 1) → Bool) (x : m.X g) : ∀ h : Hist,
    stands (m.outs g (after m mine yours x h)) = run mine yours (stands (m.outs g x)) h
  | [] => rfl
  | true :: h => by
      show stands (m.outs g (m.act g (side mine) _)) = turn mine _
      rw [m.acts, a_side_turns_its_own, they_stand_so mine yours x h]
  | false :: h => by
      show stands (m.outs g (m.act g (side yours) _)) = turn yours _
      rw [m.acts, a_side_turns_its_own, they_stand_so mine yours x h]

/-- **4. A ring of both sides is moved by both later turns, after any run,** and to the same place: one quarter on. This is what the two banks of 096 cannot do. -/
theorem both_later_turns_move_it (mine yours : Fin (g + 1) → Bool) (x : m.X g) (h : Hist) {r : Fin (g + 1)} (b : mine r = true ∧ yours r = true) :
    let now := stands (m.outs g (after m mine yours x h)) r
    stands (m.outs g (after m mine yours x (true :: h))) r = APFSib.Proposition.knock now ∧
    stands (m.outs g (after m mine yours x (false :: h))) r = APFSib.Proposition.knock now ∧ APFSib.Proposition.knock now ≠ now := by
  intro now
  have k : ∀ s : Bool × Bool, APFSib.Proposition.knock s ≠ s := by decide
  have e := it_takes_the_step_of_either b (stands (m.outs g (after m mine yours x h)))
  refine ⟨?_, ?_, k _⟩
  · rw [they_stand_so]; show turn mine _ r = _; rw [← they_stand_so]; exact e.1
  · rw [they_stand_so]; show turn yours _ r = _; rw [← they_stand_so]; exact e.2

/-- **5. If ring 0 is of neither side, what is read of a ring goes on one quarter with a turn of its owner, and stays with a turn of the other.** -/
theorem what_is_read_goes_on (K : Fin (g + 1) → Bool) (z : K 0 = false) (o : Outs (g + 1)) (i : Fin g) :
    seenAt ((side K).act o) i = if K i.succ then APFSib.Proposition.knock (seenAt o i) else seenAt o i := by
  have h := a_side_turns_its_own K o
  have h0 := congrFun h 0
  have hi := congrFun h i.succ
  rw [at_a_ring, z] at h0
  rw [at_a_ring] at hi
  have a0 : (side K).act o (0, false) = o (0, false) := congrArg Prod.fst h0
  have a1 : (side K).act o (0, true) = o (0, true) := congrArg Prod.snd h0
  have k : ∀ (a b c d e f w : Bool), ((e, f) : Bool × Bool) = (if w then APFSib.Proposition.knock (c, d) else (c, d)) →
      (((against a b e f).1, (against a b e f).2) : Bool × Bool) = if w then APFSib.Proposition.knock ((against a b c d).1, (against a b c d).2) else ((against a b c d).1, (against a b c d).2) := by
    decide
  have q := k (o (0, false)) (o (0, true)) (o (i.succ, false)) (o (i.succ, true)) _ _ (K i.succ) hi
  show (((against _ _ _ _).1, (against _ _ _ _).2) : Bool × Bool) = _
  rw [a0, a1]
  exact q

/-- a word with one more fragment keeps what it kept and what that fragment keeps -/
theorem kept_with_one_more (f : Fr g g) : ∀ {a b : ℕ} (w : Word Fr a b) (e : b = g), keptByFragments (Rec := Rec) keptFrag g (w.append (Word.single (e ▸ f))) =
    keptByFragments (Rec := Rec) keptFrag g w ∪ keptFrag g g g f
  | _, _, Word.nil _, e => by subst e; show _ ∪ ∅ = ∅ ∪ _; rw [Finset.union_empty, Finset.empty_union]
  | _, _, Word.cons f' w, e => by
      show _ ∪ keptByFragments keptFrag g (w.append _) = (_ ∪ keptByFragments keptFrag g w) ∪ _
      rw [kept_with_one_more f w e, Finset.union_assoc]

/-- **6. A run of turns costs nothing.** -/
theorem nothing_is_kept (mine yours : Fin (g + 1) → Bool) : ∀ h : Hist, resource g ⟨g, steps mine yours h⟩ = ∅
  | [] => rfl
  | true :: h => (kept_with_one_more (Fr.hold (side mine)) (steps mine yours h) rfl).trans (by
      rw [show keptByFragments (Rec := Rec) keptFrag g (steps mine yours h) = ∅ from nothing_is_kept mine yours h]; rfl)
  | false :: h => (kept_with_one_more (Fr.hold (side yours)) (steps mine yours h) rfl).trans (by
      rw [show keptByFragments (Rec := Rec) keptFrag g (steps mine yours h) = ∅ from nothing_is_kept mine yours h]; rfl)

/-- **7. One reading after any run of turns is paid once,** and it tells how the ring then stands against ring 0. -/
theorem one_reading_is_paid_once (mine yours : Fin (g + 1) → Bool) (x : m.X g) (h : Hist) (o : Rd g) :
    CtM m eps C g (x, ∅) ⟨g, (steps mine yours h).append (Word.single (Fr.draw o))⟩ ↔
      readAgainst (m.outs g (after m mine yours x h)) o = true ∧ eps ≤ C g := by
  have b : resource g ⟨g, (steps mine yours h).append (Word.single (Fr.draw o))⟩ = {recOf o} :=
    (kept_with_one_more (Fr.draw o) (steps mine yours h) rfl).trans (by
      rw [show keptByFragments (Rec := Rec) keptFrag g (steps mine yours h) = ∅ from nothing_is_kept mine yours h]; exact Finset.empty_union _)
  have only : ∀ {a b : ℕ} (w : Word Fr a b) (s : StM m a) (t t' : StM m b), Executes (stepM m) w s t → Executes (stepM m) w s t' → t = t' := by
    intro a b w
    induction w with
    | nil => intro s t t' e e'; exact Eq.trans (Eq.symm e) e'
    | cons f w ih =>
      rintro s t t' ⟨u, p, q⟩ ⟨u', p', q'⟩
      have : u = u' := by cases f <;> exact p.1.trans p'.1.symm
      subst this; exact ih u t t' q q'
  show (∃ y, _) ∧ calibration eps g (resource g ⟨g, _⟩) ≤ C g ↔ _
  rw [b, calibration, Finset.card_singleton, Nat.cast_one, mul_one]
  refine and_congr_left fun _ => ⟨?_, fun e => ?_⟩
  · rintro ⟨y, r⟩
    obtain ⟨z, p, u, q, _⟩ := (executes_append _ _ _ _ _).1 r
    rw [only _ _ _ _ p (it_runs m mine yours x h)] at q
    exact q.2
  · exact ⟨_, (executes_append _ _ _ _ _).2 ⟨_, it_runs m mine yours x h, _, ⟨rfl, e⟩, rfl⟩⟩

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **8. What can follow tells who stepped, unless the two sides are the very same rings.** Let ring 0 be of neither. The object left by my turn is the object left by
yours exactly when my rings are your rings; and then the two turns are one and the same act. -/
theorem who_stepped_is_told_unless_they_are_one (mine yours : Fin (g + 1) → Bool) (z : mine 0 = false) (z' : yours 0 = false) (x : m.X g) (h : Hist) :
    (APFB01.physicalClass (CtM m eps C g) (after m mine yours x (true :: h), ∅) = APFB01.physicalClass (CtM m eps C g) (after m mine yours x (false :: h), ∅) ↔ mine = yours) ∧
    (mine = yours → side mine = side yours) := by
  refine ⟨?_, fun e => by rw [e]⟩
  rw [same_object_iff_read_alike m eps C hC]
  show readAgainst (m.outs g (m.act g (side mine) _)) = readAgainst (m.outs g (m.act g (side yours) _)) ↔ _
  rw [m.acts, m.acts]
  generalize m.outs g (after m mine yours x h) = o
  constructor
  · intro e
    funext r
    refine Fin.cases (z.trans z'.symm) (fun i => ?_) r
    have a : seenAt ((side mine).act o) i = seenAt ((side yours).act o) i := Prod.ext (congrFun e (i, false)) (congrFun e (i, true))
    rw [what_is_read_goes_on mine z, what_is_read_goes_on yours z'] at a
    have k : ∀ (p q : Bool) (s : Bool × Bool), (if p then APFSib.Proposition.knock s else s) = (if q then APFSib.Proposition.knock s else s) → p = q := by decide
    exact k _ _ _ a
  · intro e; rw [e]

include hC in
/-- **9. So the room keeps no record of who stepped, at any run, exactly when the two hold the very same rings.** Then the object left goes by how many turns there
were, and by nothing else. -/
theorem no_record_of_who_iff_one (mine yours : Fin (g + 1) → Bool) (z : mine 0 = false) (z' : yours 0 = false) (x : m.X g) :
    (∀ h h' : Hist, h.length = h'.length →
      APFB01.physicalClass (CtM m eps C g) (after m mine yours x h, ∅) = APFB01.physicalClass (CtM m eps C g) (after m mine yours x h', ∅)) ↔ mine = yours := by
  constructor
  · intro a
    exact ((who_stepped_is_told_unless_they_are_one m eps C hC mine yours z z' x []).1).1 (a [true] [false] rfl)
  · rintro rfl h
    have k : ∀ h h' : Hist, h.length = h'.length → after m mine mine x h = after m mine mine x h' := by
      intro h
      induction h with
      | nil => intro h' e; rw [List.length_eq_zero_iff.1 e.symm]
      | cons c h ih =>
        intro h' e
        cases h' with
        | nil => exact absurd e (by simp)
        | cons c' h' =>
          have := ih h' (Nat.succ.inj e)
          cases c <;> cases c' <;> exact congrArg (m.act g (side mine)) this
    intro h' e; rw [k h h' e]

/-- **10. Both kinds are there:** two different sides with a ring in common and ring 0 of neither, and two sides that are one. -/
theorem both_kinds_are_there :
    (∃ mine yours : Fin 4 → Bool, mine 0 = false ∧ yours 0 = false ∧ mine ≠ yours ∧ ∃ r, mine r = true ∧ yours r = true) ∧
    ∃ mine yours : Fin 2 → Bool, mine 0 = false ∧ yours 0 = false ∧ mine = yours ∧ ∃ r, mine r = true ∧ yours r = true :=
  ⟨⟨fun r => r == 1 || r == 2, fun r => r == 1 || r == 3, by decide⟩, ⟨fun r => r == 1, fun r => r == 1, by decide⟩⟩

end APFBuilder.ARingBothTurn653
