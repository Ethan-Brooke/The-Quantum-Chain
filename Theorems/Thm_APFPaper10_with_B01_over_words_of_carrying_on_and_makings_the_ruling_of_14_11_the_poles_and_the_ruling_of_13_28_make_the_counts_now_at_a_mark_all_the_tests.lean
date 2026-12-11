/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_with_B01_over_words_of_carrying_on_and_makings_the_ruling_of_14_11_the_poles_and_the_ruling_of_13_28_make_the_counts_now_at_a_mark_all_the_tests
title: With B01 read over words of carrying on and makings, the ruling of 20 November 14:11, the poles and the ruling of 20 November 13:28 make the counts now at a mark all the tests; on K3's carrier the object is the two components up to a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 10:10 Pacific: "now we have something to do with b01 - we
 can derive the last piece I sense." A direction; not a ruling. The last piece is pass 357's named reading hR (every
 admissible continuation reads only through later counts). B01 as installed at revision 2026-11-28.1: "A physical
 object is its admissible continuation profile. Physical facts are fixed by that structure." The Paper 1 Supplement's
 list of continuations (v9.28, 1224 to 1235, as recorded on 14 November): a continuation may be a test, interaction,
 perturbation, composition, record-writing operation, maintenance operation or process fragment. Rulings used, as
 recorded: 20 November 14:11 HST (what a count reads now fixes every later count; of one thing's ways; "later" after
 carrying on by steps that keep no record, not makings); 18 November 17:48 HST (what is held fixes only which sides
 can be gained, never which of two); 19 November 05:56 HST (u and -u are a mark's two own places, where one two-sided
 reading is certain and where it is impossible); 20 November 13:28 HST (straight after a side is gained, the other
 side of that mark cannot be gained). Paper 10 XIII (operationalSetoid, observed_equivalence). Row 348
 (APFPaper10.NothingMoreAtOneMark). K3: Thm_APFPaper5_K3_unseen_dichotomy. The grid world's making, derived on named
 conditions in E-B3 (28 November), for the second reading below.
status: Theorems. B01 is read as Paper 10's operational quotient with the continuations as the tests, and a
 continuation at a mark is read as a finite word of two kinds of step: a stretch of carrying on, which keeps no
 record, and the making of a side, which keeps one. Every step keeps a record or does not, so the two kinds are all
 the steps; that words are all the continuations is the Supplement's list read as finite compositions. What a word
 reads is whether it can be run and, if so, the counts at its end. Taken as hypotheses: the 14:11 ruling, typed;
 and, for the K3 statement, two READINGS, named:
 (P) the poles ruling read as exhaustive: u and -u are the ONLY places where a side is certain or impossible; on
     K3's carrier, the making of a side can be run exactly where that side's count is not nought;
 (W) the weight a making leaves on the side it gains is fixed by what was counted before it (in the grid world of
     E-B3 the making keeps that weight).
 Nothing is derived from the six inputs beyond B01's reading.
statement: in words.
 1. THE THEOREM. If counts now fix counts after every stretch (14:11), if the counts now fix which makings can be
    run, and if after the same making two things that counted the same count the same, then two things that count
    the same now give every word the same reading.
 2. With B01: two things are one object exactly when they count the same now. The converse needs nothing: the empty
    word reads the counts now.
 3. Controls, one for each hypothesis of 1: a stretch that brings up what no count reads now; a making whose running
    reads what no count does; a making that leaves behind what no count read before. Each meets the other two
    hypotheses, and in each two things that count the same now are two objects.
 4. Straight after a side is gained, nothing is held on the other side (13:28 with P).
 5. On K3's two components with a third datum of any kind: under 14:11, P, 13:28 and W, two held things are one
    object exactly when a common turn carries the one's two components to the other's, where the first component
    costs something. The third datum is not held. Pass 357's hR is not used.
what moves: pass 357's hR is replaced by 17:48, 05:56 and 13:28, which are rulings, and by two narrower readings, P
 and W. P is a reading of the words "the two places" in the ruling of 05:56.
not shown: P and W; that continuations at a mark are words of these two kinds and nothing else (other marks, two
 tied things and releases are outside this file); that the counts now at a mark are K3's continuation profile (the
 list of 19 November on K3's carrier); that the two components are a mark's two sides. The carrier gap is not
 narrowed. Nothing here says how often a side is gained.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic
import Theorems.Thm_APFPaper10_Paper_10s_held_quotients_carried_into_the_tree_the_observed_equivalence_the_factorization_through_the_quotient_completeness_and_two_boundaries
import Theorems.Thm_APFPaper10_at_one_mark_if_every_test_reads_only_the_two_components_Paper_10s_lift_holds_nothing_more_and_on_K3s_carrier_it_is_the_carrier_up_to_a_common_turn
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFPaper10.CountsNowAreAllTheTests

open APFPaper10.HeldQuotients APFPaper5.K3

/-- 1. THE THEOREM, with the step of a word given as F. -/
theorem two_things_that_count_the_same_now_give_every_word_the_same_reading
    {X K Z T S : Type*} (count : X → K → Z) (go : T → X → X) (make : S → X → Option X)
    (F : Option X → T ⊕ S → Option X)
    (hF : ∀ (o : Option X) (st : T ⊕ S), F o st = o.bind (Sum.elim (fun t z => some (go t z)) (fun s z => make s z) st))
    (h1411 : ∀ x y : X, count x = count y → ∀ t : T, count (go t x) = count (go t y))
    (hopen : ∀ x y : X, count x = count y → ∀ s : S, (make s x).isSome = (make s y).isSome)
    (hleft : ∀ (s : S) (x y x' y' : X), count x = count y → make s x = some x' → make s y = some y' →
      count x' = count y')
    (x y : X) (hxy : count x = count y) (w : List (T ⊕ S)) (k : K) :
    (w.foldl F (some x)).map (fun z => count z k) = (w.foldl F (some y)).map (fun z => count z k) := by
  have key : ∀ (w : List (T ⊕ S)) (o o' : Option X),
      ((o = none ∧ o' = none) ∨ ∃ a b : X, o = some a ∧ o' = some b ∧ count a = count b) →
      ((w.foldl F o = none ∧ w.foldl F o' = none) ∨
        ∃ a b : X, w.foldl F o = some a ∧ w.foldl F o' = some b ∧ count a = count b) := by
    intro w
    induction w with
    | nil => intro o o' h; simpa using h
    | cons st w ih =>
      intro o o' h
      simp only [List.foldl_cons]
      apply ih
      rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
      · left
        simp [hF]
      · cases st with
        | inl t =>
          right
          exact ⟨go t a, go t b, by simp [hF], by simp [hF], h1411 a b hab t⟩
        | inr s =>
          have ho := hopen a b hab s
          cases ha : make s a with
          | none =>
            cases hb : make s b with
            | none => left; simp [hF, ha, hb]
            | some b' => rw [ha, hb] at ho; simp at ho
          | some a' =>
            cases hb : make s b with
            | none => rw [ha, hb] at ho; simp at ho
            | some b' =>
              right
              exact ⟨a', b', by simp [hF, ha], by simp [hF, hb], hleft s a b a' b' hab ha hb⟩
  rcases key w (some x) (some y) (Or.inr ⟨x, y, rfl, rfl, hxy⟩) with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp [hab]

/-- 2. With B01: two things are one object exactly when they count the same now. -/
theorem with_B01_one_object_exactly_when_they_count_the_same_now
    {X K Z T S : Type*} (count : X → K → Z) (go : T → X → X) (make : S → X → Option X)
    (h1411 : ∀ x y : X, count x = count y → ∀ t : T, count (go t x) = count (go t y))
    (hopen : ∀ x y : X, count x = count y → ∀ s : S, (make s x).isSome = (make s y).isSome)
    (hleft : ∀ (s : S) (x y x' y' : X), count x = count y → make s x = some x' → make s y = some y' →
      count x' = count y')
    (x y : X) :
    (operationalSetoid (fun (z : X) (p : List (T ⊕ S) × K) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t z => some (go t z)) (fun s z => make s z) st)) (some z)).map
        (fun u => count u p.2))).r x y ↔ count x = count y := by
  constructor
  · intro h
    funext k
    have e := (observed_equivalence _ x y).mp h ([], k)
    simpa using e
  · intro hxy
    apply (observed_equivalence _ x y).mpr
    intro p
    exact two_things_that_count_the_same_now_give_every_word_the_same_reading count go make _ (fun _ _ => rfl)
      h1411 hopen hleft x y hxy p.1 p.2

/-- 3a. Control for 14:11: a stretch brings up what no count reads now. -/
theorem a_control_a_stretch_brings_up_what_no_count_reads_now :
    (∀ x y : Bool × Bool, (fun (p : Bool × Bool) (_ : Unit) => p.1) x = (fun (p : Bool × Bool) (_ : Unit) => p.1) y →
      ∀ s : Empty, ((fun (s : Empty) (_ : Bool × Bool) => (s.elim : Option (Bool × Bool))) s x).isSome =
        ((fun (s : Empty) (_ : Bool × Bool) => (s.elim : Option (Bool × Bool))) s y).isSome) ∧
    ((fun (p : Bool × Bool) (_ : Unit) => p.1) (false, false) = (fun (p : Bool × Bool) (_ : Unit) => p.1) (false, true)) ∧
    ¬ (operationalSetoid (fun (z : Bool × Bool) (p : List (Unit ⊕ Empty) × Unit) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun _ z => some (z.2, z.1))
        (fun s _ => (s.elim : Option (Bool × Bool))) st)) (some z)).map (fun u => u.1))).r (false, false) (false, true) := by
  refine ⟨fun _ _ _ s => s.elim, rfl, ?_⟩
  intro h
  have e := (observed_equivalence _ _ _).mp h ([Sum.inl ()], ())
  simp at e

/-- 3b. Control for the counts fixing which makings can be run: a making's running reads what no count does. -/
theorem a_control_a_making_whose_running_reads_what_no_count_does :
    ((fun (_ : Bool) (_ : Unit) => ()) false = (fun (_ : Bool) (_ : Unit) => ()) true) ∧
    ¬ (operationalSetoid (fun (z : Bool) (p : List (Empty ⊕ Unit) × Unit) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t _ => (t.elim : Option Bool))
        (fun _ z => if z then some z else none) st)) (some z)).map (fun _ => ()))).r false true := by
  refine ⟨rfl, ?_⟩
  intro h
  have e := (observed_equivalence _ _ _).mp h ([Sum.inr ()], ())
  simp at e

/-- 3c. Control for what a making leaves: a making leaves behind what no count read before. -/
theorem a_control_a_making_leaves_behind_what_no_count_read_before :
    (∀ x y : Bool × Bool, ((fun (_ : Unit) (z : Bool × Bool) => some (z.2, z.2)) () x).isSome =
      ((fun (_ : Unit) (z : Bool × Bool) => some (z.2, z.2)) () y).isSome) ∧
    ((fun (p : Bool × Bool) (_ : Unit) => p.1) (false, false) = (fun (p : Bool × Bool) (_ : Unit) => p.1) (false, true)) ∧
    ¬ (operationalSetoid (fun (z : Bool × Bool) (p : List (Empty ⊕ Unit) × Unit) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t _ => (t.elim : Option (Bool × Bool)))
        (fun _ z => some (z.2, z.2)) st)) (some z)).map (fun u => u.1))).r (false, false) (false, true) := by
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  intro h
  have e := (observed_equivalence _ _ _).mp h ([Sum.inr ()], ())
  simp at e

/-- 4. Straight after a side is gained, nothing is held on the other side (13:28 with P). -/
theorem straight_after_a_side_is_gained_nothing_is_held_on_the_other_side {E : Type*}
    (make : Bool → Held2 × E → Option (Held2 × E))
    (hpole : ∀ p : Held2 × E, ((make true p).isSome = true ↔ recA p.1 ≠ 0) ∧
      ((make false p).isSome = true ↔ recB p.1 ≠ 0))
    (h1328 : ∀ p p' : Held2 × E, (make true p = some p' → (make false p').isSome = false) ∧
      (make false p = some p' → (make true p').isSome = false))
    (p p' : Held2 × E) :
    (make true p = some p' → p'.1.b1 = 0 ∧ p'.1.b2 = 0) ∧ (make false p = some p' → p'.1.a1 = 0 ∧ p'.1.a2 = 0) := by
  constructor
  · intro hm
    have hc := (h1328 p p').1 hm
    have hB : recB p'.1 = 0 := by
      by_contra hne
      have := (hpole p').2.2 hne
      rw [hc] at this
      exact Bool.false_ne_true this
    simp only [recB] at hB
    constructor <;> nlinarith [sq_nonneg p'.1.b1, sq_nonneg p'.1.b2]
  · intro hm
    have hc := (h1328 p p').2 hm
    have hA : recA p'.1 = 0 := by
      by_contra hne
      have := (hpole p').1.2 hne
      rw [hc] at this
      exact Bool.false_ne_true this
    simp only [recA] at hA
    constructor <;> nlinarith [sq_nonneg p'.1.a1, sq_nonneg p'.1.a2]

/-- 5. On K3's two components with a third datum: under 14:11, P, 13:28 and W, two held things are one object
exactly when a common turn carries the one's two components to the other's. -/
theorem on_K3s_carrier_with_B01_the_object_is_the_two_components_up_to_a_common_turn {E T : Type*}
    (go : T → Held2 × E → Held2 × E) (make : Bool → Held2 × E → Option (Held2 × E))
    (h1411 : ∀ p q : Held2 × E, plainAfterTurn p.1 = plainAfterTurn q.1 →
      ∀ t : T, plainAfterTurn (go t p).1 = plainAfterTurn (go t q).1)
    (hpole : ∀ p : Held2 × E, ((make true p).isSome = true ↔ recA p.1 ≠ 0) ∧
      ((make false p).isSome = true ↔ recB p.1 ≠ 0))
    (h1328 : ∀ p p' : Held2 × E, (make true p = some p' → (make false p').isSome = false) ∧
      (make false p = some p' → (make true p').isSome = false))
    (hW : ∀ p q p' q' : Held2 × E, plainAfterTurn p.1 = plainAfterTurn q.1 →
      (make true p = some p' → make true q = some q' → recA p'.1 = recA q'.1) ∧
      (make false p = some p' → make false q = some q' → recB p'.1 = recB q'.1))
    (h h' : Held2) (e e' : E) (hA : recA h ≠ 0) :
    (operationalSetoid (fun (z : Held2 × E) (p : List (T ⊕ Bool) × (ℝ × ℝ × (ℝ × ℝ × ℝ))) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t z => some (go t z)) (fun s z => make s z) st)) (some z)).map
        (fun u => plainAfterTurn u.1 p.2))).r (h, e) (h', e') ↔
      ∃ c s : ℝ, c * c + s * s = 1 ∧ commonTurn c s h = h' := by
  have hcount : ∀ p q : Held2 × E, (fun (u : Held2 × E) k => plainAfterTurn u.1 k) p =
      (fun (u : Held2 × E) k => plainAfterTurn u.1 k) q ↔ plainAfterTurn p.1 = plainAfterTurn q.1 :=
    fun _ _ => Iff.rfl
  have hopen : ∀ p q : Held2 × E, (fun (u : Held2 × E) k => plainAfterTurn u.1 k) p =
      (fun (u : Held2 × E) k => plainAfterTurn u.1 k) q → ∀ s : Bool, (make s p).isSome = (make s q).isSome := by
    intro p q hpq s
    obtain ⟨eA, eB, _, _⟩ := records_of_plainAfterTurn_eq p.1 q.1 hpq
    cases s
    · exact Bool.eq_iff_iff.mpr ((hpole p).2.trans (by rw [eB]; exact (hpole q).2.symm))
    · exact Bool.eq_iff_iff.mpr ((hpole p).1.trans (by rw [eA]; exact (hpole q).1.symm))
  have hleft : ∀ (s : Bool) (p q p' q' : Held2 × E), (fun (u : Held2 × E) k => plainAfterTurn u.1 k) p =
      (fun (u : Held2 × E) k => plainAfterTurn u.1 k) q → make s p = some p' → make s q = some q' →
      (fun (u : Held2 × E) k => plainAfterTurn u.1 k) p' = (fun (u : Held2 × E) k => plainAfterTurn u.1 k) q' := by
    intro s p q p' q' hpq hp hq
    show plainAfterTurn p'.1 = plainAfterTurn q'.1
    have g := straight_after_a_side_is_gained_nothing_is_held_on_the_other_side make hpole h1328
    cases s
    · obtain ⟨pa1, pa2⟩ := (g p p').2 hp
      obtain ⟨qa1, qa2⟩ := (g q q').2 hq
      have wB := (hW p q p' q' hpq).2 hp hq
      apply plainAfterTurn_eq_of_records
      · simp only [recA, pa1, pa2, qa1, qa2]
      · exact wB
      · simp only [crossRe, pa1, pa2, qa1, qa2]; ring
      · simp only [crossIm, pa1, pa2, qa1, qa2]; ring
    · obtain ⟨pb1, pb2⟩ := (g p p').1 hp
      obtain ⟨qb1, qb2⟩ := (g q q').1 hq
      have wA := (hW p q p' q' hpq).1 hp hq
      apply plainAfterTurn_eq_of_records
      · exact wA
      · simp only [recB, pb1, pb2, qb1, qb2]
      · simp only [crossRe, pb1, pb2, qb1, qb2]; ring
      · simp only [crossIm, pb1, pb2, qb1, qb2]; ring
  rw [with_B01_one_object_exactly_when_they_count_the_same_now (fun (u : Held2 × E) k => plainAfterTurn u.1 k)
    go make h1411 hopen hleft, ← APFPaper10.NothingMoreAtOneMark.under_the_continuation_profile_the_lift_is_the_carrier_up_to_a_common_turn
    h h' hA, observed_equivalence]
  constructor
  · intro hc t
    exact congrFun hc t
  · intro hc
    exact funext hc

end APFPaper10.CountsNowAreAllTheTests
