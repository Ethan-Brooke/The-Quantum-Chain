/-
name: APFSib_In_a_context_built_of_forms_each_with_a_line_of_its_own_every_form_is_a_bare_mark_or_a_ring_and_the_ends_hold_on_each_piece_that_is_of_rings
title: In a context built of forms each with a line of its own every form is a bare mark or a ring and the ends hold on each piece that is of rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A crossing is a hold, leaves the other forms as they were, and made again and again runs through every combination of the marks of its form.
 Proved here: nothing_across, crossing_in_places, a_form_is_a_bare_mark_or_a_ring, run_then, nil_holdM, then_holdM, lines_in_places, every_line_in_places, lines_hold, then_hold', nil_hold', own_crossing_is_a_hold, every_line_is_a_hold, crossings_reach_every_reading, way_back, brings_self, brings_on, only_one_place, brings_back, a_hold_keeps_to_the_piece, every_line_twice, of_rings_throughout, numbers_tell, on_every_piece_of_rings, what_leaves_a_ring_alone_goes_with_the_knock, where_the_marks_tell_the_state_no_hold_keeps_a_record, modulators_side_by_side.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextBuiltOfFormsSideBySideEachWithALineOfItsOwnAndItsPieces
import Theorems.Thm_APFSib_If_a_common_knock_goes_with_every_hold_and_feeds_one_place_from_another_and_the_context_is_whole_then_its_marks_fall_in_rings_and_the_ends_hold_on_it
import Definitions.Def_APFSib_AContextGivenByAListOfMarksAndACommonKnockThatGoesWithEveryHoldAndWhenItIsWhole

set_option autoImplicit false

namespace APFSib.FromForms

open APFSib.RingsFromTheKnock APFSib.EveryContext APFSib.NoRecord APFSib.FromMarks APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords

open APFOccupant.RingWordsSpread Matrix APFSib.K1Experiments APFSib.K2Readout

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

variable (C : Forms S J)

omit [Fintype J] [DecidableEq J] in
/-- a table that gives every reading the same with itself has nothing across two marks -/
theorem nothing_across (A : S → S → ℝ) (h : ∀ o o', both A o o = both A o' o') {p q : S} (ne : p ≠ q) : A p q + A q p = 0 := by
  let B : (S → ℝ) → (S → ℝ) → ℝ := fun u v => u ⬝ᵥ (Matrix.of A *ᵥ v)
  have b : ∀ o o' : S → Bool, both A o o' = B (fun r => sg (o r)) fun r => sg (o' r) := fun o o' => by
    simp only [both, B, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have e0 : (fun r : S => sg ((fun _ => false) r)) = fun _ => (1 : ℝ) := by funext r; simp [sg]
  have e1 : ∀ p : S, (fun r => sg (decide (r = p))) = (fun _ => (1 : ℝ)) - (2 : ℝ) • Pi.single p 1 := fun p => by
    funext r; by_cases c : r = p <;> simp [c, sg]; norm_num
  have e2 : (fun r => sg (decide (r = p ∨ r = q))) = (fun _ => (1 : ℝ)) - (2 : ℝ) • Pi.single p 1 - (2 : ℝ) • Pi.single q 1 := by
    funext r
    by_cases c : r = p
    · subst c; simp [sg, ne]; norm_num
    · by_cases d : r = q
      · subst d; simp [sg, c]; norm_num
      · simp [sg, c, d]
  have v0 := h (fun r => decide (r = p ∨ r = q)) (fun _ => false)
  have v1 := h (fun r => decide (r = p)) (fun _ => false)
  have v2 := h (fun r => decide (r = q)) (fun _ => false)
  rw [b, b] at v0 v1 v2
  rw [e2, e0] at v0; rw [e1 p, e0] at v1; rw [e1 q, e0] at v2
  have pq : B (Pi.single p 1) (Pi.single q 1) = A p q := by simp [B]
  have qp : B (Pi.single q 1) (Pi.single p 1) = A q p := by simp [B]
  simp only [B, sub_dotProduct, smul_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at v0 v1 v2 pq qp
  linarith

variable {C}

omit [Fintype J] [DecidableEq J] in
/-- the crossing of a form, in places -/
theorem crossing_in_places (h : OwnLines C) (j : J) : ∃ (ρ : Equiv.Perm S) (t : S → Bool), (∀ x, C.reads (C.run (C.cross j) x) = turn ρ t (C.reads x)) ∧
    (∀ p, C.of p ≠ j → ρ p = p ∧ t p = false) ∧ (∀ p, C.of p = j → C.of (ρ p) = j) ∧ ∀ p, C.of p = j → ρ p ≠ p → ρ (ρ p) = p ∧ t (ρ p) = !(t p) := by
  obtain ⟨ρ, t, hρ⟩ := every_hold_rearranges_the_list C.toMarks (h.hold j)
  have out : ∀ p, C.of p ≠ j → ρ p = p ∧ t p = false := fun p hp => by
    have at_ : ∀ o : S → Bool, xor (o (ρ p)) (t p) = o p := fun o => by
      obtain ⟨x, rfl⟩ := C.every o
      rw [← h.apart j x p hp, hρ]; rfl
    have a := at_ fun _ => false
    have b := at_ fun q => decide (q = p)
    simp only [Bool.false_xor] at a
    rw [a] at b
    exact ⟨by simpa using b, a⟩
  have inn : ∀ p, C.of p = j → C.of (ρ p) = j := fun p hp => by
    by_contra no
    have := (out _ no).1
    exact no ((congrArg C.of (ρ.injective this)).trans hp)
  refine ⟨ρ, t, hρ, out, inn, fun p hp ne => ?_⟩
  -- what a reading and the next have alike is the same for all
  let A : S → S → ℝ := fun p q => if ρ p = q then sg (t p) else 0
  have val : ∀ o, both A o o = ∑ p, sg (o p) * sg (turn ρ t o p) := fun o => by
    unfold both
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [A, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, turn, sg_xor]; ring
  have next : ∀ o, both A (turn ρ t o) (turn ρ t o) = both A o o := fun o => by
    rw [val, val, ← Equiv.sum_comp ρ fun p => sg (o p) * sg (turn ρ t o p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show turn ρ t (turn ρ t o) p = xor (turn ρ t o (ρ p)) (t p) from rfl, show turn ρ t o p = xor (o (ρ p)) (t p) from rfl, sg_xor, sg_xor]
    have := sg_mul_self (t p)
    linear_combination (sg (o (ρ p)) * sg (turn ρ t o (ρ p))) * this
  have iter : ∀ (i : ℕ) x, C.reads ((C.run (C.cross j))^[i] x) = (turn ρ t)^[i] (C.reads x) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun x => by rw [Function.iterate_succ_apply, ih, hρ, Function.iterate_succ_apply]
  have nexts : ∀ (i : ℕ) o, both A ((turn ρ t)^[i] o) ((turn ρ t)^[i] o) = both A o o := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun o => by rw [Function.iterate_succ_apply, ih, next]
  have outside : ∀ o o' : S → Bool, (∀ p, C.of p = j → o p = o' p) → both A o o = both A o' o' := fun o o' e => by
    rw [val, val]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases c : C.of p = j
    · rw [e p c, show turn ρ t o p = turn ρ t o' p by simp only [turn]; rw [e _ (inn p c)]]
    · have := out p c
      simp only [turn, this.1, this.2, Bool.xor_false]; rw [sg_mul_self, sg_mul_self]
  have const : ∀ o o', both A o o = both A o' o' := fun o o' => by
    obtain ⟨x, rfl⟩ := C.every o
    obtain ⟨i, hi⟩ := h.through j x o'
    rw [← nexts i (C.reads x), ← iter]; exact outside _ _ hi
  have z := nothing_across A const (Ne.symm ne)
  simp only [A, if_true] at z
  by_cases c : ρ (ρ p) = p
  · rw [if_pos c] at z
    refine ⟨c, ?_⟩
    revert z; cases t p <;> cases t (ρ p) <;> norm_num [sg]
  · rw [if_neg c, add_zero] at z; exact absurd z (sg_ne _)

omit [Fintype J] in
/-- **1. A form is one mark, turned over in its own place, or two, and then its crossing is the ring's quarter turn.** There is no third kind. -/
theorem a_form_is_a_bare_mark_or_a_ring (h : OwnLines C) (p : S) :
    ((∀ q, C.of q = C.of p → q = p) ∧ ∀ x, C.reads (C.run (C.cross (C.of p)) x) p = !(C.reads x p)) ∨
    ∃ q, q ≠ p ∧ C.of q = C.of p ∧ (∀ r, C.of r = C.of p → r = p ∨ r = q) ∧ (∃ s, ∀ x, C.reads (C.run (C.cross (C.of p)) x) p = xor (C.reads x q) s) ∧
      ∀ x, C.reads (C.run (C.cross (C.of p)) (C.run (C.cross (C.of p)) x)) p = !(C.reads x p) := by
  set j := C.of p with hj
  obtain ⟨ρ, t, hρ, out, inn, two⟩ := crossing_in_places h j
  have iter : ∀ (i : ℕ) x, C.reads ((C.run (C.cross j))^[i] x) = (turn ρ t)^[i] (C.reads x) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun x => by rw [Function.iterate_succ_apply, ih, hρ, Function.iterate_succ_apply]
  let T := {q : S // C.of q = j}
  -- how many combinations a crossing that comes round after `m` can run through
  have count : ∀ m : ℕ, 0 < m → (∀ (o : S → Bool) q, C.of q = j → (turn ρ t)^[m] o q = o q) → 2 ^ Fintype.card T ≤ m := fun m hm per => by
    obtain ⟨x, -⟩ := C.every fun _ => false
    have per' : ∀ (k : ℕ) (o : S → Bool) q, C.of q = j → ((turn ρ t)^[m])^[k] o q = o q := fun k => by
      induction k with
      | zero => exact fun _ _ _ => rfl
      | succ k ih => exact fun o q hq => by rw [Function.iterate_succ_apply', per _ q hq, ih o q hq]
    let φ : Fin m → T → Bool := fun i q => (turn ρ t)^[(i : ℕ)] (C.reads x) q.1
    have sur : Function.Surjective φ := fun g => by
      obtain ⟨i, hi⟩ := h.through j x fun q => if hq : C.of q = j then g ⟨q, hq⟩ else false
      refine ⟨⟨i % m, Nat.mod_lt _ hm⟩, funext fun q => ?_⟩
      have a := hi q.1 q.2
      rw [iter, dif_pos q.2] at a
      rw [← a]
      show (turn ρ t)^[i % m] (C.reads x) q.1 = _
      conv_rhs => rw [← Nat.div_add_mod i m, Function.iterate_add_apply, Function.iterate_mul]
      exact (per' _ _ _ q.2).symm
    have := Fintype.card_le_of_surjective φ sur
    simpa using this
  have twice : ∀ (o : S → Bool) q, C.of q = j → (turn ρ t)^[2] o q = if ρ q = q then o q else !(o q) := fun o q hq => by
    show xor (xor (o (ρ (ρ q))) (t (ρ q))) (t q) = _
    by_cases c : ρ q = q
    · rw [if_pos c, c, c]; cases o q <;> cases t q <;> rfl
    · obtain ⟨a, b⟩ := two q hq c
      rw [if_neg c, a, b]; cases o q <;> cases t q <;> rfl
  have atmost : Fintype.card T ≤ 2 := by
    have four := count 4 (by decide) fun o q hq => by
      rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply, twice _ q hq, twice _ q hq]; split_ifs <;> simp
    by_contra no
    have : 2 ^ 3 ≤ 2 ^ Fintype.card T := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_cases c : ρ p = p
  · left
    have alone : ∀ q, C.of q = j → q = p := fun q hq => by
      by_contra ne
      -- then every mark of the form stays in its place, and two crossings are none
      have fixed : ∀ r, C.of r = j → ρ r = r := fun r hr => by
        by_contra nr
        have three : ({⟨p, hj.symm⟩, ⟨r, hr⟩, ⟨ρ r, inn r hr⟩} : Finset T).card = 3 := by
          rw [Finset.card_eq_three]
          refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
          · intro e; have : p = r := congrArg Subtype.val e; exact nr (this ▸ c)
          · intro e; have : p = ρ r := congrArg Subtype.val e; exact nr (ρ.injective (by rw [← this, c, this]) : ρ r = r)
          · intro e; exact nr (congrArg Subtype.val e).symm
        have := Finset.card_le_univ ({⟨p, hj.symm⟩, ⟨r, hr⟩, ⟨ρ r, inn r hr⟩} : Finset T)
        omega
      have one := count 2 (by decide) fun o r hr => by rw [twice o r hr, if_pos (fixed r hr)]
      have : 1 < Fintype.card T := Fintype.one_lt_card_iff.2 ⟨⟨q, hq⟩, ⟨p, hj.symm⟩, fun e => ne (congrArg Subtype.val e)⟩
      have : 2 ^ 2 ≤ 2 ^ Fintype.card T := Nat.pow_le_pow_right (by decide) this
      omega
    refine ⟨alone, ?_⟩
    have tp : t p = true := by
      by_contra no
      have no : t p = false := by simpa using no
      have one := count 1 (by decide) fun o r hr => by rw [alone r hr]; show xor (o (ρ p)) (t p) = _; rw [c, no, Bool.xor_false]
      have : 0 < Fintype.card T := Fintype.card_pos_iff.2 ⟨⟨p, hj.symm⟩⟩
      have : 2 ^ 1 ≤ 2 ^ Fintype.card T := Nat.pow_le_pow_right (by decide) this
      omega
    intro x; rw [hρ]; show xor (C.reads x (ρ p)) (t p) = _; rw [c, tp, Bool.xor_true]
  · right
    refine ⟨ρ p, c, inn p hj.symm, fun r hr => ?_, ⟨t p, fun x => by rw [hρ]; rfl⟩, fun x => ?_⟩
    · by_contra no
      push Not at no
      have three : ({⟨p, hj.symm⟩, ⟨r, hr⟩, ⟨ρ p, inn p hj.symm⟩} : Finset T).card = 3 := by
        rw [Finset.card_eq_three]
        refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · intro e; exact no.1 (congrArg Subtype.val e).symm
        · intro e; exact c (congrArg Subtype.val e).symm
        · intro e; exact no.2 (congrArg Subtype.val e)
      have := Finset.card_le_univ ({⟨p, hj.symm⟩, ⟨r, hr⟩, ⟨ρ p, inn p hj.symm⟩} : Finset T)
      omega
    · rw [hρ, hρ]; have := twice (C.reads x) p hj.symm; rw [if_neg c] at this; exact this

variable (C) in
omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem run_then (u v : List C.Step) (x : C.X) : C.run (u ++ v) x = C.run v (C.run u x) := List.foldl_append ..

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem nil_holdM : HoldM C.toMarks (C.run []) := fun P P' => by rw [show C.run [] = id from rfl, List.map_id, List.map_id]

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem then_holdM {u v : List C.Step} (hu : HoldM C.toMarks (C.run u)) (hv : HoldM C.toMarks (C.run v)) : HoldM C.toMarks (C.run (u ++ v)) := fun P P' => by
  have r : C.run (u ++ v) = C.run v ∘ C.run u := funext fun x => run_then C u v x
  rw [r, ← List.map_map, ← List.map_map, ← hv, ← hu]

omit [Fintype J] in
/-- lines crossed one after another: each form is crossed by its own line and by no other -/
theorem lines_in_places (h : OwnLines C) (l : List J) (nd : l.Nodup) (x : C.X) (p : S) :
    C.reads (C.run (l.map C.cross).flatten x) p = if C.of p ∈ l then C.reads (C.run (C.cross (C.of p)) x) p else C.reads x p := by
  induction l generalizing x with
  | nil => simp; rfl
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.flatten_cons, run_then, ih nd.2]
    by_cases c : C.of p = j
    · have : C.of p ∉ l := c ▸ nd.1
      rw [if_neg this, if_pos (by rw [c]; exact List.mem_cons_self ..), c]
    · by_cases d : C.of p ∈ l
      · rw [if_pos d, if_pos (List.mem_cons_of_mem _ d)]
        obtain ⟨ρ, t, hρ, _, inn, _⟩ := crossing_in_places h (C.of p)
        rw [hρ, hρ]; simp only [turn]
        rw [h.apart j x (ρ p) (by rw [inn p rfl]; exact c)]
      · rw [if_neg d, if_neg (by simp [c, d])]; exact h.apart j x p c

theorem every_line_in_places (h : OwnLines C) (x : C.X) (p : S) : C.reads (C.run (every_line C) x) p = C.reads (C.run (C.cross (C.of p)) x) p := by
  rw [every_line, lines_in_places h _ (Finset.nodup_toList _), if_pos (by simp)]

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem lines_hold (h : OwnLines C) (l : List J) : HoldM C.toMarks (C.run (l.map C.cross).flatten) := by
  induction l with
  | nil => exact nil_holdM
  | cons j l ih => rw [List.map_cons, List.flatten_cons]; exact then_holdM (h.hold j) ih

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
theorem then_hold' {u v : List C.Step} (hu : Hold' C u) (hv : Hold' C v) : Hold' C (u ++ v) :=
  ⟨then_holdM hu.neither hv.neither, fun x y e => by rw [run_then, run_then]; exact hv.goes _ _ (hu.goes x y e)⟩

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
theorem nil_hold' : Hold' C [] := ⟨nil_holdM, fun _ _ e => e⟩

/-- each form's own crossing is a hold of the context -/
theorem own_crossing_is_a_hold (h : OwnLines C) (j : J) : Hold' C (C.cross j) := by
  refine ⟨h.hold j, fun x y e => funext fun p => ?_⟩
  obtain ⟨ρ, t, hρ, out, inn, _⟩ := crossing_in_places h j
  rw [every_line_in_places h, hρ]
  by_cases c : C.of p = j
  · obtain ⟨ρ', t', hρ', _, _, _⟩ := crossing_in_places h (C.of p)
    have a : ∀ x, C.reads (C.run (C.cross (C.of p)) x) = turn ρ t (C.reads x) := fun x => by rw [c, hρ]
    rw [a, hρ]
    show xor (C.reads y (ρ p)) (t p) = xor (turn ρ t (C.reads x) (ρ p)) (t p)
    rw [e, every_line_in_places h, inn p c, hρ]
  · have o := out p c
    show xor (C.reads y (ρ p)) (t p) = _
    rw [o.1, o.2, Bool.xor_false, e, every_line_in_places h]
    obtain ⟨ρ', t', hρ', _, inn', _⟩ := crossing_in_places h (C.of p)
    rw [hρ', hρ']; simp only [turn]
    rw [h.apart j x (ρ' p) (by rw [inn' p rfl]; exact c)]

theorem every_line_is_a_hold (h : OwnLines C) : Hold' C (every_line C) := by
  have : ∀ l : List J, Hold' C (l.map C.cross).flatten := fun l => by
    induction l with
    | nil => exact nil_hold'
    | cons j l ih => rw [List.map_cons, List.flatten_cons]; exact then_hold' (own_crossing_is_a_hold h j) ih
  exact this _

/-- **2. Any reading can be reached from any state, by crossings alone.** -/
theorem crossings_reach_every_reading (h : OwnLines C) (x : C.X) (o : S → Bool) : ∃ u, Hold' C u ∧ C.reads (C.run u x) = o := by
  have go : ∀ l : List J, ∃ u, Hold' C u ∧ ∀ p, C.of p ∈ l → C.reads (C.run u x) p = o p := fun l => by
    induction l with
    | nil => exact ⟨[], nil_hold', fun p hp => by simp at hp⟩
    | cons j l ih =>
      obtain ⟨u, hu, hl⟩ := ih
      obtain ⟨i, hi⟩ := h.through j (C.run u x) o
      have rep : ∀ i : ℕ, ∃ v, Hold' C v ∧ (∀ y, C.run v y = (C.run (C.cross j))^[i] y) ∧ ∀ y p, C.of p ≠ j → C.reads (C.run v y) p = C.reads y p := fun i => by
        induction i with
        | zero => exact ⟨[], nil_hold', fun _ => rfl, fun _ _ _ => rfl⟩
        | succ i ih =>
          obtain ⟨v, hv, e, a⟩ := ih
          exact ⟨C.cross j ++ v, then_hold' (own_crossing_is_a_hold h j) hv, fun y => by rw [run_then, e, Function.iterate_succ_apply],
            fun y p hp => by rw [run_then, a _ p hp, h.apart j y p hp]⟩
      obtain ⟨v, hv, e, a⟩ := rep i
      refine ⟨u ++ v, then_hold' hu hv, fun p hp => ?_⟩
      rw [run_then]
      by_cases c : C.of p = j
      · rw [e]; exact hi p c
      · rw [a _ p c]; exact hl p ((List.mem_cons.1 hp).resolve_left c)
  obtain ⟨u, hu, hl⟩ := go Finset.univ.toList
  exact ⟨u, hu, funext fun p => hl p (by simp)⟩

omit [DecidableEq J] in
/-- every hold has a way back on the readings that is itself a hold -/
theorem way_back {v : List C.Step} (hv : Hold' C v) : ∃ v', Hold' C v' ∧ ∀ x, C.reads (C.run v' (C.run v x)) = C.reads x := by
  obtain ⟨ρ, t, hρ⟩ := every_hold_rearranges_the_list C.toMarks hv.neither
  have inj : Function.Injective (turn ρ t) := fun a b e => funext fun p => by
    have := congrFun e (ρ.symm p); simp only [turn, ρ.apply_symm_apply] at this; simpa using this
  let P : Equiv.Perm (S → Bool) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite P)
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have many : ∀ k : ℕ, ∃ u, Hold' C u ∧ ∀ x, C.reads (C.run u x) = (P ^ k) (C.reads x) := fun k => by
    induction k with
    | zero => exact ⟨[], nil_hold', fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨u, hu, e⟩ := ih
      exact ⟨v ++ u, then_hold' hv hu, fun x => by rw [run_then, e, hρ, pow_succ]; rfl⟩
  obtain ⟨u, hu, e'⟩ := many m
  refine ⟨u, hu, fun x => ?_⟩
  rw [e', hρ]; show (P ^ m * P) (C.reads x) = _
  rw [← pow_succ, e]; rfl

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
theorem brings_self (p : S) : Brings C p p := ⟨[], nil_hold', false, fun _ => (Bool.xor_false _).symm⟩

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
theorem brings_on {p q r : S} : Brings C p q → Brings C q r → Brings C p r := fun ⟨u, hu, s, e⟩ ⟨v, hv, s', e'⟩ =>
  ⟨u ++ v, then_hold' hu hv, xor s s', fun x => by rw [run_then, e', e, Bool.xor_assoc]⟩

omit [Fintype S] [Fintype J] in
theorem only_one_place {p q : S} {s s' : Bool} (h : ∀ o : S → Bool, xor (o p) s = xor (o q) s') : p = q := by
  by_contra ne
  have a := h fun _ => false
  have b := h fun r => decide (r = p)
  simp only [decide_true, Bool.false_xor, decide_eq_false (Ne.symm ne)] at a b
  rw [← a] at b; cases s <;> simp at b

omit [DecidableEq J] in
theorem brings_back {p q : S} : Brings C p q → Brings C q p := fun ⟨v, hv, s, e⟩ => by
  obtain ⟨u, hu, back⟩ := way_back hv
  obtain ⟨ρ, t, hρ⟩ := every_hold_rearranges_the_list C.toMarks hu.neither
  obtain ⟨ρ', t', hρ'⟩ := every_hold_rearranges_the_list C.toMarks hv.neither
  have : ρ p = q := by
    refine only_one_place (s := t p) (s' := s) fun o => ?_
    obtain ⟨x, hx⟩ := C.every fun r => xor (o (ρ'.symm r)) (t' (ρ'.symm r))
    have a : C.reads (C.run v x) = o := by rw [hρ', hx]; funext r; simp [turn]
    have b := congrFun (back x) p
    rw [hρ] at b
    have c := e x
    rw [a] at b c
    change xor (o (ρ p)) (t p) = _ at b
    rw [b, c, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact ⟨u, hu, t p, fun x => by rw [hρ, ← this]; rfl⟩

omit [DecidableEq J] in
/-- a hold of the context rearranges the marks of a piece among themselves -/
theorem a_hold_keeps_to_the_piece (p : S) {v : List C.Step} (hv : Hold' C v) :
    ∃ (ρ : Equiv.Perm (Piece C p)) (t : Piece C p → Bool), ∀ x : C.X, (readOn C p).reads (C.run v x) = turn ρ t ((readOn C p).reads x) := by
  obtain ⟨ρ, t, hρ⟩ := every_hold_rearranges_the_list C.toMarks hv.neither
  have stay : ∀ q, Brings C p q → Brings C p (ρ q) := fun q hq => brings_on hq (brings_back ⟨v, hv, t q, fun x => by rw [hρ]; rfl⟩)
  let f : Piece C p → Piece C p := fun q => ⟨ρ q.1, stay q.1 q.2⟩
  have inj : Function.Injective f := fun a b e => Subtype.ext (ρ.injective (congrArg Subtype.val e))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), fun q => t q.1, fun x => funext fun q => by
    show C.reads (C.run v x) q.1 = _; rw [hρ]; rfl⟩

theorem every_line_twice (h : OwnLines C) (p : S) (x : C.X) :
    C.reads (C.run (every_line C) (C.run (every_line C) x)) p = C.reads (C.run (C.cross (C.of p)) (C.run (C.cross (C.of p)) x)) p := by
  obtain ⟨ρ, t, hρ, _, inn, _⟩ := crossing_in_places h (C.of p)
  rw [every_line_in_places h, hρ, hρ]; simp only [turn]
  rw [every_line_in_places h, inn p rfl]

/-- a piece with one mark of a ring is of rings throughout -/
theorem of_rings_throughout (h : OwnLines C) {p : S} (hp : OfARing C p) {q : S} (hq : Brings C p q) (x : C.X) :
    C.reads (C.run (every_line C) (C.run (every_line C) x)) q = !(C.reads x q) := by
  obtain ⟨v, hv, s, e⟩ := hq
  obtain ⟨ρ', t', hρ'⟩ := every_hold_rearranges_the_list C.toMarks hv.neither
  obtain ⟨π, k, hπ⟩ := every_hold_rearranges_the_list C.toMarks (every_line_is_a_hold h).neither
  obtain ⟨z, hz⟩ := C.every fun r => xor (C.reads x (ρ'.symm r)) (t' (ρ'.symm r))
  have a : C.reads (C.run v z) = C.reads x := by rw [hρ', hz]; funext r; simp [turn]
  have g := hv.goes _ (C.run (every_line C) (C.run (every_line C) z)) rfl
  have g' := hv.goes _ (C.run (every_line C) z) rfl
  have b : C.reads (C.run (every_line C) (C.run (every_line C) x)) = C.reads (C.run v (C.run (every_line C) (C.run (every_line C) z))) := by
    rw [g, hπ, hπ, ← a, hπ (C.run v (C.run (every_line C) z)), g', hπ (C.run v z)]
  rw [b, e, every_line_twice h, hp z, ← a, e]
  cases C.reads z p <;> cases s <;> rfl

theorem numbers_tell {a b c d : Bool} (h : ph a b = ph c d) : a = c ∧ b = d := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num

/-- **3. On every piece of rings the ends hold.** Take a context built of forms, each with a line of its own, and whatever other steps it may have. Take any mark of a ring in it, and
all the marks that some hold brings its reading to. They fall in rings on which every line crossed at once is the ring's knock, and every clause of `TheEnds` holds there, with the
context's own holds and no others. It is not supposed that the context is one piece, nor that any reading can be reached, nor that there are any steps besides the crossings. -/
theorem on_every_piece_of_rings (h : OwnLines C) (p : S) (hp : OfARing C p) :
    ∃ (n : ℕ) (e : Piece C p ≃ Fin n × Bool), 0 < n ∧ (∀ x : C.X, (readOn C p).reads (C.run (every_line C) x) ∘ e.symm = cknock ((readOn C p).reads x ∘ e.symm)) ∧
      (∀ v, Hold' C v → IsHold (paired (readOn C p) e) ((paired (readOn C p) e).run v)) ∧
      ∀ (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o), TheEnds (holdsIn (paired (readOn C p) e)) eps heps T hT := by
  have hK := every_line_is_a_hold h
  obtain ⟨π, s, hπ⟩ := a_hold_keeps_to_the_piece p hK
  have twice : TwiceIsOver π s := fun o q => by
    obtain ⟨x, rfl⟩ := (readOn C p).every o
    have a := of_rings_throughout h hp q.2 x
    have b := congrFun (hπ (C.run (every_line C) x)) q
    rw [hπ x] at b; rw [← b]; exact a
  obtain ⟨n, e, he'⟩ := a_knock_whose_double_turns_all_over_makes_rings π s twice
  have he : ∀ x : C.X, (readOn C p).reads (C.run (every_line C) x) ∘ e.symm = cknock ((readOn C p).reads x ∘ e.symm) := fun x => by
    have := he' ((readOn C p).reads x ∘ e.symm)
    have c : ((readOn C p).reads x ∘ e.symm) ∘ e = (readOn C p).reads x := by funext i; simp
    rw [c] at this
    rw [hπ, this]; funext i; simp
  have hn : 0 < n := Nat.pos_of_ne_zero fun z => by subst z; exact (e ⟨p, brings_self p⟩).1.elim0
  let F := paired (readOn C p) e
  have rd : ∀ (x : C.X) i, F.reads x i = C.reads x (e.symm i).1 := fun _ _ => rfl
  have holds : ∀ v, Hold' C v → IsHold F (F.run v) := fun v hv => by
    obtain ⟨ρ, t, hρ⟩ := a_hold_keeps_to_the_piece p hv
    refine ⟨fun P P' => (paired_alike e P P').trans ((what_turns_is_a_hold (readOn C p) (f := C.run v) ρ t hρ P P').trans (paired_alike e _ _).symm), fun x y r => ?_⟩
    have r' : (readOn C p).reads y = (readOn C p).reads (C.run (every_line C) x) := by
      have : (readOn C p).reads y ∘ e.symm = (readOn C p).reads (C.run (every_line C) x) ∘ e.symm := r.trans (he x).symm
      funext i
      have := congrFun this (e i)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this; exact this
    have a : (readOn C p).reads (C.run v y) = (readOn C p).reads (C.run (every_line C) (C.run v x)) := by
      rw [hρ y, r', ← hρ]; funext q; exact congrFun (hv.goes x _ rfl) q.1
    show (readOn C p).reads (C.run v y) ∘ e.symm = cknock ((readOn C p).reads (C.run v x) ∘ e.symm)
    rw [a, he]
  -- each ring by itself
  have own : ∀ r : Fin n, [RMove.knock r] ∈ holdsIn F := fun r => by
    set q := (e.symm (r, true)).1 with hq
    set q' := (e.symm (r, false)).1 with hq'
    have k : ∀ x, C.reads (C.run (C.cross (C.of q)) x) q = xor (C.reads x q') false := fun x => by
      rw [← every_line_in_places h]; exact (congrFun (he x) (r, true)).trans (by simp [cknock, hq', readOn])
    have form : C.of q' = C.of q ∧ ∀ m, C.of m = C.of q → m = q ∨ m = q' := by
      rcases a_form_is_a_bare_mark_or_a_ring h q with ⟨_, b⟩ | ⟨q2, _, o2, all, ⟨s2, t2⟩, _⟩
      · exfalso
        have : q = q' := only_one_place (s := true) (s' := false) fun o => by
          obtain ⟨x, rfl⟩ := C.every o; rw [Bool.xor_true, ← b, k]
        have := e.symm.injective (Subtype.ext this : e.symm (r, true) = e.symm (r, false))
        simp at this
      · have : q2 = q' := only_one_place (s := s2) (s' := false) fun o => by
          obtain ⟨x, rfl⟩ := C.every o; rw [← t2, k]
        subst this; exact ⟨o2, all⟩
    have here : ∀ (x : C.X) b, C.reads (C.run (C.cross (C.of q)) x) (e.symm (r, b)).1 = cknock (F.reads x) (r, b) := fun x b => by
      refine Eq.trans ?_ (congrFun (he x) (r, b))
      show _ = C.reads (C.run (every_line C) x) (e.symm (r, b)).1
      rw [every_line_in_places h]
      cases b
      · rw [show C.of (e.symm (r, false)).1 = C.of q from form.1]
      · rfl
    have there : ∀ (x : C.X) r', r' ≠ r → ∀ b, C.reads (C.run (C.cross (C.of q)) x) (e.symm (r', b)).1 = C.reads x (e.symm (r', b)).1 := fun x r' ne b => by
      refine h.apart _ x _ fun c => ?_
      rcases form.2 _ c with m | m
      · exact ne (congrArg Prod.fst (e.symm.injective (Subtype.ext m : e.symm (r', b) = e.symm (r, true))))
      · exact ne (congrArg Prod.fst (e.symm.injective (Subtype.ext m : e.symm (r', b) = e.symm (r, false))))
    refine ⟨C.cross (C.of q), holds _ (own_crossing_is_a_hold h _), fun x => ?_⟩
    apply phases_tell_all
    rw [a_run_does_what_its_matrix_does]
    have kn : phases (cknock (F.reads x)) = Complex.I • phases (F.reads x) := by
      rw [the_knock_on_numbers, a_run_does_what_its_matrix_does, APFSib.FewerMoves.round_num, pow_one, smul_mulVec, one_mulVec]
    funext r'
    rw [show ract [RMove.knock r] = APFOccupant.RingWords.D r from Matrix.mul_one _, APFOccupant.RingWords.D, mulVec_diagonal]
    by_cases c : r' = r
    · subst c
      have a : phases (F.reads (C.run (C.cross (C.of q)) x)) r' = phases (cknock (F.reads x)) r' := congrArg₂ ph (here x false) (here x true)
      exact a.trans (by rw [kn]; simp)
    · have a : phases (F.reads (C.run (C.cross (C.of q)) x)) r' = phases (F.reads x) r' := congrArg₂ ph (there x r' c false) (there x r' c true)
      exact a.trans (by simp [c])
  have one : OnePiece (holdsIn F) := fun M hM => by
    have off : ∀ r r', r ≠ r' → M r r' = 0 := fun r r' ne => by
      have a := congrFun (congrFun (hM _ (own r)) r) r'
      rw [show ract [RMove.knock r] = APFOccupant.RingWords.D r from Matrix.mul_one _, APFOccupant.RingWords.D, diagonal_mul, mul_diagonal] at a
      simp only [Function.update_self, Function.update_of_ne (Ne.symm ne), Pi.one_apply, mul_one] at a
      have : (Complex.I - 1) * M r r' = 0 := by linear_combination a
      exact (mul_eq_zero.1 this).resolve_left fun z => by simp [Complex.ext_iff] at z
    have same : ∀ r r', M r r = M r' r' := fun r r' => by
      obtain ⟨v, hv, s', hs⟩ := brings_on (brings_back (e.symm (r', true)).2) (e.symm (r, true)).2
      obtain ⟨w, hw, hwv⟩ := every_hold_is_among_them F v (holds v hv)
      obtain ⟨σ, m, hσ⟩ := APFSib.FewerMoves.run_form w
      have num : ∀ x : C.X, phases (F.reads (C.run v x)) r = Complex.I ^ m r * phases (F.reads x) (σ r) := fun x => by
        have := congrArg (fun o => phases o r) (hwv x)
        simp only [a_run_does_what_its_matrix_does, hσ, ← mulVec_mulVec, mulVec_diagonal] at this
        refine this.trans ?_
        congr 1; simp [P, mulVec, dotProduct]
      have goesTo : σ r = r' := by
        by_contra ne
        obtain ⟨x, hx⟩ := F.every fun _ => true
        obtain ⟨y, hy⟩ := F.every fun i => decide (i ≠ (r', true))
        have a := num x; have b := num y
        rw [hx] at a; rw [hy] at b
        have : phases (fun i : Fin n × Bool => decide (i ≠ (r', true))) (σ r) = phases (fun _ => true) (σ r) := by simp [phases, ne]
        rw [this, ← a] at b
        have c := (numbers_tell b).2
        have c : C.reads (C.run v y) (e.symm (r, true)).1 = C.reads (C.run v x) (e.symm (r, true)).1 := c
        have sx := hs x; have sy := hs y
        rw [sx, sy] at c
        rw [show C.reads y (e.symm (r', true)).1 = false from (congrFun hy (r', true)).trans (by simp), show C.reads x (e.symm (r', true)).1 = true from congrFun hx (r', true)] at c
        cases s' <;> simp at c
      have en : ∀ a b, ract w a b = if b = σ a then Complex.I ^ m a else 0 := fun a b => by rw [hσ, diagonal_mul, P, Matrix.of_apply]; split_ifs <;> simp
      have a := congrFun (congrFun (hM w hw) r) r'
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single r' (fun b _ nb => by rw [off b r' nb, mul_zero]) (by simp),
        Finset.sum_eq_single r (fun b _ nb => by rw [off r b (Ne.symm nb), zero_mul]) (by simp), en, if_pos goesTo.symm, mul_comm] at a
      exact (mul_right_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) a).symm
    refine ⟨M ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
    ext a b
    by_cases ab : a = b
    · subst ab; rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]; exact same _ _
    · rw [Matrix.smul_apply, one_apply_ne ab, smul_zero, off a b ab]
  refine ⟨n, e, hn, he, holds, fun eps heps T hT => (the_ends_hold_exactly_when_it_is_one_piece F hn ⟨APFSib.FewerMoves.round n 1, ⟨every_line C, holds _ hK, fun x => (he x).trans (the_knock_on_numbers _)⟩,
    by rw [APFSib.FewerMoves.round_num, pow_one]⟩ eps heps T hT).2 ⟨one, fun o => ?_⟩⟩
  obtain ⟨x, hx⟩ := F.every fun _ => true
  obtain ⟨y, hy⟩ := F.every o
  obtain ⟨u, hu, a⟩ := crossings_reach_every_reading h x (C.reads y)
  obtain ⟨w, hw, hwu⟩ := every_hold_is_among_them F u (holds u hu)
  refine ⟨w, hw, ?_⟩
  rw [← hx, ← hwu, ← hy]
  funext i; exact congrFun a (e.symm i).1

/-- **4. A hold that leaves one ring alone goes with the common knock,** once nothing can tell a common knock. Suppose that of two states that differ by a common knock, the hold makes
two that differ by common knocks, however many. Then it goes with the knock. So the mirror is out, and no word is needed for it. -/
theorem what_leaves_a_ring_alone_goes_with_the_knock (h : OwnLines C) {v : List C.Step} (hv : HoldM C.toMarks (C.run v)) (p : S) (hp : OfARing C p)
    (alone : ∀ r, C.of r = C.of p → ∀ x, C.reads (C.run v x) r = C.reads x r)
    (untold : ∀ x y, C.reads y = C.reads (C.run (every_line C) x) → ∃ i : ℕ, C.reads (C.run v y) = C.reads ((C.run (every_line C))^[i] (C.run v x))) : Hold' C v := by
  refine ⟨hv, fun x y e => ?_⟩
  obtain ⟨i, hi⟩ := untold x y e
  obtain ⟨π, s, hπ⟩ := every_hold_rearranges_the_list C.toMarks (every_line_is_a_hold h).neither
  have iter : ∀ (i : ℕ) w, C.reads ((C.run (every_line C))^[i] w) = (turn π s)^[i] (C.reads w) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun w => by rw [Function.iterate_succ_apply, ih, hπ, Function.iterate_succ_apply]
  -- four common knocks are none
  have two : ∀ q, (∀ o, turn π s (turn π s o) q = o q) ∨ ∀ o, turn π s (turn π s o) q = !(o q) := fun q => by
    rcases a_form_is_a_bare_mark_or_a_ring h q with ⟨_, b⟩ | ⟨_, _, _, _, _, b⟩
    · left; intro o; obtain ⟨w, rfl⟩ := C.every o
      rw [← hπ, ← hπ, every_line_twice h, b, b, Bool.not_not]
    · right; intro o; obtain ⟨w, rfl⟩ := C.every o
      rw [← hπ, ← hπ, every_line_twice h, b]
  have four : ∀ o, (turn π s)^[4] o = o := fun o => funext fun q => by
    show turn π s (turn π s (turn π s (turn π s o))) q = o q
    rcases two q with b | b <;> rw [b, b]; exact Bool.not_not _
  have fours : ∀ (k : ℕ) o, (turn π s)^[4 * k] o = o := fun k o => by rw [Function.iterate_mul]; exact Function.iterate_fixed (four o) k
  have hi' : C.reads (C.run v y) = (turn π s)^[i % 4] (C.reads (C.run v x)) := by
    rw [hi, iter]; conv_lhs => rw [← Nat.mod_add_div i 4, Function.iterate_add_apply, fours]
  rcases a_form_is_a_bare_mark_or_a_ring h p with ⟨_, b⟩ | ⟨q, _, oq, _, ⟨c, hc⟩, _⟩
  · -- a bare mark is no mark of a ring
    exfalso; have := hp x; rw [b, b] at this; revert this; cases C.reads x p <;> decide
  · have kp : ∀ o, turn π s o p = xor (o q) c := fun o => by obtain ⟨w, rfl⟩ := C.every o; rw [← hπ, every_line_in_places h, hc]
    have kk : ∀ o, turn π s (turn π s o) p = !(o p) := fun o => by obtain ⟨w, rfl⟩ := C.every o; rw [← hπ, ← hπ, every_line_twice h, hp]
    have kq : ∀ o, turn π s o q = xor (!(o p)) c := fun o => by have a := kp (turn π s o); rw [kk] at a; rw [a, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have ap := congrFun hi' p; have aq := congrFun hi' q
    rw [alone p rfl, e, hπ, kp] at ap
    rw [alone q oq, e, hπ, kq] at aq
    have small : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have xp := alone p rfl x; have xq := alone q oq x
    have is1 : i % 4 = 1 := by
      generalize i % 4 = m at ap aq small
      interval_cases m
      · change _ = C.reads (C.run v x) p at ap; change _ = C.reads (C.run v x) q at aq
        rw [xp] at ap; rw [xq] at aq
        exfalso; revert ap aq; cases C.reads x p <;> cases C.reads x q <;> cases c <;> decide
      · rfl
      · change _ = turn π s (turn π s (C.reads (C.run v x))) p at ap; change _ = turn π s (turn π s (C.reads (C.run v x))) q at aq
        rw [kk, xp] at ap; rw [kq, kp, xq] at aq
        exfalso; revert ap aq; cases C.reads x p <;> cases C.reads x q <;> cases c <;> decide
      · change _ = turn π s (turn π s (turn π s (C.reads (C.run v x)))) p at ap
        rw [kk, kp, xq] at ap
        exfalso; revert ap; cases C.reads x q <;> cases c <;> decide
    rw [hi', is1, hπ]; rfl

omit [DecidableEq J] in
/-- **5. Where a state is told by its marks, no hold keeps a record.** Whatever is said of a state, if no hold undoes it and it is so after the hold, it was so before. -/
theorem where_the_marks_tell_the_state_no_hold_keeps_a_record (told : Function.Injective C.reads) {v : List C.Step} (hv : Hold' C v) (q : C.X → Prop)
    (stays : ∀ u, Hold' C u → ∀ x, q x → q (C.run u x)) (x : C.X) (after : q (C.run v x)) : q x := by
  obtain ⟨u, hu, back⟩ := way_back hv
  exact told (back x) ▸ stays u hu _ after

open APFSib.TheMoverDrawn in
/-- **Modulators side by side, each with its own line, with any movers beside them or none,** are a context built of forms. -/
theorem modulators_side_by_side {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) : ∃ C : Forms (Fin N × Bool) (Fin N), C.toMarks = asMarks (drawn τ) ∧ OwnLines C ∧ ∀ p, OfARing C p := by
  choose u hu using fun r : Fin N => knocks_run τ fun r' => if r' = r then 1 else 0
  let C : Forms (Fin N × Bool) (Fin N) := { asMarks (drawn τ) with of := Prod.fst, cross := u }
  have act : ∀ (r : Fin N) (x : C.X) r' b, C.reads (C.run (C.cross r) x) (r', b) = if r' = r then (if b then C.reads x (r', false) else !(C.reads x (r', true))) else C.reads x (r', b) := fun r x r' b => by
    have a : C.reads (C.run (C.cross r) x) = TheMoverDrawn.reads (TheMoverDrawn.run τ (u r) x.1) := drawn_reads τ (u r) x
    have y : C.reads x = asOuts (outOf x.1) := reads_out x.1
    rw [a, reads_run τ (u r) x.2, hu, y]
    by_cases c : r' = r <;> cases b <;> simp [asOuts, c, on]
  refine ⟨C, rfl, ⟨fun r => as_marks_hold (drawn τ) (every_run_there_is_a_hold τ (u r)), fun r x p hp => ?_, fun r x o => ?_⟩, fun p x => ?_⟩
  · obtain ⟨r', b⟩ := p; exact (act r x r' b).trans (if_neg hp)
  · have f : ∀ y : C.X, C.reads (C.run (C.cross r) y) (r, false) = !(C.reads y (r, true)) := fun y => (act r y r false).trans (by simp)
    have t : ∀ y : C.X, C.reads (C.run (C.cross r) y) (r, true) = C.reads y (r, false) := fun y => (act r y r true).trans (by simp)
    have both_ : ∀ i : ℕ, C.reads ((C.run (C.cross r))^[i] x) (r, false) = o (r, false) → C.reads ((C.run (C.cross r))^[i] x) (r, true) = o (r, true) →
        ∃ i : ℕ, ∀ p, C.of p = r → C.reads ((C.run (C.cross r))^[i] x) p = o p := fun i a b => ⟨i, fun p hp => by
      obtain ⟨r', c⟩ := p; have hp : r' = r := hp; subst hp; cases c; exacts [a, b]⟩
    by_cases h0 : C.reads x (r, false) = o (r, false) ∧ C.reads x (r, true) = o (r, true)
    · exact both_ 0 h0.1 h0.2
    by_cases h1 : (!(C.reads x (r, true))) = o (r, false) ∧ C.reads x (r, false) = o (r, true)
    · exact both_ 1 ((f x).trans h1.1) ((t x).trans h1.2)
    by_cases h2 : (!(C.reads x (r, false))) = o (r, false) ∧ (!(C.reads x (r, true))) = o (r, true)
    · exact both_ 2 ((f _).trans ((congrArg _ (t x)).trans h2.1)) ((t _).trans ((f x).trans h2.2))
    · refine both_ 3 ((f _).trans ((congrArg _ ((t _).trans (f x))).trans ?_)) ((t _).trans ((f _).trans ((congrArg _ (t x)).trans ?_))) <;>
        (revert h0 h1 h2; cases C.reads x (r, false) <;> cases C.reads x (r, true) <;> cases o (r, false) <;> cases o (r, true) <;> decide)
  · obtain ⟨r, b⟩ := p
    have f : ∀ y : C.X, C.reads (C.run (C.cross r) y) (r, false) = !(C.reads y (r, true)) := fun y => (act r y r false).trans (by simp)
    have t : ∀ y : C.X, C.reads (C.run (C.cross r) y) (r, true) = C.reads y (r, false) := fun y => (act r y r true).trans (by simp)
    cases b
    · exact (f _).trans (congrArg _ (t x))
    · exact (t _).trans (f x)

end APFSib.FromForms
