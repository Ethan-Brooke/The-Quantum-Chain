/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_dictionary_from_B01_a_field_and_its_gaussian_multiples_are_one_B01_object_on_the_grid_and_for_two_ways_so_the_calibrated_field_of_held_rings_is_the_field
title: The dictionary from B01: a field and its Gaussian multiples are one B01 object, on the grid and for two
 ways, so the calibrated field of held rings is the field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 21:56 Pacific: "lets clean this up - The route still rests on recovering the
 joint field through the dictionary - that strikes me as lazy...".
status: PROVED (standard axioms).
statement: in words. A Gaussian multiple of a state keeps its records and multiplies the number at every place
 (for two ways, both parts of the joint at every pair of places) by one nonzero Gaussian integer a + b i.
 The grid world, one way (Paper 6's marks on the grid):
 1. A record of the rule on the whole field, and a field held at one place, commute with the multiple.
 2. So every fragment runs on the multiple exactly where it runs on the state, and leaves the multiple of what it
    leaves; so does every word.
 3. So a state and its multiple have one continuation profile at every capacity and on every axis: by B01 they
    are one object.
 4. The calibration by 1 + i is such a multiple. So the B01 object of every state of the grid world is the object
    of a state whose every place holds the number of a family of held rings.
 The two-ways grid world:
 5. Exchanging the two ways, a record of the rule for either way, and a making by either way commute with the
    multiple; a side can be gained by either way on the multiple exactly where it can on the state.
 6. So every fragment and every word runs alike on the multiple and leaves the multiple of what it leaves.
 7. So a state and its multiple are one B01 object, at every capacity and in every context.
 8. So the B01 object of every state of the two-ways grid world is the object of a state whose joint, at every
    pair of places and in each of its two parts, has each heading's parts of one parity: the number of a family
    of held rings.
note: What it shows. Packet 19's dictionary (record 197, item 3: a raw unit of the grid's field is one held ring)
 was taken as a reading. Here it is a theorem from B01, which is counted: the raw field and its presentation by
 families of held rings are one object, because no word of the world runs differently on them and none leaves a
 different record. The same holds for the joint field of two ways, which is what row 1673's recovery reads. So
 that recovery needs no reading beyond B01. What is left of the dictionary is the factor (one ring per raw unit,
 the fewest: record 198's least); every nonzero factor gives the same object, so recovery does not use it. This
 is row 1661's result for the mark world, carried to the grid and to two ways. What it does not show: that the
 counted family ends may be read place by place and heading by heading (MSG builder 456, question 2); coverage of
 every eligible pair (MSG builder 454); anything about the factor's cost in capacity. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged. Nothing here says a trace, a weight or a share is a probability.
-/
import Theorems.Thm_APFSib_the_K5_reading_checked_a_ways_records_forget_every_nonzero_gaussian_multiple_so_numbers_with_one_rank_one_matrix_are_one_B01_object
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid

set_option autoImplicit false

namespace APFSib.DictionaryFromB01

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFSib.KFiveReading

/-! ## The grid world, one way -/

/-- A nonzero Gaussian multiple of the nought number is nought, and of nothing else. -/
theorem a_multiple_is_nought_exactly_when_the_number_is (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (q : Num4) :
    gmul a b q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  have h1 := a_part_times_a_nonzero_gaussian_integer_is_nought_exactly_when_it_is a b hab q.r q.x
  have h2 := a_part_times_a_nonzero_gaussian_integer_is_nought_exactly_when_it_is a b hab q.y q.z
  constructor
  · intro h
    have e1 : q.r * a - q.x * b = 0 := congrArg Num4.r h
    have e2 : q.r * b + q.x * a = 0 := congrArg Num4.x h
    have e3 : q.y * a - q.z * b = 0 := congrArg Num4.y h
    have e4 : q.y * b + q.z * a = 0 := congrArg Num4.z h
    obtain ⟨hr, hx⟩ := h1.1 ⟨e1, e2⟩
    obtain ⟨hy, hz⟩ := h2.1 ⟨e3, e4⟩
    cases q
    simp_all
  · rintro rfl
    simp [gmul]

/-- **1a.** A record of the rule on the whole field commutes with the multiple. -/
theorem a_tick_of_the_field_commutes_with_a_multiple (a b : ℤ) (k : Fin 3) (ψ : V3 → Num4) :
    MarkGrid.tickField k (fun p => gmul a b (ψ p)) = fun p => gmul a b (MarkGrid.tickField k ψ p) := by
  funext p
  simp only [MarkGrid.tickField, the_relay_commutes_with_a_gaussian_multiple]
  simp [gmul]

/-- **1b.** A field held at one place commutes with the multiple. -/
theorem a_field_at_one_place_commutes_with_a_multiple (a b : ℤ) (c : V3) (q : Num4) :
    MarkGrid.onlyAt c (gmul a b q) = fun p => gmul a b (MarkGrid.onlyAt c q p) := by
  funext p
  simp only [MarkGrid.onlyAt]
  split_ifs <;> simp [gmul]

/-- **2a.** Every fragment of the grid world runs on the multiple exactly where it runs on the state, and leaves
the multiple of what it leaves. -/
theorem a_grid_fragment_runs_and_acts_alike_on_a_multiple (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) {g h : Fin 3}
    (f : MarkGrid.Fr g h) (x : MarkGrid.St) :
    (MarkGrid.runs f (x.1, fun p => gmul a b (x.2 p)) ↔ MarkGrid.runs f x) ∧
      MarkGrid.act f (x.1, fun p => gmul a b (x.2 p)) =
        ((MarkGrid.act f x).1, fun p => gmul a b ((MarkGrid.act f x).2 p)) := by
  cases f with
  | rd p k s => exact ⟨Iff.rfl, rfl⟩
  | mk p k s =>
    refine ⟨a_side_is_open_after_a_nonzero_multiple_exactly_when_before a b hab s (x.2 p), ?_⟩
    simp only [MarkGrid.act, MarkGrid.made, a_making_commutes_with_a_gaussian_multiple,
      a_field_at_one_place_commutes_with_a_multiple]
  | tick =>
    refine ⟨Iff.rfl, ?_⟩
    show (x.1, MarkGrid.tickField (g + 1) (fun p => gmul a b (x.2 p))) =
      (x.1, fun p => gmul a b (MarkGrid.tickField (g + 1) x.2 p))
    rw [a_tick_of_the_field_commutes_with_a_multiple]

/-- **2b.** So does every word. -/
theorem a_grid_word_runs_from_a_multiple_exactly_when_it_runs (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ {g h : Fin 3} (w : Word MarkGrid.Fr g h) (x : MarkGrid.St),
      (∃ z : MarkGrid.St, Executes MarkGrid.step w (x.1, fun p => gmul a b (x.2 p)) z) ↔
        ∃ z : MarkGrid.St, Executes MarkGrid.step w x z
  | _, _, Word.nil _, x => ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨(x.1, fun p => gmul a b (x.2 p)), rfl⟩⟩
  | _, _, Word.cons f w, x => by
    obtain ⟨hr, ha⟩ := a_grid_fragment_runs_and_acts_alike_on_a_multiple a b hab f x
    have ih := a_grid_word_runs_from_a_multiple_exactly_when_it_runs a b hab w (MarkGrid.act f x)
    constructor
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2, ha] at hz
      obtain ⟨z', hz'⟩ := ih.1 ⟨z, hz⟩
      exact ⟨z', MarkGrid.act f x, ⟨hr.1 hy1, rfl⟩, hz'⟩
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2] at hz
      obtain ⟨z', hz'⟩ := ih.2 ⟨z, hz⟩
      refine ⟨z', MarkGrid.act f (x.1, fun p => gmul a b (x.2 p)), ⟨hr.2 hy1, rfl⟩, ?_⟩
      rw [ha]
      exact hz'

/-- **3a.** A state of the grid world and its multiple have one continuation profile. -/
theorem a_grid_state_and_its_multiple_have_one_profile (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (C : NNReal)
    (g : Fin 3) (x : MarkGrid.St) :
    MarkGrid.InClass C g (x.1, fun p => gmul a b (x.2 p)) = MarkGrid.InClass C g x := by
  funext w
  apply propext
  show Cont MarkGrid.step MarkGrid.resource MarkGrid.calibration (MarkGrid.cap C) g
      (x.1, fun p => gmul a b (x.2 p)) w ↔
    Cont MarkGrid.step MarkGrid.resource MarkGrid.calibration (MarkGrid.cap C) g x w
  unfold Cont
  rw [a_grid_word_runs_from_a_multiple_exactly_when_it_runs a b hab w.2 x]

/-- **3b.** So they are one B01 object. -/
theorem a_grid_state_and_its_multiple_are_one_object (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (C : NNReal) (g : Fin 3)
    (x : MarkGrid.St) :
    APFB01.physicalClass (MarkGrid.InClass C g) (x.1, fun p => gmul a b (x.2 p)) =
      APFB01.physicalClass (MarkGrid.InClass C g) x :=
  Quot.sound (a_grid_state_and_its_multiple_have_one_profile a b hab C g x)

/-- The calibration by 1 + i is the multiple by 1 + i. -/
theorem the_calibration_is_the_multiple_by_one_plus_i (ψ : V3 → Num4) :
    APFSib.MobiusOccupant.Calibration.calib ψ = fun p => gmul 1 1 (ψ p) := by
  funext p
  simp only [APFSib.MobiusOccupant.Calibration.calib, APFSib.MobiusOccupant.Calibration.scaleNum_eq,
    APFSib.MobiusOccupant.Calibration.onePlusI, gmul]
  apply Num4.ext <;> simp <;> ring

/-- **4.** The dictionary, one way: every state of the grid world is one B01 object with a state whose every
place holds the number of a family of held rings. -/
theorem the_dictionary_on_the_grid_from_B01 (C : NNReal) (g : Fin 3) (x : MarkGrid.St) :
    ∃ y : MarkGrid.St, APFB01.physicalClass (MarkGrid.InClass C g) y =
        APFB01.physicalClass (MarkGrid.InClass C g) x ∧ y.1 = x.1 ∧
      ∀ p : V3, ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St),
        (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
          APFSib.MobiusOccupant.RingsAsFields.placeNum
            (APFOccupant.AnyRings.numN (APFSib.MobiusOccupant.Bridge.ringsTally fam)) = y.2 p := by
  refine ⟨(x.1, APFSib.MobiusOccupant.Calibration.calib x.2), ?_, rfl, fun p =>
    APFSib.MobiusOccupant.Calibration.every_place_of_a_calibrated_field_holds_a_family_of_held_rings x.2 p⟩
  rw [the_calibration_is_the_multiple_by_one_plus_i]
  exact a_grid_state_and_its_multiple_are_one_object 1 1 (Or.inl one_ne_zero) C g x

/-! ## The two-ways grid world -/

/-- **5a.** Exchanging the two ways commutes with the multiple. -/
theorem exchanging_the_ways_commutes_with_a_multiple (a b : ℤ) (J : TwoWays.Joint2) :
    TwoWaysGrid.swapJ (gmul a b J.1, gmul a b J.2) =
      (gmul a b (TwoWaysGrid.swapJ J).1, gmul a b (TwoWaysGrid.swapJ J).2) := by
  simp [TwoWaysGrid.swapJ, gmul]

/-- **5b.** A record of the rule for the second way commutes with the multiple. -/
theorem a_tick_of_the_second_way_commutes_with_a_multiple (a b : ℤ) (k : Fin 3) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.tickSecond k (fun p q => (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) =
      fun p q => (gmul a b (TwoWaysGrid.tickSecond k Ψ p q).1, gmul a b (TwoWaysGrid.tickSecond k Ψ p q).2) := by
  funext p q
  simp only [TwoWaysGrid.tickSecond]
  rw [a_tick_of_the_field_commutes_with_a_multiple a b k (fun q' => (Ψ p q').1),
    a_tick_of_the_field_commutes_with_a_multiple a b k (fun q' => (Ψ p q').2)]

/-- **5c.** A record of the rule for the first way commutes with the multiple. -/
theorem a_tick_of_the_first_way_commutes_with_a_multiple (a b : ℤ) (k : Fin 3) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.tickFirst k (fun p q => (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) =
      fun p q => (gmul a b (TwoWaysGrid.tickFirst k Ψ p q).1, gmul a b (TwoWaysGrid.tickFirst k Ψ p q).2) := by
  funext p q
  simp only [TwoWaysGrid.tickFirst, exchanging_the_ways_commutes_with_a_multiple]
  rw [a_tick_of_the_field_commutes_with_a_multiple a b k (fun p' => (TwoWaysGrid.swapJ (Ψ p' q)).1),
    a_tick_of_the_field_commutes_with_a_multiple a b k (fun p' => (TwoWaysGrid.swapJ (Ψ p' q)).2)]
  beta_reduce
  exact exchanging_the_ways_commutes_with_a_multiple a b
    (MarkGrid.tickField k (fun p' => (TwoWaysGrid.swapJ (Ψ p' q)).1) p,
      MarkGrid.tickField k (fun p' => (TwoWaysGrid.swapJ (Ψ p' q)).2) p)

/-- **5d.** A making by the first way commutes with the multiple. -/
theorem a_making_by_the_first_way_commutes_with_a_multiple (a b : ℤ) (p : V3) (s : Bool)
    (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madeFirstF p s (fun p q => (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) =
      fun p' q => (gmul a b (TwoWaysGrid.madeFirstF p s Ψ p' q).1,
        gmul a b (TwoWaysGrid.madeFirstF p s Ψ p' q).2) := by
  funext p' q
  simp only [TwoWaysGrid.madeFirstF]
  split_ifs
  · cases s <;> simp [TwoWays.gainFirst, gmul]
  · simp [TwoWaysGrid.zeroJ, gmul]

/-- **5e.** A making by the second way commutes with the multiple. -/
theorem a_making_by_the_second_way_commutes_with_a_multiple (a b : ℤ) (q : V3) (t : Bool)
    (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madeSecondF q t (fun p q => (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) =
      fun p q' => (gmul a b (TwoWaysGrid.madeSecondF q t Ψ p q').1,
        gmul a b (TwoWaysGrid.madeSecondF q t Ψ p q').2) := by
  funext p q'
  simp only [TwoWaysGrid.madeSecondF]
  split_ifs
  · simp only [TwoWays.gainSecond, a_making_commutes_with_a_gaussian_multiple]
  · simp [TwoWaysGrid.zeroJ, gmul]

/-- **5f.** A side can be gained by either way on the multiple exactly where it can on the state. -/
theorem a_side_is_open_for_either_way_on_a_multiple_exactly_when_on_the_state (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (w : Bool) (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.openAt w p s (fun p q => (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) ↔
      TwoWaysGrid.openAt w p s Ψ := by
  cases w
  · show (∃ p' : V3, TwoWays.secondOpen s (gmul a b (Ψ p' p).1, gmul a b (Ψ p' p).2)) ↔
      ∃ p' : V3, TwoWays.secondOpen s (Ψ p' p)
    simp only [TwoWays.secondOpen, a_side_is_open_after_a_nonzero_multiple_exactly_when_before a b hab]
  · show (∃ q : V3, TwoWays.firstOpen s (gmul a b (Ψ p q).1, gmul a b (Ψ p q).2)) ↔
      ∃ q : V3, TwoWays.firstOpen s (Ψ p q)
    cases s <;> simp only [TwoWays.firstOpen, ne_eq, a_multiple_is_nought_exactly_when_the_number_is a b hab]

/-- **6a.** Every fragment of the two-ways grid world runs alike on the multiple and leaves the multiple of what
it leaves. -/
theorem a_two_ways_fragment_runs_and_acts_alike_on_a_multiple (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    {g h : TwoWaysGrid.Ctx} (f : TwoWaysGrid.Fr g h) (x : TwoWaysGrid.St) :
    (TwoWaysGrid.runs f (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) ↔ TwoWaysGrid.runs f x) ∧
      TwoWaysGrid.act f (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) =
        ((TwoWaysGrid.act f x).1, fun p q =>
          (gmul a b ((TwoWaysGrid.act f x).2 p q).1, gmul a b ((TwoWaysGrid.act f x).2 p q).2)) := by
  cases f with
  | rd w p s => exact ⟨Iff.rfl, rfl⟩
  | mk w p s =>
    refine ⟨a_side_is_open_for_either_way_on_a_multiple_exactly_when_on_the_state a b hab w p s x.2, ?_⟩
    cases w
    · simp only [TwoWaysGrid.act, TwoWaysGrid.made, TwoWaysGrid.madeF,
        a_making_by_the_second_way_commutes_with_a_multiple]
    · simp only [TwoWaysGrid.act, TwoWaysGrid.made, TwoWaysGrid.madeF,
        a_making_by_the_first_way_commutes_with_a_multiple]
  | tick1 =>
    refine ⟨Iff.rfl, ?_⟩
    show (x.1, TwoWaysGrid.tickFirst (g.1 + 1) (fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2))) =
      (x.1, fun p q => (gmul a b (TwoWaysGrid.tickFirst (g.1 + 1) x.2 p q).1,
        gmul a b (TwoWaysGrid.tickFirst (g.1 + 1) x.2 p q).2))
    rw [a_tick_of_the_first_way_commutes_with_a_multiple]
  | tick2 =>
    refine ⟨Iff.rfl, ?_⟩
    show (x.1, TwoWaysGrid.tickSecond (g.2 + 1) (fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2))) =
      (x.1, fun p q => (gmul a b (TwoWaysGrid.tickSecond (g.2 + 1) x.2 p q).1,
        gmul a b (TwoWaysGrid.tickSecond (g.2 + 1) x.2 p q).2))
    rw [a_tick_of_the_second_way_commutes_with_a_multiple]

/-- **6b.** So does every word. -/
theorem a_two_ways_word_runs_from_a_multiple_exactly_when_it_runs (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ {g h : TwoWaysGrid.Ctx} (w : Word TwoWaysGrid.Fr g h) (x : TwoWaysGrid.St),
      (∃ z : TwoWaysGrid.St,
          Executes TwoWaysGrid.step w (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) z) ↔
        ∃ z : TwoWaysGrid.St, Executes TwoWaysGrid.step w x z
  | _, _, Word.nil _, x =>
    ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨(x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)), rfl⟩⟩
  | _, _, Word.cons f w, x => by
    obtain ⟨hr, ha⟩ := a_two_ways_fragment_runs_and_acts_alike_on_a_multiple a b hab f x
    have ih := a_two_ways_word_runs_from_a_multiple_exactly_when_it_runs a b hab w (TwoWaysGrid.act f x)
    constructor
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2, ha] at hz
      obtain ⟨z', hz'⟩ := ih.1 ⟨z, hz⟩
      exact ⟨z', TwoWaysGrid.act f x, ⟨hr.1 hy1, rfl⟩, hz'⟩
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2] at hz
      obtain ⟨z', hz'⟩ := ih.2 ⟨z, hz⟩
      refine ⟨z', TwoWaysGrid.act f (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)),
        ⟨hr.2 hy1, rfl⟩, ?_⟩
      rw [ha]
      exact hz'

/-- **7a.** A state of the two-ways grid world and its multiple have one continuation profile. -/
theorem a_two_ways_state_and_its_multiple_have_one_profile (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (C : NNReal)
    (g : TwoWaysGrid.Ctx) (x : TwoWaysGrid.St) :
    TwoWaysGrid.InClass C g (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) =
      TwoWaysGrid.InClass C g x := by
  funext w
  apply propext
  show Cont TwoWaysGrid.step TwoWaysGrid.resource TwoWaysGrid.calibration (TwoWaysGrid.cap C) g
      (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) w ↔
    Cont TwoWaysGrid.step TwoWaysGrid.resource TwoWaysGrid.calibration (TwoWaysGrid.cap C) g x w
  unfold Cont
  rw [a_two_ways_word_runs_from_a_multiple_exactly_when_it_runs a b hab w.2 x]

/-- **7b.** So they are one B01 object. -/
theorem a_two_ways_state_and_its_multiple_are_one_object (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (C : NNReal)
    (g : TwoWaysGrid.Ctx) (x : TwoWaysGrid.St) :
    APFB01.physicalClass (TwoWaysGrid.InClass C g)
        (x.1, fun p q => (gmul a b (x.2 p q).1, gmul a b (x.2 p q).2)) =
      APFB01.physicalClass (TwoWaysGrid.InClass C g) x :=
  Quot.sound (a_two_ways_state_and_its_multiple_have_one_profile a b hab C g x)

/-- **8.** The dictionary, two ways: every state of the two-ways grid world is one B01 object with a state whose
joint, at every pair of places and in each part, has each heading's parts of one parity. -/
theorem the_dictionary_for_two_ways_from_B01 (C : NNReal) (g : TwoWaysGrid.Ctx) (x : TwoWaysGrid.St) :
    ∃ y : TwoWaysGrid.St, APFB01.physicalClass (TwoWaysGrid.InClass C g) y =
        APFB01.physicalClass (TwoWaysGrid.InClass C g) x ∧ y.1 = x.1 ∧
      ∀ p q : V3, APFSib.MobiusOccupant.Bridge.PartsPaired (y.2 p q).1 ∧
        APFSib.MobiusOccupant.Bridge.PartsPaired (y.2 p q).2 := by
  refine ⟨(x.1, fun p q => (gmul 1 1 (x.2 p q).1, gmul 1 1 (x.2 p q).2)),
    a_two_ways_state_and_its_multiple_are_one_object 1 1 (Or.inl one_ne_zero) C g x, rfl, fun p q => ?_⟩
  have h : ∀ n : Num4, gmul 1 1 n = APFSib.MobiusOccupant.Calibration.scaleNum
      APFSib.MobiusOccupant.Calibration.onePlusI n := by
    intro n
    rw [APFSib.MobiusOccupant.Calibration.scaleNum_eq]
    simp only [APFSib.MobiusOccupant.Calibration.onePlusI, gmul]
    apply Num4.ext <;> simp <;> ring
  exact ⟨by dsimp only; rw [h]; exact APFSib.MobiusOccupant.Calibration.calib_paired _,
    by dsimp only; rw [h]; exact APFSib.MobiusOccupant.Calibration.calib_paired _⟩

end APFSib.DictionaryFromB01
