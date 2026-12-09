/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_a_hold_is_a_run_of_knocks_so_every_hold_rearranges_the_two_outputs_has_a_way_back_turns_both_over_in_two_and_keeps_a_table_exactly_where_it_treats_them_alike
title: A hold is a run of knocks. So every hold rearranges the two outputs, has a way back, turns both over in
 two, and keeps a table exactly where the table treats them alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 09:20 Pacific: "I rule that a hold is the
 occupant's own step of re-entry" (record 122), read as a run of knocks of the occupant's own modulator (Sib's
 second seat of 09:10, part 3b). The rulings it is set against: 14 November 11:33 (a hold's two readings), 15
 November 13:23 (a hold keeps the table), 16 November 15:09 (the two readings define a hold), 16:41 (its
 rearrangement is a permutation) and 19:24 (it has an admitted reverse), all HST; 20 November 17:50 (a turn
 that never comes back is not a hold); record 104 and call 12 (a); call 11. The knock on two outputs and the
 hold as typed before: the builder's file of 4 December (the K2 end).
status: PROVED. No definition is added beyond the definition file of record 122. Said of the knock on a place's
 two outputs, runs of it, and the hold as typed before against a table.
statement: in words. "A hold" is a run of knocks (record 122).
 0. The knock four times is no step; a run of knocks is fixed by its count less whole fours.
 1. A hold is one of four maps: nothing; the knock; both outputs turned over; the knock the other way round.
 2. Every hold rearranges the two outputs by a permutation, each on one side or the other.
 3. Every hold takes the four states one to one onto the four, so every pair of sides is still held by some
    state it leads to.
 4. Every hold has a way back that is a hold, and comes back in four.
 5. Two knocks turn both outputs over, and two more bring them back.
 6. Every hold is a hold as typed before, against a table, exactly when the table gives each output with itself
    one value and the two in either order one.
 7. Control. Turning one output over alone meets both readings of 16 November 15:09 against the overlap's table,
    and is no run of knocks.
note: What it shows. Under record 122 the rulings on what every hold does become theorems, said of the knock on
 a place's two outputs: 14 November 11:33, both readings (2, 3); 16 November 16:41 (2); the reverse of 16
 November 19:24 (4); the second clause of 20 November 17:50 (4); record 104 and call 12 (a), on the two outputs
 (5). 15 November 13:23 and call 11 hold exactly where the table treats the two outputs alike (6): that
 condition is left, and on file it rests on rulings of cost (Sib, 09:10). The definition of 16 November 15:09
 is replaced, not derived, and the new one is narrower (7): a hold is now one of the four turns of the two
 outputs, not one of the eight ways to permute them with turnings over. A mirror of one output is no longer a
 hold. Which way round the knock goes is still a naming: the knock and the knock the other way are both holds
 (1). NOT SHOWN. That a hold keeps no record: that is the scope of record 122, from the basement's last
 sentence with record 114, and it is not in the types here. That the turn of the grid's own headings, or the
 meeting of two ways, is a run of knocks. Anything of a tally or a way. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Definitions.Def_APFPaper5_K2_Hold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFPaper5.K2.AHoldIsARunOfKnocks

open APFPaper5.K2 APFPaper5.K2.RunOfKnocks

/-- **0a. The knock four times is no step.** -/
theorem the_knock_four_times_is_no_step : knock^[4] = id := by
  funext x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl

/-- **0b. A run of knocks is fixed by its count less whole fours.** -/
theorem a_run_of_knocks_is_fixed_by_its_count_less_whole_fours (n : ℕ) : knock^[n] = knock^[n % 4] := by
  conv_lhs => rw [← Nat.mod_add_div n 4, Function.iterate_add, Function.iterate_mul, the_knock_four_times_is_no_step,
    Function.iterate_id, Function.comp_id]

/-- **1. A hold is one of four maps.** -/
theorem a_hold_is_one_of_four_maps (h : Bool × Bool → Bool × Bool) :
    IsRunOfKnocks h ↔
      h = id ∨ h = (fun x => (!x.2, x.1)) ∨ h = (fun x => (!x.1, !x.2)) ∨ h = (fun x => (x.2, !x.1)) := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [a_run_of_knocks_is_fixed_by_its_count_less_whole_fours]
    have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (n % 4)
    · left; rfl
    · right; left; funext x; rfl
    · right; right; left; funext x; obtain ⟨a, b⟩ := x; rfl
    · right; right; right; funext x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · refine ⟨2, ?_⟩; funext x; obtain ⟨a, b⟩ := x; rfl
    · refine ⟨3, ?_⟩; funext x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl

/-- **2. Every hold rearranges the two outputs by a permutation, each on one side or the other** (16 November
16:41 HST; 14 November 11:33, the first reading). -/
theorem every_hold_rearranges_the_two_outputs_by_a_permutation_each_on_one_side_or_the_other
    (h : Bool × Bool → Bool × Bool) (hh : IsRunOfKnocks h) :
    ∃ (sigma : Equiv.Perm Bool) (flip : Bool → Bool),
      RearrangesFamily (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id h (sigma : Bool → Bool) flip := by
  rcases (a_hold_is_one_of_four_maps h).1 hh with rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl Bool, fun _ => false, by intro i x; cases i <;> simp⟩
  · exact ⟨Equiv.swap true false, fun i => i, by
      intro i x; cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]⟩
  · exact ⟨Equiv.refl Bool, fun _ => true, by intro i x; cases i <;> simp⟩
  · exact ⟨Equiv.swap true false, fun i => !i, by
      intro i x; cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]⟩

/-- **3. Every hold takes the four states one to one onto the four, so every pair of sides is still held by
some state it leads to** (14 November 11:33, the second reading). -/
theorem every_hold_is_one_to_one_onto_the_four_states (h : Bool × Bool → Bool × Bool) (hh : IsRunOfKnocks h) :
    Function.Bijective h := by
  obtain ⟨n, rfl⟩ := hh
  have hk : Function.Bijective knock := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(y.2, !y.1), ?_⟩⟩
    · obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
      simp only [knock, Prod.mk.injEq, Bool.not_inj_iff] at hxy
      simp [hxy.1, hxy.2]
    · obtain ⟨a, b⟩ := y; simp [knock]
  exact hk.iterate n

/-- **4. Every hold has a way back that is a hold, and comes back in four** (16 November 19:24 HST, the
admitted reverse; 20 November 17:50, a turn that never comes back is not a hold). -/
theorem every_hold_has_a_way_back_that_is_a_hold_and_comes_back_in_four (h : Bool × Bool → Bool × Bool)
    (hh : IsRunOfKnocks h) :
    (∃ g, IsRunOfKnocks g ∧ ∀ x, g (h x) = x) ∧ ∀ x, h^[4] x = x := by
  obtain ⟨n, rfl⟩ := hh
  refine ⟨⟨knock^[3 * n], ⟨3 * n, rfl⟩, fun x => ?_⟩, fun x => ?_⟩
  · rw [← Function.iterate_add_apply, show 3 * n + n = 4 * n by ring, Function.iterate_mul,
      the_knock_four_times_is_no_step, Function.iterate_id, id]
  · rw [← Function.iterate_mul, show n * 4 = 4 * n by ring, Function.iterate_mul, the_knock_four_times_is_no_step,
      Function.iterate_id, id]

/-- **5. Two knocks turn both outputs over, and two more bring them back** (record 104: a held side turned over
and brought back by carrying on is the same with a sign turned; call 12 (a)). -/
theorem two_knocks_turn_both_outputs_over_and_two_more_bring_them_back (x : Bool × Bool) :
    knock^[2] x = (!x.1, !x.2) ∧ knock^[2] (knock^[2] x) = x := by
  obtain ⟨a, b⟩ := x; exact ⟨rfl, by cases a <;> cases b <;> rfl⟩

/-- **6. Every hold keeps a table exactly when the table treats the two outputs alike** (15 November 13:23 and
call 11, as far as the table goes): every run of knocks is a hold as typed before, against a table, exactly
when the table gives each output with itself one value and the two in either order one. -/
theorem every_hold_is_a_hold_as_typed_before_exactly_when_the_table_treats_the_two_outputs_alike
    (G : Bool → Bool → ℝ) :
    (∀ h, IsRunOfKnocks h → ∃ (sigma : Equiv.Perm Bool) (flip : Bool → Bool),
        IsHold (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id G h sigma flip) ↔
      G true true = G false false ∧ G true false = G false true := by
  constructor
  · intro hall
    obtain ⟨sigma, flip, hr, hk⟩ := hall knock ⟨1, rfl⟩
    have s1 : sigma true = false := by
      by_contra hs
      have hst : sigma true = true := by cases e : sigma true <;> simp_all
      have e1 := hr true (false, false)
      have e2 := hr true (false, true)
      simp [hst, knock] at e1 e2
      simp_all
    have s2 : sigma false = true := by
      by_contra hs
      have hsf : sigma false = false := by cases e : sigma false <;> simp_all
      exact Bool.noConfusion (sigma.injective (hsf.trans s1.symm))
    have e1 := hk true true
    have e2 := hk true false
    rw [s1] at e1 e2; rw [s2] at e2
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨h1, h2⟩ h hh
    obtain ⟨sigma, flip, hr⟩ := every_hold_rearranges_the_two_outputs_by_a_permutation_each_on_one_side_or_the_other h hh
    refine ⟨sigma, flip, hr, ?_⟩
    intro a b
    have : (sigma : Bool → Bool) = id ∨ (sigma : Bool → Bool) = Equiv.swap true false := by
      rcases hs1 : sigma true with _ | _ <;> rcases hs2 : sigma false with _ | _
      · exact absurd (sigma.injective (hs2.trans hs1.symm)) (by decide)
      · right; funext z; cases z <;> simp [hs1, hs2, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · left; funext z; cases z <;> simp [hs1, hs2]
      · exact absurd (sigma.injective (hs2.trans hs1.symm)) (by decide)
    rcases this with hs | hs <;> rw [hs]
    · rfl
    · cases a <;> cases b <;> simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> linarith

/-- **7. Control: a map that meets both readings of 16 November 15:09 need not be a hold.** Turning the first
output over alone rearranges the two outputs and keeps the overlap's table, and it is no run of knocks. So the
ruling of 6 December 09:20 is narrower than the definition it replaces: a mirror of one output is not a hold. -/
theorem control_turning_one_output_alone_meets_both_readings_and_is_no_run_of_knocks :
    (∃ (sigma : Equiv.Perm Bool) (flip : Bool → Bool),
        IsHold (fun (i : Bool) (x : Bool × Bool) => if i then x.1 else x.2) id
          (fun i j : Bool => if i = j then (1 : ℝ) else 0) (fun x : Bool × Bool => (!x.1, x.2)) sigma flip) ∧
      ¬ IsRunOfKnocks (fun x : Bool × Bool => (!x.1, x.2)) := by
  refine ⟨⟨Equiv.refl Bool, fun i => i, ⟨by intro i x; cases i <;> simp, fun a b => rfl⟩⟩, ?_⟩
  intro hh
  rcases (a_hold_is_one_of_four_maps _).1 hh with h | h | h | h <;>
    · have h1 := congrFun h (false, false)
      have h2 := congrFun h (false, true)
      simp at h1 h2

end APFPaper5.K2.AHoldIsARunOfKnocks
