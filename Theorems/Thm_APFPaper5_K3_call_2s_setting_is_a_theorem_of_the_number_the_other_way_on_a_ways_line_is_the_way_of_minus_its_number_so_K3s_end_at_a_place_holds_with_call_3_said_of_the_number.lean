/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFPaper5_K3_call_2s_setting_is_a_theorem_of_the_number_the_other_way_on_a_ways_line_is_the_way_of_minus_its_number_so_K3s_end_at_a_place_holds_with_call_3_said_of_the_number
title: Call 2's setting is a theorem of the number: the other way on a way's line is the way of minus its number,
 so K3's end at a place holds with call 3 said of the number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 21:03 Pacific: "Yes proceed as advised", to this
 seat's question "Shall I type rank 1 next (call 2's setting from calls 8, 3 and 23)?" (the MAP of the corpus
 routes, 21:00, section 4, rank 1). A direction; not a ruling. Rulings named, by the records on file. Call 2
 (record 109): "record 104 set on the tally; a held way's side is its line, its sign the arrow, and the quarter
 turn the knock". Call 3 (record 109; record 139, wherever a way is counted): a held way with its sign turned
 counts as minus that way. Call 23 (record 119): what is ruled of a way or a place is said also of the number
 that reads it. Call 8 with call 1 (Sib's H3, record 119): each part of the number reads one output. Imported:
 row 505 (Sib's end at a place with call 3 of either way), and through it row 460 (statement 1: on a way's line
 the one other way is its reverse) and Sib's definitions of 1 December (UWay, numU, oppU, knockU).
status: PROVED. No definition is added.
statement: in words.
 1. A way crossed on both outputs has minus its number.
 2. Two ways of one number are one way.
 3. A way has minus another's number exactly when it is the other crossed on both outputs.
 4. Call 2's setting is a theorem of the number: the other way on a way's line (its heading, and whether its
    two outputs read alike) is exactly the way whose number is minus the way's number.
 5. The knock turns a way's number a quarter from the near side, and two knocks bring the way back crossed on
    both outputs, with minus its number.
 6. Call 3 said of the number (a way whose number is minus another's counts as minus it) is call 3 under call
    2's setting, in the first slot of a table and in the second.
 7. K3's end at a place, with call 3 said of the number and no hypothesis that the common knock keeps the
    table: two families of one number are one object, by B01 read as the end reads it.
 8. Control: read by a number of the first output only, a way can have minus another's number without being on
    its line.
note: What it shows. Row 505's end states its sign premise with a way's line: its heading, and whether its two
 outputs read alike. That form is call 2's setting. Statement 4 shows the setting follows from the number of a
 way: the way on the same line is the way of minus the number. So statement 7 states the end with call 3 said of
 the number, by call 23, and needs nothing of call 2. The last clause of call 2, the quarter turn the knock, was
 already a theorem (row 415, statement 1; and statement 5 here, on the number). What it rests on. The number of
 a way is Sib's numU: each part reads one output (call 8 with call 1), by signZ (forced by call 23). Statement 8
 shows the setting needs each part on its own output. What it does not show. That "its sign turned", said of a
 way, is read through its number: that is call 23 applied to call 3, and is put to Sib for a second seat. That
 anything here comes from FOUNDATION_INPUTS alone. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_end_at_a_place_holds_with_call_3_read_of_either_way_of_a_count_and_no_hypothesis_that_the_common_knock_keeps_the_table_so_call_11_is_not_needed_at_the_ends

set_option autoImplicit false

namespace APFPaper5.K3.Call2SettingFromTheNumber

open APFSib.UnitWays
open APFOne.FamilyOnTheRing
open APFPaper6.TurnRule3
open APFMark.Inside

/-- **1. A way crossed on both outputs has minus its number.** -/
theorem a_way_crossed_on_both_outputs_has_minus_its_number (w : UWay) :
    numU (oppU w) = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ := by
  obtain ⟨h, a, b⟩ := w
  cases h <;> cases a <;> cases b <;> simp [numU, oppU, signZ]

/-- **2. A way's number tells it apart: two ways of one number are one way.** -/
theorem two_ways_of_one_number_are_one_way (u w : UWay) (h : numU u = numU w) : u = w := by
  obtain ⟨h1, a1, b1⟩ := u
  obtain ⟨h2, a2, b2⟩ := w
  cases h1 <;> cases a1 <;> cases b1 <;> cases h2 <;> cases a2 <;> cases b2 <;>
    simp_all [numU, signZ, Num4.ext_iff]

/-- **3. A way has minus another's number exactly when it is the other crossed on both outputs.** -/
theorem a_way_has_minus_anothers_number_exactly_when_it_is_the_other_crossed (w u : UWay) :
    numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ ↔ u = oppU w := by
  constructor
  · intro h
    apply two_ways_of_one_number_are_one_way
    rw [h, a_way_crossed_on_both_outputs_has_minus_its_number]
  · rintro rfl
    exact a_way_crossed_on_both_outputs_has_minus_its_number w

/-- **4. Call 2's setting is a theorem of the number.** The other way on a way's line (its heading, and
whether its two outputs read alike) is exactly the way whose number is minus the way's number. -/
theorem call_2s_setting_is_a_theorem_of_the_number (w u : UWay) :
    ((u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) ∧ u ≠ w) ↔
      numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ := by
  rw [APFPaper5.K3.SignAsCall3Reads.on_a_ways_line_the_one_other_way_is_its_reverse,
    a_way_has_minus_anothers_number_exactly_when_it_is_the_other_crossed]

/-- **5. The knock turns a way's number a quarter, from the near side, and two knocks bring the way back with
minus its number.** -/
theorem the_knock_turns_a_ways_number_a_quarter_and_two_knocks_give_minus_it (w : UWay) :
    numU (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (numU w) ∧ knockU (knockU w) = oppU w ∧
      numU (knockU (knockU w)) = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ := by
  have hk : knockU (knockU w) = oppU w := by
    obtain ⟨h, a, b⟩ := w
    cases h <;> cases a <;> cases b <;> rfl
  refine ⟨?_, hk, ?_⟩
  · obtain ⟨h, a, b⟩ := w
    cases h <;> cases a <;> cases b <;> simp [numU, knockU, turnInPlace, qmul, signZ]
  · rw [hk]; exact a_way_crossed_on_both_outputs_has_minus_its_number w

/-- **6. Call 3 said of the number is call 3 under call 2's setting,** in the first slot of a table and in the
second. -/
theorem call_3_said_of_the_number_is_call_3_under_call_2s_setting (P : UWay → UWay → ℤ) :
    ((∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P u v = -P w v) ↔
      (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
        P u v = -P w v)) ∧
    ((∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P v u = -P v w) ↔
      (∀ w u v : UWay, (u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) → u ≠ w →
        P v u = -P v w)) := by
  refine ⟨⟨fun h w u v hl hne => h w u v ((call_2s_setting_is_a_theorem_of_the_number w u).1 ⟨hl, hne⟩),
    fun h w u v hn => ?_⟩, ⟨fun h w u v hl hne => h w u v ((call_2s_setting_is_a_theorem_of_the_number w u).1 ⟨hl, hne⟩),
    fun h w u v hn => ?_⟩⟩
  · obtain ⟨hl, hne⟩ := (call_2s_setting_is_a_theorem_of_the_number w u).2 hn
    exact h w u v hl hne
  · obtain ⟨hl, hne⟩ := (call_2s_setting_is_a_theorem_of_the_number w u).2 hn
    exact h w u v hl hne

/-- **7. K3's end at a place, with call 3 said of the number** ("a held way with its sign turned counts as
minus that way", the sign read off the way's number, wherever the way is counted), and no hypothesis that the
common knock keeps the table. -/
theorem k3s_end_at_a_place_with_call_3_said_of_the_number {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P u v = -P w v) ∧
      (∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P v u = -P v w) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  refine APFSib.EndAtAPlaceEitherWay.k3s_end_at_a_place_with_call_3_of_either_way_and_no_knock obj ρ hB01
    (fun k => ?_) fam fam' h
  obtain ⟨P, m, g, h3, h3', hg⟩ := hcounts k
  exact ⟨P, m, g, ((call_3_said_of_the_number_is_call_3_under_call_2s_setting P).1).1 h3,
    ((call_3_said_of_the_number_is_call_3_under_call_2s_setting P).2).1 h3', hg⟩

/-- **8. Control: each part must read its own output.** Read by a number that sees the first output only, a
way can have minus another's number without being on its line. -/
theorem with_a_number_of_the_first_output_only_minus_is_not_the_line :
    ∃ w u : UWay, signZ u.2.1 = -signZ w.2.1 ∧ u.1 = w.1 ∧
      ¬ ((u.1, decide (u.2.1 = u.2.2)) = (w.1, decide (w.2.1 = w.2.2)) ∧ u ≠ w) :=
  ⟨(true, false, false), (true, true, false), by decide⟩

end APFPaper5.K3.Call2SettingFromTheNumber
