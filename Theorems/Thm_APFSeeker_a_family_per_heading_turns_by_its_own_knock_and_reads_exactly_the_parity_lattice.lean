/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_a_family_per_heading_turns_by_its_own_knock_and_reads_exactly_the_parity_lattice
title: Exact range and action of the original held-ring number on one heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: Exact range and action of the original held-ring number on one heading. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Definitions.Def_APFSeeker_TwoFamiliesOfHeldRingsPerSliceAndATickUsingOnlyKnocksAndLists
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

theorem appendNumber (a b : Beads) : number (a ++ b) = number a + number b := by
  have h : tallyN (family (a ++ b)) = tallyN (family a) + tallyN (family b) := by
    simp [family, tallyN]
  rw [number, h, numN_add]
  rfl

theorem turnNumber (a : Beads) :
    (number (turn a)).re = -(number a).im ∧ (number (turn a)).im = (number a).re := by
  have h : family (turn a) = (family a).map knockCtx := by
    simp only [family, turn, List.map_map]
    rfl
  have hh : ∀ c ∈ family a, ∀ k, held (c k) := by
    intro c hc k
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact z.property
  unfold number
  rw [h, a_family_of_held_rings_knocked_holds_its_tally_knocked _ hh,
    a_knocked_tallys_number_is_i_times]
  constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

theorem parity (a : Beads) : (2 : ℤ) ∣ (number a).re - (number a).im := by
  obtain ⟨r,i⟩ := numN_parts (tallyN (family a)) 0
  unfold number
  rw [r,i]
  exact ⟨tallyN (family a) (0,false,true) - tallyN (family a) (0,true,false), by ring⟩

private theorem diagonalNat (n : ℕ) :
    ∃ a : Beads, (number a).re = n ∧ (number a).im = n := by
  induction n with
  | zero => exact ⟨[], by decide, by decide⟩
  | succ n ih =>
    obtain ⟨a,r,i⟩ := ih
    have hh : held APFOccupant.HeldRing.H3 :=
      (APFOccupant.HeldRing.held_iff _).mpr (.inr (.inr (.inl rfl)))
    let e : Beads := [⟨APFOccupant.HeldRing.H3,hh⟩]
    have one : number e = ⟨1,1⟩ := by rw [number, show family e = [fun _ => APFOccupant.HeldRing.H3] from rfl]; decide
    refine ⟨a ++ e, ?_⟩
    rw [appendNumber,one]
    simp [r,i]

private theorem diagonal (z : ℤ) : ∃ a : Beads, (number a).re = z ∧ (number a).im = z := by
  obtain ⟨a,r,i⟩ := diagonalNat z.natAbs
  by_cases h : 0 ≤ z
  · exact ⟨a, by omega, by omega⟩
  obtain ⟨r₁,i₁⟩ := turnNumber a
  obtain ⟨r₂,i₂⟩ := turnNumber (turn a)
  exact ⟨turn (turn a), by omega, by omega⟩

theorem rangeNumber (r i : ℤ) :
    (∃ a : Beads, (number a).re = r ∧ (number a).im = i) ↔ (2 : ℤ) ∣ r - i := by
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact parity a
  rintro ⟨d,hd⟩
  obtain ⟨a,u,v⟩ := diagonal (r - d)
  obtain ⟨b,x,y⟩ := diagonal (-d)
  obtain ⟨s,t⟩ := turnNumber b
  refine ⟨a ++ turn b, ?_⟩
  rw [appendNumber, Zsqrtd.re_add, Zsqrtd.im_add]
  constructor <;> omega

end Seeker.Held230
