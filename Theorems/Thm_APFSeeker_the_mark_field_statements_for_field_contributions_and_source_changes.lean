/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_mark_field_statements_for_field_contributions_and_source_changes
title: Mark field in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, MarkField158.lean and its original source and build records.
statement: The one-context field of marks is too narrow even without a settledness hypothesis. Every starting joint slice has a real part zero at the remote site.
-/
import Definitions.Def_APFSeeker_TheMarkFieldForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open APFMark.Inside (modulator readsCell)

open APFSib.UnitWays APFOne.FamilyAtAPoint

open Seeker.Signal152 (delivered)

open Seeker.TwoHomes145 (remote)

namespace Seeker.MarkField158

private theorem settleIff (N : ℕ) (v : Num4) :
    represented N v ↔ (∃ fam : Family, fam.length = N ∧ numT (tallyOf fam) = v) := by
  constructor
  · rintro ⟨fam,len,_,h⟩
    exact ⟨fam,len,h⟩
  · rintro ⟨fam,len,h⟩
    obtain ⟨f,size,held,tally⟩ :=
      APFSib.AFieldOfFamilies.every_family_has_a_family_of_settled_contexts_with_the_same_tally fam
    exact ⟨f,size.trans len,held,(congrArg numT tally).trans h⟩

private theorem sourceCount (N : ℕ) (first : Bool) :
    represented N (part first (⟨0,0,0,-4⟩,⟨0,4,0,0⟩)) ↔ 2 ∣ N ∧ 4 ≤ N := by
  rw [settleIff,APFSib.TheFamilyAtAPoint.a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity]
  cases first <;> simp only [part,if_false,if_true,Bool.false_eq_true] <;> omega

private theorem arrivalCount (N : ℕ) (first : Bool) :
    represented N (part first (⟨0,0,0,256⟩,⟨0,-256,0,0⟩)) ↔ 2 ∣ N ∧ 256 ≤ N := by
  rw [settleIff,APFSib.TheFamilyAtAPoint.a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity]
  cases first <;> simp only [part,if_false,if_true,Bool.false_eq_true] <;> omega

theorem zeroCount (N : ℕ) (first : Bool) :
    represented N (part first TwoWaysGrid.zeroJ) ↔ 2 ∣ N := by
  rw [settleIff,APFSib.TheFamilyAtAPoint.a_family_of_N_members_holds_exactly_the_numbers_whose_parts_run_from_minus_N_to_N_in_Ns_parity]
  cases first <;> simp only [part,if_false,if_true,Bool.false_eq_true,TwoWaysGrid.zeroJ] <;> omega

/-- Every source preparation in the named trial: at home each projected part has
exact minimum four; off the home pair, empty families suffice. Length counts
contexts of this tally representation. -/
theorem launch (n : Fin 4) (sender first : Bool) (p q : V3) (N : ℕ) :
    represented N (part first ((delivered n sender).1.2 p q)) ↔
      2 ∣ N ∧ ((p = site ∧ q = site) → 4 ≤ N) := by
  rw [Relay157.sourceField]
  by_cases h : p = site ∧ q = site
  · rw [Field134.input,TwoWaysGrid.onlyAtJ,if_pos h,sourceCount]
    exact ⟨fun ⟨even,le⟩ => ⟨even,fun _ => le⟩,fun ⟨even,cond⟩ => ⟨even,cond h⟩⟩
  · rw [Field134.input,TwoWaysGrid.onlyAtJ,if_neg h,zeroCount]
    simp only [h,false_implies,and_true]

/-- The same fixed receiver: 256 is the attained minimum on the bright arm;
zero is the attained minimum on the extinguished arm. -/
theorem destination (n : Fin 4) (sender first extra : Bool) (N : ℕ) :
    represented N (part first ((Offer157.arrival n sender extra).1.2 remote remote)) ↔
      2 ∣ N ∧ (extra = false → 256 ≤ N) := by
  cases extra with
  | false => rw [(Offer157.arrivalEntries n sender).1,arrivalCount]; simp
  | true => rw [(Offer157.arrivalEntries n sender).2,zeroCount]; simp

/-- The one-context field of marks is too narrow even without a settledness
hypothesis. Every starting joint slice has a real part zero at the remote site. -/
theorem noSingleField (n : Fin 4) (sender first : Bool) (q : V3) :
    ¬ ∃ m : APFOne.FieldOfMarks.MarkField,
      APFOne.FieldOfMarks.InStep (fun p => part first ((delivered n sender).1.2 p q)) m := by
  rintro ⟨m,hm⟩
  have atRemote := congrArg Num4.r (hm remote)
  change (part first ((delivered n sender).1.2 remote q)).r = _ at atRemote
  rw [Relay157.sourceField,Field134.input,TwoWaysGrid.onlyAtJ,
    if_neg (show ¬ (remote = site ∧ q = site) from fun h => (by decide : remote ≠ site) h.1)] at atRemote
  change _ = APFMark.Inside.signZ _ at atRemote
  have hzero : (part first TwoWaysGrid.zeroJ).r = 0 := by cases first <;> rfl
  rw [hzero] at atRemote
  unfold APFMark.Inside.signZ at atRemote
  split at atRemote <;> omega

end Seeker.MarkField158
