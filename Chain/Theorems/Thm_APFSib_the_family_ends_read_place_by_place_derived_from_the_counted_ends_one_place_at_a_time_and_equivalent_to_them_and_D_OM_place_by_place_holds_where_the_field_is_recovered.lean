/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_family_ends_read_place_by_place_derived_from_the_counted_ends_one_place_at_a_time_and_equivalent_to_them_and_D_OM_place_by_place_holds_where_the_field_is_recovered
title: The family ends read place by place: derived from the counted ends one place at a time, and equivalent to
 them; and D-OM place by place holds where the field is recovered
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 22:06 Pacific: "the famiies ends may indeed be read place by place - ill check
 on the rest"; 22:08: "we should really derive this".
status: PROVED (standard axioms).
statement: in words. Fix one original context g, as in rows 538 and 540. A slot is any index of where a family
 sits: a place, a pair of places, a pair of places and a heading. A field of families gives a family of contexts of
 n rings at every slot; a family map sends a field of families to a raw possibility of g. D-OM slot by slot asks:
 two fields that differ at one slot only, by families of one oriented multiplicity there, have one execution
 domain on in-budget words.
 1. The end at one tally, read slot by slot. Given D-OM slot by slot, two fields of families that differ at
    finitely many slots and have one tally at every slot are one original object. Derived from row 538's end
    itself: applied at one slot, the rest held fixed, and chained over the slots where the fields differ.
 2. K3's end at a place, read slot by slot: the same with one number at every slot, from row 540's end.
 3. With one slot, the end read slot by slot is row 538's end, and K3's read slot by slot is row 540's. So the
    reading slot by slot is equivalent to the counted ends, not a change to them.
 4. D-OM slot by slot holds outright for any family map that is fixed by the slots' oriented multiplicities: two
    fields whose families have one oriented multiplicity at every slot are sent to one raw possibility.
 5. So for such a map the ends read slot by slot need no D-OM premise at all.
note: What it shows. MSG builder 456 asked whether reading the family ends place by place and heading by heading is
 a reading of row 538's end or a change to it. It is a reading: statements 1 and 2 derive it from the counted ends,
 and statement 3 gets them back from it. The places and headings are only the slots; any index works. Statement 4
 is where row 1673 comes in. On the launch book, its statement 6 says two states whose carrying families have one
 oriented multiplicity everywhere are one state, which is statement 4's premise for the launch book's family map;
 and Sib's packet of 22:04 (Closet ee741ea) reads those families as what the world holds, by B01. What it does not
 show: coverage of every eligible pair beyond the launch book (MSG builder 454); MSG Sib 511's reading of option (b),
 which the Auditor classifies; call 7 at its sites that use B01; that two fields reached by the world differ at
 finitely many slots (the hypothesis D below; it holds for fields reached by finite words from a field held at
 finitely many places). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map
import Theorems.Thm_APFOccupant_K3s_end_at_a_place_and_the_grids_end_on_the_original_occupant_their_B01_premise_proved_their_record_premise_D_OM_on_families_and_on_runs

set_option autoImplicit false

namespace APFSib.FamilyEndsPlaceByPlace

open APFPaper1.Continuation APFOccupant.AnyRings APFOriented APFOccupant.OnTheOriginal

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (g : Context)

/-- Changing two fields at one slot, from where they agree elsewhere, by the slots' values. -/
theorem changing_one_slot_toward_the_other_field {Slot : Type*} [DecidableEq Slot] {α : Type*}
    (F F' : Slot → α) (s : Slot) (D : Finset Slot) (hout : ∀ t, t ∉ insert s D → F t = F' t) :
    ∀ t, t ∉ D → Function.update F s (F' s) t = F' t := by
  intro t ht
  by_cases hts : t = s
  · subst hts
    simp
  · rw [Function.update_of_ne hts]
    exact hout t (by simp [hts, ht])

/-- **1. The end at one tally, read slot by slot.** -/
theorem the_end_at_one_tally_read_slot_by_slot {Slot : Type*} [DecidableEq Slot] {n : ℕ}
    (rep : (Slot → FamilyN n) → Raw g)
    (hDOM : ∀ (F : Slot → FamilyN n) (s : Slot) (fam fam' : FamilyN n),
      omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
          ((∃ z, Executes step w.2 (rep (Function.update F s fam)) z) ↔
            (∃ z, Executes step w.2 (rep (Function.update F s fam')) z)))
    (D : Finset Slot) :
    ∀ F F' : Slot → FamilyN n, (∀ t, t ∉ D → F t = F' t) → (∀ t, tallyN (F t) = tallyN (F' t)) →
      APFB01.physicalClass (Cont step resource calibration C g) (rep F) =
        APFB01.physicalClass (Cont step resource calibration C g) (rep F') := by
  induction D using Finset.induction_on with
  | empty =>
    intro F F' hout _
    have : F = F' := funext fun t => hout t (Finset.notMem_empty t)
    rw [this]
  | insert s D hs ih =>
    intro F F' hout htal
    have e1 := the_end_at_one_tally_on_the_original_occupant step resource calibration C g
      (fun fam => rep (Function.update F s fam)) (hDOM F s) (F s) (F' s) (htal s)
    simp only [Function.update_eq_self] at e1
    refine e1.trans (ih (Function.update F s (F' s)) F'
      (changing_one_slot_toward_the_other_field F F' s D hout) ?_)
    intro t
    by_cases hts : t = s
    · subst hts
      simp
    · rw [Function.update_of_ne hts]
      exact htal t

/-- **2. K3's end at a place, read slot by slot.** -/
theorem k3s_end_read_slot_by_slot {Slot : Type*} [DecidableEq Slot] {n : ℕ}
    (rep : (Slot → FamilyN n) → Raw g)
    (hDOM : ∀ (F : Slot → FamilyN n) (s : Slot) (fam fam' : FamilyN n),
      omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
          ((∃ z, Executes step w.2 (rep (Function.update F s fam)) z) ↔
            (∃ z, Executes step w.2 (rep (Function.update F s fam')) z)))
    (D : Finset Slot) :
    ∀ F F' : Slot → FamilyN n, (∀ t, t ∉ D → F t = F' t) →
      (∀ t, numN (tallyN (F t)) = numN (tallyN (F' t))) →
      APFB01.physicalClass (Cont step resource calibration C g) (rep F) =
        APFB01.physicalClass (Cont step resource calibration C g) (rep F') := by
  induction D using Finset.induction_on with
  | empty =>
    intro F F' hout _
    have : F = F' := funext fun t => hout t (Finset.notMem_empty t)
    rw [this]
  | insert s D hs ih =>
    intro F F' hout hnum
    have e1 := k3s_end_at_a_place_on_the_original_occupant step resource calibration C g
      (fun fam => rep (Function.update F s fam)) (hDOM F s) (F s) (F' s) (hnum s)
    simp only [Function.update_eq_self] at e1
    refine e1.trans (ih (Function.update F s (F' s)) F'
      (changing_one_slot_toward_the_other_field F F' s D hout) ?_)
    intro t
    by_cases hts : t = s
    · subst hts
      simp
    · rw [Function.update_of_ne hts]
      exact hnum t

/-- **3a.** With one slot, the end read slot by slot is row 538's end. -/
theorem with_one_slot_the_end_read_slot_by_slot_is_the_counted_end {n : ℕ} (rep : FamilyN n → Raw g)
    (hDOM : ∀ fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)))
    (fam fam' : FamilyN n) (h : tallyN fam = tallyN fam') :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') := by
  have := the_end_at_one_tally_read_slot_by_slot step resource calibration C g (Slot := Unit)
    (fun F => rep (F ())) (fun F s a a' e w hw => by simpa using hDOM a a' e w hw) Finset.univ
    (fun _ => fam) (fun _ => fam') (fun t ht => absurd (Finset.mem_univ t) ht) (fun _ => h)
  simpa using this

/-- **3b.** With one slot, K3's end read slot by slot is row 540's end. -/
theorem with_one_slot_k3s_end_read_slot_by_slot_is_the_counted_end {n : ℕ} (rep : FamilyN n → Raw g)
    (hDOM : ∀ fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
        ((∃ z, Executes step w.2 (rep fam) z) ↔ (∃ z, Executes step w.2 (rep fam') z)))
    (fam fam' : FamilyN n) (h : numN (tallyN fam) = numN (tallyN fam')) :
    APFB01.physicalClass (Cont step resource calibration C g) (rep fam) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep fam') := by
  have := k3s_end_read_slot_by_slot step resource calibration C g (Slot := Unit)
    (fun F => rep (F ())) (fun F s a a' e w hw => by simpa using hDOM a a' e w hw) Finset.univ
    (fun _ => fam) (fun _ => fam') (fun t ht => absurd (Finset.mem_univ t) ht) (fun _ => h)
  simpa using this

/-- **4.** D-OM slot by slot holds outright for a family map fixed by the slots' oriented multiplicities. -/
theorem D_OM_slot_by_slot_holds_where_the_map_is_fixed_by_the_slots_oriented_multiplicities {Slot : Type*}
    [DecidableEq Slot] {n : ℕ} (rep : (Slot → FamilyN n) → Raw g)
    (hfix : ∀ F F' : Slot → FamilyN n,
      (∀ t, omult oppN (tallyN (F t)) = omult oppN (tallyN (F' t))) → rep F = rep F') :
    ∀ (F : Slot → FamilyN n) (s : Slot) (fam fam' : FamilyN n),
      omult oppN (tallyN fam) = omult oppN (tallyN fam') →
        ∀ w : WordFrom Frag g, calibration g (resource g w) ≤ C g →
          ((∃ z, Executes step w.2 (rep (Function.update F s fam)) z) ↔
            (∃ z, Executes step w.2 (rep (Function.update F s fam')) z)) := by
  intro F s fam fam' e w _
  have : rep (Function.update F s fam) = rep (Function.update F s fam') := by
    apply hfix
    intro t
    by_cases hts : t = s
    · subst hts
      simpa using e
    · rw [Function.update_of_ne hts, Function.update_of_ne hts]
  rw [this]

/-- **5.** So for such a map the end read slot by slot needs no D-OM premise. -/
theorem the_end_read_slot_by_slot_needs_no_D_OM_where_the_map_is_fixed_by_the_slots {Slot : Type*}
    [DecidableEq Slot] {n : ℕ} (rep : (Slot → FamilyN n) → Raw g)
    (hfix : ∀ F F' : Slot → FamilyN n,
      (∀ t, omult oppN (tallyN (F t)) = omult oppN (tallyN (F' t))) → rep F = rep F')
    (D : Finset Slot) (F F' : Slot → FamilyN n) (hout : ∀ t, t ∉ D → F t = F' t)
    (h : ∀ t, tallyN (F t) = tallyN (F' t)) :
    APFB01.physicalClass (Cont step resource calibration C g) (rep F) =
      APFB01.physicalClass (Cont step resource calibration C g) (rep F') :=
  the_end_at_one_tally_read_slot_by_slot step resource calibration C g rep
    (D_OM_slot_by_slot_holds_where_the_map_is_fixed_by_the_slots_oriented_multiplicities step resource
      calibration C g rep hfix) D F F' hout h

end APFSib.FamilyEndsPlaceByPlace
