/-
name: APFAuditor_in_a_context_of_held_rings_where_every_combination_of_sides_is_held_the_outputs_read_against_one_ring_are_the_whole_list
title: In a context of held rings where every combination of sides is held, the outputs read against one ring are the whole list
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (273), Closet branch auditor/273-f70c4233, 21 December 2026; research, carried under record 196.
 No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Take a context of held rings, with an entry on its list for each output, set by its reading where ring 0 is at its first state.
    Where every finite combination of sides is held by some state (B02), there is no further entry. That the list is finite is not
    assumed.
 2. So if the outputs are tested and carried, every entry is.
 3. The side an entry is named by is forced by the occupant's own carrier. B02 does not let two opposite entries stand on one list.
 4. A check on two bits: a list that is independent, and tells all states apart, may still lack an output that is asked for.
note: Conditional. That an occupant's context is held rings, and that each output has an entry, are taken. By item 4 the entry for each output has to be shown, and does not follow from completeness alone. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore
import Definitions.Def_APFB02_EachTakesBothSides

set_option autoImplicit false

namespace APFAuditor.List273

open APFB06 APFSib.K1Finish APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

variable {X Q : Type*} {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)} {n : ℕ}

/-- If every reference-calibrated output has a listed entry with one fixed sign,
the outputs exhaust the entire B02 list. No assumption of a finite list. -/
theorem exhausted {rings : X → Outs (n + 1)} (h : IsHeldRings Cont D rings)
    (out : Fin n × Bool → Task Cont D) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass Cont x) = xor (rings x (i.1.succ, i.2)) (s i))
    (comb : APFB02.EveryCombinationHeld (fun (d : Task Cont D) x => d.1 x)) :
    Function.Surjective out := by
  classical
  intro d
  by_contra missing
  let S := insert d (Finset.univ.image out)
  obtain ⟨x,hx⟩ := comb S (fun _ => false)
  obtain ⟨y,hy⟩ := comb S (fun e => decide (e = d))
  dsimp only at hx hy
  obtain ⟨a,ha⟩ := Quot.exists_rep x
  obtain ⟨b,hb⟩ := Quot.exists_rep y
  change APFB01.physicalClass Cont a = x at ha
  change APFB01.physicalClass Cont b = y at hb
  have eq : readAgainst (rings a) = readAgainst (rings b) := by
    funext i
    have ne : out i ≠ d := fun e => missing ⟨i,e⟩
    have hi : out i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem out (Finset.mem_univ i))
    have rel := a_listed_output_is_the_output_read_against_one_ring h (out i).1 i (s i) (listed i)
    have e : xor (readAgainst (rings a) i) (s i) = xor (readAgainst (rings b) i) (s i) := by
      rw [← rel a, ← rel b, ha, hb, hx _ hi, hy _ hi]
      simp [ne]
    cases hsi : s i <;> rw [hsi] at e <;> simpa using e
  have t := every_distinction_is_read_off_the_rings_against_one h a b eq d.1 d.2
  have hd : d ∈ S := Finset.mem_insert_self _ _
  rw [ha,hb,hx d hd,hy d hd] at t
  simp at t

/-- No separate testing or carrying hypothesis on additional list entries remains. -/
theorem whole_of_outputs (out : Fin n × Bool → Task Cont D) (a : OriginalAlignment Cont D)
    (test : Task Cont D → Prop) (allOut : Function.Surjective out)
    (tst : ∀ i, test (out i)) (held : ∀ i, out i ∈ a.carried) :
    ∀ d, test d ∧ d ∈ a.carried := by
  intro d
  obtain ⟨i,rfl⟩ := allOut d
  exact ⟨tst i, held i⟩

/-- Once carried, the side is forced by the original carrier. -/
theorem polarity (a : OriginalAlignment Cont D) (t : Task Cont D) (ht : t ∈ a.carried)
    (u : X → Bool) (s : Bool) (rel : ∀ x, t.1 (APFB01.physicalClass Cont x) = xor (u x) s)
    (x : X) (hx : APFB01.physicalClass Cont x = a.carrier) : s = !(u x) := by
  have e := a.active t ht
  rw [← hx, rel x] at e
  cases h : u x <;> rw [h] at e <;> simpa using e

/-- B02 forbids two complementary tests as separate members of the same list. -/
theorem not_both (comb : APFB02.EveryCombinationHeld (fun (d : Task Cont D) x => d.1 x))
    (d e : Task Cont D) : ¬ ∀ x, e.1 x = !(d.1 x) := by
  classical
  intro opposite
  obtain ⟨x,hx⟩ := comb {d,e} (fun _ => true)
  dsimp only at hx
  have h := opposite x
  rw [hx e (by simp),hx d (by simp)] at h
  contradiction

/-- A finite coding check only. A jointly separating, independent list need not
contain a requested coordinate, even allowing a fixed complement. -/
theorem coding : Function.Bijective (fun x : Bool × Bool => (x.1, xor x.1 x.2)) ∧
    ¬ ∃ i s : Bool, ∀ x : Bool × Bool, (if i then xor x.1 x.2 else x.1) = xor x.2 s := by
  constructor
  · constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    · rintro ⟨a,b⟩
      exact ⟨(a,xor a b),by cases a <;> cases b <;> rfl⟩
  · decide

end APFAuditor.List273
