/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_a_source_with_a_joint_record_one_record_each_holds_the_pair_needs_a_record_neither_needs_alone_and_the_own_record_clause_holds
title: A source with a joint record: three protocols and three records where each distinction has one record, the two together need a record neither needs alone, and the own-record clause of the ruled K1 node holds
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word to this seat, 2026-11-26, 17:13 Pacific time: "make an implementation plan on what
 needs to change and write a note to the sib on it then get started on your part". This is the first
 step of this seat's part: what a joint record is in the source's own typing.
 CONSULTED FIRST: Def_APFPaper1_OneRecordEach, Def_APFPaper1_DrawsExactly, Def_APFPaper5_K1_
 SourceScoreAndOwnRecord (read cold today); the pull-back seat's joint pair, which is a book with no
 protocols; the builder seat's world with the tie, its source data, where the pair's mark is one more
 distinction with a record of its own.
status: SUPPLIED data, made small on purpose: two distinctions, three records, three protocols keeping
 {0}, {1} and all three. No states, no continuations, no alignment; the eight forms are not checked of it.
 It shows that the source's typing ALLOWS a joint record with one record each: the record is forced on
 every protocol that serves both, by there being no protocol that keeps records 0 and 1 and not 2.
 It is not a world of the inputs and nothing is derived.
statement: one record each holds; record 2 is among what the pair needs and among what neither needs alone;
 the pair needs three records where each needs one; the own-record clause holds at one unit a record.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that Paper 5's obligation K1 is discharged.
-/
import Definitions.Def_APFPaper5_K1_SourceScoreAndOwnRecord
import Definitions.Def_APFPaper1_OneRecordEach
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper5.K1 APFPaper1.Source
namespace APFSib.JointSource

/-- Three protocols: the first keeps record 0, the second record 1, the third all three. -/
def kept : Fin 3 → Set (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | _ => Set.univ

/-- The record of a distinction: its own number. -/
def recOf (d : Fin 2) : Fin 3 := ⟨d.val, by omega⟩

/-- A set of records is sufficient for a distinction when it holds that distinction's record. -/
def suff (_ : Fin 3) (s : Set (Fin 3)) (d : Fin 2) : Prop := recOf d ∈ s

def uses (_ : Fin 3) (_ : Fin 2) (_ : Set (Fin 3)) : Prop := True

theorem serves_iff (p : Fin 3) (S : Finset (Fin 2)) :
    SourceServes kept suff uses p S ↔ ∀ d ∈ S, recOf d ∈ kept p := by
  constructor
  · intro h d hd
    obtain ⟨s, hs, hsuf, _⟩ := h d hd
    exact hs hsuf
  · intro h d hd
    exact ⟨{recOf d}, by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h d hd,
      Set.mem_singleton _, trivial⟩

/-- Each distinction has one record, and a protocol draws it exactly when it keeps that record. -/
theorem one_record_each_holds : OneRecordEach kept suff uses := by
  refine ⟨fun d => {recOf d}, fun p d => ?_⟩
  constructor
  · rintro ⟨s, hs, hsuf, _⟩ x hx
    rw [Set.mem_singleton_iff.mp hx]; exact hs hsuf
  · intro h
    exact ⟨{recOf d}, h, Set.mem_singleton _, trivial⟩

/-- The pair together needs record 2. -/
theorem the_pair_needs_the_joint_record :
    (2 : Fin 3) ∈ sourceNeeds kept suff uses (Finset.univ : Finset (Fin 2)) := by
  intro p hp
  rw [serves_iff] at hp
  have h0 := hp 0 (Finset.mem_univ _)
  have h1 := hp 1 (Finset.mem_univ _)
  fin_cases p
  · exact absurd h1 (by simp [kept, recOf])
  · exact absurd h0 (by simp [kept, recOf])
  · trivial

/-- Neither distinction alone needs record 2. -/
theorem neither_alone_needs_the_joint_record (d : Fin 2) :
    (2 : Fin 3) ∉ sourceNeeds kept suff uses {d} := by
  intro h
  fin_cases d
  · have := h 0 ((serves_iff 0 _).mpr (by intro d hd; rw [Finset.mem_singleton.mp hd]; simp [kept, recOf]))
    simp [kept] at this
  · have := h 1 ((serves_iff 1 _).mpr (by intro d hd; rw [Finset.mem_singleton.mp hd]; simp [kept, recOf]))
    simp [kept] at this

/-- Each distinction alone needs exactly its own record. -/
theorem what_each_alone_needs (d : Fin 2) (a : Fin 3) :
    a ∈ sourceNeeds kept suff uses {d} ↔ a = recOf d := by
  constructor
  · intro h
    fin_cases d
    · have := h 0 ((serves_iff 0 _).mpr (by intro d hd; rw [Finset.mem_singleton.mp hd]; simp [kept, recOf]))
      simpa [kept, recOf] using this
    · have := h 1 ((serves_iff 1 _).mpr (by intro d hd; rw [Finset.mem_singleton.mp hd]; simp [kept, recOf]))
      simpa [kept, recOf] using this
  · rintro rfl p hp
    exact (serves_iff p _).mp hp d (Finset.mem_singleton_self d)

/-- The pair together needs every record: three, where each alone needs one. -/
theorem the_pair_needs_every_record (a : Fin 3) :
    a ∈ sourceNeeds kept suff uses (Finset.univ : Finset (Fin 2)) := by
  intro p hp
  rw [serves_iff] at hp
  have h0 := hp 0 (Finset.mem_univ _)
  have h1 := hp 1 (Finset.mem_univ _)
  fin_cases p
  · exact absurd h1 (by simp [kept, recOf])
  · exact absurd h0 (by simp [kept, recOf])
  · trivial

/-- The own-record clause of the ruled K1 node holds of the pair, at one unit a record. -/
theorem the_own_record_clause_holds_with_a_joint_record :
    SourceHasOwnPaidRecord (ι := Fin 2) (D := Fin 2) (fun _ : Fin 3 => (1 : ℝ)) kept suff uses
      (fun i => i) := by
  intro i
  refine ⟨recOf i, one_pos, ?_, ?_⟩
  · exact (what_each_alone_needs i (recOf i)).mpr rfl
  · intro h
    fin_cases i
    · have := h 1 ((serves_iff 1 _).mpr (by
        intro d hd
        have hd' := (Finset.mem_image.mp hd)
        obtain ⟨j, hj, rfl⟩ := hd'
        have : j ≠ 0 := (Finset.mem_erase.mp hj).1
        fin_cases j
        · exact absurd rfl this
        · simp [kept, recOf]))
      simp [kept, recOf] at this
    · have := h 0 ((serves_iff 0 _).mpr (by
        intro d hd
        have hd' := (Finset.mem_image.mp hd)
        obtain ⟨j, hj, rfl⟩ := hd'
        have : j ≠ 1 := (Finset.mem_erase.mp hj).1
        fin_cases j
        · simp [kept, recOf]
        · exact absurd rfl this))
      simp [kept, recOf] at this

end APFSib.JointSource
