/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_K2s_own_readout_equivalence_with_records_as_the_readout_is_equality_up_to_a_common_phase_on_the_occupants_ring_moves_and_the_common_knock_is_no_move
title: K2's own readout equivalence, with records as the readout, is equality up to a common phase on the occupant's
 ring moves; the common knock is no move
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 21:47 Pacific: "Proceed". MSG sib 295 asks this seat to join
 side pass 16 to Def_APFPaper5_K2_ClosedBoundary with the records readout, as rows 567 and 568 did for the number.
 Under record 153 (the K2 readout follows Paper 5's route: readout equivalence by records). Imported: K2's readout
 equivalence (master, unchanged) and side pass 16 (carried beside this row).
status: PROVED (standard axioms).
statement: in words. Take side pass 16's moves on the chain's contexts of n held rings as the fragments of Paper 1's
 words at one boundary, every word defined, and the readout the phase-blind records the number out satisfies.
 1. K2's own readout equivalence (master Def_APFPaper5_K2_ClosedBoundary, unchanged) of two words is side pass 16's
    readout equivalence by records of their lists.
 2. So it holds exactly when the two words' actions differ by one power of i, the same at every number.
 3. The common knock (every ring knocked), as a Paper 1 word, is K2-readout-equivalent to no move.
note: What it does. Under record 153, it joins side pass 16 to the master's own K2 definition: K2's readout classes of
 the occupant's ring moves are their actions up to a common phase (the projective classes), and the common phase is
 record-null, as clause 24 asks. The complex unit is carried as the quarter turn, which every run commutes with
 (side pass 16, statement 2).
 What it does not do. A record here is any phase-blind proposition about the number (side pass 16's typing); that
 kept records (record 124) are exactly these is the Auditor's check. Every word defined is total evaluation, not
 the original continuation domain (Auditor 032). The moves are record 144's second half and an exchange of rings not
 ruled (Sib 293); an end that used them would add items unless derived. The words never spread one ring over two
 (row 572). It is one place: not the K2 end of record.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_SidePass16sMovesAsPaper1FragmentsAtOneBoundaryAWordAsItsListFirstMoveFirstAndTheRecordsItLeaves
import Theorems.Thm_APFOccupant_under_the_Paper_5_route_readout_equivalence_by_records_is_equality_up_to_a_common_phase_every_word_commutes_with_the_quarter_turn

set_option autoImplicit false

namespace APFOccupant.RecordsAtK2

open APFOccupant.Records

variable {n : ℕ}

theorem recordsLeft_apply (g : Unit) (w : APFPaper1.Continuation.WordFrom (RFrag n) g) (x : X n) :
    recordsLeft g w x = fun r => PhaseRecord r ∧ r (act (toList w.2) x) := rfl

theorem toList_append {a b c : Unit} (w : APFPaper1.Continuation.Word (RFrag n) a b)
    (u : APFPaper1.Continuation.Word (RFrag n) b c) : toList (w.append u) = toList u ++ toList w := by
  induction w with
  | nil => simp [toList, APFPaper1.Continuation.Word.append]
  | cons f w ih => simp [toList, APFPaper1.Continuation.Word.append, ih]

theorem toList_ofList (l : List (Move n)) : toList (ofList l) = l := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [ofList, toList_append, ih, toList]

/-- A Paper 1 word runs its first fragment first. -/
theorem first_fragment_first {a b : Unit} (f : Move n) (w : APFPaper1.Continuation.Word (RFrag n) a b) (x : X n) :
    act (toList (.cons (g := a) (h := a) f w)) x = act (toList w) (moveL f x) := by
  simp [toList, act_append, act]

theorem profiles_equal_iff (a b : X n) :
    ((fun r => PhaseRecord r ∧ r a) = fun r => PhaseRecord r ∧ r b) ↔ ∀ r, PhaseRecord r → (r a ↔ r b) := by
  constructor
  · intro h r hr
    have := congrFun h r
    simp only [eq_iff_iff] at this
    exact ⟨fun ha => (this.1 ⟨hr, ha⟩).2, fun hb => (this.2 ⟨hr, hb⟩).2⟩
  · intro h; funext r; apply propext
    exact ⟨fun ⟨hr, ha⟩ => ⟨hr, (h r hr).1 ha⟩, fun ⟨hr, hb⟩ => ⟨hr, (h r hr).2 hb⟩⟩

/-- **1. K2's own readout equivalence, with records as the readout, is side pass 16's readout equivalence.** -/
theorem k2_readout_by_records_is_pass_16s {a b : Unit} (W W' : APFPaper1.Continuation.Word (RFrag n) a b) :
    APFPaper5.K2.ReadoutEq (Raw := fun _ => X n) definedAlways recordsLeft W W' ↔
      ReadoutEqR (toList W) (toList W') := by
  constructor
  · intro h s p x r hr
    have e := (h () () (ofList p) (ofList s) x trivial trivial).2 trivial trivial
    rw [recordsLeft_apply, recordsLeft_apply] at e
    dsimp only [APFPaper1.Continuation.sandwich] at e
    rw [toList_append, toList_append, toList_append, toList_append, toList_ofList, toList_ofList] at e
    have e2 := (profiles_equal_iff _ _).1 e r hr
    simpa only [List.append_assoc] using e2
  · intro h g c P S x _ _
    refine ⟨Iff.rfl, fun _ _ => ?_⟩
    rw [recordsLeft_apply, recordsLeft_apply]
    dsimp only [APFPaper1.Continuation.sandwich]
    rw [toList_append, toList_append, toList_append, toList_append]
    refine (profiles_equal_iff _ _).2 fun r hr => ?_
    have e2 := h (toList S) (toList P) x r hr
    simpa only [List.append_assoc] using e2

/-- **2. So K2's readout by records identifies two words exactly when their actions differ by one common phase.** -/
theorem k2_readout_by_records_is_equality_up_to_a_common_phase {a b : Unit}
    (W W' : APFPaper1.Continuation.Word (RFrag n) a b) :
    APFPaper5.K2.ReadoutEq (Raw := fun _ => X n) definedAlways recordsLeft W W' ↔
      ∃ k : ℕ, ∀ x, act (toList W) x = iG ^ k • act (toList W') x := by
  rw [k2_readout_by_records_is_pass_16s, readoutEqR_iff]

/-- **3. The common knock, as a Paper 1 word, is K2-readout-equivalent to no move (record 153, item 2).** -/
theorem the_common_knock_is_no_move_at_k2 :
    APFPaper5.K2.ReadoutEq (Raw := fun _ => X n) definedAlways recordsLeft
      (ofList ((List.finRange n).map Move.knock)) (APFPaper1.Continuation.Word.nil ()) := by
  rw [k2_readout_by_records_is_pass_16s, toList_ofList]
  exact the_common_knock_is_no_move_by_records

end APFOccupant.RecordsAtK2
