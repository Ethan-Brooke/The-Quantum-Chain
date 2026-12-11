/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_a_written_grid_entry_persists_and_a_common_successful_word_preserves_agreement_of_books_and_marks
title: A written grid entry persists, and a common successful word preserves agreement of books and marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 b6818f782d90eabba1052c949b10543ae904a9b5a16450aa4aea3364262a82ff; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 510.
status: CARRIED. Every declaration and proof below this header is the Seeker's own; only this header is added, and
 one local name in memoryStep's first pattern, a single capital letter, is renamed Xu, for the gate's word rule.
 Nothing else is changed. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. In the quarter-turn one world alone: (memoryStepQ, persistent) a true grid entry persists
 under every executed word; (memoryStep, memoryRun) a word executed successfully on two states with equal books and
 marks leaves them equal; (excludesBlank) such a word excludes the blank. The Seeker's scope: world-level
 invariants of retention and agreement, not the full profile merger.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker · Occurrence and the same-word boundary · 8 December 2026.
Ported from the checked ReachWord and DownstreamProfile proofs using only
the original quarter-turn world. This says nothing about failed trials.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.Quarter (StQ stepQO actQO)
namespace APFOne.RetainedEntries

theorem memoryStepQ {g h : Ctx} (f : Fr g h) (x : StQ g) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : (actQO f x).1.1.1 k = true := by
  have up (j : TiedGrid.Rc) : Function.update x.1.1.1 j true k = true := by
    by_cases e : k = j
    · subst k; exact Function.update_self ..
    · rw [Function.update_of_ne e,a]
  cases f with
  | marks | knockBoth => exact a
  | grid _ t =>
    cases t with
    | mk | mkPair => exact up _
    | tick1 | tick2 | rd | rdPair => exact a

theorem persistent {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : y.1.1.1 k = true := by
  induction w with
  | nil => cases run; exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    exact ih tail (memoryStepQ f _ _ a)



theorem memoryStep {g h : Ctx} (f : Fr g h) {x y : StQ g} (same : x.1.1.1 = y.1.1.1 ∧ x.2 = y.2) :
    (actQO f x).1.1.1 = (actQO f y).1.1.1 ∧ (actQO f x).2 = (actQO f y).2 := by
  rcases x with ⟨⟨⟨bx,X⟩,Xu,V⟩,mx⟩
  rcases y with ⟨⟨⟨byy,Y⟩,R,S⟩,myy⟩
  change bx = byy ∧ mx = myy at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | marks _ k => cases k <;> exact ⟨rfl,rfl⟩
  | knockBoth => exact ⟨rfl,rfl⟩
  | grid _ k => cases k <;> exact ⟨rfl,rfl⟩

theorem memoryRun {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {u v : StQ h}
    (same : x.1.1.1 = y.1.1.1 ∧ x.2 = y.2) (a : Executes stepQO w x u) (b : Executes stepQO w y v) :
    u.1.1.1 = v.1.1.1 ∧ u.2 = v.2 := by
  induction w with
  | nil => cases a; cases b; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,leftRun⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rightRun⟩ := b
    exact ih (memoryStep f same) leftRun rightRun



theorem excludesBlank {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) (blank : StQ h) (absent : blank.1.1.1 k = false) :
    y ≠ blank := by
  intro e
  subst y
  exact Bool.false_ne_true (absent.symm.trans (persistent w run k a))

end APFOne.RetainedEntries
