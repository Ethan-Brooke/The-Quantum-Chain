/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06_on_words
title: The still world meets the proposed form of the reduced B06 on words, and no word moves any raw state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: Every statement is about the SUPPLIED still world (and, in the last file, the SUPPLIED mark world). Nothing is
 derived from the inputs. The form of the reduced B06 is the proposed form on file, PROPOSED_NOT_CERTIFIED. Theorem
 names are kept as in the mark world's files; here they are said of the still world, in namespace APFOne.StillWorld.
statement: in words.
 1. A closed word that keeps no record changes no distinction of its context, and the form on words holds.
 2. No word, protocol or not, moves any raw state; so no word changes how any distinction reads. This takes the place
    of the mark world's theorem that a protocol keeping a record changes what is recorded.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_on_words
import Theorems.Thm_APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- A word that begins and ends in a context and keeps no record changes how no distinction of that
context's domain reads. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context (g : Fin 3)
    (W : Word Fr g g) (x y : St)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag g W = ∅) (hex : Executes step W x y)
    (f : APFB01.PhysicalState (InClass g) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g)) :
    f (APFB01.physicalClass (InClass g) y) = f (APFB01.physicalClass (InClass g) x) := by
  obtain ⟨d, rfl⟩ := hf
  have h : y.1 = x.1 := a_word_that_keeps_no_record_leaves_the_records g W hk x y hex
  show d.val y = d.val x
  rcases d.property with e | e
  · rw [e]
    show y.1 (g, true) = x.1 (g, true)
    rw [h]
  · rw [e]
    show y.1 (g, false) = x.1 (g, false)
    rw [h]

/-- The place with three marks meets the form proposed for all eleven sentences of the reduced B06. -/
theorem the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words :
    APFB06.AmendedB06_20261118_proposed_on_words (Record := fun _ => Rc) step resource calibration
      cap (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      (actualJoint each_distinction_respects) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ _ => True) (fun _ => 1) :=
  ⟨the_mark_world_meets_the_proposed_form_of_the_reduced_B06, keeping_no_record_costs_nothing,
    fun g W x y hk hex f hf =>
      a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context g W x y hk hex f hf⟩

/-- Nothing moves in this world: every word, protocol or not, runs only from a raw state to itself. -/
theorem no_word_moves_any_raw_state : ∀ {g h : Fin 3} (W : Word Fr g h) (x y : St),
    Executes step W x y → y = x
  | _, _, Word.nil _, x, y, h => by
      have e : x = y := h
      exact e.symm
  | _, _, @Word.cons _ _ _ _ _ f w, x, y, h => by
      obtain ⟨y1, hy1, hrest⟩ := h
      have e1 : y1 = act f x := hy1.2
      have ih := no_word_moves_any_raw_state w y1 y hrest
      rw [ih, e1]
      cases f <;> rfl

/-- So no word changes how any distinction of any context's domain reads. -/
theorem no_word_changes_any_distinction (g h : Fin 3) (W : Word Fr g h) (x y : St)
    (hex : Executes step W x y) (f : APFB01.PhysicalState (InClass g) → Bool) :
    f (APFB01.physicalClass (InClass g) y) = f (APFB01.physicalClass (InClass g) x) := by
  rw [no_word_moves_any_raw_state W x y hex]

end APFOne.StillWorld
