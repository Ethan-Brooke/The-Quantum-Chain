/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_every_installed_reverse_fixes_both_original_feedback_forms_even_when_the_forward_word_is_charged
title: A reverse on all original raw forms forces exact identity on both feedback cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: A reverse on all original raw forms forces exact identity on both feedback cells. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_wire_that_can_leave_a_feedback_cell_blank_must_copy_it_if_its_place_is_missing

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem high (a b : Bool) (e : (a || !b) = false) : b = true := by
  cases b <;> simp_all

theorem fixed {p q : LocalWord} {C : NNReal}
    (rev : IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step p q) {x y : Room} (fwd : Executes step p x y) :
    x.2.2 0 = y.2.2 0 ∧ x.2.2 9 = y.2.2 9 := by
  obtain ⟨_,freeQ,f,g,runs,back,inv,_⟩ := rev
  have zero := Raw280.emptyOf q freeQ
  have miss (i : Fin 2) : inrE gTwo i ∉ charge q := by rw [zero]; exact Finset.notMem_empty _
  have undo (z : Room) : Executes step q (f z) z := (back (f z) z).mpr (inv z).symm
  let z : Room := (x.1,(fun _ => .blank),fun _ => .blank)
  rw [(runs x y).mp fwd]
  constructor
  · exact copy 0 0 (fun m => high (value (m.1 0)) (value (m.2 0)))
      (by change (false || !value ((pin 0).2 0)) = false; simp only [pin]; split <;> first | rfl | contradiction)
      (miss 0) (undo z) (undo x) rfl
  · exact copy 1 9 (fun m => high (value (m.1 1)) (value (m.2 9)))
      (by change (false || !value ((pin 9).2 9)) = false; simp only [pin]; split <;> first | rfl | contradiction)
      (miss 1) (undo z) (undo x) rfl

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v w : LocalWord} {x y s : Room}

theorem noRaw (d : Distinction C hr b u v x y) (h : served C hr b w s (0,0))
    (p q : LocalWord) (path : Executes step p x s ∨ Executes step p y s) :
    ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step p q := by
  intro rev
  rcases path with left|right
  · have old : value (x.2.2 9) = true := congrArg Prod.fst d.1.2.2.2
    have new : value (s.2.2 9) = false := congrArg Prod.fst h.2.2.2
    rw [(fixed rev left).2,new] at old
    contradiction
  · have old : value (y.2.2 0) = true := congrArg Prod.fst d.2.1.2.2.1
    have new : value (s.2.2 0) = false := congrArg Prod.fst h.2.2.1
    rw [(fixed rev right).1,new] at old
    contradiction

theorem noHold (d : Distinction C hr b u v x y) (h : served C hr b w s (0,0))
    (p : LocalWord) (path : Executes step p x s ∨ Executes step p y s)
    {ι T : Type*} (reads : T → Room → Bool) (dist : ι → T) (G : ι → ι → ℝ)
    (sigma : Equiv.Perm ι) (flip : ι → Bool) :
    ¬IsHoldWord (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step p reads dist G sigma flip := by
  rintro ⟨_,_,q,rev⟩
  exact noRaw d h p q path rev

end Seeker.Own281
