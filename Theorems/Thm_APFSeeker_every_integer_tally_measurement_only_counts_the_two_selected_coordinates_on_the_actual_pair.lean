/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_every_integer_tally_measurement_only_counts_the_two_selected_coordinates_on_the_actual_pair
title: The integer tally probability is half the number of selected coordinates after every represented run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The integer tally probability is half the number of selected coordinates after every represented run. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_bounded_self_adjoint_two_ring_Gaussian_integer_effect_is_a_diagonal_selection
import Theorems.Thm_APFSeeker_knocks_and_exchanges_keep_the_size_two_of_each_actual_singleton_entry

set_option autoImplicit false

namespace Seeker.Prediction312
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix

theorem diagonalScore (x : Fin 2 → GaussianInt) (h : ∀ i, star (x i) * x i = 2)
    (E : Matrix (Fin 2) (Fin 2) GaussianInt) (a : E 0 1 = 0) (b : E 1 0 = 0) :
    readZ x E = 2 * ((E 0 0).re + (E 1 1).re) := by
  have aux (i : Fin 2) (c : GaussianInt) : star (x i) * (c * x i) = c * 2 := by
    rw [mul_left_comm, h]
  simp only [readZ,scoreZ,dotProduct,mulVec,Fin.sum_univ_two,Pi.star_apply,a,b,
    zero_mul,zero_add,add_zero,aux]
  simp [mul_two]
  ring

theorem halfTrace (x : Fin 2 → GaussianInt) (h : ∀ i, star (x i) * x i = 2)
    (e : TalEf 2) : readQ x e.val =
      (((e.val 0 0).re : ℚ) + (e.val 1 1).re) / 2 := by
  obtain ⟨a,b,_⟩ := selection e
  have d : sizeZ x = 4 := by
    rw [sizeZ,diagonalScore x h 1 (by simp) (by simp)]
    norm_num
  rw [readQ,d,diagonalScore x h e.val a b]
  push_cast
  ring

theorem fixedOdds (s : Room) (r : List (RMove 2)) (M : TalMs 2) (i : Fin M.1) :
    let E := (M.2.1 i).val
    (tallyFragment 2).weight ((tallyProcesses 2).act r ⟨num s.2,nonzero s⟩) (M.2.1 i) =
      (((E 0 0).re : ℝ) + (E 1 1).re) / 2 := by
  intro E
  change (readQ (ractZ r *ᵥ num s.2) E : ℝ) = _
  rw [halfTrace _ (equalSize s r) (M.2.1 i)]
  push_cast
  rfl

end Seeker.Prediction312
