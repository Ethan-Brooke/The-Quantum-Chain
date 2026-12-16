/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_an_arbitrary_eight_bit_dictionary_for_all_settings_is_a_permutation
title: Recovering the before and after readings forces one common state bijection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Pass 186 gave the width bound. Here the decoder of the 256 states may initially be arbitrary.
statement: One fixed decoder, even with separate loading maps at each input, must intertwine both update maps. An individual-mark reading forces a permutation of marks.
-/
import Theorems.Thm_APFSeeker_one_active_source_recovers_every_connection_of_an_arbitrary_cross

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


/-- No assumed injectivity of the code, compatibility of the loads for the two
    inputs, or clause about the internal names of the coding states. -/
theorem conjugate (w : Net 8) (code : Bool → Gates → Gates) (d : Gates → Gates)
    (start : ∀ a x, d (code a x) = x)
    (next : ∀ a x, d (APFSib.EightMarks.step w a (code a x)) = eightStep a x) :
    ∃ f : Equiv.Perm Gates, (∀ z, f z = d z) ∧
      (∀ a x, code a x = f.symm x) ∧
      ∀ a z, f (APFSib.EightMarks.step w a z) = APFSib.EightMarks.step e4Net a (f z) := by
  have onto : Function.Surjective d := fun z => ⟨code false z,start false z⟩
  let f := Equiv.ofBijective d ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  have back (a : Bool) (x : Gates) : code a x = f.symm x := by
    apply f.injective
    rw [f.apply_symm_apply]
    exact start a x
  refine ⟨f,fun _ => rfl,back,?_⟩
  intro a z
  have eq := next a (f z)
  rw [back,f.symm_apply_apply] at eq
  rw [e4Net_step_is_eightStep]
  exact eq

/-- Recovering each original address through a single fixed mark determines a
    permutation. The candidate can use any number of incoming sources. -/
theorem individual (w : Net 8) (code : Bool → Gates → Gates) (name : Fin 8 → Fin 8)
    (start : ∀ a x i, code a x (name i) = x i)
    (next : ∀ a x i, APFSib.EightMarks.step w a (code a x) (name i) = eightStep a x i) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∧ ∀ i, (w i).card = 2 := by
  have inj : Function.Injective name := by
    intro i j e
    let x : Gates := fun k => decide (k = i)
    have eq : x i = x j := by rw [← start false x i,← start false x j,e]
    have : x j = true := eq.symm.trans (by simp [x])
    exact (of_decide_eq_true this).symm
  let τ := Equiv.ofBijective name ⟨inj,Finite.surjective_of_injective inj⟩
  have loadEq (a : Bool) (x : Gates) : x ∘ τ.symm = code a x := by
    funext i
    obtain ⟨j,rfl⟩ := τ.surjective i
    rw [Function.comp_apply,τ.symm_apply_apply]
    exact (start a x j).symm
  have selected := recover w τ (fun s i => by rw [loadEq]; exact next _ _ i)
  exact ⟨⟨τ.symm,selected.1⟩,selected.2⟩

end Seeker.Arity187
