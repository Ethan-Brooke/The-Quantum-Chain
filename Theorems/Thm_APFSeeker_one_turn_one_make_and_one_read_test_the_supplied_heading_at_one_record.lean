/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_one_turn_one_make_and_one_read_test_the_supplied_heading_at_one_record
title: One turn one make and one read test the supplied heading at one record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: One turn one make and one read test the supplied heading at one record. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToPresentTheServedRingsAndTheQuestionAtTheDestination

set_option autoImplicit false

namespace Seeker.Destination291

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Way278 (Distinction)
open APFPaper6.TurnRule3 (V3 Num4)
open APFTwoG (NumG)
open APFTwoG.TwoWays (Joint2 pairOf quarter jquarter)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open APFTwoG.Place (cpart)
open APFSib.TwentyNovember (countAt ticks)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}
open APFTwoG.MarkWorld (made kf)

theorem oneKey (k : Fin 3) (s : Bool) :
    APFTwoG.MarkWorld.resource k (question k s) = {(k+1,s)} := by
  simp [question,APFTwoG.MarkWorld.resource,Word.single,keptByFragments,APFTwoG.MarkWorld.keptFrag,kf]

theorem actualQuestion (rec : Rc → Bool) (k : Fin 3) (s : Bool) (q : NumG) :
    accepts rec k s q ↔ SideOpen s (relay q) := by
  constructor
  · rintro ⟨⟨_,x,⟨_,rfl⟩,_,⟨j,_⟩,_⟩,_⟩
    exact j
  · intro j
    refine ⟨⟨made (k+1) s (rec,relay q), (rec,relay q),⟨trivial,rfl⟩,
      made (k+1) s (rec,relay q),⟨j,rfl⟩,_,⟨?_,rfl⟩,rfl⟩,?_⟩
    · change (Function.update rec (k+1,s) true) (k+1,s) = true
      exact Function.update_self _ _ _
    · rw [oneKey]
      simp only [APFTwoG.MarkWorld.calibration,Finset.card_singleton,Nat.cast_one,APFTwoG.MarkWorld.cap]
      norm_num

theorem compare (d : Distinction C hr b u v x y) (rec : Rc → Bool) (k : Fin 3) :
    accepts rec k true (asOne x) ∧ ¬ accepts rec k false (asOne x) ∧
    ¬ accepts rec k true (asOne y) ∧ accepts rec k false (asOne y) := by
  simp only [actualQuestion]
  exact compareRelay d.1.2.2 d.2.1.2.2

theorem calibrated (d : Distinction C hr b u v x y) (rec : Rc → Bool) (k : Fin 3) :
    (accepts rec k true (asOne x) ↔ allowed C b u) ∧
    (accepts rec k true (asOne y) ↔ allowed C b v) := by
  have c := compare d rec k
  exact ⟨iff_of_true c.1 d.2.2.2.1.2.1,iff_of_false c.2.2.1 d.2.2.2.2.1⟩

end Seeker.Destination291
