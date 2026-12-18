/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_same_crossed_room_is_reached_with_every_mark_read_before_the_grid_path
title: The ordered mark path may run before the grid path at the same exact charge
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The ordered mark path may run before the grid path at the same exact charge. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_native_schedules_can_be_exchanged_without_deleting_a_positive_read

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem marksFirst (u v : W) {x y a b z : Room}
    (g : Executes step u x a) (m : Executes step v y b)
    (p : Executes step (splice u v) (mix x y) z) :
    let mp := markPath gTwo.1 v
    let gp := gridPath gTwo.2 u
    let q : Room := (shift^[turns v] x.1,b.2)
    Executes step mp (mix x y) q ∧ Executes step gp q z ∧
    Executes step (mp.append gp) (mix x y) z ∧
    charge (mp.append gp) = charge (splice u v) := by
  intro mp gp q
  have e : Executes step mp (mix x y) q := marksGo _ v m x.1
  obtain ⟨F,r,_⟩ := gridGo gTwo.2 u g b.2
  obtain ⟨G,s,_⟩ := gridGo gTwo.2 u g y.2
  have eq : F = G := WordGrid138.sameGrid gp (x := (x.1,b.2)) (y := (x.1,y.2)) rfl r s
  subst G
  have first : Executes step (splice u v) (mix x y) (shift^[turns v] F,b.2) :=
    (executes_append step _ _ _ _).mpr ⟨_,s,marksGo _ v m F⟩
  have h : z = (shift^[turns v] F,b.2) :=
    (Pair083.reached83 _ p).symm.trans (Pair083.reached83 _ first)
  subst z
  have l : Executes step gp q (shift^[turns v] F,b.2) := move (turns v) gp r
  refine ⟨e,l,(executes_append step _ _ _ _).mpr ⟨_,e,l⟩,?_⟩
  rw [charge_append,(ledger _ _).1]
  exact Finset.union_comm _ _

theorem profile (C : NNReal) {u v : W} {a b z : Room}
    (h : balance u v a b z) :
    cls C z = cls C (mix a b) ∧
    ∀ w : WordFrom Fr gTwo, InClass C gTwo z w ↔ InClass C gTwo (mix a b) w := by
  have c : cls C z = cls C (mix a b) :=
    (sameClass C _ z).symm.trans ((congrArg (cls C) h).trans (sameClass C _ _))
  have k : InClass C gTwo z = InClass C gTwo (mix a b) :=
    congrArg (Quot.lift (InClass C gTwo) (fun _ _ e => e)) c
  exact ⟨c,fun w => (congrFun k w).to_iff⟩

end Seeker.Cross261
