/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_same_launch_has_sixteen_distinguishable_paid_futures_after_the_full_lap_and_four_after_storage
title: One common launch supplies a complete sixteen to four comparison at the same whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: One common launch supplies a complete sixteen to four comparison at the same whole price. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_paid_launch_has_two_product_preserving_closures_with_opposite_access_to_the_two_signs
import Theorems.Thm_APFSeeker_a_full_product_preserving_word_loses_separate_access_exactly_when_four_paid_profiles_suffice

set_option autoImplicit false

namespace Seeker.Product311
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

/-- Each product can be paired with every first sign. -/
theorem fill (z a : Signs) : ∃ b : Signs, times a b = decode z := by
  have all : ∀ u v : Signs, times v (false,false) = decode u ∨
      times v (false,true) = decode u ∨ times v (true,false) = decode u ∨
      times v (true,true) = decode u := by decide +kernel
  rcases all z a with h|h|h|h <;> exact ⟨_,h⟩

theorem census {C : NNReal} {hr : Respects C} {x base : Room} {w : Local}
    (p : paid C hr x w base) :
    ∃ W : Signs → Signs → Local,
      (∀ z a, ∃ s, paid C hr x (W z a) s ∧ s.1 = base.1 ∧
        reading s = decode z ∧ signAt s 0 = a ∧
        paid C hr x ((W z a).append lap) (lapEnd s) ∧
        paid C hr x ((W z a).append (storeWord none)) (stored none s)) ∧
      (∀ z a y b, future C x ((W z a).append lap) = future C x ((W y b).append lap) ↔
        z = y ∧ a = b) ∧
      (∀ z a y b, future C x ((W z a).append (storeWord none)) =
        future C x ((W y b).append (storeWord none)) ↔ z = y) ∧
      (∀ i s, paid C hr x i s → s.1 = base.1 →
        future C x (i.append lap) = future C x ((W (code s) (signAt s 0)).append lap)) := by
  have obtainOne (z a : Signs) :
      ∃ (v : Local) (s : Room), paid C hr x v s ∧ s.1 = base.1 ∧
        reading s = decode z ∧ signAt s 0 = a := by
    obtain ⟨b,h⟩ := fill z a
    obtain ⟨v,s,q,g,l,r,_⟩ := sixteen p a b
    exact ⟨v,s,q,g,by rw [multiply,l,r,h],l⟩
  choose W S take using obtainOne
  refine ⟨W,?_,?_,?_,?_⟩
  · intro z a
    obtain ⟨q,g,l,r⟩ := take z a
    exact ⟨S z a,q,g,l,r,(lapPaid q).1,(fixedPaid q).1⟩
  · intro z a y b
    obtain ⟨q,g,l,r⟩ := take z a
    obtain ⟨q',g',l',r'⟩ := take y b
    rw [(lapPaid q).2.2,(lapPaid q').2.2,complete q q' (g.trans g'.symm),
      two q q',l,l',r,r',Keep233.injective.eq_iff]
  · intro z a y b
    obtain ⟨q,g,l,_⟩ := take z a
    obtain ⟨q',g',l',_⟩ := take y b
    rw [(alternatives p).2.1 _ _ _ _ q q' g g',l,l',Keep233.injective.eq_iff]
  · intro i s q g
    obtain ⟨v,f,h,a⟩ := take (code s) (signAt s 0)
    rw [(lapPaid q).2.2,(lapPaid v).2.2,complete q v (g.trans f.symm),two q v,h,a,correct]
    exact ⟨rfl,rfl⟩

end Seeker.Product311
