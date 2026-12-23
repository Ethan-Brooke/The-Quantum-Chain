/-
name: APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike
title: On two held banks the usual sign changes at every common knock and the mirror never does, and a sign that must change at each is one that either single knock changes alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fromHeld, paid, responses, readings, changesIff, mirrorFails: asked by paid questions at three units.
note: Both signs can be asked for. That the one is what is held is not shown. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
import Theorems.Thm_APFVoid_On_096_neither_of_the_two_banks_can_be_moved_by_both_of_the_later_single_knocks_whatever_word_was_run_before_and_any_run_of_double_knocks_can_be_cleared_with_no_meeting
import Definitions.Def_APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks

set_option autoImplicit false

noncomputable section

namespace Astra.ReadTurn096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open TwoInputs096 (Phase Pair lamp)

open EmissionMultiplicity (source W)

open NativeGuard096 (Data data ask law fee)

open Banks096 (held bank trial onBoth)

theorem fromHeld (s : Room) (p : Pair) (h : held s p) : read s=p := by
  have k (x : Phase) : fromGates (eight x 3) (eight x 7)=x := by fin_cases x <;> rfl
  have a : data s 4=eight p.1 3 :=
    (Seeker.Timed150.rawGate 0 3 _).trans (congrFun (congrArg Prod.snd h.1) 3)
  have b : data s 8=eight p.1 7 :=
    (Seeker.Timed150.rawGate 0 7 _).trans (congrFun (congrArg Prod.snd h.1) 7)
  have c : data s 13=eight p.2 3 :=
    (Seeker.Timed150.rawGate 1 3 _).trans (congrFun (congrArg Prod.snd h.2) 3)
  have d : data s 17=eight p.2 7 :=
    (Seeker.Timed150.rawGate 1 7 _).trans (congrFun (congrArg Prod.snd h.2) 7)
  rw [read,phases,a,b,c,d,k,k]

theorem paid (p : Pair) (n : ℕ) (f : Pair → Bool) (b : Bool) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,offered p n f b⟩ ↔ f (onBoth^[n] p)=b ∧ 3≤cap C gTwo := by
  have a := Banks096.turns p n
  have eq := fromHeld _ _ a.2.2.2
  have cost : charge (offered p n f b)=keys := by
    rw [offered,askFor,charge_append,a.2.1,Finset.union_eq_left.mpr (fee _ _)]
  rw [Banks096.price cost]
  apply and_congr_left; intro _
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨s,past,k⟩ := (executes_append step _ _ _ _).mp h
    rw [(Seeker.Pair083.reached83 _ past).symm.trans (Seeker.Pair083.reached83 _ a.1)] at k
    have r : (f (read (bank p n))==b)=true := ((law _ _ _ _).mp k).1
    rwa [eq,beq_iff_eq] at r
  · intro h
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,a.1,(law _ _ _ _).mpr ⟨?_,rfl⟩⟩⟩
    change (f (read (bank p n))==b)=true
    rw [eq,h,beq_self_eq_true]

theorem responses (x y : Phase) :
    lamp (onBoth (x,y))=(!lamp (x,y)) ∧
    mirror (onBoth (x,y))=mirror (x,y) ∧
    mirror (x+1,y)=(!mirror (x,y+1)) ∧
    mirror (x,y+2)=(!mirror (x,y)) ∧ lamp (x,y+2)=(!lamp (x,y)) := by
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem readings (p : Pair) (n : ℕ) (C : NNReal) (ok : 3≤cap C gTwo) :
    let q := onBoth^[n] p
    InClass C gTwo source ⟨gTwo,offered p n lamp (lamp q)⟩ ∧
    InClass C gTwo source ⟨gTwo,offered p (n+1) lamp (!lamp q)⟩ ∧
    InClass C gTwo source ⟨gTwo,offered p n mirror (mirror q)⟩ ∧
    InClass C gTwo source ⟨gTwo,offered p (n+1) mirror (mirror q)⟩ := by
  intro q
  have h := responses q.1 q.2
  rw [paid,paid,paid,paid,Function.iterate_succ_apply']
  exact ⟨⟨rfl,ok⟩,⟨h.1,ok⟩,⟨rfl,ok⟩,h.2.1,ok⟩

/-- Sib's yes/no test, expressed directly in the actual admission relation. -/
theorem changesIff (f : Pair → Bool) (rev : ∀ x y : Phase, f (x,y+2)=(!f (x,y)))
    (C : NNReal) (ok : 3≤cap C gTwo) :
    (∀ p : Pair, InClass C gTwo source ⟨gTwo,offered p 1 f (!f p)⟩) ↔
      ∀ x y : Phase, f (x+1,y)=f (x,y+1) := by
  have two (x : Phase) : x+1+1=x+2 := by fin_cases x <;> rfl
  constructor
  · intro h x y
    have k : f (x+1,y+1+1)=(!f (x,y+1)) := ((paid _ _ _ _ _).mp (h (x,y+1))).1
    rw [two,rev] at k
    exact Bool.not_inj k
  · rintro h ⟨x,y⟩
    rw [paid]
    refine ⟨?_,ok⟩
    change f (x+1,y+1)=(!f (x,y))
    rw [h,two,rev]

theorem mirrorFails (C : NNReal) (p : Pair) :
    ¬ InClass C gTwo source ⟨gTwo,offered p 1 mirror (!mirror p)⟩ := by
  rw [paid]
  intro h
  have same := (responses p.1 p.2).2.1
  have e : mirror p=(!mirror p) := same.symm.trans h.1
  cases k : mirror p <;> rw [k] at e <;> contradiction

end Astra.ReadTurn096
