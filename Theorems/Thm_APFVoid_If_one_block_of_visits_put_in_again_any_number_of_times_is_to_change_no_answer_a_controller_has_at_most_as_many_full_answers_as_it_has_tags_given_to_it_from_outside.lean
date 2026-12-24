/-
name: APFVoid_If_one_block_of_visits_put_in_again_any_number_of_times_is_to_change_no_answer_a_controller_has_at_most_as_many_full_answers_as_it_has_tags_given_to_it_from_outside
title: If one block of visits put in again any number of times is to change no answer, a controller has at most as many full answers as it has tags given to it from outside
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 length, stable, found, menu, bound, impossible.
note: What would supply the tag is not said. The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AHistoryWithABlockPutInAgainAndATagFromOutsideThatPicksTheWord
import Theorems.Thm_APFVoid_A_controller_that_sees_every_answer_the_three_paid_keys_can_give_and_keeps_any_memory_still_chooses_one_word_for_all_the_histories_delivered_to_the_same_cut_on_096
import Definitions.Def_APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts

set_option autoImplicit false

noncomputable section

namespace Astra.Memory052

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Watch052 (Cut accepted every recover)

open APFB01 (PhysicalState)

open Divide047 (profile)

variable {M : Type} {x : Tape → W}

theorem length (s p : Tape) (i : ℕ) : (pad s p i).length=p.length+s.length*i := by
  induction i with
  | zero => simp [pad]
  | succ i ih => rw [pad,List.length_append,ih,Nat.mul_succ];omega

theorem stable {s : Tape} {tag : Tape → M} {actOn : M → W}
    (e : hides x s tag actOn) (p : Tape) (i : ℕ) :
    read x tag actOn (pad s p i)=read x tag actOn p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad,e,ih]

variable [Fintype M]

/-- Give the controller an arbitrary outside tag. Among at most m+1
    copies (including zero), an action on a repeated tag must write. -/
theorem found (X : Cut x) {s : Tape} (hs : 0<s.length)
    {tag : Tape → M} {actOn : M → W} (go : ∀ p, accepted x (actOn (tag p)))
    (e : hides x s tag actOn) (p : Tape) :
    ∃ i : Fin (Fintype.card M+1), writes (actOn (tag (pad s p i.val))) := by
  let f : Fin (Fintype.card M+1) → M := fun i => tag (pad s p i.val)
  obtain ⟨i,j,n,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i,?_⟩
  by_contra k
  have a := (stable e p i.val).trans (stable e p j.val).symm
  unfold read at a
  change tag (pad s p i.val)=tag (pad s p j.val) at eq
  rw [←eq] at a
  have b := (recover X (go _) k _ _ a).1
  rw [length,length] at b
  exact n (Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel b)))

/-- Every output lies in the image of one fixed input under the menu of m words. -/
theorem menu (X : Cut x) {s : Tape} (hs : 0<s.length)
    {tag : Tape → M} {actOn : M → W} (go : ∀ p, accepted x (actOn (tag p)))
    (e : hides x s tag actOn) (q p : Tape) :
    ∃ i : M, read x tag actOn p=point 2 ((x q).append (actOn i)) := by
  obtain ⟨i,k⟩ := found X hs go e p
  refine ⟨tag (pad s p i.val),?_⟩
  exact (stable e p i.val).symm.trans (X.wipe _ q _ (every X (go _) q).2.1 k 2)

theorem bound (X : Cut x) {s : Tape} (hs : 0<s.length)
    {tag : Tape → M} {actOn : M → W} (go : ∀ p, accepted x (actOn (tag p)))
    (e : hides x s tag actOn) {I : Type} [Fintype I] (sample : I → Tape)
    (distinct : Function.Injective (fun i => read x tag actOn (sample i))) :
    Fintype.card I ≤ Fintype.card M := by
  choose f hf using fun i => menu X hs go e [] (sample i)
  apply Fintype.card_le_of_injective f
  intro i j k
  apply distinct
  exact (hf i).trans (by rw [k];exact (hf j).symm)

/-- Asking to retain all the experimentally available signed answers is
    enough. No assumption about what addition should mean in the output. -/
theorem impossible (X : Cut x) {s : Tape} (hs : 0<s.length)
    {tag : Tape → M} {actOn : M → W} (go : ∀ p, accepted x (actOn (tag p)))
    (e : hides x s tag actOn) :
    ¬ ∀ p q, read x tag actOn p=read x tag actOn q → val p=val q := by
  intro keep
  let m := Fintype.card M
  let f : Fin (m+1) → Tape := fun i => Balance046.form m i.val
  have good (i) : val (f i)=(i.val:ℤ) := (Balance046.shown m _ (by omega) (by omega)).2
  have b := bound X hs go e f (by
    intro i j h
    have a := keep (f i) (f j) h
    rw [good,good] at a
    exact Fin.ext (by omega))
  rw [Fintype.card_fin] at b
  exact (Nat.not_succ_le_self m) b

end Astra.Memory052
