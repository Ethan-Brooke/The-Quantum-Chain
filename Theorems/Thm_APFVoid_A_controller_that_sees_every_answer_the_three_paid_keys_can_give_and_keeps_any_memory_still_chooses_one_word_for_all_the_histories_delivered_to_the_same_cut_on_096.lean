/-
name: APFVoid_A_controller_that_sees_every_answer_the_three_paid_keys_can_give_and_keeps_any_memory_still_chooses_one_word_for_all_the_histories_delivered_to_the_same_cut_on_096
title: A controller that sees every answer the three paid keys can give and keeps any memory still chooses one word for all the histories delivered to the same cut on 096
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 delivered, carry, samePath, every, edge, recover.
note: No physical controller is given. The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp

set_option autoImplicit false

noncomputable section

namespace Astra.Watch052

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

open Divide047 (profile)

open APFB01 (PhysicalState)

open RouteRim096 (Rim level)

open Common048 (drift)

theorem delivered : Cut done where
  reached p := ⟨_,(Lone096.endAt p).1,rfl⟩
  fee p := (Lone096.endAt p).2
  same p q := (Divide047.paid _ _ _).mpr (Balance046.threeSame p q)
  wipe := Reuse047.lost

theorem carry {C : NNReal} {u v : W} (h : point C u=point C v) (w : W) :
    point C (u.append w)=point C (v.append w) := by
  apply (Divide047.paid _ _ _).mpr
  intro g z
  rw [Word.append_assoc,Word.append_assoc]
  exact (Divide047.paid _ _ _).mp h (w.append z)

theorem samePath {M : Type} (choose : Rule M) (start : M) {u v : W}
    (h : point 1 u=point 1 v) (n : ℕ) :
    route choose start u n=route choose start v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [route,ih,carry h]

variable {x : Tape → W}

theorem every (X : Cut x) {w : W} (h : accepted x w) (p : Tape) :
    InClass 1 gTwo source ⟨gTwo,(x p).append w⟩ ∧ charge w ⊆ keys ∧
    charge ((x p).append w)=keys := by
  obtain ⟨q,a⟩ := h
  have t := ((Divide047.paid _ _ _).mp (X.same q p) w).mp a
  obtain ⟨s,e,_⟩ := X.reached p
  have b := ((LiveRounds096.scope e (X.fee p) 1 three.ge (by rw [three];norm_num) w).mp t).2
  exact ⟨t,b,by rw [charge_append,X.fee,Finset.union_eq_left.mpr b]⟩

theorem edge (X : Cut x) {w : W} (h : accepted x w) (k : ¬writes w) (p : Tape) :
    ∃ (s : Room) (a b : V3), Executes step ((x p).append w) source s ∧ Rim s.1.2 a b ∧
      level a=level (diagonal (R p))+drift true w ∧
      level b=level (diagonal (-(S p:ℤ)))-drift false w := by
  obtain ⟨s,e⟩ := (every X h p).1.1
  obtain ⟨y,i,j⟩ := (executes_append step _ _ _ _).mp e
  obtain ⟨z,l,m⟩ := X.reached p
  rw [(Seeker.Pair083.reached83 _ i).symm.trans (Seeker.Pair083.reached83 _ l)] at j
  have r := Order047.edgeOf p
  rw [←m] at r
  obtain ⟨a,b,t⟩ := Common048.motion w j k r
  exact ⟨s,a,b,e,t⟩

theorem recover (X : Cut x) {w : W} (h : accepted x w) (k : ¬writes w)
    (p q : Tape) (u : point 2 ((x p).append w)=point 2 ((x q).append w)) :
    p.length=q.length ∧ val p=val q := by
  obtain ⟨_,_,_,e,r,a,b⟩ := edge X h k p
  obtain ⟨_,_,_,f,t,c,d⟩ := edge X h k q
  have i := Common048.sees e f (every X h p).2.2 (every X h q).2.2 u r t
  have j := Common048.sees f e (every X h q).2.2 (every X h p).2.2 u.symm t r
  have l := Flight047.coordinates p
  have m := Flight047.coordinates q
  simp only [level,diagonal] at i j a b c d
  unfold Flight047.height at l m
  omega

end Astra.Watch052
