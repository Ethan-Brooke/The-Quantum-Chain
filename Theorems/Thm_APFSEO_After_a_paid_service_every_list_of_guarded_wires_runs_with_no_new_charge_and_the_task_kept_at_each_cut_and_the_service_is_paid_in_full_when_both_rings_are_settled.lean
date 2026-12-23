/-
name: APFSEO_After_a_paid_service_every_list_of_guarded_wires_runs_with_no_new_charge_and_the_task_kept_at_each_cut_and_the_service_is_paid_in_full_when_both_rings_are_settled
title: After a paid service every list of guarded wires runs with no new charge and the task kept at each cut, and the service is paid in full when both rings are settled
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. start_active, one_active, all_prefixes, suffix_empty: every cut of every list.
 2. paid_iff: what is left to ask is that both rings are settled.
 3. bank_step, bank_list: what a list does to each ring.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AServiceThatIsLiveAndListsOfGuardedWiresAfterIt
import Theorems.Thm_APFSEO_On_a_ring_crossed_only_when_settled_five_of_its_nine_bits_are_needed_and_enough_to_tell_that_it_is_settled_and_once_it_may_be_crossed_early_all_nine_are_needed
import Definitions.Def_APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem start_active (p : paid C hr x w s) : Active C hr x w s :=
  ⟨weaken p,paid_lit p⟩

theorem paid_iff (p : Active C hr x w s) :
    paid C hr x w s ↔ held (bank s.2 0) ∧ held (bank s.2 1) := by
  constructor
  · intro hp
    exact ⟨hp.2.2.1.2.2 0,hp.2.2.1.2.2 1⟩
  · rintro ⟨a,b⟩
    have l := (Bool.and_eq_true _ _).mp p.2
    refine ⟨p.1.1,p.1.2.1,⟨p.1.2.2.1,?_,?_⟩,p.1.2.2.2⟩
    · intro i
      fin_cases i
      · exact l.1
      · exact l.2
    · intro j
      fin_cases j
      · exact a
      · exact b

theorem suffix_empty (l : List Lead) : charge (appendW l) = ∅ := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    change charge ((wireAt (gate f)).append (appendW l)) = _
    rw [charge_append,empty_alone,ih,Finset.empty_union]

theorem one_active (p : Active C hr x w s) (f : Lead) :
    Active C hr x (w.append (wireAt (gate f))) (runAt (gate f) s) := by
  have e : (runAt (gate f) s).2.1 = s.2.1 := listed_fixed _ _
  have h : lit (runAt (gate f) s).2 = true := by rw [ReentryStudy.lit,e]; exact p.2
  refine ⟨applyWire p.1 _ ?_,h⟩
  have a := (Bool.and_eq_true _ _).mp h
  intro i
  fin_cases i
  · exact a.1
  · exact a.2

theorem all_prefixes (p : Active C hr x w s) (l : List Lead) :
    Executes step (appendW l) s (actW s l) ∧
    Active C hr x (w.append (appendW l)) (actW s l) := by
  induction l generalizing s w with
  | nil =>
    change _ ∧ Active C hr x (w.append (.nil gTwo)) s
    rw [Word.append_nil]
    exact ⟨rfl,p⟩
  | cons f l ih =>
    obtain ⟨run,h⟩ := ih (one_active p f)
    rw [Word.append_assoc] at h
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,run⟩,h⟩

theorem bank_step (z : Room) (h : lit z.2 = true) (i j : Fin 2) (b : Bool) :
    bank (runAt (gate (wire i b)) z).2 j =
      if i = j then move b (bank z.2 j) else bank z.2 j := by
  change bank (runWire WireCheck.G.dims (gate (wire i b)) z.2) j = _
  rw [guarded_reads _ _ h]
  cases b
  · exact refresh_reads _ _ _
  · exact feedback_reads _ _ _

theorem bank_list (p : Active C hr x w s) (i j : Fin 2) (l : List Bool) :
    bank (actW s (l.map (wire i))).2 j =
      if i = j then trace (bank s.2 j) l else bank s.2 j := by
  induction l generalizing s w with
  | nil => simp [actW,trace]
  | cons b l ih =>
    change bank (actW (runAt (gate (wire i b)) s) (l.map (wire i))).2 j = _
    rw [ih (one_active p _),bank_step s p.2]
    split <;> rfl

end CompletionStudy
