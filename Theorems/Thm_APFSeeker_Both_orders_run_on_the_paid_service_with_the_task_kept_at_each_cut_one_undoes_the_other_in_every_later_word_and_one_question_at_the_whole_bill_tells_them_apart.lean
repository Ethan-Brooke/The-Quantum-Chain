/-
name: APFSeeker_Both_orders_run_on_the_paid_service_with_the_task_kept_at_each_cut_one_undoes_the_other_in_every_later_word_and_one_question_at_the_whole_bill_tells_them_apart
title: Both orders run on the paid service with the task kept at each cut, one undoes the other in every later word, and one question at the whole bill tells them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. trace, prefix_ok, performed: each cut and each end.
 2. undone: the one after the other is as if nothing had been done.
 3. distinction: gate three.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoOrdersAsFreeWiresOnTheSecondRing
import Theorems.Thm_APFSeeker_Two_orders_of_the_same_thirteen_events_with_crossings_in_the_same_places_and_the_same_gates_tried_bring_a_ring_one_quarter_turn_on_and_one_quarter_turn_back
import Definitions.Def_APFSeeker_TwoOrdersOfThirteenEventsOnARingAndWhatIsCountedAlongThem

set_option autoImplicit false

namespace Order363

open CausalOrder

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

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem trace (p : Active C hr x w s) (l : List ℕ) :
    let t := actW s (l.map instr)
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = run l (bank s.2 1) := by
  induction l generalizing s w with
  | nil => exact ⟨rfl,rfl⟩
  | cons k l ih =>
    obtain ⟨a,d⟩ := ih (one_active p (instr k))
    have u : bank (runAt (gate (instr k)) s).2 0 = bank s.2 0 ∧
        bank (runAt (gate (instr k)) s).2 1 = Order363.change (bank s.2 1) k := by
      by_cases e : k = 0
      · subst k
        exact ⟨bank_step s p.2 1 0 true, bank_step s p.2 1 1 true⟩
      · rw [instr,Order363.change,if_neg e,if_neg e]
        exact masked p (selectG k)
    rw [u.2] at d
    exact ⟨a.trans u.1,d⟩

theorem prefix_ok (p : paid C hr x w s) (b : Bool) (j : ℕ) :
    let l := (program b).take j
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) t ∧ bank t.2 0 = bank s.2 0 ∧
    bank t.2 1 = run ((order b).take j) (bank s.2 1) := by
  intro l t
  obtain ⟨a,d⟩ := all_prefixes (start_active p) l
  refine ⟨a,suffix_empty _,d,?_⟩
  dsimp only [t,l,program]
  rw [← List.map_take]
  exact trace (start_active p) _

theorem performed (p : paid C hr x w s) (b : Bool) :
    let y := result s b
    Executes step (appendW (program b)) s y ∧ charge (appendW (program b)) = ∅ ∧
    paid C hr x (extend w b) y ∧ y.1 = s.1 ∧
    bank y.2 0 = bank s.2 0 ∧ bank y.2 1 = advance b (bank s.2 1) := by
  intro y
  obtain ⟨a,d⟩ := all_prefixes (start_active p) (program b)
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  obtain ⟨e,k⟩ := trace (start_active p) (order b)
  rw [(checked _ h b).2.2] at k
  refine ⟨a,suffix_empty _,(paid_iff d).mpr ?_,Blank362.grid _ _,e,k⟩
  change held (bank (actW s ((order b).map instr)).2 0) ∧
    held (bank (actW s ((order b).map instr)).2 1)
  rw [e,k]
  exact ⟨p.2.2.1.2.2 0,(action _ h b).1⟩

theorem undone (p : paid C hr x w s) (b : Bool) :
    let t := result (result s b) (!b)
    let v := extend (extend w b) (!b)
    paid C hr x v t ∧ ReturnTest.agrees s t ∧ Blank362.sameFutures C x w v := by
  obtain ⟨_,_,q,g,u,f⟩ := performed p b
  obtain ⟨_,_,r,g',u',f'⟩ := performed q (!b)
  rw [f,(action _ (show held (bank s.2 1) from p.2.2.1.2.2 1) b).2.2.1] at f'
  have e := Blank362.bank_agreement p r (g'.trans g).symm (u'.trans u).symm f'.symm
  exact ⟨r,e,Blank362.transfer p r e⟩

theorem distinction (p : paid C hr x w s) :
    (Blank362.answer C x (extend w false) ↔ ¬ Blank362.answer C x (extend w true)) ∧
    (¬ Blank362.sameFutures C x (extend w false) (extend w true)) ∧
    ∀ b, charge ((extend w b).append Blank362.screen) = keys ∧
      (∀ ε, bill86 ε ((extend w b).append Blank362.screen) = 3*ε) ∧
      (Blank362.answer C x (extend w b) → ∃ t,
        Executes step Blank362.screen (result s b) t ∧
        paid C hr x ((extend w b).append Blank362.screen) t ∧
        t.1 = (result s b).1 ∧ t.2.2 = (result s b).2.2) := by
  obtain ⟨_,_,q,_,_,i⟩ := performed p false
  obtain ⟨_,_,r,_,_,j⟩ := performed p true
  have e := (action _ (show held (bank s.2 1) from p.2.2.1.2.2 1) false).2.2.2.2.2
  have a := (Blank362.reading q).1
  have d := (Blank362.reading r).1
  rw [i] at a
  rw [j] at d
  have c : Blank362.answer C x (extend w false) ↔ ¬ Blank362.answer C x (extend w true) := by
    rw [a,d]
    exact (by decide : ∀ x y : Bool, x ≠ y → (x = true ↔ ¬y = true)) _ _ e
  refine ⟨c,?_,?_⟩
  · intro eq
    have ht : Blank362.answer C x (extend w false) ↔ Blank362.answer C x (extend w true) :=
      eq Blank362.screen
    have hn : ¬Blank362.answer C x (extend w false) := fun h => (c.mp h) (ht.mp h)
    exact hn (c.mpr (fun v => hn (ht.mpr v)))
  · intro b
    have a0 := (performed p b).2.2.1
    have r0 := Blank362.reading a0
    exact ⟨r0.2.1,r0.2.2,Blank362.successful a0⟩

end Order363
