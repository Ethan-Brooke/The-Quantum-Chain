/-
name: APFSeeker_From_two_paid_cuts_half_a_turn_apart_the_start_that_both_orders_share_and_then_one_fixed_inspection_leaves_nothing_by_which_any_later_word_could_tell_them
title: From two paid cuts half a turn apart the start that both orders share, and then one fixed inspection, leaves nothing by which any later word could tell them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. prepared, both_prepared: the opposite ring, and both rings turned, are really prepared.
 2. shared_start, collapse: the inspection begins as both orders do, and brings opposite starts together.
 3. inspected, paid_loss: the two cuts differ before and are alike after.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheOppositePreparationTheCommonHalfTurnAndTheInspection
import Theorems.Thm_APFSeeker_Both_orders_run_on_the_paid_service_with_the_task_kept_at_each_cut_one_undoes_the_other_in_every_later_word_and_one_question_at_the_whole_bill_tells_them_apart
import Definitions.Def_APFSeeker_TheTwoOrdersAsFreeWiresOnTheSecondRing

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

theorem prepared (p : paid C hr x w s) :
    paid C hr x (otherW w) (other s) ∧ (other s).1 = s.1 ∧
    bank (other s).2 0 = bank s.2 0 ∧ bank (other s).2 1 = twin (bank s.2 1) := by
  obtain ⟨_,_,q,g,u,f⟩ := performed p false
  obtain ⟨_,_,r,g',u',f'⟩ := performed q false
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [f,(action _ h false).2.2.2.1] at f'
  exact ⟨r,g'.trans g,u'.trans u,f'⟩

/-- The reference can also take two ordinary knocks. The two rings here
    undergo a common half turn at the endpoints, not during each fragment. -/
theorem both_prepared (p : paid C hr x w s) :
    paid C hr x (commonW w) (common s) ∧ (common s).1 = s.1 ∧
    bank (common s).2 0 = twin (bank s.2 0) ∧ bank (common s).2 1 = twin (bank s.2 1) := by
  obtain ⟨q,g,l,r⟩ := prepared p
  have a := start_active q
  have h : held (bank s.2 0) := p.2.2.1.2.2 0
  have k : held (bank (other s).2 1) := q.2.2.1.2.2 1
  have e := bank_list a 0 0 [true,false,false,false,false,true,false,false,false,false]
  have f := bank_list a 0 1 [true,false,false,false,false,true,false,false,false,false]
  simp only [l] at e
  rw [if_neg (by decide : (0:Fin 2) ≠ 1)] at f
  have unit : ∀ (u : St), held u →
      CompletionStudy.trace u [true,false,false,false,false,true,false,false,false,false] =
        twin u ∧ held (twin u) := by
    intro u hu
    rcases OwnMotion.four u hu with rfl|rfl|rfl|rfl <;> decide +kernel
  have z : bank (common s).2 0 = twin (bank s.2 0) := e.trans (unit _ h).1
  have v : bank (common s).2 1 = bank (other s).2 1 := f
  refine ⟨(paid_iff (all_prefixes a halfRef).2).mpr ?_,(Blank362.grid _ _).trans g,z,v.trans r⟩
  change held (bank (common s).2 0) ∧ held (bank (common s).2 1)
  exact ⟨z.symm ▸ (unit _ h).2,v.symm ▸ k⟩

theorem shared_start (b : Bool) :
    (order b).take 4 = probeOrder.take 4 ∧
    inspection = crossAt 2 ++ (Blank362.first.map mask) := by
  constructor
  · cases b <;> rfl
  · have e : ∀ k : Fin 8, selectG 255 k = true := by decide
    have full : mask (selectG 255) = mask Blank362.allEight := congrArg mask (funext e)
    have eq : (probeOrder.drop 4).map selectG = Blank362.first := by decide
    have first : (probeOrder.drop 4).map instr =
        ((probeOrder.drop 4).map selectG).map mask := by rfl
    rw [← eq,← first]
    have all : mask Blank362.allEight = wire 1 false := by
      refine Prod.ext rfl (funext fun j => ?_)
      fin_cases j <;> rfl
    change [wire 1 true,mask (selectG 255),mask (selectG 255),wire 1 true] ++
      ((probeOrder.drop 4).map instr) = _
    rw [full,all]
    rfl

theorem collapse (u : St) (h : held u) :
    held (run probeOrder u) ∧ run probeOrder u = run probeOrder (twin u) ∧
    run probeOrder u = Blank362.checkEnd false (again u 2) ∧
    PhaseRetention.uptake (pulse 2 u) ∧ ¬PhaseRetention.permits (pulse 2 u) := by
  rcases OwnMotion.four u h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem inspected (p : paid C hr x w s) :
    Executes step (appendW inspection) s (seenAt s) ∧ charge (appendW inspection) = ∅ ∧
    paid C hr x (seenW w) (seenAt s) ∧ (seenAt s).1 = s.1 ∧
    bank (seenAt s).2 0 = bank s.2 0 ∧ bank (seenAt s).2 1 = run probeOrder (bank s.2 1) := by
  obtain ⟨a,d⟩ := all_prefixes (start_active p) inspection
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  obtain ⟨e,k⟩ := Order363.trace (start_active p) probeOrder
  refine ⟨a,suffix_empty _,(paid_iff d).mpr ?_,Blank362.grid _ _,e,k⟩
  change held (bank (actW s (probeOrder.map instr)).2 0) ∧
    held (bank (actW s (probeOrder.map instr)).2 1)
  rw [e,k]
  exact ⟨p.2.2.1.2.2 0,(collapse _ h).1⟩

theorem paid_loss (p : paid C hr x w s) :
    ¬Blank362.sameFutures C x w (otherW w) ∧
    Blank362.sameFutures C x (seenW w) (seenW (otherW w)) := by
  obtain ⟨q,g,l,r⟩ := prepared p
  obtain ⟨_,_,d,y,a,b⟩ := inspected p
  obtain ⟨_,_,f,k,c,e⟩ := inspected q
  have h : held (bank s.2 1) := p.2.2.1.2.2 1
  constructor
  · intro eq
    have test : Blank362.answer C x w ↔ Blank362.answer C x (otherW w) := eq Blank362.screen
    rw [(Blank362.reading p).1,(Blank362.reading q).1,r] at test
    exact (PhaseRetention.opposite _ h).2.2
      ((by decide : ∀ a b : Bool, (a = true ↔ b = true) → b = a) _ _ test)
  · rw [r,← (collapse _ h).2.1] at e
    exact Blank362.transfer d f
      (Blank362.bank_agreement d f (y.trans (k.trans g).symm) (a.trans (c.trans l).symm)
        (b.trans e.symm))

end Order363
