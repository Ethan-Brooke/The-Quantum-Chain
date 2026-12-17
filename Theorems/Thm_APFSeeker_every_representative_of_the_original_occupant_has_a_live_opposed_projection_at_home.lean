/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_every_representative_of_the_original_occupant_has_a_live_opposed_projection_at_home
title: A remake and a two-key continuation require a live opposed home projection in every representative
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: A remake and a two-key continuation require a live opposed home projection in every representative. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_first_write_class_requires_opposite_entries_on_every_localized_served_field
import Theorems.Thm_APFSeeker_any_executed_word_ending_in_the_designated_occupant_only_uses_the_original_keys

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

theorem repeatCost : calibration gTwo (charge (.cons (TurnWriter.writer site) query)) = 2 := by
  have whole : charge (.cons (TurnWriter.writer site) query) =
      insert (.inl (TiedGrid.pairRec (0,0) site false)) ({Sum.inl extra} : Finset (Rec gTwo)) := by
    change keptFrag gTwo gTwo gTwo (TurnWriter.writer site) ∪ charge query = _
    rw [queryCost]
    simp [TurnWriter.writer,keptFrag,TiedGrid.kf,inlE]
  rw [whole]
  change (↑(insert (Sum.inl (TiedGrid.pairRec (0,0) site false))
    ({Sum.inl extra} : Finset (Rec gTwo))).card : NNReal) = 2
  rw [Finset.card_insert_of_notMem (by decide),Finset.card_singleton]
  norm_num

theorem againTest (C : NNReal) (hc : 1 ≤ C) (s : Room) :
    InClass C gTwo s ⟨both,.cons (TurnWriter.writer site) query⟩ ↔
    ¬ opposed (s.1.2 site site) := by
  let j := s.1.2 site site
  have f : (act (TurnWriter.writer site) s).1.2 = seed j.1.y j.1.z j.2.r j.2.x := rfl
  have q := (queryRun (act (TurnWriter.writer site) s)).trans
    (pairGate _ _ _ _ _ (congrArg mix f))
  have fit : calibration gTwo (charge (.cons (TurnWriter.writer site) query)) ≤ cap C gTwo := by
    rw [repeatCost]
    exact le_trans (by norm_num) (capacity C hc)
  constructor
  · rintro ⟨⟨t,y,⟨_,rfl⟩,e⟩,_⟩
    exact q.mp ⟨t,e⟩
  · intro diff
    have yes : runs (TurnWriter.writer site) s := by
      change gainPair false j ≠ zeroJ
      change ¬ opposed j at diff
      simp [opposed] at diff
      simp [gainPair,zeroJ]
      omega
    obtain ⟨t,e⟩ := q.mpr diff
    exact ⟨⟨t,_,⟨yes,rfl⟩,e⟩,fit⟩

theorem homeCondition (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Room)
    (eq : Return.cls C s = (alignTwo C hr site).carrier) :
    opposed (s.1.2 site site) ∧ gainPair false (s.1.2 site site) ≠ zeroJ := by
  have off := sameAt C (t := occTwo site) eq (.cons (TurnWriter.writer site) query)
  rw [againTest C hc,againTest C hc] at off
  have good : opposed ((occTwo site).1.2 site site) := by
    change opposed (onlyAtJ site site TwoWays.singlet site site)
    simp [onlyAtJ,opposed,TwoWays.singlet]
  refine ⟨Classical.byContradiction (fun h => off.mp h good),?_⟩
  have transfer := sameAt C (t := occTwo site) eq (.single (TurnWriter.writer site))
  have go : InClass C gTwo (occTwo site) ⟨gTwo,.single (TurnWriter.writer site)⟩ := by
    have guard : runs (TurnWriter.writer site) (occTwo site) := by
      change gainPair false (onlyAtJ site site TwoWays.singlet site site) ≠ zeroJ
      simp [gainPair,onlyAtJ,TwoWays.singlet,zeroJ]
    refine ⟨⟨_,_,⟨guard,rfl⟩,rfl⟩,?_⟩
    change calibration gTwo (charge (.single (TurnWriter.writer site))) ≤ _
    apply le_trans _ (capacity C hc)
    simp [calibration,charge,Word.single,keptByFragments,TurnWriter.writer,keptFrag,TiedGrid.kf]
  obtain ⟨⟨_,_,⟨op,_⟩,_⟩,_⟩ := transfer.mpr go
  exact op

end Seeker.Source241
