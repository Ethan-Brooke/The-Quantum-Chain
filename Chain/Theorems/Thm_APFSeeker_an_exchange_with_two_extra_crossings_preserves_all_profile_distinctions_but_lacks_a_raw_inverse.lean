/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_an_exchange_with_two_extra_crossings_preserves_all_profile_distinctions_but_lacks_a_raw_inverse
title: The same physical exchange can fail literal reversal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: The modified wire agrees with the original exchange on all observable cells for every room. It preserves and reflects profile equality at every capacity. As a map of raw rooms it misses a blank form.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneExchangeWithTheFirstGateCrossedTwice

set_option autoImplicit false

namespace Seeker.Return304
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

theorem turnCost : charge (instruction wrapped) = ∅ := by
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators wrapped) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ i).mp hi
    fin_cases i <;> exact absurd rfl hz
  change (APFMark.Words.keptFrag _ _ _ (.wire _ wrapped)).map (inrE gTwo) ∪ ∅ = ∅
  rw [h,Finset.map_empty,Finset.union_empty]

theorem turnMatch (x : Room) :
    (turn x).1 = x.1 ∧ (turn x).2.1 = x.2.1 ∧
    agrees (turn x) (advance false x) ∧
    context89 (turn x).2 0 = context89 (advance false x).2 0 ∧
    context89 (turn x).2 1 = context89 x.2 1 := by
  have twice (z : Form) : value (.cross (.cross z)) = value z :=
    Bool.not_not _
  refine ⟨rfl,?_,⟨rfl,fun _ => rfl,?_⟩,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> first | rfl | exact twice _
  · refine Prod.ext rfl (funext ?_)
    intro i
    fin_cases i <;> first | rfl | exact twice _
  · exact Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))

theorem neverRaw (C : NNReal) (w : LocalWord) :
    ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g u j => j ∈ resource g u) step (instruction wrapped) w := by
  rintro ⟨_,_,f,g,go,_,_,back⟩
  let x : Room := (home.1,home.2.1,fun _ => Form.blank)
  have h := ((go _ _).mp (runOne wrapped (g x))).trans (back x)
  have b := congrArg (fun z : Room => z.2.2 1) h
  change Form.cross _ = Form.blank at b
  cases b

theorem agreeTurns (x : Room) :
    agrees (turn (turn x)) x := by
  have a := (turnMatch x).2.2.1
  have b := (turnMatch (turn x)).2.2.1
  have d := ((Return297.stable a (once false)).2 _ _
    (effects false (turn x)).1 (effects false (advance false x)).1).1
  rw [reverseRaw] at d
  exact ⟨b.1.trans d.1,fun i => (b.2.1 i).trans (d.2.1 i),
    fun j => (b.2.2 j).trans (d.2.2 j)⟩

theorem prefixIff (C : NNReal) (x : Room) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo x ⟨g,(instruction wrapped).append w⟩ ↔
      InClass C gTwo (turn x) ⟨g,w⟩ := by
  have e : charge ((instruction wrapped).append w) = charge w := by
    rw [charge_append,turnCost,Finset.empty_union]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨z,run⟩
      obtain ⟨t,go,rest⟩ := (executes_append step _ _ _ _).mp run
      rw [(runsWire wrapped _ _).mp go] at rest
      exact ⟨z,rest⟩
    · rintro ⟨z,run⟩
      exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,runOne wrapped x,run⟩⟩
  · change calibration gTwo (charge ((instruction wrapped).append w)) ≤ _ ↔
      calibration gTwo (charge w) ≤ _
    rw [e]

theorem descends (C : NNReal) {x y : Room}
    (h : InClass C gTwo x = InClass C gTwo y) :
    InClass C gTwo (turn x) = InClass C gTwo (turn y) := by
  funext w
  obtain ⟨g,w⟩ := w
  apply propext
  rw [← prefixIff C x w,← prefixIff C y w,h]

/-- Even equality of the entire profile relation is preserved and
reflected on every raw room, independent of capacity. -/
theorem noMerging (C : NNReal) (x y : Room) :
    InClass C gTwo (turn x) = InClass C gTwo (turn y) ↔
    InClass C gTwo x = InClass C gTwo y := by
  refine ⟨fun h => ?_,descends C⟩
  have d := descends C h
  rw [agree_gives_same_profile C _ _ (agreeTurns x),
    agree_gives_same_profile C _ _ (agreeTurns y)] at d
  exact d

end Seeker.Return304
