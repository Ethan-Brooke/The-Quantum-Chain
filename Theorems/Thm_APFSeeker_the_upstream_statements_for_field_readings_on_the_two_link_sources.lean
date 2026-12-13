/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_upstream_statements_for_field_readings_on_the_two_link_sources
title: Upstream in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Upstream144.lean and its original source and build records.
statement: At four ticks, the two actual amplitudes already predict the result of the specified later word. The prediction reads a field mathematically. The physical detector entry is the later make and reread.
-/
import Definitions.Def_APFSeeker_TheUpstreamForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Upstream144

open APFPaper1.Continuation APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField)

open APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Trial143 (launch serviceEnd)

open Trial142 (clock context tick reached flight)

open Sides143 (table)

/-- The two full lower-side values in the native zero-anchored frame. -/
theorem values (c r : Bool) (k : Fin 2) :
    let F := (point4 (table c r) k).1.1.2
    (F left site).2 = (if c ^^ r then ⟨-4,0,0,4⟩ else ⟨4,0,0,-4⟩) ∧
    (F right site).2 = (if r then ⟨4,0,0,4⟩ else ⟨-4,0,0,-4⟩) := by
  dsimp only [point4,serviceEnd]
  rw [Trial142.physicalField]
  cases c <;> cases r <;> decide +kernel

theorem sourceClass (c r : Bool) (k : Fin 2) :
    same (point4 (table c r) k).1.1.2 ↔ c = true := by
  obtain ⟨l,h⟩ := values c r k
  unfold same amplitude
  rw [l,h]
  cases c <;> cases r <;> decide

theorem factor (k : Fin 2) (side : Bool) : (stem k).append (rest side) = Word143.full k side := by
  have flight6 : PlanarTrial142.firstFlight =
      ((flight 4).append (Word.single (tick 4))).append (Word.single sixth) := rfl
  simp only [stem,rest,Word143.full,Word143.toCut,Word143.throughPickup,flight6,Word.append_assoc]

/-- At four ticks, the two actual amplitudes already predict the result of the
specified later word. The prediction reads a field mathematically. The physical
detector entry is the later make and reread. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b c r : Bool) (k : Fin 2) :
    let L := table c r
    let x := launch L b
    let y := point4 L k
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO (stem k) x y ∧
    charge (stem k) = Dispatch.keys ∧
    (∀ ε : NNReal, ε * calibration gTwo (charge (stem k)) = 3*ε) ∧
    InClassQO C gTwo x ⟨context 4,stem k⟩ ∧
    (InClassQO C gTwo x ⟨gTwo,(stem k).append (rest true)⟩ ↔ same y.1.1.2) := by
  intro L x y
  obtain ⟨orig,all⟩ := TrialField140.named C hc hr b k
  obtain ⟨service,member,_⟩ := all L
  have facts := orig
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ks,oldBill,_⟩ := facts
  have ran : Executes stepQO (stem k) x y :=
    (executes_append stepQO _ _ _ _).mpr ⟨serviceEnd L k,service,Trial142.flightRun 4 _⟩
  have spent : charge (stem k) = Dispatch.keys := by
    rw [stem,charge_append,Trial142.flightCharge,Finset.union_empty,ks]
  refine ⟨orig,ran,spent,?_,?_,?_⟩
  · intro ε
    rw [spent,← ks]
    exact oldBill ε
  · refine ⟨⟨y,ran⟩,?_⟩
    change calibration gTwo (charge (stem k)) ≤ _
    rw [spent,← ks]
    exact member.2
  · rw [factor]
    exact (Sides143.upperIff C hc hr budget b k c r).trans (sourceClass c r k).symm

end Seeker.Upstream144
