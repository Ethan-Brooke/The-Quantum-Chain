/-
name: APFSeeker_From_such_launches_come_the_coordinates_the_reference_and_the_comparison_of_370_and_at_every_precision_just_one_reading_fits_them
title: From such launches come the coordinates, the reference and the comparison of 370, and at every precision just one reading fits them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. display_eq, scale_eq, reading_eq: the three numbers of 370.
 2. finitePrecision, determined, doubleBoth, concrete: duplication at both ends, and the case of 63 over 65.
note: P11 stays counted. Which launches are signal and which are reference is supplied. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheComparisonOf370FromOriginalLaunches
import Theorems.Thm_APFSeeker_One_original_launch_for_each_output_costs_five_units_and_one_more_for_each_match_and_what_is_over_the_five_is_the_greatest_draw_of_the_rebuilt_run
import Definitions.Def_APFSeeker_TheBillOfOneLaunchForEachOutput

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo cap)

variable {n : ℕ} (C δ : NNReal)

variable (hc : 1 ≤ C) (hr : APFOne.Respects C) (ok : 6 ≤ cap C gTwo)

variable (m : Made) (K : ℕ → NNReal) (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g) (hd : 0 < δ)

include hc hr ok m hK

theorem display_eq (j : Rd n) (p : Batch n) :
    display C δ j p = point m δ K j p := by
  simp only [display,point,fromBills,bridge C hc hr ok m δ K hK]

theorem scale_eq (j : Rd n) (p e : Batch n) :
    scale C δ j p e = referenceBill m δ K j p e := by
  simp only [scale,referenceBill,bridge C hc hr ok m δ K hK]

theorem reading_eq (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    reading C δ j w p e = compareAt m δ K j w p e := by
  simp only [reading,compareAt,readings,scale_eq C δ hc hr ok m K hK,bridge C hc hr ok m δ K hK]

theorem finitePrecision (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    covers C δ j w x y r ↔ approaches m δ K j w x y r := by
  simp only [covers,display_eq C δ hc hr ok m K hK,reading_eq C δ hc hr ok m K hK,
    tolerance m δ K]

include hd

theorem determined (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    covers C δ j w x y r ↔ r = tally w x y :=
  (finitePrecision C δ hc hr ok m K hK j w x y r).trans (graph m δ K hK hd j w x y r)

theorem doubleBoth (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) :
    ∃! r, covers C δ j w x y r ∧
      ∀ s, covers C δ j w ((2:ℝ) • x) ((2:ℝ) • y) s ↔ s = 4*r := by
  simp only [finitePrecision C δ hc hr ok m K hK]
  exact duplication m δ K hK hd j w x y

theorem concrete (j : Rd 2) :
    display C δ j firstBatch = firstEnd ∧ display C δ j secondBatch = secondEnd ∧
    scale C δ j firstBatch secondBatch = 260 * (δ : ℝ) ∧
    reading C δ j [] firstBatch secondBatch = 63/65 := by
  obtain ⟨den,num,_⟩ := receipts m δ K hK hd j
  obtain ⟨x,y⟩ := endpoints m δ K hK hd j
  rw [display_eq C δ hc hr ok m K hK,display_eq C δ hc hr ok m K hK,
      scale_eq C δ hc hr ok m K hK,reading_eq C δ hc hr ok m K hK,
      compareAt,div_eq_iff (meter_pos m δ K hK hd j firstBatch secondBatch).ne',num,den]
  exact ⟨x,y,rfl,by ring⟩

end Seeker.Link371
