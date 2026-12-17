/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_writer_is_open_on_the_nonzero_opposed_sector_and_its_output_has_the_calculated_common_scale
title: The actual writer guard and output on the localized inputs and the full service wherever that guard opens
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The actual writer guard and output on the localized inputs and the full service wherever that guard opens. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTestFromTheWriterCutAndTheLocalizedOriginalStart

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

open APFOne.CornerScalar (joint field num state)
open Seeker.Home100 (twoFlightReading)

theorem fieldAtWrite (x : Room) (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) :
    (written x).1.2 = seed (4*j.1.z) (-4*j.1.y) (4*j.2.x) (-4*j.2.r) := by
  change onlyAtJ site site (twoFlightReading x.1.2) = _
  rw [loc,homeMap]
  apply congrArg (onlyAtJ site site)
  apply Prod.ext <;> apply Num4.ext <;>
    simp [joint,num,zeroGain,gainPair,TwoWays.cmul,raw]

theorem opens (x : Room) (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) :
    runs (TurnWriter.writer site) (Match128.six x) ↔
    ¬ (j.1.y = 0 ∧ j.1.z = 0 ∧ j.2.r = 0 ∧ j.2.x = 0) := by
  change twoFlightReading x.1.2 ≠ zeroJ ↔ _
  rw [loc,homeMap]
  simp [joint,num,zeroGain,gainPair,TwoWays.cmul,zeroJ]
  omega

theorem rescale (j : Joint2) (matchSign : opposed j) :
    written (initial j) = state (j.1.y,j.1.z) (flatWrite named83) := by
  apply Prod.ext
  · apply Prod.ext
    · funext r
      change Function.update (fun _ => false) (TiedGrid.pairRec (0,0) site false) true r =
        decide (r = TiedGrid.pairRec (0,0) site false)
      by_cases e : r = TiedGrid.pairRec (0,0) site false
      · subst r
        simp
      · rw [Function.update_of_ne e,decide_eq_false e]
    · rw [fieldAtWrite (initial j) j rfl]
      change _ = field (j.1.y,j.1.z) (flatWrite named83).1.2
      have h : (flatWrite named83).1.2 = live := served named83
      rw [h]
      unfold live seed
      rw [← CornerScalar.localized]
      apply congrArg (onlyAtJ site site)
      apply Prod.ext <;> apply Num4.ext <;>
        simp [joint,num,TwoWays.cmul,raw,matchSign.1,matchSign.2] <;> ring
  · rfl

theorem fullRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (go : runs (TurnWriter.writer site) (Match128.six x)) :
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x) := by
  have srv := (FullLinkedService.service_iff C hc hr (Match128.six x)).mpr go
  have ex : Executes step Coupling.trial x (ready x) :=
    (executes_append step Coupling.motion (TurnWriter.writeServe site) _ _).mpr
      ⟨_,Run128.sixRun x,srv.2.2.1⟩
  have paid := Relative225.price C _ _ _ ex keys Coupling.cost.2.1 3 basic
  exact ⟨paid.2.1.mpr (capacity C hc),⟨ex,srv.2.2.2.2.2.1,Coupling.cost.2.1,paid⟩,srv.2.1⟩

end Seeker.Source241
