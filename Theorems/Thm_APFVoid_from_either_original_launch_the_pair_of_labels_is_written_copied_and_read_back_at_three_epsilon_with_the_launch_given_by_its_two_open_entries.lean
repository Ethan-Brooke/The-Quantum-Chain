/-
name: APFVoid_from_either_original_launch_the_pair_of_labels_is_written_copied_and_read_back_at_three_epsilon_with_the_launch_given_by_its_two_open_entries
title: From either original launch the pair of labels is written, copied and read back at three epsilon, with the launch given by its two open entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. firstWrite: every launch whose two crossed entries are one and nought, minus one and nought, writes the same first room, whatever its other four are.
 2. launch, complete: from every such launch the settled room is reached, and the pair of labels is written, copied and read back, for three epsilon.
 3. sameLaunch: both original real launches are in that family. Only this statement names the older encoding.
note: Void: launch and complete do not use the shared turn of the paired field. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes
import Theorems.Thm_APFVoid_two_worked_preparations_from_the_named_launch_and_the_labels_written_in_the_two_settings_score_two_together
import Definitions.Def_APFVoid_TheScoreOfTheTwoLabelsActuallyWritten

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (flatFinish flatWrite sameWord)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open Seeker.Self232 Seeker.Sheet222

open Seeker.Source241 (initial written)

open Seeker.Domain089 (afterService89 serveThenSettle89 context89)

open APFOne.OccupiedFlight (charge charge_append)

open Astra.RawCrossed316 Astra.SettingOnly316

open APFPaper6.TwoWays (Joint2)

-- The diagonal entries are entirely free. Both original real launches are in this family.

private theorem identityScale (s : Room) : CornerScalar.state (1,0) s = s := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.state,CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

theorem firstWrite (a b c d : ℤ) :
    written (initial (inlet a b c d)) = flatWrite named83 := by
  have h := Seeker.Source241.rescale (inlet a b c d) ⟨rfl,rfl⟩
  exact h.trans (identityScale _)

private theorem listed (order : List (Fin 8)) (s : Room) (i : Fin 2) :
    value ((Seeker.Return.settle order s).2.1 i) = value (s.2.1 i) := by
  induction order generalizing s with
  | nil => rfl
  | cons k l ih =>
    change value ((Seeker.Return.settle l (Seeker.Return.update k s)).2.1 i) = _
    rw [ih]
    fin_cases i <;> rfl

theorem launch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b c d : ℤ) :
    let x := initial (inlet a b c d)
    step gTwo gTwo (TurnWriter.writer site) (Seeker.Match128.six x) (flatWrite named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) := by
  intro x
  have go := (Seeker.Source241.opens x (inlet a b c d) rfl).mpr (by simp [inlet])
  obtain ⟨_,hist,st⟩ := Seeker.Source241.fullRun C hc hr x go
  have first : written x = flatWrite named83 := firstWrite a b c d
  have same : Seeker.Fork240.ready x = flatFinish named83 := congrArg ServingMotion.finish first
  rw [first] at st
  rw [same] at hist
  obtain ⟨ex,met,_,_⟩ := hist
  obtain ⟨sweep,free,grid,_,_⟩ := Seeker.Return.pairRun Seeker.Return.order (flatFinish named83)
  have endRun : Executes step serveThenSettle89 x (afterService89 named83) :=
    (executes_append step _ _ _ _).mpr ⟨_,ex,sweep⟩
  have cost : charge serveThenSettle89 = keys := by
    change charge (Seeker.Coupling.trial.append Seeker.Load084.sweep84) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,show charge Seeker.Load084.sweep84 = ∅ from free,Finset.union_empty]
  have capOK : calibration gTwo keys ≤ cap C gTwo := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have own : drawn (afterService89 named83) := by
    intro i
    rw [show value ((afterService89 named83).2.1 i) = value ((flatFinish named83).2.1 i) from listed _ _ _]
    fin_cases i <;> rfl
  have held := Seeker.Return.bothSettled (flatFinish named83)
  have both : ∀ i, APFPaper5.K1.SideAndRing.held (context89 (afterService89 named83).2 i) := by
    intro i
    fin_cases i
    · exact held.1
    · exact held.2.1
  have finishGrid : (afterService89 named83).1 = (flatFinish named83).1 := grid
  have newMet := Seeker.Sheet222.taskWith C hr _ _ met own
  have eta : ((flatFinish named83).1,(afterService89 named83).2) = afterService89 named83 :=
    Prod.ext finishGrid.symm rfl
  rw [eta] at newMet
  exact ⟨st,certify C hr _ _ _ endRun ⟨newMet,own,both⟩ cost capOK⟩

theorem complete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b c d : ℤ) (r : Bool) :
    let x := initial (inlet a b c d)
    let z := prepared (afterService89 named83) false true
    let u := fromCut (startWord serveThenSettle89 false true) r
    let ab := answer (bits z) r
    Seeker.Persistence307.paid C hr x u (finish z r) ∧
    (∀ ε, Seeker.Price086.bill86 ε u = 3*ε) ∧ ab.1 ≠ ab.2 ∧ ∀ m v,
    (value ((finish z r).2.2 (pin m v)) = true ↔ v = memberBit r m ab) ∧
    (value ((finish z r).2.2 (mirror m v)) = true ↔ v = memberBit r m ab) :=
  trial (launch C hc hr a b c d).2 r

-- Only this comparison mentions the older encoding. The execution above does not import it as a premise.

theorem sameLaunch (side : Bool) :
    initial (realInput side) = FirstPairRecord.start site side named83 := by cases side <;> rfl

end Astra.Launch316
