/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_owner_labels_statements_for_registered_local_actions
title: Owner labels in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, OwnerLabels146.lean and its original source and build records.
statement: Even a rule given both actual home addresses and their separate complete profiles cannot choose an exchange-covariant ordered factor from these three profiles.
-/
import Definitions.Def_APFSeeker_TheOwnerLabelsForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.TwoHomes145 (remote closed checked)

namespace Seeker.Exchange146

private theorem classExchange (C : NNReal) (x : St gTwo) (w : WordFrom Fr gTwo) :
    InClass C gTwo (room x) (other w) ↔ InClass C gTwo x w := by
  change ((∃ z, Executes step (word w.2) (room x) z) ∧ calibration gTwo (charge (word w.2)) ≤ _) ↔
    ((∃ z, Executes step w.2 x z) ∧ calibration gTwo (charge w.2) ≤ _)
  rw [possibleWord, whole]
  simp only [calibration,Finset.card_map]

theorem isolatedSwap (p : V3) : room (occTwo p) = CornerScalar.state (-1,0) (occTwo p) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext r
    change decide (keySwap r = TurnWriter.pairKey p) = decide (r = TurnWriter.pairKey p)
    have e : keySwap r = TurnWriter.pairKey p ↔ r = TurnWriter.pairKey p := by
      constructor
      · intro h
        exact (twiceKey r).symm.trans (congrArg keySwap h)
      · rintro rfl
        rfl
    simp only [e]
  · funext a b
    by_cases ha : a = p <;> by_cases hb : b = p <;>
      change TwoWaysGrid.swapJ (TwoWaysGrid.onlyAtJ p p TwoWays.singlet b a) =
        CornerScalar.joint (-1,0) (TwoWaysGrid.onlyAtJ p p TwoWays.singlet a b) <;>
      simp [TwoWaysGrid.onlyAtJ,ha,hb] <;> rfl

theorem isolatedProfile (C : NNReal) (p : V3) :
    exchangeProfile (InClass C gTwo (occTwo p)) = InClass C gTwo (occTwo p) := by
  funext w
  apply propext
  have h := classExchange C (occTwo p) w
  rw [isolatedSwap,CornerScalar.profile C (-1,0) (by decide)] at h
  exact h

theorem sourceSwap (b : Bool) (m : Seeker.Contact.Memory) :
    room (FirstPairRecord.start site b m) = CornerScalar.state (-1,0) (FirstPairRecord.start site (!b) m) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = site <;> cases b <;>
    change TwoWaysGrid.swapJ (TwoWaysGrid.onlyAtJ _ _ _ q p) =
      CornerScalar.joint _ (TwoWaysGrid.onlyAtJ _ _ _ p q) <;>
    simp [TwoWaysGrid.onlyAtJ,hp,hq] <;> rfl

theorem pairedLaunch (C : NNReal) (b : Bool) (m : Seeker.Contact.Memory) (w : WordFrom Fr gTwo) :
    InClass C gTwo (FirstPairRecord.start site (!b) m) (other w) ↔
      InClass C gTwo (FirstPairRecord.start site b m) w := by
  have res := classExchange C (FirstPairRecord.start site b m) w
  rw [sourceSwap,CornerScalar.profile C (-1,0) (by decide)] at res
  exact res

theorem jointFixed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Seeker.Contact.Memory) :
    exchangeProfile (jointProfile C b m) = jointProfile C b m :=
  funext fun w => propext (paid C hc hr b m w.2)

/-- Even a rule given both actual home addresses and their separate complete profiles
    cannot choose an exchange-covariant ordered factor from these three profiles. -/
theorem noCovariantLabel (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (m : Seeker.Contact.Memory)
    (f : V3 → V3 → Profile → Profile → Profile → Bool) :
    let hp := InClass C gTwo (occTwo site)
    let hq := InClass C gTwo (occTwo remote)
    let j := jointProfile C b m
    f site remote (exchangeProfile hp) (exchangeProfile hq) (exchangeProfile j) ≠
      ! (f site remote hp hq j) := by
  intro hp hq j
  dsimp only [hp,hq,j]
  rw [isolatedProfile,isolatedProfile,jointFixed C hc hr]
  cases f site remote _ _ _ <;> decide

end Seeker.Exchange146
