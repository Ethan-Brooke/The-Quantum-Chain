/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_trial_statements_for_oriented_square_readings
title: Trial in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Trial143.lean and its original source and build records.
statement: Every upstream word executed from the named launch keeps this first-way signed square count, for any link table and any next comparison context.
-/
import Definitions.Def_APFSeeker_TheTrialForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Trial143

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Pair083 (named83)

open Trial142 (served context)

open TrialField140 (liftRoom)

open PlanarTrial142 (Flux terminal mid full paid throughPickup pickAddr pickKey catchKey)

/-- All original room data at launch and service, including the field. The final
book and full mark memory also agree. Later amplitudes are outside this projection. -/
theorem commonData (L M : LinksQ) (b : Bool) (k : Fin 2) :
    ((launch L b).1.1,(launch L b).2) = ((launch M b).1.1,(launch M b).2) ∧
    ((serviceEnd L k).1.1,(serviceEnd L k).2) = ((serviceEnd M k).1.1,(serviceEnd M k).2) ∧
    entries (mid (serviceEnd L k)) = entries (mid (serviceEnd M k)) ∧
    entries (finish L k) = entries (finish M k) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · unfold entries
    rw [(PlanarTrial142.ledger _).1,(PlanarTrial142.ledger _).2,
        (PlanarTrial142.ledger _).1,(PlanarTrial142.ledger _).2]
    rfl
  · unfold entries finish
    rw [(PlanarTrial142.finalLedger _).1,(PlanarTrial142.finalLedger _).2,
        (PlanarTrial142.finalLedger _).1,(PlanarTrial142.finalLedger _).2]
    rfl

/-- The successful named experiment starts at the lifted original preparation,
uses the original protocol member, and explicitly charges the complete history. -/
theorem positive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : Flux) (active : A 0 2 + A 0 1 ≠ 0) :
    let L := Patterns139.links A
    let x := launch L b
    let z := serviceEnd L k
    let t := finish L k
    let p := Knock132.wholeWord k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO p x z ∧ InClassQO C gTwo x ⟨gTwo,p⟩ ∧
    Executes stepQO (p.append throughPickup) x (mid z) ∧
    charge (p.append throughPickup) = insert pickAddr Dispatch.keys ∧
    (InClassQO C gTwo x ⟨context 5,p.append throughPickup⟩ ↔ 4 ≤ cap C gTwo) ∧
    Executes stepQO (full k) x t ∧ charge (full k) = paid ∧
    (∀ ε : NNReal, Price086.bill86 ε (full k) = 5 * ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ 5 ≤ cap C gTwo) ∧
    Return.satisfies C hr (t.1.1,t.2) ∧ t.1.1.1 pickKey = true ∧ t.1.1.1 catchKey = true ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
      (∃ s, Executes stepQO u t s) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo := by
  intro L x z t p
  obtain ⟨orig,ps,pa,er,ec,ea,run,cost,price,admission,last⟩ := PlanarTrial142.named C hc hr b k A
  obtain ⟨task,pick,record,future⟩ := last active
  exact ⟨orig,ps,pa,er,ec,ea,(run t).mpr ⟨active,rfl⟩,cost,price,
    admission.trans (and_iff_right active),task,pick,record,future⟩

/-- Every upstream word executed from the named launch keeps this first-way
signed square count, for any link table and any next comparison context. -/
theorem sourceCount (L : LinksQ) (b : Bool) {g : Ctx} (w : Word Fr gTwo g) {y : StQ g}
    (run : Executes stepQO w (launch L b) y) :
    Incidence139.squareFlux y.1.2.1 2 (0,2,3) = Incidence139.squareFlux L 2 (0,2,3) := by
  have e : y.1.2.1 = L := congrArg Prod.fst (Origin142.keepsLinks w run)
  rw [e]

end Seeker.Trial143
