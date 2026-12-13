/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_two_destination_records_and_rereads_execute_on_the_original_served_history_with_six_addresses
title: The two destination records on the admitted original flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: The original receiver makes and rereads both fresh output side bits. The retained field has the exact incoming signed corner, the full task holds, and the complete price is six epsilon.
-/
import Theorems.Thm_APFSeeker_two_native_side_makes_isolate_the_reached_signed_corner_and_keep_both_book_answers
import Theorems.Thm_APFSeeker_the_chosen_destination_side_keys_cost_one_address_each_and_their_rereads_reuse_both
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge)
open Seeker.Dispatch (Room keys)
open Seeker.Field134 (firstSite secondSite port)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
namespace Seeker.Capture135

private theorem fee {x z : Room} {w : Word Fr gTwo gTwo} {n : NNReal}
    (C : NNReal) (run : Executes step w x z) (size : calibration gTwo (charge w) = n) :
    (∀ ε, Price086.bill86 ε w = n*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) := by
  constructor
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,run⟩

theorem sameFinalBook : (finish (cut false)).1.1 = (finish (cut true)).1.1 := by
  change Function.update (Function.update (cut false).1.1 _ true) _ true =
    Function.update (Function.update (cut true).1.1 _ true) _ true
  rw [cutBook,cutBook]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turn : Bool) :
    let x := FirstPairRecord.start site false named83
    let y := Match128.finished false named83
    let z := cut turn
    let m := middle z
    let v := finish z
    let w := priorWord turn
    let half := w.append first
    let full := half.append second
    let both : Word Fr gTwo gTwo := .cons (.grid _ (.rd (0,0) true firstSite false)) (Record119.read secondSite)
    let complete := full.append both
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared false named83) y ∧
    InClass C gTwo (Match128.prepared false named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ charge Derivation.sameWord.val.2 = keys ∧
    Executes step w x z ∧ satisfies C hr z ∧ charge w = four ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (leftBit z = false ∧ rightBit z = false) ∧
    (leftBit m = true ∧ rightBit m = false) ∧ (leftBit v = true ∧ rightBit v = true) ∧
    Executes step half x m ∧ satisfies C hr m ∧ charge half = five ∧
    (∀ ε, Price086.bill86 ε half = 5*ε) ∧ (InClass C gTwo x ⟨gTwo,half⟩ ↔ 5 ≤ cap C gTwo) ∧
    Executes step full x v ∧ Executes step both v v ∧ Executes step complete x v ∧
    satisfies C hr v ∧ charge full = six ∧ charge complete = six ∧
    (∀ ε, Price086.bill86 ε complete = 6*ε) ∧ (InClass C gTwo x ⟨gTwo,complete⟩ ↔ 6 ≤ cap C gTwo) ∧
    v.1.2 = TwoWaysGrid.onlyAtJ firstSite secondSite
      (⟨0,0,0,0⟩,⟨(port z.1.2).1,(port z.1.2).2,0,0⟩) ∧
    (port z.1.2 = if turn then (512,-1024) else (-1024,-512)) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,complete.append u⟩ ↔
       (∃ t, Executes step u v t) ∧ calibration gTwo (six ∪ charge u) ≤ cap C gTwo) := by
  intro x y z m v w half full both complete
  obtain ⟨owner,member,serve,ad,my,_,_,_,ran,mz,three,paid,bill,gate,_⟩ :=
    PhaseTest134.named C hc hr false (if turn then 1 else 0)
  obtain ⟨a,b⟩ := atDestination turn
  have r5 : Executes step half x m := (executes_append step w first x m).mpr ⟨z,ran,a⟩
  have r6 : Executes step full x v := (executes_append step half second x v).mpr ⟨m,r5,b⟩
  have check : Executes step complete x v :=
    (executes_append step full both x v).mpr ⟨v,r6,bothRead z⟩
  obtain ⟨hm,hv⟩ := met C hr z mz
  obtain ⟨ba,bb,bc,bd⟩ := book z
  obtain ⟨p5,p6,p6'⟩ := totals (show charge w = four from paid)
  obtain ⟨bill5,ad5⟩ := fee C r5 (p5 ▸ sizes.1)
  obtain ⟨bill6,ad6⟩ := fee C check (p6' ▸ sizes.2)
  refine ⟨owner,member,serve,ad,my,three,ran,mz,paid,bill,gate,freshBits turn,
    ⟨ba,bb.trans (freshBits turn).2⟩,⟨bc,bd⟩,r5,hm,p5,bill5,ad5,r6,bothRead z,
    check,hv,p6,p6',bill6,ad6,isolated z,atCut turn,?_⟩
  intro h u
  rw [← p6']
  exact Close124.fitsAfter C complete check u

end Seeker.Capture135
