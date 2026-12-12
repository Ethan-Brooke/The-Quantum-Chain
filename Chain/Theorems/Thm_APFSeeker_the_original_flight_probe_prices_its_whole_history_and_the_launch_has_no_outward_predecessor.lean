/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_the_original_flight_probe_prices_its_whole_history_and_the_launch_has_no_outward_predecessor
title: The original flight probe adds a fourth address and the aligned launch has no outward predecessor
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: The existing second-way writer prices the diagnostic on its entire physical word. A forward extension confined to reached original readings has an endpoint defect under the stated one-sided inverse condition.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock
set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2 secondOpen)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ openSecondAt gainPair)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Lineage092 (served92)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Service097 (LocalWord)
open Seeker.Coupling (height)
open Seeker.Orbit101 (room101)
open Seeker.TickOrbit101 (Offset placed clock)
open Seeker.Lineage091 (lapRuns91)

namespace Seeker.Radius102
private theorem outside (o : Offset) (q : V3) : probeKey o q ∉ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [probeKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]

theorem wholePrice102 (n : ℕ) (o : Offset) (q : V3) :
    charge (checked n o q) = insert (probeKey o q) keys ∧
    calibration gTwo (charge (checked n o q)) = 4 ∧
    ∀ ε : NNReal, ε * calibration gTwo (charge (checked n o q)) = 4 * ε := by
  have free : charge (Seeker.TickOrbit101.pre o) = ∅ := by cases o <;> rfl
  have pay : charge (checked n o q) = insert (probeKey o q) keys := by
    rw [checked,outward,charge_append,charge_append,Seeker.Bill101.outwardCharge101,free,Finset.union_empty]
    change keys ∪ {probeKey o q} = _
    exact Finset.union_singleton ..
  have accounted : calibration gTwo (charge (checked n o q)) = 4 := by
    have prior := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at prior
    change ((charge _).card : NNReal) = 4
    rw [pay,Finset.card_insert_of_notMem (outside o q),Nat.cast_add,prior]; norm_num
  refine ⟨pay,accounted,fun ε => ?_⟩
  rw [accounted,mul_comm]

/-- At the original clock this is the existing whole-word bill verbatim. -/
theorem alignedPrice102 (n : ℕ) (q : V3) (ε : NNReal) :
    Seeker.Price086.bill86 ε (checked n .first q) = 4 * ε :=
  (wholePrice102 n .first q).2.2 ε

/-- On an original completed service the full probe trial executes exactly
    where the extreme is open, and its admission additionally requires four
    record units in the original launch context. -/
theorem wholeRead102 (C : NNReal) (x y : Room) (orig : Executes step sameWord.val.2 x y)
    (n : ℕ) (o : Offset) (q : V3) :
    InClass C gTwo x ⟨clock o,checked n o q⟩ ↔
      openSecondAt q true (reached n o y).1.2 ∧ 4 ≤ cap C gTwo := by
  have pre : Executes step (Seeker.TickOrbit101.pre o) (room101 n y) (reached n o y) := by
    cases o with
    | first => rfl
    | second => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
    | third => exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have prior : Executes step (outward n o) x (reached n o y) :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨y,orig,Seeker.Orbit101.lapRun101 _ _⟩,pre⟩
  have price : calibration gTwo (resource gTwo ⟨clock o,checked n o q⟩) = 4 :=
    (wholePrice102 n o q).2.1
  constructor
  · rintro ⟨⟨z,run⟩,bill⟩
    obtain ⟨w,first,u,⟨ok,_⟩,_⟩ := (executes_append step (outward n o) (test o q) _ _).mp run
    have same : w = reached n o y := (Seeker.Pair083.reached83 _ first).symm.trans (Seeker.Pair083.reached83 _ prior)
    subst w
    exact ⟨ok,price ▸ bill⟩
  · rintro ⟨ok,bill⟩
    refine ⟨⟨_,(executes_append step (outward n o) (test o q) _ _).mpr
      ⟨_,prior,_,⟨ok,rfl⟩,rfl⟩⟩,price.symm ▸ bill⟩

end Seeker.Radius102

namespace Seeker.Commute105
/-- At the aligned launch there is no same-profile predecessor in the outward ray,
even allowing a different successful serving finish. -/
theorem launch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b y b' y' : Room)
    (hy : y ∈ served92 C hr b) (hy' : y' ∈ served92 C hr b') (n : ℕ) :
    InClass C gTwo (room101 (n+1) y') ≠ InClass C gTwo y := by
  intro e
  have bad := Seeker.Radius102.profileDepth102 C hc hr b' y' b y hy' hy (n+1) 0 .first e
  omega

/-- Any total extension confined to reached outward readings has an endpoint defect. -/
theorem launchCommutator (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b y : Room)
    (hy : y ∈ served92 C hr b) (F B : Reading → Reading)
    (forwardOn : ∀ b' y', y' ∈ served92 C hr b' → ∀ n,
      F (InClass C gTwo (room101 n y')) = InClass C gTwo (room101 (n+1) y'))
    (backOnLaunch : ∃ b' y' n, y' ∈ served92 C hr b' ∧
      B (InClass C gTwo y) = InClass C gTwo (room101 n y'))
    (cancel : B (F (InClass C gTwo y)) = InClass C gTwo y) :
    F (B (InClass C gTwo y)) ≠ B (F (InClass C gTwo y)) := by
  obtain ⟨b',y',n,hy',e⟩ := backOnLaunch
  rw [e,forwardOn b' y' hy' n,cancel]
  exact launch C hc hr b y b' y' hy hy' n

end Seeker.Commute105
