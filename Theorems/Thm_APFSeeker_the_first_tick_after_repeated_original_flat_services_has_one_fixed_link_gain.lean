/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_first_tick_after_repeated_original_flat_services_has_one_fixed_link_gain
title: The first tick after repeated original services has one fixed contact gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5 and original B06 repeated service 098, compared at the specified first-tick contact of 078.
statement: The actual unchanged service reaches both incoming rows, whose sum has a fixed signed gain. Its complete original history keeps the full task and its three keys.
-/
import Definitions.Def_APFSeeker_TheFlatFirstTickAndItsTwoIncomingRows

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.TicksAsWords (ticksSecond)
open APFMark.Inside (twoModulators)
open Seeker.Repeat098
open Seeker.Contact (Memory)
open APFPaper6.TwoWays (Joint2 singlet cmul)
open APFPaper6.TwoWaysGrid (tickSecond onlyAtJ)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
open Seeker.Derivation (sameWord)
open Seeker.Price086 (bill86)
open APFOne.OccupiedFlight (charge)
open APFOne.FirstPairRecord (start)

namespace Seeker.FlatEdge134

theorem packetForGain (v : ℤ × ℤ) :
    tickSecond 1 (CornerScalar.field v seed98) site (MarkGrid.behind 1 site) = packet v := by
  obtain ⟨a,b⟩ := v
  apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
    simp [tickSecond,CornerScalar.field,CornerScalar.joint,CornerScalar.num,seed98,site,
      MarkGrid.tickField,MarkGrid.behind,MarkGrid.ahead,MarkWorld.relay,onlyAtJ,singlet,cmul,packet,
      TwoWaysGrid.zeroJ]

theorem fixedGain (v : ℤ × ℤ) :
    output (packet v) = (⟨-1,-1⟩ : GaussianInt) * ⟨v.1,v.2⟩ := by
  apply Zsqrtd.ext <;> simp [output,packet] <;> ring

theorem atCut (n : ℕ) (m : Memory) :
    (cut n m).1.2 site (MarkGrid.behind 1 site) = packet (gain98 n) := by
  change tickSecond 1 (end98 n m).1.2 site (MarkGrid.behind 1 site) = _
  rw [field98,packetForGain]

theorem namedFlight (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) (n : ℕ) :
    let s := end98 n m
    let y := cut n m
    let z := end98 (n+1) m
    let x := start site b m
    let w := repeatWord98 (n+1)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step (repeatWord98 n) x s ∧ Executes step forward s y ∧
    Executes step remaining y z ∧ Executes step sameWord.val.2 s z ∧
    (y.1.2 site (MarkGrid.behind 1 site) = packet (gain98 n)) ∧
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3 * ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
       (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro s y z x w
  obtain ⟨_,_,before,_,_,_,_⟩ := allServices98 C hc hr b m n
  obtain ⟨owner,member,all,ad,task,price,bill⟩ := allServices98 C hc hr b m (n+1)
  obtain ⟨whole,_,_⟩ := nextService98 C hc hr n m
  have tick : Executes step forward s y := ⟨y,⟨trivial,rfl⟩,rfl⟩
  have split : Executes step (forward.append remaining) s z := whole
  obtain ⟨v,toV,fromV⟩ := (executes_append step forward remaining s z).1 split
  have ve : v = y := (Seeker.Pair083.reached83 _ toV).symm.trans (Seeker.Pair083.reached83 _ tick)
  subst v
  refine ⟨owner,member,before,tick,fromV,whole,atCut n m,all,ad,task,price,bill,?_⟩
  intro t u
  rw [Seeker.Close124.fitsAfter C _ all,price]

theorem thirdService (m : Memory) :
    output ((cut 2 m).1.2 site (MarkGrid.behind 1 site)) = ⟨64,-64⟩ ∧
    output ((cut 2 m).1.2 site (MarkGrid.behind 1 site)) ≠ ⟨-32,-96⟩ := by
  rw [atCut]
  decide

end Seeker.FlatEdge134
