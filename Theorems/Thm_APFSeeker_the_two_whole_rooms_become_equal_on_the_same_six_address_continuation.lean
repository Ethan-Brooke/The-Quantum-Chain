/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_two_whole_rooms_become_equal_on_the_same_six_address_continuation
title: At six the same continuation reunites the entire rooms and every priced future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: At six the same continuation reunites the entire rooms and every priced future. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_continuation_after_either_service_meets_both_demands_at_exactly_six
import Theorems.Thm_APFSeeker_the_earlier_entry_separates_physical_profiles_before_and_after_any_five_address_return

set_option autoImplicit false

namespace Seeker.Request274

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)

theorem commonField (x y : Room) (eq : x.1.2 = y.1.2) :
    (reunited x).1.2 = (reunited y).1.2 := by
  have same : flip (backHome (target x false)).1.2 =
      flip (backHome (target y false)).1.2 := by rw [roll,roll,eq]
  exact congrArg (TwoWaysGrid.madePairF site true) (congrArg flip same)

theorem sameRoom (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    reunited (served m false) = reunited (served m true) := by
  have bk (b : Bool) (k : TiedGrid.Rc) :
      (reunited (served m b)).1.1 k = true ↔
        (src m).1.1 k = true ∨ Sum.inl k ∈ pairKeys := by
    rw [First224.bookLaw _ (together C hc hr m b).2.1,total C hc hr]
  have fld (b : Bool) := (serve C hc hr m b).2.2.2.2
  have marks (x : Room) : (reunited x).2 = x.2 := rfl
  refine Prod.ext (Prod.ext ?_ (commonField _ _ ((fld false).trans (fld true).symm))) ?_
  · funext k
    exact Bool.eq_iff_iff.mpr ((bk false k).trans (bk true k).symm)
  · rw [marks,marks]
    exact (equalInputs m).2.2

theorem future (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo (src m) ⟨g,(complete m false).append v⟩ ↔
    InClass C gTwo (src m) ⟨g,(complete m true).append v⟩ := by
  rw [(together C hc hr m false).2.2.2.2.2.2 v,
    (together C hc hr m true).2.2.2.2.2.2 v,sameRoom C hc hr m]

theorem threshold (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (∃ (v w : W) (x y : Room),
      Executes step ((service m false).append v) (src m) x ∧
      Executes step ((service m true).append w) (src m) y ∧
      InClass C gTwo (src m) ⟨gTwo,(service m false).append v⟩ ∧
      InClass C gTwo (src m) ⟨gTwo,(service m true).append w⟩ ∧
      satisfies C hr x ∧ satisfies C hr y ∧ cls C x = cls C y) ↔ 6 ≤ cap C gTwo := by
  constructor
  · rintro ⟨v,w,x,y,u,t,a,b,_,_,eq⟩
    by_contra! small
    exact allReturns C hc hr m v w x y u t (lt_of_le_of_lt a.2 small)
      (lt_of_le_of_lt b.2 small) eq
  · intro room
    have a := (together C hc hr m false).2
    have b := (together C hc hr m true).2
    exact ⟨serial,serial,_,_,a.1,b.1,a.2.2.2.2.1.mpr room,b.2.2.2.2.1.mpr room,
      a.2.1,b.2.1,congrArg (cls C) (sameRoom C hc hr m)⟩

end Seeker.Request274
