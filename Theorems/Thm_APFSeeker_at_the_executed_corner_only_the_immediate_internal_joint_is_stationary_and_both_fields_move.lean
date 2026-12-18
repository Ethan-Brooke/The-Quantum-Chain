/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_at_the_executed_corner_only_the_immediate_internal_joint_is_stationary_and_both_fields_move
title: The two actual ticks separate local stationarity from motion with the complete three-key history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The two actual ticks separate local stationarity from motion with the complete three-key history. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_fixed_corner_makes_and_rereads_the_delayed_answer_with_the_entire_four_key_history
import Theorems.Thm_APFSeeker_the_four_actual_destinations_reassemble_Sibs_corner_without_a_uniform_field

set_option autoImplicit false

namespace Seeker.Home263

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open Seeker.Fork240 (pos mix raw joined hops hit)
open APFSib.TheTieAlongTheAxes (nextJ)

theorem localAtHome (m : Memory) (i use : Bool) :
    let F := (ready (start m i use)).1.2
    collect (mix F) = nextJ (F site site) ∧
    ((∃ a b, collect (mix F) = TwoWays.jcmul a b (F site site)) ↔ i = true) ∧
    (∀ a b, mix F ≠ CornerScalar.field (a,b) F) := by
  intro F
  let j := home m i
  have f : F = outputField j := wholeField m i use
  let a := 4*j.1.z
  let b := -4*j.1.y
  let c := 4*j.2.x
  let d := -4*j.2.r
  have r : F site site = raw a b c d := by
    rw [f,outputField,seed,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  have e : collect (mix F) = nextJ (F site site) := by
    rw [r,f]
    exact destinations a b c d
  have eq : (c = -a ∧ d = -b) ↔ Source241.opposed j := by
    unfold a b c d Seeker.Source241.opposed
    omega
  refine ⟨e,?_,?_⟩
  · rw [e,r,localMode,eq,(entries m i).2]
  · have nz : Source241.alive j := (entries m i).1
    have live : (a,b) ≠ ((0,0) : ℤ × ℤ) := by
      unfold Source241.alive at nz
      simp only [ne_eq,Prod.mk.injEq] at nz ⊢
      unfold a b
      omega
    rw [f]
    exact moves a b c d live

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i use : Bool) :
    let y := ready (start m i use)
    let s := joined y
    let F := y.1.2
    let w := (route m i use).append hops
    Executes step w (src m) s ∧ charge w = keys ∧
    InClass C gTwo (src m) ⟨Fork240.both,w⟩ ∧
    collect s.1.2 = nextJ (F site site) ∧
    ((∃ a b, collect s.1.2 = TwoWays.jcmul a b (F site site)) ↔
      cls C (written (start m i use)) = (alignTwo C hr site).carrier) ∧
    (runs hit s ↔ i = false) ∧
    (∀ a b, s.1.2 ≠ CornerScalar.field (a,b) F) := by
  intro y s F w
  have h := (named C hc hr m i use).2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,k,b⟩ := Fork240.freeHops y
  have e : Executes step w (src m) s := (executes_append step _ _ _ _).mpr ⟨y,h.1,k⟩
  have cost : charge w = keys := by unfold w; rw [charge_append,b,Finset.union_empty,h.2.2.1]
  have fit : calibration gTwo (charge w) ≤ cap C gTwo := by
    rw [cost,Fork240.basic]
    exact Fork240.capacity C hc
  obtain ⟨d,j,u⟩ := localAtHome m i use
  exact ⟨e,cost,⟨⟨s,e⟩,fit⟩,d,j.trans (carrierIff C hc hr m i use).symm,
    assay m i use,u⟩

end Seeker.Home263
