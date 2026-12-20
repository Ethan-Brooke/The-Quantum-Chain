/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_timing_is_exactly_the_side_that_the_earlier_make_accepts
title: At the reached cut the native positive guard identifies the arrival time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: At the reached cut the native positive guard identifies the arrival time. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_filter_return_reconstructs_the_whole_receiving_slice_for_the_serving_word
import Theorems.Thm_APFSeeker_the_filtered_corner_returns_one_nonzero_complex_entry_at_either_timing

set_option autoImplicit false

namespace Seeker.Probe262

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

theorem lost (x : Room) (b : Bool) (closed : ¬ runs (gate b) x) :
    (act (gate b) x).1.2 = fun _ _ => zeroJ := by
  change ¬ ∃ q, TwoWays.firstOpen b (x.1.2 bottom q) at closed
  change madeFirstF bottom b x.1.2 = _
  funext p q
  have h : ¬ TwoWays.firstOpen b (x.1.2 bottom q) := fun e => closed ⟨q,e⟩
  rw [madeFirstF]
  split
  · cases b <;> simp [TwoWays.firstOpen] at h <;>
      simp [TwoWays.gainFirst,h,zeroJ]
  · rfl

theorem alive (m : Memory) (i : Bool) :
    Source241.alive (CornerScalar.joint (8,0) (input m i)) := by
  have h := live m i
  simp only [ne_eq,Prod.mk.injEq] at h
  simp [Source241.alive,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]
  omega

theorem opens (m : Memory) (i : Bool) : runs (gate i) (cleared m i) := by
  by_contra no
  have h : (selected m i).1.2 = fun _ _ => zeroJ := lost _ _ no
  have z : (start m i).1.2 site site = zeroJ := by
    change LoadedInlet.fly (lapOne (selected m i).1.2) site site = zeroJ
    rw [h]
    rfl
  rw [focused,onlyAtJ,if_pos ⟨rfl,rfl⟩] at z
  have a := alive m i
  rw [z] at a
  exact a rfl

theorem sideIff (m : Memory) (i b : Bool) :
    runs (gate b) (cleared m i) ↔ b = i := by
  constructor
  · intro h
    by_contra bad
    have e : b = !i := by cases b <;> cases i <;> simp_all
    subst b
    exact otherClosed m i h
  · rintro rfl
    exact opens m _

end Seeker.Probe262
