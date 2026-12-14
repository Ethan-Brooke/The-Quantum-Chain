/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_two_native_side_makes_isolate_the_reached_signed_corner_and_keep_both_book_answers
title: Two native side makes isolate the reached signed corner and keep both book answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: The actual reached corner opens both makes. After the makes its coefficient remains as the sole joint entry. The receiver has two native, rereadable Boolean entries.
-/
import Definitions.Def_APFSeeker_TheTwoDestinationSideRecordsAtTheReachedSignedCorner
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Field134 (firstSite secondSite port)
open Seeker.Pair083 (named83)
namespace Seeker.Capture135

theorem atCut (turn : Bool) : port (cut turn).1.2 =
    if turn then (512,-1024) else (-1024,-512) := by
  cases turn
  · exact CountedCrossing134.measuredPair.1
  · exact CountedCrossing134.turnedPair.1

theorem cutBook (turn : Bool) : (cut turn).1.1 =
    Function.update (Function.update (fun _ => false) Match128.entry true) (pairKey site) true := by
  cases turn <;> rfl

theorem freshBits (turn : Bool) : leftBit (cut turn) = false ∧ rightBit (cut turn) = false := by
  change (cut turn).1.1 _ = false ∧ (cut turn).1.1 _ = false
  rw [cutBook]
  have e : Close124.entry firstSite false ≠ Match128.entry := by decide
  have f : Record119.entry secondSite ≠ Match128.entry := by decide
  simp only [Function.update_of_ne (show Close124.entry firstSite false ≠ pairKey site by decide),
    Function.update_of_ne (show Record119.entry secondSite ≠ pairKey site by decide),
    Function.update_of_ne e,Function.update_of_ne f,true_and]

theorem makes (x : Room) (nz : (port x.1.2).1 ≠ 0) :
    Executes step first x (middle x) ∧ Executes step second (middle x) (finish x) := by
  have gate : TwoWaysGrid.openFirstAt firstSite false x.1.2 := by
    refine ⟨secondSite,?_⟩
    intro zero
    exact nz (congrArg Num4.r zero)
  have gate2 : TwoWaysGrid.openSecondAt secondSite true (middle x).1.2 := by
    refine ⟨firstSite,Or.inr (Or.inl ?_)⟩
    change (TwoWaysGrid.madeFirstF firstSite false x.1.2 firstSite secondSite).2.r ≠ 0
    simpa [port,TwoWaysGrid.madeFirstF,TwoWays.gainFirst] using nz
  have run := (Record119.writeIff secondSite (middle x) (finish x)).mpr ⟨gate2,rfl⟩
  exact ⟨Close124.run _ _ _ gate, ⟨_,⟨gate2,rfl⟩,(Record119.afterWrite _ run).2⟩⟩

theorem atDestination (turn : Bool) :
    Executes step first (cut turn) (middle (cut turn)) ∧
    Executes step second (middle (cut turn)) (finish (cut turn)) := by
  apply makes
  rw [atCut]
  cases turn <;> decide

theorem isolated (x : Room) : (finish x).1.2 =
    TwoWaysGrid.onlyAtJ firstSite secondSite
      (⟨0,0,0,0⟩,⟨(port x.1.2).1,(port x.1.2).2,0,0⟩) := by
  change TwoWaysGrid.madeSecondF _ _ (TwoWaysGrid.madeFirstF _ _ _) = _
  funext a b
  by_cases h : a = firstSite <;> by_cases k : b = secondSite <;>
    simp [TwoWaysGrid.madeSecondF,TwoWaysGrid.madeFirstF,TwoWaysGrid.onlyAtJ,h,k,
      TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,TwoWaysGrid.zeroJ,port]

theorem book (x : Room) : leftBit (middle x) = true ∧ rightBit (middle x) = rightBit x ∧
    leftBit (finish x) = true ∧ rightBit (finish x) = true := by
  obtain ⟨left,right⟩ := Close124.retains firstSite secondSite false x
  refine ⟨left,right,?_,by simp [rightBit,finish,Record119.bit,Record119.written]⟩
  change Function.update (middle x).1.1 (Record119.entry secondSite) true (Close124.entry firstSite false) = true
  rw [Function.update_of_ne (by decide : Close124.entry firstSite false ≠ Record119.entry secondSite)]
  exact left

theorem bothRead (x : Room) :
    Executes step (.cons (.grid _ (.rd (0,0) true firstSite false)) (Record119.read secondSite))
      (finish x) (finish x) := by
  obtain ⟨_,_,a,b⟩ := book x
  exact ⟨_,⟨a,rfl⟩,(Record119.readIff ..).mpr ⟨b,rfl⟩⟩

theorem met (C : NNReal) (hr : Respects C) (x : Room) (h : Seeker.Return.satisfies C hr x) :
    Seeker.Return.satisfies C hr (middle x) ∧ Seeker.Return.satisfies C hr (finish x) := by
  have hm := Close124.served C hr firstSite false x h
  refine ⟨hm,?_⟩
  intro t ht
  have old := hm t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change Function.update (middle x).1.1 (Record119.entry secondSite) true (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by decide : TiedGrid.pairRec (0,0) site false ≠ Record119.entry secondSite)]
    exact old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    exact old

end Seeker.Capture135
