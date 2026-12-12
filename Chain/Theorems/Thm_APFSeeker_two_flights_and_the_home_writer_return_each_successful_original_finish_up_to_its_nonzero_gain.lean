/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain
title: Two flights and the home writer give an exact return on every original serving finish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: The two independent opposed entries each acquire the same nonzero gain. The writer preserves the served book and complete mark memory.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedHomeComponentsOnAnOriginalGrid
import Definitions.Def_APFSeeker_TheArmedOneAndTwoFlightWordsOfTheOriginalGrid
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false
namespace Seeker.Home100

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter APFOne.CornerScalar
open APFOne.TicksBeforePair (site)
open APFOne.WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open Seeker.Dispatch (Room)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Derivation (zeroGain sameWord)
open Seeker.Orbit101 (room101)
open Seeker.Return (satisfies)

/-- Each original tick is additive on its complete two-way field. -/
theorem additiveTick (k : Fin 3) (F G : JField) :
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [tickSecond,addField,jadd,nadd,MarkGrid.tickField,MarkWorld.relay] <;> ring

/-- One whole aligned flight commutes with any common complex multiplier. -/
theorem scaleLap (v : ℤ × ℤ) (F : JField) :
    fly (field v F) = field v (fly F) := by
  simp only [fly,(CornerScalar.tick v _ _).2]

/-- The original six ticks multiply each of the two independent opposed complex entries
by minus four times the imaginary unit. No relation between those entries is assumed. -/
theorem opposedTransfer (j : Joint2) :
    twoFlightReading (onlyAtJ site site (gainPair false j)) = joint zeroGain (gainPair false j) := by
  let a := (j.1.y,j.1.z)
  let b := (j.2.r,j.2.x)
  have split : onlyAtJ site site (gainPair false j) =
      addField (field a (onlyAtJ site site (opposedBasis false)))
               (field b (onlyAtJ site site (opposedBasis true))) := by
    funext p q
    by_cases eq : p=site ∧ q=site <;> apply Prod.ext <;> apply Num4.ext <;>
      simp [gainPair,onlyAtJ,eq,addField,field,joint,num,opposedBasis,jadd,cmul,nadd,zeroJ,a,b]
  have add (F G : JField) : twoFlightReading (addField F G) =
      jadd (twoFlightReading F) (twoFlightReading G) := by
    simp only [twoFlightReading,fly,additiveTick]
    rfl
  have scale (v : ℤ × ℤ) (F : JField) : twoFlightReading (field v F) = joint v (twoFlightReading F) := by
    unfold twoFlightReading
    rw [scaleLap,scaleLap]
    exact CornerScalar.project ..
  have basic (c : Bool) : twoFlightReading (onlyAtJ site site (opposedBasis c)) =
      joint zeroGain (opposedBasis c) := by cases c <;> decide +kernel
  rw [split,add,scale,scale,basic,basic]
  apply Prod.ext <;> apply Num4.ext <;> simp [a,b,zeroGain,joint,num,gainPair,opposedBasis,jadd,cmul,nadd] <;> ring

/-- A successful serving finish is supported at home on the actual writer output;
the original pair key is on and the opposed entries are jointly nonzero. -/
theorem servedShape {x y : Room} (run : Executes APFOne.step sameWord.val.2 x y) :
    ∃ j : Joint2, y.1.2 = onlyAtJ site site (gainPair false j) ∧
      y.1.1 (pairKey site) = true ∧ gainPair false j ≠ zeroJ := by
  obtain ⟨t,_,w,write,keep⟩ := (executes_append APFOne.step Seeker.Coupling.motion (writeServe site) x y).1 run
  obtain ⟨openHome,atWrite⟩ := (WriterBoundary.writer_rule site t w).1 write
  obtain ⟨_,atEnd⟩ := (ServingMotion.executes_iff site w y).1 keep
  refine ⟨t.1.2 site site,?_,?_,openHome⟩
  · rw [atEnd,atWrite]; rfl
  · rw [atEnd,atWrite]; change Function.update t.1.1 (pairKey site) true (pairKey site) = true; simp

/-- At the second lap the bare writer is enabled and reuses the same key. -/
theorem captureTwo {x y : Room} (run : Executes APFOne.step sameWord.val.2 x y) :
    APFOne.step gTwo gTwo (writer site) (room101 2 y) (state zeroGain y) := by
  obtain ⟨j,loc,paid,live⟩ := servedShape run
  have projected : gainPair false ((room101 2 y).1.2 site site) = joint zeroGain (gainPair false j) := by
    change twoFlightReading y.1.2 = _
    rw [loc,opposedTransfer]
  have nz : joint zeroGain (gainPair false j) ≠ zeroJ := by
    intro killed
    apply live
    apply Prod.ext <;> apply Num4.ext <;>
      simp [joint,num,zeroGain,gainPair,cmul,zeroJ,Num4.mk.injEq] at killed ⊢ <;> omega
  have sameBook : Function.update y.1.1 (pairKey site) true = y.1.1 := by
    funext k; by_cases e : k = pairKey site
    · subst k; rw [Function.update_self,paid]
    · exact Function.update_of_ne e ..
  apply (WriterBoundary.writer_rule site _ _).2
  refine ⟨projected ▸ nz,?_⟩
  change state zeroGain y = ((Function.update y.1.1 (pairKey site) true,
      onlyAtJ site site (gainPair false ((room101 2 y).1.2 site site))),y.2)
  rw [sameBook,projected,CornerScalar.localized,←loc]
  rfl

/-- Any number of flights from an original serving finish still meets the original carried task. -/
theorem taskOnFlight (C : NNReal) (hr : Respects C) {x y : Room}
    (run : Executes APFOne.step sameWord.val.2 x y) (n : ℕ) : satisfies C hr (room101 n y) := by
  obtain ⟨cut,_,w,_,keep⟩ := (executes_append APFOne.step Seeker.Coupling.motion (writeServe site) x y).1 run
  obtain ⟨paid,finish⟩ := (ServingMotion.executes_iff site w y).1 keep
  rw [finish]
  exact FamilyRepair.established C hr site (room101 n w) paid

end Seeker.Home100
