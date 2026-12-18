/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_the_original_opposed_output_and_the_lower_contact_separate_exactly_the_diagonal_difference
title: For fixed opposed entries the outgoing corner separates exactly the diagonal difference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: For fixed opposed entries the outgoing corner separates exactly the diagonal difference. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_lower_contact_opens_on_both_inputs_but_changes_the_opposed_sum

set_option autoImplicit false

namespace Seeker.Witness271

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Fork240 (mix)
open Seeker.Home263 (outputField)

theorem whatChanged (j k : Joint2) (h : gainPair false j = gainPair false k) :
    mix (outputField (back j)) (pos true) (pos true) =
      mix (outputField (back k)) (pos true) (pos true) ↔
    j.1.r - j.2.y = k.1.r - k.2.y ∧ j.1.x - j.2.z = k.1.x - k.2.z := by
  rw [analyzer,analyzer]
  simp only [gainPair,Prod.mk.injEq,Num4.mk.injEq] at h
  obtain ⟨⟨_,_,a,b⟩,c,d,_⟩ := h
  have scale (x y : ℤ) : 8*x = 8*y ↔ x = y := by omega
  simp [a,b,c,d,scale]

theorem darkIff (j : Joint2) (h : Source241.opposed j) :
    mix (outputField (back j)) (pos true) (pos true) = zeroJ ↔
      j.1.r = j.2.y ∧ j.1.x = j.2.z := by
  rw [analyzer]
  unfold Source241.opposed at h
  simp [zeroJ,h.1,h.2,sub_eq_zero]

theorem actualContrast (m : Memory) :
    let a := here (start m true false)
    let b := here (start m true true)
    gainPair false a = gainPair false b ∧ Source241.opposed a ∧ Source241.opposed b ∧
    (a.1.r ≠ a.2.y ∨ a.1.x ≠ a.2.z) ∧ (b.1.r = b.2.y ∧ b.1.x = b.2.z) := by
  dsimp only
  rw [Raw267.beforeService,Raw267.beforeService]
  generalize reference m = r
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> unfold Source241.opposed <;> decide +kernel

end Seeker.Witness271
