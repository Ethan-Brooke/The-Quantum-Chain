/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_a_blank_book_and_a_common_turn_characterize_exact_reachability
title: The full B06 trial is reachable exactly on the corresponding orbit of blank fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: The full B06 trial is reachable exactly on the corresponding orbit of blank fields. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_earlier_field_excludes_the_opposite_calibrated_preparation

set_option autoImplicit false

namespace Seeker.Ancestry250

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
theorem literal (z : Room) (m : Memory) :
    Executes step (useWire (draw m)) z (z.1,m) := by
  have e : runWire twoModulators.dims (draw m) z.2 = m :=
    Prod.ext (funext fun _ => Raw243.constantForm z.2 _) (funext fun _ => Raw243.constantForm z.2 _)
  exact ⟨(z.1,m),⟨trivial,Prod.ext rfl e.symm⟩,rfl⟩

theorem restore (x : Room) (m : Memory) (i : Bool) (n : ℕ)
    (b : ∀ r, x.1.1 r = false)
    (g : (turnField^[n]) x.1.2 = inlet (packetAt (gainFor m i) i)) :
    Executes step (prepare n m) x (cutAt m i) := by
  obtain ⟨z,a,t,p⟩ := Origin248.turnRun n x
  have eq : (z.1,m) = cutAt m i := Prod.ext (Prod.ext (t.trans (funext b)) (p.trans g)) rfl
  have k := literal z m
  rw [eq] at k
  exact (executes_append step _ _ _ _).mpr ⟨_,a,k⟩

theorem exactOrbit (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (x : Room) (m : Memory) (i : Bool) :
    reachable C hr x m i ↔ inOrbit x m i := by
  constructor
  · rintro ⟨w,a,_⟩
    refine ⟨?_,(counts w).1,(earlier a).2.2.1⟩
    intro r
    exact Bool.eq_false_iff.mpr fun hy =>
      Bool.false_ne_true ((First224.bookLaw w a r).mpr (Or.inl hy))
  · rintro ⟨blank,n,g⟩
    exact ⟨prepare n m,priced C hc hr (restore x m i n blank g)⟩

theorem exclusive {C : NNReal} {hr : Respects C} {x : Room} {m n : Memory} {i : Bool}
    (h : reachable C hr x m i) : ¬ reachable C hr x n (!i) := by
  rintro ⟨_,a,_⟩
  obtain ⟨_,b,_⟩ := h
  exact (show ∀ j : Bool, j ≠ (!j) by decide) i (oneOrigin rfl b a)

theorem exactlyOne (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room) (m : Memory) :
    (∃! i, reachable C hr x m i) ↔ inOrbit x m false ∨ inOrbit x m true := by
  constructor
  · rintro ⟨i,h,_⟩
    cases i
    · exact .inl ((exactOrbit C hc hr _ _ _).mp h)
    · exact .inr ((exactOrbit C hc hr _ _ _).mp h)
  · intro h
    obtain ⟨i,p⟩ : ∃ i, reachable C hr x m i := by
      rcases h with p | p
      · exact ⟨false,(exactOrbit C hc hr _ _ _).mpr p⟩
      · exact ⟨true,(exactOrbit C hc hr _ _ _).mpr p⟩
    exact ⟨i,p,fun j q => (residue q).1.symm.trans (residue p).1⟩

end Seeker.Ancestry250
