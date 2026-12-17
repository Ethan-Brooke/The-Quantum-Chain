/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_each_diagonal_visit_flies_on_the_native_clocks_and_respects_the_other_coordinate
title: The first three ticks and the next nine execute in order and each acts only on its chosen coordinate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The first three ticks and the next nine execute in order and each acts only on its chosen coordinate. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheDiagonalVisitAndTheTwoServedHomesAroundOneMidpoint

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

theorem rowStep {F G : JField} {p : V3} (e : ∀ q, F p q = G p q) (k : Fin 3) :
    ∀ q, tickSecond k F p q = tickSecond k G p q := by
  intro q
  simp only [tickSecond,e]

theorem columnStep {F G : JField} {q : V3} (e : ∀ p, F p q = G p q) (k : Fin 3) :
    ∀ p, tickFirst k F p q = tickFirst k G p q := by
  intro p
  simp only [tickFirst,e]

theorem rowFly {F G : JField} {p : V3} (e : ∀ q, F p q = G p q) :
    ∀ q, fly F p q = fly G p q := by
  have a := rowStep (rowStep (rowStep e 1) 2) 0
  have b := rowStep (rowStep (rowStep a 1) 2) 0
  exact rowStep (rowStep (rowStep b 1) 2) 0

theorem across {s t : V3} {J K : Joint2}
    (e : left (onlyAtJ s s J) t s = K) :
    fly (left (onlyAtJ s s J)) t t = fly (valueAt s K) t t := by
  apply rowFly
  intro q
  by_cases h : q = s
  · subst q
    simpa only [valueAt,if_true] using e
  · have z (v : V3) : onlyAtJ s s J v q = (fun _ _ => zeroJ : JField) v q := by
      simp [onlyAtJ,h]
    have k := columnStep (F := onlyAtJ s s J) (G := fun _ _ => zeroJ) (q := q) z 1
    have u := columnStep (columnStep k 2) 0 t
    rw [show left (onlyAtJ s s J) t q = zeroJ from u]
    simp [valueAt,h]

theorem flyRun (s : Room) : Executes step nine s (carry s (fly s.1.2)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem hopRun (s : Room) : Executes step hop s (carry s (fly (left s.1.2))) := by
  have a : Executes step first s (carry s (left s.1.2)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  exact (executes_append step first nine _ _).mpr ⟨_,a,flyRun _⟩

end Seeker.Clock200
