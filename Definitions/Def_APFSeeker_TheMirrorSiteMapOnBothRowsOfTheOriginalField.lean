/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_TheMirrorSiteMapOnBothRowsOfTheOriginalField
title: The literal mirror step on the two rows with the first way kept as a reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The literal mirror step on the two rows with the first way kept as a reference. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_original_word_leaves_an_exposed_row_or_a_free_flight_from_one_address
import Theorems.Thm_APFSib_the_walks_second_node_is_the_mirror_hand_and_a_sign_by_the_count_times_the_third_map_couples_the_hands_with_an_exact_gap_at_rest

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

abbrev Face := C2 × C2
abbrev Wave := V3 → V3 → Face

def see (F : JField) : Wave := fun p q => (toC (F p q).1,toC (F p q).2)

def signAt (v : V3) : ℝ := if height v % 4 < 2 then 1 else -1

def spin (c d : ℂ) (q : V3) (w : C2) : C2 :=
  (c * w.1 + I * d * signAt q * w.2, c * w.2 + I * d * signAt q * w.1)

def mix (c d : ℂ) (X : Wave) : Wave :=
  fun p q => (spin c d q (X p q).1,spin c d q (X p q).2)

def move (k : Fin 3) (X : Wave) : Wave := fun p q =>
  (cTick k (fun v => (X p v).1) q,cTick k (fun v => (X p v).2) q)

def round (X : Wave) := move 0 (move 2 (move 1 X))

def origin : Joint2 := (⟨0,0,0,-4⟩,⟨0,4,0,0⟩)
def impulse := onlyAtJ site site origin
def initial : Wave := see impulse

def stays (X : Wave) : Prop := ∀ p q, p ≠ site → X p q = 0
def both (X : Wave) : Prop := (∃ q, (X site q).1 ≠ 0) ∧ (∃ q, (X site q).2 ≠ 0)
def high (X : Wave) (q : V3) : Prop :=
  ∀ v, height q ≤ height v → v ≠ q → X site v = 0
def low (X : Wave) (q : V3) : Prop :=
  ∀ v, height v ≤ height q → v ≠ q → X site v = 0

def upper (J : Face) : C2 := (J.1.1 + I * J.1.2,J.2.1 + I * J.2.2)
def lower (J : Face) : C2 := (J.1.1 - I * J.1.2,J.2.1 - I * J.2.2)
def two (X : Wave) : Prop := ∃ u v, u ≠ v ∧ X site u ≠ 0 ∧ X site v ≠ 0

def edges (X : Wave) : Prop :=
  ∃ u v, height v ≤ height u ∧ high X u ∧ low X v ∧ upper (X site u) ≠ 0 ∧ lower (X site v) ≠ 0

def possible (k : Fin 3) (X : Wave) : Prop := ∃ F, Trail k F ∧ see F = X

def peak := ahead 0 (ahead 2 (ahead 1 site))

abbrev served : Seeker.Dispatch.Room := Seeker.Derivation.flatFinish Seeker.Pair083.named83

/-- On the original three addresses only the opposed pair can be made. -/
inductive Old : Fin 3 → JField → Prop
  | seed (k : Fin 3) (p : V3) (J : Joint2) : Old k (onlyAtJ p p (gainPair false J))
  | more {k F} (t : Old k F) : Old (k+1) (tickSecond (k+1) F)

def narrow (k : Fin 3) (F : JField) := rim (flip F) ∨ Old k F

def possibleOld (k : Fin 3) (X : Wave) := ∃ F, Old k F ∧ see F = X
end

end Seeker.Mirror209
