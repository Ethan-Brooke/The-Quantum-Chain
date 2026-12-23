/-
name: APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely
title: A rule that chooses when to cross while the gates answer freely
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: GateRule, Options, hot, one, admits, honest, oneOnly, Back, Net, Row, test, testDec, verified. It must bring the ring to rest with its drive crossed, whatever answers.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

abbrev GateRule := St → Bool

abbrev Options := St → Gates → Prop

def hot (z : St) (i : Fin 8) := eightStep z.1 z.2 i ≠ z.2 i

def one (z : St) (i : Fin 8) : Gates :=
  fun j => if j = i then eightStep z.1 z.2 j else z.2 j

def admits (Uo : Options) := ∀ z i, hot z i → Uo z (one z i)

def honest (Uo : Options) := ∀ z y, Uo z y → change z y

def oneOnly (z : St) (y : Gates) := ∃ i, hot z i ∧ y = one z i

/-- After the initial crossing, stop at the first settled state. On a
  release the rule must work for every offered nonempty response.
  Induction requires a finite successful return on every branch. -/
inductive Back (Uo : Options) (f : GateRule) (d : Bool) : St → Prop
  | done {z} : held z → z.1 ≠ d → Back Uo f d z
  | cross {z} : ¬held z → f z = true → Back Uo f d (flip z) → Back Uo f d z
  | release {z} : ¬held z → f z = false → (∃ y, Uo z y) →
      (∀ y, Uo z y → Back Uo f d (z.1,y)) → Back Uo f d z

/-- An adverse response for each possible decision. At the singled-out
  state x it suffices to give a continuation for the drive crossing. -/
structure Net (d : Bool) (x : St) where
  states : Set St
  entry : x ∈ states
  stop : ∀ z ∈ states, held z → z.1 = d
  cross : ∀ z ∈ states, ¬held z → flip z ∈ states
  gate : ∀ z ∈ states, ¬held z → z = x ∨ ∃ i, hot z i ∧ (z.1,one z i) ∈ states

/-- Each row holds the current state, flip successor, chosen gate,
    and successor for that gate. All edges are checked by Lean. -/
structure Row (n : ℕ) where
  state : St
  reverse : Fin n
  index : Fin 8
  next : Fin n

def test {n : ℕ} (tab : Fin n → Row n) (d : Bool) (x : St) (i : Fin n) : Prop :=
  let r := tab i
  let z := r.state
  if held z then z.1 = d else
    flip z = (tab r.reverse).state ∧ (z = x ∨
      (eightStep z.1 z.2 r.index ≠ z.2 r.index ∧ (z.1,one z r.index) = (tab r.next).state))

instance testDec {n : ℕ} (tab : Fin n → Row n) (d : Bool) (x : St) (i : Fin n) :
    Decidable (test tab d x i) := by unfold test; dsimp only; infer_instance

def verified {n : ℕ} (tab : Fin n → Row n) (d : Bool) (x : St)
    (j : Fin n) (entry : (tab j).state = x) (h : ∀ i, test tab d x i) : Net d x where
  states := {z | ∃ i, (tab i).state = z}
  entry := ⟨j,entry⟩
  stop := by
    rintro _ ⟨i,rfl⟩ e
    simpa only [test,if_pos e] using h i
  cross := by
    rintro _ ⟨i,rfl⟩ e
    have g := h i
    simp only [test,if_neg e] at g
    exact ⟨_,g.1.symm⟩
  gate := by
    rintro _ ⟨i,rfl⟩ e
    have g := h i
    simp only [test,if_neg e] at g
    exact g.2.imp_right fun b => ⟨_,b.1,_,b.2.symm⟩

end FreeGate
