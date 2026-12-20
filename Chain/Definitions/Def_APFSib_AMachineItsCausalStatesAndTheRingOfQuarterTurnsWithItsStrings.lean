/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings
title: A machine, its causal states, and the ring of quarter turns with its strings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 18:12: "Yes", to this seat's proposed scope: "the trial's minimal predictor
 (compute it, count its states, and type its uniqueness) and the gauge statement on the ring (prove the predictor
 sees only loops and strings, first odd/even, then quarter turns)", on worlds already on file and with no new
 premises. The idea is computational mechanics' causal states (Crutchfield and Young, 1989: histories with the
 same future predictions are one state), read here as B01 with P1: an object is its continuation profile, and
 objects no record tells apart are one. The odd/even ring is the 27 November file's
 (Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair, namespace APFB06.ByTheTie.Ring).
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. A machine: states, steps that each carry a state to a state, and a reading of each state. Running a list of
    steps, the first step first.
 2. Two states have one future when they read alike now and after every finite list of steps.
 3. Another machine predicts this one through a map of states when, from the image of any state, it reads alike
    along every list of steps.
 4. The causal states: the states up to having one future. Their step and their reading are well defined, since
    one future now is one future after any step, and one future reads alike now.
 5. The ring of quarter turns: three members and three links, each counted round in fours (a quarter turn is one
    count), member k joined to member k + 1 by link k. A quarter turn at a member advances that member one
    count, advances the link into it one count and takes the link out of it back one count.
 6. A string along link k: the link, plus the member at its start, less the member at its end. The loop: the
    three links added.
 7. On the 27 November ring, its three strings read together.
note: The quarter-turn ring lifts the 27 November ring's turn (one of two values) to a turn of one of four values,
 the knock read as one count. Its orientation (into a member, out of it) is this seat's choice; the opposite
 choice gives the same results with strings negated. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFSib.Predictor

variable {S A O : Type}

/-- Run a list of steps, the first step first. -/
def run (step : A → S → S) : List A → S → S
  | [], x => x
  | a :: w, x => run step w (step a x)

/-- Two states have one future: they read alike now and after every finite list of steps. -/
def SameFuture (step : A → S → S) (read : S → O) (x y : S) : Prop :=
  ∀ w : List A, read (run step w x) = read (run step w y)

/-- Another machine predicts this one through a map of states. -/
def Predicts (step : A → S → S) (read : S → O) {S' : Type} (step' : A → S' → S') (read' : S' → O)
    (f : S → S') : Prop :=
  ∀ (w : List A) (x : S), read' (run step' w (f x)) = read (run step w x)

/-- Having one future, as a setoid. -/
def futureSetoid (step : A → S → S) (read : S → O) : Setoid S where
  r := SameFuture step read
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h1 h2 w => (h1 w).trans (h2 w)⟩

/-- The causal states: the states up to having one future. -/
abbrev CausalState (step : A → S → S) (read : S → O) : Type := Quotient (futureSetoid step read)

/-- The step of the causal states. -/
def causalStep (step : A → S → S) (read : S → O) (a : A) :
    CausalState step read → CausalState step read :=
  Quotient.map (step a) (fun _ _ h w => h (a :: w))

/-- The reading of the causal states. -/
def causalRead (step : A → S → S) (read : S → O) : CausalState step read → O :=
  Quotient.lift read (fun _ _ h => h [])

end APFSib.Predictor

namespace APFSib.OddEvenRing

/-- The three strings of the 27 November ring, read together. -/
def ringStrings (x : APFB06.ByTheTie.Ring.GS) : Fin 3 → Bool := fun k => APFB06.ByTheTie.Ring.string k x

end APFSib.OddEvenRing

namespace APFSib.QuarterTurnRing

/-- A state: a count in four for each of three members, and for each of three links. -/
abbrev QS : Type := (Fin 3 → ZMod 4) × (Fin 3 → ZMod 4)

/-- A quarter turn at member `i`: the member advances one count, the link into it one count, and the link out of
it goes back one count. Link `k` runs from member `k` to member `k + 1`. -/
def quarterTurn (i : Fin 3) (x : QS) : QS :=
  (fun j => if j = i then x.1 j + 1 else x.1 j,
   fun k => x.2 k + (if k + 1 = i then 1 else 0) - (if k = i then 1 else 0))

/-- A string along link `k`: the link, plus the member at its start, less the member at its end. -/
def qstring (k : Fin 3) (x : QS) : ZMod 4 := x.2 k + x.1 k - x.1 (k + 1)

/-- The three strings. -/
def qstrings (x : QS) : Fin 3 → ZMod 4 := fun k => qstring k x

/-- The loop: the three links added. -/
def qloop (x : QS) : ZMod 4 := x.2 0 + x.2 1 + x.2 2

end APFSib.QuarterTurnRing
