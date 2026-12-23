/-
name: APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount
title: A rule on finitely many states drawn as marks, and the marks of an account
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 drawnAs: the marks of a rule, two for each state. wait, nextAnswer, past, when: how long until an answer comes, which it is, and on past it. most, Standing, atStart, settle, comesAt:
 the place in an account with what is owed, and one step. marksOf: the marks of an account, read from answer to answer.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheListOfATrialsOwnCompletedRunsOutputByOutput
import Theorems.Thm_APFSib_by_that_rule_on_the_list_of_a_trials_own_completed_runs_each_answer_comes_in_its_share_of_whole_bills_in_any_order_and_whatever_is_owed_at_the_start

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k : ℕ}

section drawn

variable {σ : Type} [Fintype σ] [DecidableEq σ] (on : σ → σ) (r : σ → Fin k) (s₀ : σ)

open Classical in
/-- The marks of a rule. Two for each state: one that is drawn when the rule stands there, and one that is drawn when it is not about to. -/
noncomputable def drawnAs : Marks k where
  ι := σ × Bool
  fin := inferInstance
  dec := inferInstance
  reads i := if i.2 then [(i.1, false)] else (Finset.univ.filter fun s => on s = i.1).toList.map fun s => (s, true)
  start i := xor (decide (i.1 = s₀)) (!i.2)
  answer s := if h : ∃ q, s (q, true) = true then r h.choose else r s₀

end drawn

section answers

variable {σ : Type} (f : σ → σ) (c : σ → Option (Fin k)) (o₀ : Fin k) (s₀ : σ)

/-- How long it is, from a state, until an answer comes. -/
noncomputable def wait (s : σ) : ℕ := sInf {t | c (f^[t] s) ≠ none}

/-- The answer that then comes. -/
noncomputable def nextAnswer (s : σ) : Fin k := (c (f^[wait f c s] s)).getD o₀

/-- And on, past it. -/
noncomputable def past (s : σ) : σ := f^[wait f c s + 1] s

/-- The step at which the answers come to be `m`. -/
noncomputable def when : ℕ → ℕ
  | 0 => 0
  | m + 1 => when m + (wait f c (f^[when m] s₀) + 1)

end answers

section account

variable (A : List (Fin k × Bool)) (hA : 0 < A.length) (d₀ : Fin k → ℕ)

/-- What may be owed at most: what was owed at the start, and one time through. -/
def most : ℕ := ∑ o, d₀ o + A.length

/-- A state of the rule: the place in the account, and what is owed to each answer. There are finitely many. -/
abbrev Standing : Type := Fin A.length × (Fin k → Fin (most A d₀ + 1))

/-- One step of the rule. -/
def settle (s : Standing A d₀) : Standing A d₀ :=
  (⟨(s.1 + 1) % A.length, Nat.mod_lt _ hA⟩, Function.update s.2 A[s.1].1
    ⟨min (if A[s.1].2 then (s.2 A[s.1].1 : ℕ) - 1 else s.2 A[s.1].1 + 1) (most A d₀), by omega⟩)

/-- What comes at a state. -/
def comesAt (s : Standing A d₀) : Option (Fin k) := if A[s.1].2 = true ∧ (s.2 A[s.1].1 : ℕ) = 0 then some A[s.1].1 else none

/-- The start. -/
def atStart : Standing A d₀ := (⟨0, hA⟩, fun o => ⟨min (d₀ o) (most A d₀), by omega⟩)

/-- **The marks of an account.** Its rule, drawn, and read from answer to answer. -/
noncomputable def marksOf : Marks k :=
  drawnAs (past (settle A hA d₀) (comesAt A d₀)) (nextAnswer (settle A hA d₀) (comesAt A d₀) A[0].1) (atStart A hA d₀)

end account

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

end APFSib.ClosingOnTheOccupant
