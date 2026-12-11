/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 294, 2026-11-29; not gated, not reviewed)
name: APFProc_AProcessAsATreeOfInstrumentStepsItsChannelAndTheChannelsRealizedFromASituation
title: A process as a tree of instrument steps: done, or one step of an instrument with finitely many branches, each with its weight and its operator on the number, followed on each branch by a process; the channel of a process; an instrument at a situation with the situation each branch ends at; a process that runs from a situation on the instruments offered; and the channels realized from a situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:15 Pacific: "Let's return to our work proceed as advised". This
 seat's RULING of 08:27 (processes read under the apparatus condition): "What a process then is. A family of the one
 world's words, steered by what each makes, with branches. Each step may draw its fresh second way. The process acts
 on a state as the mixture its branches leave, each branch's weight kept ... The definition is this seat's to draw,
 and the author's to read." Sib's RULING RECORD of 09:50 (calls 67 to 73 with this seat's two riders: a way whose
 state the records fix may be reset to a known start, the records kept). The channels of pass 292 (Chan, ad).
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world
 is named: the instruments a world offers are a parameter. Which instruments the one world offers under the
 condition is piece 3 of the RULING of 08:27.
statement: in words.
 1. Proc: a process is done, or a step of an instrument with n branches, each with a weight w j and an operator K j on
    the number, followed on branch j by a process cont j.
 2. act p: the channel of p. Done leaves every matrix as it is; a step takes ρ to the sum over its branches of w j
    times the channel of cont j applied to K j ρ K jᴴ.
 3. Instr S: an instrument, its n branches' weights and operators and the situation each branch ends at.
 4. Runs I s p: p runs from s on the instruments I offers. Done runs from every situation; a step runs from s when its
    instrument is offered at s and each branch's process runs from the situation where that branch ends.
 5. Realized I s: the channels of the processes that run from s.
note: A world's branch whose operator on the number is c times a unitary V enters as weight |c|² and operator V: the
 channel of c V is |c|² times that of V. The reset of a way whose state the records fix, and the reading that ends a
 step, are inside an instrument: an instrument is one step as the number sees it. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries

set_option autoImplicit false
open Matrix APFSib.Steering

namespace APFProc.Trees
open APFProc.Channels

/-- 1. A process: done, or one step of an instrument with n branches, each with its weight and its operator on the
number, followed on each branch by a process. -/
inductive Proc : Type where
  | done : Proc
  | step (n : ℕ) (w : Fin n → ℝ) (K : Fin n → M2) (cont : Fin n → Proc) : Proc

/-- 2. The channel of a process: each branch's operator, then that branch's process, weighted. -/
def act : Proc → Chan
  | .done => fun ρ => ρ
  | .step n w K cont => fun ρ => ∑ j : Fin n, ((w j : ℝ) : ℂ) • act (cont j) (ad (K j) ρ)

/-- 3. An instrument at a situation: its branches' weights and operators, and the situation each branch ends at. -/
structure Instr (S : Type) : Type where
  n : ℕ
  w : Fin n → ℝ
  K : Fin n → M2
  ends : Fin n → S

/-- 4. A process runs from s on the instruments I offers: each step's instrument is offered where it is taken, and
each branch goes on from the situation where it ends. -/
inductive Runs {S : Type} (I : S → Set (Instr S)) : S → Proc → Prop where
  | done (s : S) : Runs I s .done
  | step (s : S) (ins : Instr S) (h : ins ∈ I s) (cont : Fin ins.n → Proc)
      (hc : ∀ j, Runs I (ins.ends j) (cont j)) : Runs I s (.step ins.n ins.w ins.K cont)

/-- 5. The channels realized at s: those of the processes that run from s. -/
def Realized {S : Type} (I : S → Set (Instr S)) (s : S) : Set Chan := {Φ | ∃ p, Runs I s p ∧ act p = Φ}

theorem act_step (n : ℕ) (w : Fin n → ℝ) (K : Fin n → M2) (cont : Fin n → Proc) (ρ : M2) :
    act (.step n w K cont) ρ = ∑ j : Fin n, ((w j : ℝ) : ℂ) • act (cont j) (ad (K j) ρ) := rfl

end APFProc.Trees
