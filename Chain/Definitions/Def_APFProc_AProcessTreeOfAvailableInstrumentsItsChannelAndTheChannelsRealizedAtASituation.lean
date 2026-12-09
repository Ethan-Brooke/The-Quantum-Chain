/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 294, 2026-11-29; not gated, not reviewed)
name: APFProc_AProcessTreeOfAvailableInstrumentsItsChannelAndTheChannelsRealizedAtASituation
title: A process tree of available instruments, on Sib's instruments of the fragment: done, or an available instrument with a process tree at each branch's next situation; a process tree's channel; and the channels realized at a situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:15 Pacific: "Let's return to our work proceed as advised"; 10:32:
 "Sb is done done". This seat's RULING of 08:27 (processes read under the apparatus condition): "What a process then
 is. A family of the one world's words, steered by what each makes, with branches ... The process acts on a state as
 the mixture its branches leave, each branch's weight kept ... The definition is this seat's to draw, and the
 author's to read." Sib's Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation (Inst: branches with K and next, the sum of KᴴK one; the available instruments A and
 their meaning sem), which these process trees share with her effect trees, so the two sides have one instrument;
 Sib's MSG_228 of 10:39. The channels of pass 292 (Chan, ad).
status: SUPPLIED definitions, about two by two complex matrices only. Nothing is derived from the inputs, and no world
 is named: the available instruments are a parameter. Which instruments the one world makes available under the
 condition is piece 3 of the RULING of 08:27.
statement: in words.
 1. PTree A sem s: a process tree at s is done, or an available instrument a at s followed, at each of its branches
    j, by a process tree at that branch's next situation.
 2. act t: the channel of a process tree. Done leaves every matrix as it is; a step takes ρ to the sum over the
    branches of the branch's tree acting on K j ρ K jᴴ.
 3. Realized A sem s: the channels of the process trees at s.
note: Sib's effect trees (Tree, eff) and these process trees read one instrument, Sib's Inst, in its two pictures:
 Kᴴ F K for an effect, K ρ Kᴴ for a state. The reset of a way whose state the records fix, and the reading that ends a
 step, are inside an instrument. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
import Definitions.Def_APFProc_ChannelsOnAWaysNumberTheirNearnessAndTheLawsOfATurnThatNeverComesBackAndABalancedQuarterTurnWithRetries

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels

namespace APFProc.Trees

/-- 1. A process tree of available instruments: done, or an available instrument with a process tree at each
branch's next situation. -/
inductive PTree {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) : S → Type where
  | done (s : S) : PTree A sem s
  | step (s : S) (a : A s) (child : (j : Fin (sem s a).n) → PTree A sem ((sem s a).next j)) : PTree A sem s

/-- 2. A process tree's channel: done leaves every matrix as it is; a step takes ρ to the sum over the branches of
the branch's tree acting on K ρ Kᴴ. -/
def act {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} : {s : S} → PTree A sem s → Chan
  | _, .done _ => fun ρ => ρ
  | _, .step s a child => fun ρ => ∑ j, act (child j) (ad ((sem s a).K j) ρ)

/-- 3. The channels of the process trees at a situation. -/
def Realized {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) (s : S) : Set Chan :=
  {Φ | ∃ t : PTree A sem s, act t = Φ}

end APFProc.Trees
