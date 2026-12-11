/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_AHeldStateIsAMarkThatReEnters
title: A mark that re-enters, a state held on a distinction with the run of its own re-entry, and the author's ruling of 2026-11-26 that a held state is a mark that re-enters, as a named hypothesis
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-26 20:39 Pacific: "Yes I rule it", to this seat's question "Do you rule the
 bridge, 'a held state is a mark that re-enters', with Chapter 11 in the basement?"
 (RULING_a_held_state_is_a_mark_that_re_enters_with_Chapter_11_of_Laws_of_Form_in_the_basement_2026-11-26).
 The basement's forms are the archive's (Def_LawsOfForm_Arithmetic, Def_LawsOfForm_Reentry), carried byte for
 byte in the builder's tree at pass 186.
status: Definitions only. `ReEnters` is Spencer-Brown's E3 said of a trace of values: at each step the mark
 is its own crossing of the step before, read by the basement's own `value`. `HeldOn` is a potential state every
 step of whose own re-entry, under the context's re-entry step, every kept record allows: held, not recorded.
 `basementReads`, `basementAllows` and `basementReenter` are the basement's own
 context: the two values of one mark, the one distinction read as the value, no record kept, and the mark's
 re-entry as its step. `HeldIsAMarkThatReEnters` is
 the ruling, typed by this seat; it is RULED and is carried as a named
 hypothesis, not as an input. FOUNDATION_INPUTS is not changed.
statement: in words.
 1. ReEnters f: a trace of values in which, at every step, the next value is the value of the mark crossed
    over the last one (Chapter 11's E3, said of a trace).
 2. HeldOn allows K reenter x: every state along x's own run of re-entry is allowed.
 3. HeldIsAMarkThatReEnters reads allows K reenter d: the ruling as a named hypothesis: along every held
    state's run, distinction d reads as a mark that re-enters.
 4. basementReads, basementAllows, basementReenter: the basement's own context: one distinction, read off
    the mark, with nothing forbidden and the crossing as its re-entry.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_LawsOfForm_Reentry
import Definitions.Def_APFPaper1_RecordOccupant

set_option autoImplicit false

namespace APFSib.Basement

open LawsOfForm

/-- A mark that re-enters (Laws of Form, Chapter 11, E3): at each step the mark is its own crossing of the
step before, read by the basement's own `value`. -/
def ReEnters (f : ℕ → Bool) : Prop :=
  ∀ t : ℕ, f (t + 1) = value (Form.cross (normal (f t)))

/-- A state held on the records `K`, under the context's re-entry step `reenter`: every kept record allows
every step of the state's own re-entry. So no kept record tells those steps apart. -/
def HeldOn {X Rec : Type*} (allows : Rec → X → Prop) (K : Finset Rec) (reenter : X → X) (x : X) : Prop :=
  ∀ t : ℕ, (reenter^[t] x) ∈ APFPaper1.RecordOccupant.allowed allows K

/-- The ruling of 2026-11-26 20:39 Pacific, typed: a held state is a mark that re-enters. For every state
held on `K`, its reading of the distinction `d` along its own re-entry is a mark that re-enters. RULED; a
named hypothesis. -/
def HeldIsAMarkThatReEnters {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop)
    (K : Finset Rec) (reenter : X → X) (d : D) : Prop :=
  ∀ x : X, HeldOn allows K reenter x → ReEnters (fun t => reads d (reenter^[t] x))

/-- The basement's own context: states the two values of one mark, the one distinction read as the
value, no record kept. -/
def basementReads : Unit → Bool → Bool := fun _ v => v

/-- With no record kept, every record allows every state. -/
def basementAllows : Empty → Bool → Prop := fun _ _ => True

/-- The basement's re-entry step: the mark crossed, read by the basement's own value. -/
def basementReenter : Bool → Bool := fun b => value (Form.cross (normal b))

end APFSib.Basement
