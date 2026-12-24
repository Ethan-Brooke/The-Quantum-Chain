/-
name: APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm
title: A row with each thing beside a side of its own, when it is its own reverse, and two families as one form
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: rowFrom, ItsOwnReverse, laidOut, oneWithTheOtherTurnedOver, asked, OneForm, valueOf, Shut, sense, marksIn, placeOf. The sides may change names.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AQuestionThatMayBeAskedAndWhatCanFollowAFamilyOfReadingsAndThePlaceARunOfHopsReachesOnSuchQuestions
import Theorems.Thm_APFBuilder_On_the_questions_that_may_be_asked_families_of_one_number_are_one_object_the_places_runs_of_hops_reach_on_held_rings_are_the_grid_and_none_is_paid_less_than_nought
import Definitions.Def_APFBuilder_TheFormOfAStateOfHeldRingsDrawnInMarksWithASideLeftOpenBesideEachOutputReadAgainstRing0
import Theorems.Thm_APFBuilder_Drawn_in_marks_with_a_side_left_open_beside_each_reading_two_states_with_no_record_kept_are_one_object_by_B01_exactly_when_the_algebra_makes_their_forms_one

set_option autoImplicit false

namespace APFBuilder.FamiliesAsForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661 APFBuilder.Derived662 APFBuilder.StatesAsForms LawsOfForm

variable {n : ℕ}

/-- a row of forms, each beside a side of its own, from the `k`-th side on -/
def rowFrom : ℕ → List Expr → Expr
  | _, [] => .blank
  | k, f :: l => .beside (allOf [.var k, f]) (rowFrom (k + 1) l)

/-- **It is its own reverse:** the row, and the row with everything in it crossed, are one form by the algebra once the sides have changed names -/
def ItsOwnReverse (l : List Expr) : Prop := ∃ q : Equiv.Perm ℕ, Algebra (subst (fun k => .var (q k)) (rowFrom 0 l)) (rowFrom 0 (l.map .cross))

/-- the marks of a family of readings, laid out: each output of each member, drawn or blank -/
def laidOut (L : List (Outs n)) : List Expr := L.flatMap fun o => (listed n).map fun i => asDrawn (o i)

/-- the one family, and the other turned over, laid out together -/
def oneWithTheOtherTurnedOver (A B : List (Outs n)) : List Expr := laidOut A ++ (laidOut B).map .cross

/-- where a question that may be asked leaves a family: the ends of its runs -/
def asked (T : Outs n → List (Hold n)) (x : MayBeAsked n) (P : List (Outs n)) : List (Outs n) :=
  endsOf T (endsAfter x.1.1 P) (reference n x.1.2.1 ++ x.1.2.2) (endsAfter x.1.1 P)

/-- **Two families are one form:** after every question that may be asked, the one with the other turned over is its own reverse -/
def OneForm (T : Outs n → List (Hold n)) (P P' : List (Outs n)) : Prop := ∀ x : MayBeAsked n, ItsOwnReverse (oneWithTheOtherTurnedOver (asked T x P) (asked T x P'))

/-- what a closed form reads -/
def valueOf (f : Expr) : Bool := eval (fun _ => false) f

/-- a form with no side left open -/
def Shut (f : Expr) : Prop := ∀ r : ℕ → Bool, eval r f = valueOf f

/-- a mark forward, a blank back -/
def sense (f : Expr) : ℤ := if valueOf f then 1 else -1

/-- the places in a row that hold a mark -/
def marksIn (l : List Expr) : Finset ℕ := (Finset.range l.length).filter fun i => valueOf (l.getD i .blank) = true

variable {d : ℕ}

/-- the place a run of hops reaches: the marks it leaves, and all that is one form with them -/
def placeOf (T : Outs (d + 1) → List (Hold (d + 1))) (w : List (Fin d × Bool)) : Quot (OneForm T) := Quot.mk _ (marksOf w)

end APFBuilder.FamiliesAsForms
