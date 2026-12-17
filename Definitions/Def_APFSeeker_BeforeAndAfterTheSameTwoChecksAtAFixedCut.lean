/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_BeforeAndAfterTheSameTwoChecksAtAFixedCut
title: The first row at two checked cuts gives two candidate readings without using the Gaussian pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The first row at two checked cuts gives two candidate readings without using the Gaussian pairing. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_preparation_gives_a_common_physical_history_before_the_original_service_on_both_real_inlets
import Theorems.Thm_APFSeeker_one_original_word_supplies_four_independent_orientation_checks_at_the_same_price
import Definitions.Def_APFSeeker_TwoRegisteredHomesAndAChosenCompensatedTurn

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243 Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

def line (X : JointM) : GaussianInt := ⟨X 0 0, X 0 1⟩
def changeAt (X Y : JointM) : GaussianInt := line X - line Y
def commonAt (X Y : JointM) : GaussianInt := line X + line Y

def passThree (A B third V : JointM) (R : JointM → GaussianInt) : Prop :=
  R B = -R A ∧ R V = -R third ∧ R V = (⟨0,1⟩ : GaussianInt) * R A

def readPair (A B : JointM) : W :=
  (((testWord A).append (nativeWord 1)).append (nativeWord 0)).append (testWord B)

def series (A B third V : JointM) : W :=
  ((readPair A B).append (nativeWord 1)).append (readPair third V)

def offerAll (A : JointM) : W :=
  series A (twice A) (knockSecond (twice A)) (twice (knockSecond (twice A)))

noncomputable def prepared (A : JointM) : W := (common.append (offerAll A)).append closeWord

/-- The result of a fixed addition of the first two rows, in the operation
family of row 2272. This is a test on numbers, with no native execution claim. -/
def merge (X : APFTwoG.TwoWays.Joint2) : APFTwoG.TwoWays.Joint2 :=
  APFTwoG.TwoWays.actFirst ⟨1,0,0,0⟩ ⟨1,0,0,0⟩ X

def answer (p : Joint2) : Prop := APFTwoG.TwoWays.firstOpen true (merge (toJ p))

open APFTwoG (NumG)
open APFTwoG.TwoWays (actFirst actSecond)

def difference : JointM →+ GaussianInt where
  toFun X := changeAt X (twice X)
  map_zero' := by ext <;> simp [changeAt,line,Test231.twice,knockFirst,knockSecond]
  map_add' := by
    intro X Y
    ext <;> simp [changeAt,line,Test231.twice,knockFirst,knockSecond] <;> ring

def together : JointM →+ GaussianInt where
  toFun X := commonAt X (twice X)
  map_zero' := by ext <;> simp [commonAt,line,Test231.twice,knockFirst,knockSecond]
  map_add' := by
    intro X Y
    ext <;> simp [commonAt,line,Test231.twice,knockFirst,knockSecond] <;> ring

/-- Use the same two coefficients at every cut. This is a family to be tested. -/
def blend (a b : GaussianInt) (X : JointM) :=
  a * line X + b * line (twice X)

/-- Corner readout on two arbitrary Gaussian ways. Only integer incidence
counts, a pair of raw moves, and subtraction enter the definition. -/
def fromCuts (x y : GaussianInt) : GaussianInt :=
  difference (pairM x y)

abbrev Composite := APFTwoG.TwoWays.Joint2
def blank : NumG := ⟨0,0,0,0⟩
def emptyJoint : Composite := (blank,blank)

/-- This is the compositional data test, with both operations fixed for
both inputs. No claim of a serial native word for either generator. -/
def localUse (a b : NumG) (j : Composite) :=
  actSecond blank b (actFirst a a j)

def through {T : Type} (C : NNReal) (m : Memory) (f : Composite → T) :=
  ∀ a b : NumG, ∃ reader : _ → T, ∀ i : Bool,
    reader (Return.cls C (source m (factors i i))) = f (localUse a b (toJ (factors i i)))

end Seeker.Read246
