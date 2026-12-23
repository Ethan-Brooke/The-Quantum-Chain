/-
name: APFBuilder_TwoPathsOfHopsOpenToOneOccupantOrTakenOneByEachOfTwo
title: Two paths of hops, open to one occupant or taken one by each of two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: definitions only.
statement: in words.
 turn: how far a path of hops turns a ring. came: the one has come by one path and the other by another. TwoOpenToOne: hops made before the paths part are not shown. BothTaken: fixed by which hops were made, all
 told. asOne, asTwo: the hops of the two as one run, without and with whose each is. ReadAsOneRun, ReadWithWhose: the basement's sentence said of each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFBuilder_APassOfOneStepBetweenTwoTheBillOfARingAndTheNetOfARun
import Theorems.Thm_APFBuilder_a_pass_of_one_step_between_two_costs_what_a_step_of_both_costs_so_no_such_bill_picks_the_sum_and_if_a_run_of_the_two_is_read_by_its_net_it_is_the_sum

set_option autoImplicit false

namespace APFBuilder.TakenAndOpen

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFOriented

variable {m n : ℕ} {X : Type*}

/-- how far a path of hops turns: a quarter for each hop, and a quarter back for each hop back -/
def turn (p : List Bool) : ZMod 4 := (p.map fun f => if f then (1 : ZMod 4) else -1).sum

/-- the one has come by the path `p`, and the other by the path `q` -/
def came (p q : List Bool) : Turns m n := (fun _ => turn p, fun _ => turn q)

/-- **Two paths open to one occupant.** Hops made before the paths part are in both, and what is read of the two together does not show
them. -/
def TwoOpenToOne (r : Turns m n → X) : Prop := ∀ x s p q, held r (x + came (s ++ p) (s ++ q)) = held r (x + came p q)

/-- **Two paths taken.** What is held is fixed by which hops have been made, all told. Who made which is not in it. -/
def BothTaken (r : Turns m n → X) : Prop :=
  ∀ x p q p' q', (p ++ q).Perm (p' ++ q') → held r (x + came p q) = held r (x + came p' q')

/-- all the hops the two have made, as one run, each hop drawn by its axis and side alone -/
def asOne (p q : List Bool) : List (Fin 1 × Bool) := (p ++ q).map fun f => (0, f)

/-- the same hops, each drawn with whose it is -/
def asTwo (p q : List Bool) : List (Fin 2 × Bool) := (p.map fun f => (0, f)) ++ q.map fun f => (1, f)

/-- The basement's sentence, by the tree's own typing, said of the hops of the two drawn as one run. -/
def ReadAsOneRun (r : Turns m n → X) : Prop := ∀ x, ∃ g : Drawing (Fin 1 × Bool) → (Turns m n → X),
  ReadsOnlyOrientedMultiplicity hopBack g ∧ ∀ p q, held r (x + came p q) = g (runDrawing (asOne p q))

/-- The same sentence, with whose each hop is drawn too. -/
def ReadWithWhose (r : Turns m n → X) : Prop := ∀ x, ∃ g : Drawing (Fin 2 × Bool) → (Turns m n → X),
  ReadsOnlyOrientedMultiplicity hopBack g ∧ ∀ p q, held r (x + came p q) = g (runDrawing (asTwo p q))

end APFBuilder.TakenAndOpen
