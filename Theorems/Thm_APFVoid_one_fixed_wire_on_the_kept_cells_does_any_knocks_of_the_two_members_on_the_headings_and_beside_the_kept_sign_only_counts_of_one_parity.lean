/-
name: APFVoid_one_fixed_wire_on_the_kept_cells_does_any_knocks_of_the_two_members_on_the_headings_and_beside_the_kept_sign_only_counts_of_one_parity
title: One fixed wire on the kept cells does any knocks of the two members on the headings, and beside the kept sign only counts of one parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. interpretation: what each wire of the packet reads from the kept cells.
 2. truth: for r knocks of the first member and s of the second, the wire's cells are those that the knocks done first would have left; on the headings for all
    sixteen (r, s), and with the sign of the top left entry kept as well for the eight in which r and s are both even or both odd.
 3. lost: in the other eight the kept sign tells the reached pair from its exchange.
note: A calculation on the kept cells. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_KnocksOfTheTwoMembersCountedByFourAndTheWiresThatDoThemOnTheKeptCells
import Theorems.Thm_APFVoid_two_paid_histories_kept_with_the_sign_have_every_later_run_alike_just_when_that_one_answer_agrees_on_what_they_hold

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

theorem interpretation (z : Room) (g : Gate) :
    see z g.expr = g.eval (fun j => value (z.2.2 j)) := by
  induction g with
  | pin j => fin_cases j <;> rfl
  | inv g ih => exact congrArg Bool.not ih
  | same g h l r => simp only [Gate.expr,Gate.eval,Seeker.Meet317.eqSignBit,l,r]

theorem truth (extra : Bool) (r s : Count) (ok : compatible extra r s = true) (a b : Signs)
    (j : Fin 18) : (gate extra r s j).eval (bit extra a b) =
        bit extra (rotate r a) (rotate s b) j := by
  exact (show ∀ (e : Bool) (r s : Count), compatible e r s = true →
    ∀ a b j, (gate e r s j).eval (bit e a b) = bit e (rotate r a) (rotate s b) j from by
    decide +kernel) extra r s ok a b j

theorem lost (r s : Count) (no : compatible true r s = false) :
    flag (rotate r leftSign) (rotate s rightSign) ≠ flag (rotate r rightSign) (rotate s leftSign) :=
  (show ∀ (r s : Count), compatible true r s = false →
    flag (rotate r leftSign) (rotate s rightSign) ≠ flag (rotate r rightSign) (rotate s leftSign)
    from by decide) r s no

end Astra.KnockAfterKeeper316
