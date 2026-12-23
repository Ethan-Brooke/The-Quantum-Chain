/-
name: APFVoid_TwoInputsWithOneCommonHeadingAlikeOrReversed
title: Two inputs with one common heading, alike or reversed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. source: the pair (a + ic) and itself, or its reverse.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes
import Theorems.Thm_APFVoid_two_native_crossings_and_a_bank_of_two_guarded_makes_record_whether_the_two_ports_agree_and_give_the_ports_back

set_option autoImplicit false

namespace Astra.RelativePortLaw093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open PortComparer093 (split)

/-- The same occupied input pair with an arbitrary common complex heading.
    Inputs here specify a calibration, not a command passed to the reader. -/
def source (B : MarkWorld.Rc → Bool) (a c : ℤ) (like : Bool) : MarkWorld.St :=
  (B,⟨a,c,if like then a else -a,if like then c else -c⟩)

end Astra.RelativePortLaw093
