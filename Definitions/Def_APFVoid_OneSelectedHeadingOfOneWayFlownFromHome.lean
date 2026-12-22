/-
name: APFVoid_OneSelectedHeadingOfOneWayFlownFromHome
title: One selected heading of one way, flown from home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. basis, product, branch: a heading, a field that is a product, and a selected heading flown n ticks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_native_prewrite_flights_from_the_original_pair_have_one_scalar_at_the_common_home
import Definitions.Def_APFVoid_TheHomeReferenceKeptInEitherOfTwoSenses
import Theorems.Thm_APFVoid_with_the_reference_fixed_the_three_original_keys_leave_the_second_port_empty_and_the_writer_closed_and_a_second_packet_costs_at_least_four

set_option autoImplicit false

namespace Astra.FourBranch093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.MarkGrid (onlyAt tickField)

open APFPaper6.TwoWaysGrid (JField pairF gainPair madeF madeFirstF madeSecondF madePairF onlyAtJ zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Pre128 (staged nextStage homeSlice)

open Seeker.FlightSymbol (Slice)

open Astra.FixedReference093 (home)

def basis (s : Bool) : Num4 := if s then ⟨1,0,0,0⟩ else ⟨0,0,1,0⟩

def product (b : Bool) (u a : Slice) : JField := if b then pairF u a else pairF a u

def branch (b s : Bool) (c : TiedGrid.Ctx) (F : JField) : Prop :=
  ∃ n a, F = product b (staged (TwoWays.axisOf b c) n (basis s)) a

end Astra.FourBranch093
