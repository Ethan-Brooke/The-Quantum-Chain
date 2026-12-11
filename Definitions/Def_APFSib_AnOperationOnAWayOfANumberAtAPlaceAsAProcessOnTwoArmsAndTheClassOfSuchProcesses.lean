/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_AnOperationOnAWayOfANumberAtAPlaceAsAProcessOnTwoArmsAndTheClassOfSuchProcesses
title: The builder's Paper 6 has an operation on a way, `opOn A B`: the map of numbers that sends the unit
 number on the heading with the axis to `A` and the unit number on the heading against it to `B`
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: SUPPLIED definitions, chosen by this seat. Nothing is asserted and nothing is derived from the inputs.
statement: in words. `operationAsProcess A B` is the process on two arms (a four by four table of real numbers,
 as in the chain joined of this morning) that such an operation is when a number is read part for part. Its four
 columns are `A`, the quarter turn of `A`, `B`, and the quarter turn of `B`. `operationsOnAWay` is the class of
 all such processes. Nothing is asserted here. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged. Defined: operationAsProcess: The process on two arms that an operation on a way is, a number being
 read part for part. operationsOnAWay: The operations on a way, as a class of processes on two arms.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ANumberAtAPlaceReadAsTwoArmsPartForPartAndReadWithItsLastPartReversed

set_option autoImplicit false

namespace APFSib.NumberAsArms

open Matrix APFSib.ChainJoined APFPaper6.TurnRule3

/-- The process on two arms that an operation on a way is, a number being read part for part. -/
def operationAsProcess (A B : Num4) : Proc :=
  !![(A.r : ℝ), -(A.x : ℝ), (B.r : ℝ), -(B.x : ℝ);
     (A.x : ℝ), (A.r : ℝ), (B.x : ℝ), (B.r : ℝ);
     (A.y : ℝ), -(A.z : ℝ), (B.y : ℝ), -(B.z : ℝ);
     (A.z : ℝ), (A.y : ℝ), (B.z : ℝ), (B.y : ℝ)]

/-- The operations on a way, as a class of processes on two arms. -/
def operationsOnAWay : Set Proc := {p | ∃ A B : Num4, p = operationAsProcess A B}

end APFSib.NumberAsArms
