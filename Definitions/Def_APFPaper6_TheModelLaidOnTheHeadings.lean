/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TheModelLaidOnTheHeadings
title: Data for reading the model of the rule on a list as a pattern of the rule on file: the model's number at a place laid on the two headings along an axis; one record of the model on a number at every place; a list read as a number at every place; a pattern times a whole number; and the six records of the cycle on file in their order
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 18:39 HST, to this seat's question "Shall I type next that the model
 is the rule on file?": "yes". A direction; no ruling. Def_APFPaper6_TheRuleInWholeNumbersOnAList
 (pass 138), the model. Def_APFPaper6_OneAxisRule (pass 74) and Def_APFPaper6_ThereAndBack (pass
 75), the records of the rule on file, which are not changed. SUPPLIED by this seat: every
 definition here.
consumes_inputs: none.
standing: SUPPLIED. Bare data. It meets no declared form. No definition on file is changed.
statement: laidOn a q is the pattern at one place with q plus sideOf a q on the heading forward
 along the axis a, q minus sideOf a q on the heading back along it, and nothing on the other four.
 hopBack a x and hopOn a x are the places one hop back and one hop on from x along a. recordF a is
 one record of the model on a number at every place: at x, the forward part of the number one hop
 back plus the backward part of the number one hop on. runF does the records of a list of axes in
 turn. totalAt p l is the total of the numbers the list l gives to the place p; atEveryPlace l is
 that total at every place. laidOnAll a Q lays the number Q has at each place on the axis a.
 scaled c is a pattern with every number times the whole number c. cycleOnFile is the six records
 of pass 75 in their order: onto the next axis twice, straight on, onto the axis before twice,
 straight on. startOnFile is the pattern with the two-part number (2, 0 | 2, 0) on the first axis
 at the place (0, 0, 0) and nothing anywhere else.
not_claimed: that the rule on file is the ledger's rule. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TheRuleInWholeNumbersOnAList

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The model's number at a place laid on the two headings along an axis. -/
def laidOn (a : ℕ) (q : Num4) : Headings6 :=
  match a with
  | 0 => ⟨numPlus q (sideOf 0 q), numMinus q (sideOf 0 q), ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 1 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, numPlus q (sideOf 1 q), numMinus q (sideOf 1 q), ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | _ => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, numPlus q (sideOf 2 q), numMinus q (sideOf 2 q)⟩

/-- The place one hop back along an axis. -/
def hopBack (a : ℕ) (x : V3) : V3 :=
  match a with
  | 0 => ⟨x.x - 1, x.y, x.z⟩
  | 1 => ⟨x.x, x.y - 1, x.z⟩
  | _ => ⟨x.x, x.y, x.z - 1⟩

/-- The place one hop on along an axis. -/
def hopOn (a : ℕ) (x : V3) : V3 :=
  match a with
  | 0 => ⟨x.x + 1, x.y, x.z⟩
  | 1 => ⟨x.x, x.y + 1, x.z⟩
  | _ => ⟨x.x, x.y, x.z + 1⟩

/-- One record of the model along the axis `a`, on a number at every place. -/
def recordF (a : ℕ) (Q : V3 → Num4) (x : V3) : Num4 :=
  numPlus (numPlus (Q (hopBack a x)) (sideOf a (Q (hopBack a x))))
    (numMinus (Q (hopOn a x)) (sideOf a (Q (hopOn a x))))

/-- The records along the axes of a list, the first first, on a number at every place. -/
def runF : List ℕ → (V3 → Num4) → V3 → Num4
  | [], Q => Q
  | a :: rest, Q => runF rest (recordF a Q)

/-- The total of the numbers a list gives to a place. -/
def totalAt (p : ℤ × ℤ × ℤ) : List ((ℤ × ℤ × ℤ) × Num4) → Num4
  | [] => ⟨0, 0, 0, 0⟩
  | e :: rest => if e.1 = p then numPlus e.2 (totalAt p rest) else totalAt p rest

/-- A list read as a number at every place. -/
def atEveryPlace (l : List ((ℤ × ℤ × ℤ) × Num4)) (x : V3) : Num4 := totalAt (x.x, x.y, x.z) l

/-- The number at each place laid on the two headings along an axis. -/
def laidOnAll (a : ℕ) (Q : V3 → Num4) (x : V3) : Headings6 := laidOn a (Q x)

/-- A pattern with every number times a whole number. -/
def scaled (c : ℤ) (ψ : V3 → Headings6) (x : V3) : Headings6 := h6scale c (ψ x)

/-- The six records of the cycle on file, in their order. -/
def cycleOnFile (ψ : V3 → Headings6) : V3 → Headings6 :=
  fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S (fieldStep3N (fieldStep3N ψ)))))

/-- The two-part number (2, 0 | 2, 0) on the first axis at the place (0, 0, 0), nothing elsewhere. -/
def startOnFile (x : V3) : Headings6 :=
  if x = ⟨0, 0, 0⟩ then onFirstAxis 2 0 2 0 else onFirstAxis 0 0 0 0

end APFPaper6.TurnRule3
