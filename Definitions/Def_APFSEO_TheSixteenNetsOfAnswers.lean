/-
name: APFSEO_TheSixteenNetsOfAnswers
title: The sixteen nets of answers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: t00, w00, t01, w01, t02, w02, t03, w03, t10, w10, t11, w11, t12, w12, t13, w13, t20, w20, t21, w21, t22, w22, t23, w23, t30, w30, t31, w31, t32, w32, t33, w33. Each a table of states, crossings and gates.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely
import Theorems.Thm_APFSEO_A_rule_chooses_when_to_cross_the_drive_while_any_open_gate_may_answer_and_where_the_gates_can_answer_so_that_no_crossing_helps_the_rule_must_not_cross

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

def t00 : Fin 2 → Row 2 := ![
  ⟨(false,![false,false,true,false,false,true,true,false]), 1, 0, 0⟩,
  ⟨(true,![false,false,true,false,false,true,true,false]), 0, 0, 0⟩]

def w00 : Net z0.1 (pulse 0 z0) :=
  verified t00 _ _ 0 (by decide +kernel) (by decide +kernel)

def t01 : Fin 3 → Row 3 := ![
  ⟨(false,![true,false,true,false,false,true,true,false]), 2, 0, 0⟩,
  ⟨(true,![false,false,true,false,false,true,true,false]), 0, 0, 0⟩,
  ⟨(true,![true,false,true,false,false,true,true,false]), 0, 0, 1⟩]

def w01 : Net z0.1 (pulse 1 z0) :=
  verified t01 _ _ 0 (by decide +kernel) (by decide +kernel)

def t02 : Fin 5 → Row 5 := ![
  ⟨(false,![true,false,false,false,false,true,true,false]), 4, 0, 0⟩,
  ⟨(false,![false,false,false,false,false,true,true,false]), 2, 0, 0⟩,
  ⟨(true,![false,false,false,false,false,true,true,false]), 1, 2, 3⟩,
  ⟨(true,![false,false,true,false,false,true,true,false]), 0, 0, 0⟩,
  ⟨(true,![true,false,false,false,false,true,true,false]), 0, 0, 2⟩]

def w02 : Net z0.1 (pulse 2 z0) :=
  verified t02 _ _ 0 (by decide +kernel) (by decide +kernel)

def t03 : Fin 25 → Row 25 := ![
  ⟨(false,![true,false,false,true,false,true,true,false]), 21, 0, 0⟩,
  ⟨(false,![false,false,false,true,false,true,true,false]), 12, 0, 0⟩,
  ⟨(false,![false,true,false,true,false,false,false,false]), 13, 0, 10⟩,
  ⟨(false,![false,true,false,true,false,false,true,false]), 15, 6, 2⟩,
  ⟨(false,![false,true,false,true,false,true,true,false]), 16, 5, 3⟩,
  ⟨(false,![true,false,false,false,false,false,true,false]), 17, 5, 6⟩,
  ⟨(false,![true,false,false,false,false,true,true,false]), 18, 3, 0⟩,
  ⟨(false,![true,false,false,false,true,false,false,false]), 19, 6, 8⟩,
  ⟨(false,![true,false,false,false,true,false,true,false]), 20, 4, 5⟩,
  ⟨(false,![true,false,false,true,true,false,false,false]), 22, 3, 7⟩,
  ⟨(false,![true,true,false,true,false,false,false,false]), 23, 4, 11⟩,
  ⟨(false,![true,true,false,true,true,false,false,false]), 24, 1, 9⟩,
  ⟨(true,![false,false,false,true,false,true,true,false]), 1, 1, 16⟩,
  ⟨(true,![false,true,false,true,false,false,false,false]), 2, 7, 14⟩,
  ⟨(true,![false,true,false,true,false,false,false,true]), 0, 0, 0⟩,
  ⟨(true,![false,true,false,true,false,false,true,false]), 3, 6, 13⟩,
  ⟨(true,![false,true,false,true,false,true,true,false]), 4, 5, 15⟩,
  ⟨(true,![true,false,false,false,false,false,true,false]), 5, 5, 18⟩,
  ⟨(true,![true,false,false,false,false,true,true,false]), 6, 3, 21⟩,
  ⟨(true,![true,false,false,false,true,false,false,false]), 7, 6, 20⟩,
  ⟨(true,![true,false,false,false,true,false,true,false]), 8, 4, 17⟩,
  ⟨(true,![true,false,false,true,false,true,true,false]), 0, 0, 12⟩,
  ⟨(true,![true,false,false,true,true,false,false,false]), 9, 3, 19⟩,
  ⟨(true,![true,true,false,true,false,false,false,false]), 10, 0, 13⟩,
  ⟨(true,![true,true,false,true,true,false,false,false]), 11, 1, 22⟩]

def w03 : Net z0.1 (pulse 3 z0) :=
  verified t03 _ _ 0 (by decide +kernel) (by decide +kernel)

def t10 : Fin 2 → Row 2 := ![
  ⟨(true,![true,false,false,true,false,false,true,false]), 1, 0, 0⟩,
  ⟨(false,![true,false,false,true,false,false,true,false]), 0, 0, 0⟩]

def w10 : Net z1.1 (pulse 0 z1) :=
  verified t10 _ _ 0 (by decide +kernel) (by decide +kernel)

def t11 : Fin 3 → Row 3 := ![
  ⟨(true,![false,false,false,true,false,false,true,false]), 1, 0, 0⟩,
  ⟨(false,![false,false,false,true,false,false,true,false]), 0, 0, 2⟩,
  ⟨(false,![true,false,false,true,false,false,true,false]), 0, 0, 0⟩]

def w11 : Net z1.1 (pulse 1 z1) :=
  verified t11 _ _ 0 (by decide +kernel) (by decide +kernel)

def t12 : Fin 5 → Row 5 := ![
  ⟨(true,![false,true,false,true,false,false,true,false]), 1, 0, 0⟩,
  ⟨(false,![false,true,false,true,false,false,true,false]), 0, 0, 3⟩,
  ⟨(false,![true,false,false,true,false,false,true,false]), 0, 0, 0⟩,
  ⟨(false,![true,true,false,true,false,false,true,false]), 4, 1, 2⟩,
  ⟨(true,![true,true,false,true,false,false,true,false]), 3, 0, 0⟩]

def w12 : Net z1.1 (pulse 2 z1) :=
  verified t12 _ _ 0 (by decide +kernel) (by decide +kernel)

def t13 : Fin 9 → Row 9 := ![
  ⟨(true,![false,true,false,true,false,false,false,false]), 2, 0, 0⟩,
  ⟨(false,![false,false,false,true,false,false,false,false]), 6, 0, 3⟩,
  ⟨(false,![false,true,false,true,false,false,false,false]), 0, 0, 5⟩,
  ⟨(false,![true,false,false,true,false,false,false,false]), 7, 6, 4⟩,
  ⟨(false,![true,false,false,true,false,false,true,false]), 0, 0, 0⟩,
  ⟨(false,![true,true,false,true,false,false,false,false]), 8, 1, 3⟩,
  ⟨(true,![false,false,false,true,false,false,false,false]), 1, 1, 0⟩,
  ⟨(true,![true,false,false,true,false,false,false,false]), 3, 0, 6⟩,
  ⟨(true,![true,true,false,true,false,false,false,false]), 5, 0, 0⟩]

def w13 : Net z1.1 (pulse 3 z1) :=
  verified t13 _ _ 0 (by decide +kernel) (by decide +kernel)

def t20 : Fin 2 → Row 2 := ![
  ⟨(false,![false,true,false,true,false,false,false,true]), 1, 0, 0⟩,
  ⟨(true,![false,true,false,true,false,false,false,true]), 0, 0, 0⟩]

def w20 : Net z2.1 (pulse 0 z2) :=
  verified t20 _ _ 0 (by decide +kernel) (by decide +kernel)

def t21 : Fin 3 → Row 3 := ![
  ⟨(false,![false,true,false,true,true,false,false,true]), 2, 0, 0⟩,
  ⟨(true,![false,true,false,true,false,false,false,true]), 0, 0, 0⟩,
  ⟨(true,![false,true,false,true,true,false,false,true]), 0, 4, 1⟩]

def w21 : Net z2.1 (pulse 1 z2) :=
  verified t21 _ _ 0 (by decide +kernel) (by decide +kernel)

def t22 : Fin 5 → Row 5 := ![
  ⟨(false,![false,true,false,false,true,false,false,true]), 3, 0, 0⟩,
  ⟨(false,![false,true,false,false,false,false,false,true]), 2, 4, 0⟩,
  ⟨(true,![false,true,false,false,false,false,false,true]), 1, 3, 4⟩,
  ⟨(true,![false,true,false,false,true,false,false,true]), 0, 4, 2⟩,
  ⟨(true,![false,true,false,true,false,false,false,true]), 0, 0, 0⟩]

def w22 : Net z2.1 (pulse 2 z2) :=
  verified t22 _ _ 0 (by decide +kernel) (by decide +kernel)

def t23 : Fin 25 → Row 25 := ![
  ⟨(false,![false,true,true,false,true,false,false,true]), 20, 0, 0⟩,
  ⟨(false,![false,false,false,false,true,false,false,true]), 12, 1, 5⟩,
  ⟨(false,![false,false,true,false,false,true,false,false]), 13, 4, 4⟩,
  ⟨(false,![false,false,true,false,false,true,false,true]), 14, 7, 2⟩,
  ⟨(false,![false,false,true,false,true,true,false,false]), 16, 0, 11⟩,
  ⟨(false,![false,true,false,false,true,false,false,true]), 17, 2, 0⟩,
  ⟨(false,![false,true,true,false,false,false,false,true]), 18, 4, 0⟩,
  ⟨(false,![false,true,true,false,false,true,false,true]), 19, 1, 3⟩,
  ⟨(false,![true,false,false,false,true,false,false,false]), 21, 7, 9⟩,
  ⟨(false,![true,false,false,false,true,false,false,true]), 22, 0, 1⟩,
  ⟨(false,![true,false,true,false,true,false,false,false]), 23, 2, 8⟩,
  ⟨(false,![true,false,true,false,true,true,false,false]), 24, 5, 10⟩,
  ⟨(true,![false,false,false,false,true,false,false,true]), 1, 1, 17⟩,
  ⟨(true,![false,false,true,false,false,true,false,false]), 2, 6, 15⟩,
  ⟨(true,![false,false,true,false,false,true,false,true]), 3, 7, 13⟩,
  ⟨(true,![false,false,true,false,false,true,true,false]), 0, 0, 0⟩,
  ⟨(true,![false,false,true,false,true,true,false,false]), 4, 4, 13⟩,
  ⟨(true,![false,true,false,false,true,false,false,true]), 5, 2, 20⟩,
  ⟨(true,![false,true,true,false,false,false,false,true]), 6, 5, 19⟩,
  ⟨(true,![false,true,true,false,false,true,false,true]), 7, 1, 14⟩,
  ⟨(true,![false,true,true,false,true,false,false,true]), 0, 4, 18⟩,
  ⟨(true,![true,false,false,false,true,false,false,false]), 8, 7, 22⟩,
  ⟨(true,![true,false,false,false,true,false,false,true]), 9, 0, 12⟩,
  ⟨(true,![true,false,true,false,true,false,false,false]), 10, 2, 21⟩,
  ⟨(true,![true,false,true,false,true,true,false,false]), 11, 0, 16⟩]

def w23 : Net z2.1 (pulse 3 z2) :=
  verified t23 _ _ 0 (by decide +kernel) (by decide +kernel)

def t30 : Fin 2 → Row 2 := ![
  ⟨(true,![false,false,true,false,true,false,false,true]), 1, 0, 0⟩,
  ⟨(false,![false,false,true,false,true,false,false,true]), 0, 0, 0⟩]

def w30 : Net z3.1 (pulse 0 z3) :=
  verified t30 _ _ 0 (by decide +kernel) (by decide +kernel)

def t31 : Fin 3 → Row 3 := ![
  ⟨(true,![false,false,true,false,false,false,false,true]), 1, 0, 0⟩,
  ⟨(false,![false,false,true,false,false,false,false,true]), 0, 4, 2⟩,
  ⟨(false,![false,false,true,false,true,false,false,true]), 0, 0, 0⟩]

def w31 : Net z3.1 (pulse 1 z3) :=
  verified t31 _ _ 0 (by decide +kernel) (by decide +kernel)

def t32 : Fin 5 → Row 5 := ![
  ⟨(true,![false,false,true,false,false,true,false,true]), 1, 0, 0⟩,
  ⟨(false,![false,false,true,false,false,true,false,true]), 0, 4, 3⟩,
  ⟨(false,![false,false,true,false,true,false,false,true]), 0, 0, 0⟩,
  ⟨(false,![false,false,true,false,true,true,false,true]), 4, 5, 2⟩,
  ⟨(true,![false,false,true,false,true,true,false,true]), 3, 4, 0⟩]

def w32 : Net z3.1 (pulse 2 z3) :=
  verified t32 _ _ 0 (by decide +kernel) (by decide +kernel)

def t33 : Fin 9 → Row 9 := ![
  ⟨(true,![false,false,true,false,false,true,false,false]), 2, 0, 0⟩,
  ⟨(false,![false,false,true,false,false,false,false,false]), 6, 4, 3⟩,
  ⟨(false,![false,false,true,false,false,true,false,false]), 0, 4, 5⟩,
  ⟨(false,![false,false,true,false,true,false,false,false]), 7, 7, 4⟩,
  ⟨(false,![false,false,true,false,true,false,false,true]), 0, 0, 0⟩,
  ⟨(false,![false,false,true,false,true,true,false,false]), 8, 5, 3⟩,
  ⟨(true,![false,false,true,false,false,false,false,false]), 1, 5, 0⟩,
  ⟨(true,![false,false,true,false,true,false,false,false]), 3, 4, 6⟩,
  ⟨(true,![false,false,true,false,true,true,false,false]), 5, 4, 0⟩]

def w33 : Net z3.1 (pulse 3 z3) :=
  verified t33 _ _ 0 (by decide +kernel) (by decide +kernel)

end FreeGate
