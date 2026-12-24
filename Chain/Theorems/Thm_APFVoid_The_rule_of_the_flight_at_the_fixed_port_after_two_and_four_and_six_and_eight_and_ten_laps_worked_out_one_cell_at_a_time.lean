/-
name: APFVoid_The_rule_of_the_flight_at_the_fixed_port_after_two_and_four_and_six_and_eight_and_ten_laps_worked_out_one_cell_at_a_time
title: The rule of the flight at the fixed port after two and four and six and eight and ten laps, worked out one cell at a time
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 at0, at1, at2, at3, at4: the five tables, each from the cells before it.
note: The table was made by a program and is checked here line by line. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_096_laps_of_one_way_act_on_a_single_start_as_one_linear_rule_of_its_two_components_got_cell_by_cell_from_the_cells_just_behind_and_just_ahead
import Definitions.Def_APFVoid_TheRuleOfAFlightOnOneWay

set_option autoImplicit false

namespace Astra.LocalTables096

open APFPaper6.TwoWaysGrid (zeroJ)

open LocalKernel096

private theorem cell0 : basis 2 ⟨-2,1,1⟩ = zeroJ := off 2 ⟨-2,1,1⟩ (by decide +kernel)

private theorem cell1 : basis 0 ⟨0,0,0⟩ = (⟨1,0,0,0⟩,⟨0,0,1,0⟩) := rfl

private theorem cell2 : basis 0 ⟨0,2,0⟩ = zeroJ := off 0 ⟨0,2,0⟩ (by decide +kernel)

private theorem cell3 : basis 1 ⟨0,1,0⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 0 ⟨0,1,0⟩ (⟨1,0,0,0⟩,⟨0,0,1,0⟩) zeroJ cell1 cell2

private theorem cell4 : basis 1 ⟨0,1,2⟩ = zeroJ := off 1 ⟨0,1,2⟩ (by decide +kernel)

private theorem cell5 : basis 2 ⟨0,1,1⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 1 ⟨0,1,1⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell3 cell4

private theorem cell6 : basis 3 ⟨-1,1,1⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 2 ⟨-1,1,1⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell0 cell5

private theorem cell7 : basis 3 ⟨-1,3,1⟩ = zeroJ := off 3 ⟨-1,3,1⟩ (by decide +kernel)

private theorem cell8 : basis 4 ⟨-1,2,1⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 3 ⟨-1,2,1⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) zeroJ cell6 cell7

private theorem cell9 : basis 4 ⟨-1,2,3⟩ = zeroJ := off 4 ⟨-1,2,3⟩ (by decide +kernel)

private theorem cell10 : basis 5 ⟨-1,2,2⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 4 ⟨-1,2,2⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) zeroJ cell8 cell9

private theorem cell11 : basis 2 ⟨2,1,1⟩ = zeroJ := off 2 ⟨2,1,1⟩ (by decide +kernel)

private theorem cell12 : basis 3 ⟨1,1,1⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 2 ⟨1,1,1⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell5 cell11

private theorem cell13 : basis 3 ⟨1,3,1⟩ = zeroJ := off 3 ⟨1,3,1⟩ (by decide +kernel)

private theorem cell14 : basis 4 ⟨1,2,1⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 3 ⟨1,2,1⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell12 cell13

private theorem cell15 : basis 4 ⟨1,2,3⟩ = zeroJ := off 4 ⟨1,2,3⟩ (by decide +kernel)

private theorem cell16 : basis 5 ⟨1,2,2⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 4 ⟨1,2,2⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell14 cell15

private theorem cell17 : basis 6 ⟨0,2,2⟩ = (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) := @tick 5 ⟨0,2,2⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell10 cell16

theorem at0 : basis 6 atPort = (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) := cell17

private theorem cell18 : basis 5 ⟨-3,0,0⟩ = zeroJ := off 5 ⟨-3,0,0⟩ (by decide +kernel)

private theorem cell19 : basis 2 ⟨-2,-1,-1⟩ = zeroJ := off 2 ⟨-2,-1,-1⟩ (by decide +kernel)

private theorem cell20 : basis 1 ⟨0,-1,-2⟩ = zeroJ := off 1 ⟨0,-1,-2⟩ (by decide +kernel)

private theorem cell21 : basis 0 ⟨0,-2,0⟩ = zeroJ := off 0 ⟨0,-2,0⟩ (by decide +kernel)

private theorem cell22 : basis 1 ⟨0,-1,0⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 0 ⟨0,-1,0⟩ zeroJ (⟨1,0,0,0⟩,⟨0,0,1,0⟩) cell21 cell1

private theorem cell23 : basis 2 ⟨0,-1,-1⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 1 ⟨0,-1,-1⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell20 cell22

private theorem cell24 : basis 3 ⟨-1,-1,-1⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) := @tick 2 ⟨-1,-1,-1⟩ zeroJ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell19 cell23

private theorem cell25 : basis 2 ⟨-2,1,-1⟩ = zeroJ := off 2 ⟨-2,1,-1⟩ (by decide +kernel)

private theorem cell26 : basis 1 ⟨0,1,-2⟩ = zeroJ := off 1 ⟨0,1,-2⟩ (by decide +kernel)

private theorem cell27 : basis 2 ⟨0,1,-1⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 1 ⟨0,1,-1⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell26 cell3

private theorem cell28 : basis 3 ⟨-1,1,-1⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 2 ⟨-1,1,-1⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell25 cell27

private theorem cell29 : basis 4 ⟨-1,0,-1⟩ = (⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩) := @tick 3 ⟨-1,0,-1⟩ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell24 cell28

private theorem cell30 : basis 2 ⟨-2,-1,1⟩ = zeroJ := off 2 ⟨-2,-1,1⟩ (by decide +kernel)

private theorem cell31 : basis 1 ⟨0,-1,2⟩ = zeroJ := off 1 ⟨0,-1,2⟩ (by decide +kernel)

private theorem cell32 : basis 2 ⟨0,-1,1⟩ = (⟨0,1,0,0⟩,⟨1,0,0,0⟩) := @tick 1 ⟨0,-1,1⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) zeroJ cell22 cell31

private theorem cell33 : basis 3 ⟨-1,-1,1⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 2 ⟨-1,-1,1⟩ zeroJ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) cell30 cell32

private theorem cell34 : basis 4 ⟨-1,0,1⟩ = (⟨-1,0,0,-1⟩,⟨0,1,1,0⟩) := @tick 3 ⟨-1,0,1⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell33 cell6

private theorem cell35 : basis 5 ⟨-1,0,0⟩ = (⟨0,-2,-2,0⟩,⟨0,0,0,0⟩) := @tick 4 ⟨-1,0,0⟩ (⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩) (⟨-1,0,0,-1⟩,⟨0,1,1,0⟩) cell29 cell34

private theorem cell36 : basis 6 ⟨-2,0,0⟩ = zeroJ := @tick 5 ⟨-2,0,0⟩ zeroJ (⟨0,-2,-2,0⟩,⟨0,0,0,0⟩) cell18 cell35

private theorem cell37 : basis 5 ⟨-3,2,0⟩ = zeroJ := off 5 ⟨-3,2,0⟩ (by decide +kernel)

private theorem cell38 : basis 3 ⟨-1,3,-1⟩ = zeroJ := off 3 ⟨-1,3,-1⟩ (by decide +kernel)

private theorem cell39 : basis 4 ⟨-1,2,-1⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 3 ⟨-1,2,-1⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell28 cell38

private theorem cell40 : basis 5 ⟨-1,2,0⟩ = (⟨1,0,0,1⟩,⟨0,1,-1,0⟩) := @tick 4 ⟨-1,2,0⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) cell39 cell8

private theorem cell41 : basis 6 ⟨-2,2,0⟩ = (⟨0,0,2,0⟩,⟨0,0,0,2⟩) := @tick 5 ⟨-2,2,0⟩ zeroJ (⟨1,0,0,1⟩,⟨0,1,-1,0⟩) cell37 cell40

private theorem cell42 : basis 7 ⟨-2,1,0⟩ = (⟨0,0,0,-2⟩,⟨0,0,2,0⟩) := @tick 6 ⟨-2,1,0⟩ zeroJ (⟨0,0,2,0⟩,⟨0,0,0,2⟩) cell36 cell41

private theorem cell43 : basis 5 ⟨-3,0,2⟩ = zeroJ := off 5 ⟨-3,0,2⟩ (by decide +kernel)

private theorem cell44 : basis 4 ⟨-1,0,3⟩ = zeroJ := off 4 ⟨-1,0,3⟩ (by decide +kernel)

private theorem cell45 : basis 5 ⟨-1,0,2⟩ = (⟨0,0,0,0⟩,⟨0,2,0,0⟩) := @tick 4 ⟨-1,0,2⟩ (⟨-1,0,0,-1⟩,⟨0,1,1,0⟩) zeroJ cell34 cell44

private theorem cell46 : basis 6 ⟨-2,0,2⟩ = (⟨0,0,0,0⟩,⟨0,0,0,2⟩) := @tick 5 ⟨-2,0,2⟩ zeroJ (⟨0,0,0,0⟩,⟨0,2,0,0⟩) cell43 cell45

private theorem cell47 : basis 5 ⟨-3,2,2⟩ = zeroJ := off 5 ⟨-3,2,2⟩ (by decide +kernel)

private theorem cell48 : basis 6 ⟨-2,2,2⟩ = (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) := @tick 5 ⟨-2,2,2⟩ zeroJ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) cell47 cell10

private theorem cell49 : basis 7 ⟨-2,1,2⟩ = (⟨0,0,1,0⟩,⟨-2,0,0,1⟩) := @tick 6 ⟨-2,1,2⟩ (⟨0,0,0,0⟩,⟨0,0,0,2⟩) (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) cell46 cell48

private theorem cell50 : basis 8 ⟨-2,1,1⟩ = (⟨2,0,0,-1⟩,⟨0,2,-1,0⟩) := @tick 7 ⟨-2,1,1⟩ (⟨0,0,0,-2⟩,⟨0,0,2,0⟩) (⟨0,0,1,0⟩,⟨-2,0,0,1⟩) cell42 cell49

private theorem cell51 : basis 2 ⟨2,-1,-1⟩ = zeroJ := off 2 ⟨2,-1,-1⟩ (by decide +kernel)

private theorem cell52 : basis 3 ⟨1,-1,-1⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 2 ⟨1,-1,-1⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) zeroJ cell23 cell51

private theorem cell53 : basis 2 ⟨2,1,-1⟩ = zeroJ := off 2 ⟨2,1,-1⟩ (by decide +kernel)

private theorem cell54 : basis 3 ⟨1,1,-1⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 2 ⟨1,1,-1⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) zeroJ cell27 cell53

private theorem cell55 : basis 4 ⟨1,0,-1⟩ = (⟨1,0,0,1⟩,⟨0,-1,-1,0⟩) := @tick 3 ⟨1,0,-1⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) cell52 cell54

private theorem cell56 : basis 2 ⟨2,-1,1⟩ = zeroJ := off 2 ⟨2,-1,1⟩ (by decide +kernel)

private theorem cell57 : basis 3 ⟨1,-1,1⟩ = (⟨0,1,0,0⟩,⟨1,0,0,0⟩) := @tick 2 ⟨1,-1,1⟩ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) zeroJ cell32 cell56

private theorem cell58 : basis 4 ⟨1,0,1⟩ = (⟨0,1,1,0⟩,⟨1,0,0,1⟩) := @tick 3 ⟨1,0,1⟩ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell57 cell12

private theorem cell59 : basis 5 ⟨1,0,0⟩ = (⟨0,0,0,0⟩,⟨0,-2,2,0⟩) := @tick 4 ⟨1,0,0⟩ (⟨1,0,0,1⟩,⟨0,-1,-1,0⟩) (⟨0,1,1,0⟩,⟨1,0,0,1⟩) cell55 cell58

private theorem cell60 : basis 6 ⟨0,0,0⟩ = (⟨0,-4,0,0⟩,⟨0,0,0,-4⟩) := @tick 5 ⟨0,0,0⟩ (⟨0,-2,-2,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-2,2,0⟩) cell35 cell59

private theorem cell61 : basis 3 ⟨1,3,-1⟩ = zeroJ := off 3 ⟨1,3,-1⟩ (by decide +kernel)

private theorem cell62 : basis 4 ⟨1,2,-1⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 3 ⟨1,2,-1⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) zeroJ cell54 cell61

private theorem cell63 : basis 5 ⟨1,2,0⟩ = (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) := @tick 4 ⟨1,2,0⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell62 cell14

private theorem cell64 : basis 6 ⟨0,2,0⟩ = zeroJ := @tick 5 ⟨0,2,0⟩ (⟨1,0,0,1⟩,⟨0,1,-1,0⟩) (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) cell40 cell63

private theorem cell65 : basis 7 ⟨0,1,0⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 6 ⟨0,1,0⟩ (⟨0,-4,0,0⟩,⟨0,0,0,-4⟩) zeroJ cell60 cell64

private theorem cell66 : basis 4 ⟨1,0,3⟩ = zeroJ := off 4 ⟨1,0,3⟩ (by decide +kernel)

private theorem cell67 : basis 5 ⟨1,0,2⟩ = (⟨0,2,0,0⟩,⟨0,0,0,0⟩) := @tick 4 ⟨1,0,2⟩ (⟨0,1,1,0⟩,⟨1,0,0,1⟩) zeroJ cell58 cell66

private theorem cell68 : basis 6 ⟨0,0,2⟩ = (⟨0,0,0,2⟩,⟨0,2,0,0⟩) := @tick 5 ⟨0,0,2⟩ (⟨0,0,0,0⟩,⟨0,2,0,0⟩) (⟨0,2,0,0⟩,⟨0,0,0,0⟩) cell45 cell67

private theorem cell69 : basis 7 ⟨0,1,2⟩ = (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) := @tick 6 ⟨0,1,2⟩ (⟨0,0,0,2⟩,⟨0,2,0,0⟩) (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) cell68 cell17

private theorem cell70 : basis 8 ⟨0,1,1⟩ = (⟨0,-4,-2,0⟩,⟨4,0,0,2⟩) := @tick 7 ⟨0,1,1⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) cell65 cell69

private theorem cell71 : basis 9 ⟨-1,1,1⟩ = (⟨3,0,0,-2⟩,⟨0,1,6,0⟩) := @tick 8 ⟨-1,1,1⟩ (⟨2,0,0,-1⟩,⟨0,2,-1,0⟩) (⟨0,-4,-2,0⟩,⟨4,0,0,2⟩) cell50 cell70

private theorem cell72 : basis 6 ⟨-2,4,0⟩ = zeroJ := off 6 ⟨-2,4,0⟩ (by decide +kernel)

private theorem cell73 : basis 7 ⟨-2,3,0⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 6 ⟨-2,3,0⟩ (⟨0,0,2,0⟩,⟨0,0,0,2⟩) zeroJ cell41 cell72

private theorem cell74 : basis 6 ⟨-2,4,2⟩ = zeroJ := off 6 ⟨-2,4,2⟩ (by decide +kernel)

private theorem cell75 : basis 7 ⟨-2,3,2⟩ = (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 6 ⟨-2,3,2⟩ (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) zeroJ cell48 cell74

private theorem cell76 : basis 8 ⟨-2,3,1⟩ = (⟨0,2,-1,0⟩,⟨-2,0,0,-1⟩) := @tick 7 ⟨-2,3,1⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) cell73 cell75

private theorem cell77 : basis 6 ⟨0,4,0⟩ = zeroJ := off 6 ⟨0,4,0⟩ (by decide +kernel)

private theorem cell78 : basis 7 ⟨0,3,0⟩ = zeroJ := @tick 6 ⟨0,3,0⟩ zeroJ zeroJ cell64 cell77

private theorem cell79 : basis 6 ⟨0,4,2⟩ = zeroJ := off 6 ⟨0,4,2⟩ (by decide +kernel)

private theorem cell80 : basis 7 ⟨0,3,2⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 6 ⟨0,3,2⟩ (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) zeroJ cell17 cell79

private theorem cell81 : basis 8 ⟨0,3,1⟩ = (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) := @tick 7 ⟨0,3,1⟩ zeroJ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell78 cell80

private theorem cell82 : basis 9 ⟨-1,3,1⟩ = (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) := @tick 8 ⟨-1,3,1⟩ (⟨0,2,-1,0⟩,⟨-2,0,0,-1⟩) (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) cell76 cell81

private theorem cell83 : basis 10 ⟨-1,2,1⟩ = (⟨5,0,0,-1⟩,⟨0,7,1,0⟩) := @tick 9 ⟨-1,2,1⟩ (⟨3,0,0,-2⟩,⟨0,1,6,0⟩) (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) cell71 cell82

private theorem cell84 : basis 7 ⟨-2,1,4⟩ = zeroJ := off 7 ⟨-2,1,4⟩ (by decide +kernel)

private theorem cell85 : basis 8 ⟨-2,1,3⟩ = (⟨0,1,0,0⟩,⟨-3,0,0,0⟩) := @tick 7 ⟨-2,1,3⟩ (⟨0,0,1,0⟩,⟨-2,0,0,1⟩) zeroJ cell49 cell84

private theorem cell86 : basis 7 ⟨0,1,4⟩ = zeroJ := off 7 ⟨0,1,4⟩ (by decide +kernel)

private theorem cell87 : basis 8 ⟨0,1,3⟩ = (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) := @tick 7 ⟨0,1,3⟩ (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) zeroJ cell69 cell86

private theorem cell88 : basis 9 ⟨-1,1,3⟩ = (⟨0,1,-2,0⟩,⟨-3,0,0,2⟩) := @tick 8 ⟨-1,1,3⟩ (⟨0,1,0,0⟩,⟨-3,0,0,0⟩) (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) cell85 cell87

private theorem cell89 : basis 7 ⟨-2,3,4⟩ = zeroJ := off 7 ⟨-2,3,4⟩ (by decide +kernel)

private theorem cell90 : basis 8 ⟨-2,3,3⟩ = (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 7 ⟨-2,3,3⟩ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) zeroJ cell75 cell89

private theorem cell91 : basis 7 ⟨0,3,4⟩ = zeroJ := off 7 ⟨0,3,4⟩ (by decide +kernel)

private theorem cell92 : basis 8 ⟨0,3,3⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 7 ⟨0,3,3⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell80 cell91

private theorem cell93 : basis 9 ⟨-1,3,3⟩ = (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) := @tick 8 ⟨-1,3,3⟩ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell90 cell92

private theorem cell94 : basis 10 ⟨-1,2,3⟩ = (⟨0,-1,1,0⟩,⟨-5,0,0,1⟩) := @tick 9 ⟨-1,2,3⟩ (⟨0,1,-2,0⟩,⟨-3,0,0,2⟩) (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) cell88 cell93

private theorem cell95 : basis 11 ⟨-1,2,2⟩ = (⟨6,0,0,-2⟩,⟨0,8,-4,0⟩) := @tick 10 ⟨-1,2,2⟩ (⟨5,0,0,-1⟩,⟨0,7,1,0⟩) (⟨0,-1,1,0⟩,⟨-5,0,0,1⟩) cell83 cell94

private theorem cell96 : basis 5 ⟨3,0,0⟩ = zeroJ := off 5 ⟨3,0,0⟩ (by decide +kernel)

private theorem cell97 : basis 6 ⟨2,0,0⟩ = zeroJ := @tick 5 ⟨2,0,0⟩ (⟨0,0,0,0⟩,⟨0,-2,2,0⟩) zeroJ cell59 cell96

private theorem cell98 : basis 5 ⟨3,2,0⟩ = zeroJ := off 5 ⟨3,2,0⟩ (by decide +kernel)

private theorem cell99 : basis 6 ⟨2,2,0⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 5 ⟨2,2,0⟩ (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) zeroJ cell63 cell98

private theorem cell100 : basis 7 ⟨2,1,0⟩ = (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) := @tick 6 ⟨2,1,0⟩ zeroJ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell97 cell99

private theorem cell101 : basis 5 ⟨3,0,2⟩ = zeroJ := off 5 ⟨3,0,2⟩ (by decide +kernel)

private theorem cell102 : basis 6 ⟨2,0,2⟩ = (⟨0,2,0,0⟩,⟨0,0,0,0⟩) := @tick 5 ⟨2,0,2⟩ (⟨0,2,0,0⟩,⟨0,0,0,0⟩) zeroJ cell67 cell101

private theorem cell103 : basis 5 ⟨3,2,2⟩ = zeroJ := off 5 ⟨3,2,2⟩ (by decide +kernel)

private theorem cell104 : basis 6 ⟨2,2,2⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 5 ⟨2,2,2⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell16 cell103

private theorem cell105 : basis 7 ⟨2,1,2⟩ = (⟨0,2,1,0⟩,⟨0,0,0,1⟩) := @tick 6 ⟨2,1,2⟩ (⟨0,2,0,0⟩,⟨0,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell102 cell104

private theorem cell106 : basis 8 ⟨2,1,1⟩ = (⟨-2,0,0,1⟩,⟨0,-2,1,0⟩) := @tick 7 ⟨2,1,1⟩ (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) (⟨0,2,1,0⟩,⟨0,0,0,1⟩) cell100 cell105

private theorem cell107 : basis 9 ⟨1,1,1⟩ = (⟨0,-6,-1,0⟩,⟨2,0,0,-3⟩) := @tick 8 ⟨1,1,1⟩ (⟨0,-4,-2,0⟩,⟨4,0,0,2⟩) (⟨-2,0,0,1⟩,⟨0,-2,1,0⟩) cell70 cell106

private theorem cell108 : basis 6 ⟨2,4,0⟩ = zeroJ := off 6 ⟨2,4,0⟩ (by decide +kernel)

private theorem cell109 : basis 7 ⟨2,3,0⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 6 ⟨2,3,0⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell99 cell108

private theorem cell110 : basis 6 ⟨2,4,2⟩ = zeroJ := off 6 ⟨2,4,2⟩ (by decide +kernel)

private theorem cell111 : basis 7 ⟨2,3,2⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 6 ⟨2,3,2⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell104 cell110

private theorem cell112 : basis 8 ⟨2,3,1⟩ = (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) := @tick 7 ⟨2,3,1⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell109 cell111

private theorem cell113 : basis 9 ⟨1,3,1⟩ = (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) := @tick 8 ⟨1,3,1⟩ (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) cell81 cell112

private theorem cell114 : basis 10 ⟨1,2,1⟩ = (⟨0,-7,-1,0⟩,⟨5,0,0,-1⟩) := @tick 9 ⟨1,2,1⟩ (⟨0,-6,-1,0⟩,⟨2,0,0,-3⟩) (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) cell107 cell113

private theorem cell115 : basis 7 ⟨2,1,4⟩ = zeroJ := off 7 ⟨2,1,4⟩ (by decide +kernel)

private theorem cell116 : basis 8 ⟨2,1,3⟩ = (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) := @tick 7 ⟨2,1,3⟩ (⟨0,2,1,0⟩,⟨0,0,0,1⟩) zeroJ cell105 cell115

private theorem cell117 : basis 9 ⟨1,1,3⟩ = (⟨-2,0,0,3⟩,⟨0,2,-1,0⟩) := @tick 8 ⟨1,1,3⟩ (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) cell87 cell116

private theorem cell118 : basis 7 ⟨2,3,4⟩ = zeroJ := off 7 ⟨2,3,4⟩ (by decide +kernel)

private theorem cell119 : basis 8 ⟨2,3,3⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 7 ⟨2,3,3⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell111 cell118

private theorem cell120 : basis 9 ⟨1,3,3⟩ = (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) := @tick 8 ⟨1,3,3⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell92 cell119

private theorem cell121 : basis 10 ⟨1,2,3⟩ = (⟨-5,0,0,1⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨1,2,3⟩ (⟨-2,0,0,3⟩,⟨0,2,-1,0⟩) (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) cell117 cell120

private theorem cell122 : basis 11 ⟨1,2,2⟩ = (⟨0,-8,-4,0⟩,⟨6,0,0,2⟩) := @tick 10 ⟨1,2,2⟩ (⟨0,-7,-1,0⟩,⟨5,0,0,-1⟩) (⟨-5,0,0,1⟩,⟨0,1,-1,0⟩) cell114 cell121

private theorem cell123 : basis 12 ⟨0,2,2⟩ = (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) := @tick 11 ⟨0,2,2⟩ (⟨6,0,0,-2⟩,⟨0,8,-4,0⟩) (⟨0,-8,-4,0⟩,⟨6,0,0,2⟩) cell95 cell122

theorem at1 : basis 12 atPort = (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) := cell123

private theorem cell124 : basis 8 ⟨-4,-1,-1⟩ = zeroJ := off 8 ⟨-4,-1,-1⟩ (by decide +kernel)

private theorem cell125 : basis 5 ⟨-3,-2,-2⟩ = zeroJ := off 5 ⟨-3,-2,-2⟩ (by decide +kernel)

private theorem cell126 : basis 4 ⟨-1,-2,-3⟩ = zeroJ := off 4 ⟨-1,-2,-3⟩ (by decide +kernel)

private theorem cell127 : basis 3 ⟨-1,-3,-1⟩ = zeroJ := off 3 ⟨-1,-3,-1⟩ (by decide +kernel)

private theorem cell128 : basis 4 ⟨-1,-2,-1⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 3 ⟨-1,-2,-1⟩ zeroJ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) cell127 cell24

private theorem cell129 : basis 5 ⟨-1,-2,-2⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 4 ⟨-1,-2,-2⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell126 cell128

private theorem cell130 : basis 6 ⟨-2,-2,-2⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 5 ⟨-2,-2,-2⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell125 cell129

private theorem cell131 : basis 5 ⟨-3,0,-2⟩ = zeroJ := off 5 ⟨-3,0,-2⟩ (by decide +kernel)

private theorem cell132 : basis 4 ⟨-1,0,-3⟩ = zeroJ := off 4 ⟨-1,0,-3⟩ (by decide +kernel)

private theorem cell133 : basis 5 ⟨-1,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,0,-2,0⟩) := @tick 4 ⟨-1,0,-2⟩ zeroJ (⟨0,-1,-1,0⟩,⟨-1,0,0,-1⟩) cell132 cell29

private theorem cell134 : basis 6 ⟨-2,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,0,0,2⟩) := @tick 5 ⟨-2,0,-2⟩ zeroJ (⟨0,0,0,0⟩,⟨0,0,-2,0⟩) cell131 cell133

private theorem cell135 : basis 7 ⟨-2,-1,-2⟩ = (⟨1,0,0,0⟩,⟨0,-1,2,0⟩) := @tick 6 ⟨-2,-1,-2⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,2⟩) cell130 cell134

private theorem cell136 : basis 5 ⟨-3,-2,0⟩ = zeroJ := off 5 ⟨-3,-2,0⟩ (by decide +kernel)

private theorem cell137 : basis 3 ⟨-1,-3,1⟩ = zeroJ := off 3 ⟨-1,-3,1⟩ (by decide +kernel)

private theorem cell138 : basis 4 ⟨-1,-2,1⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 3 ⟨-1,-2,1⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell137 cell33

private theorem cell139 : basis 5 ⟨-1,-2,0⟩ = (⟨-1,0,0,-1⟩,⟨0,1,-1,0⟩) := @tick 4 ⟨-1,-2,0⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell128 cell138

private theorem cell140 : basis 6 ⟨-2,-2,0⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,2⟩) := @tick 5 ⟨-2,-2,0⟩ zeroJ (⟨-1,0,0,-1⟩,⟨0,1,-1,0⟩) cell136 cell139

private theorem cell141 : basis 7 ⟨-2,-1,0⟩ = (⟨0,-2,0,0⟩,⟨-2,0,0,0⟩) := @tick 6 ⟨-2,-1,0⟩ (⟨0,0,-2,0⟩,⟨0,0,0,2⟩) zeroJ cell140 cell36

private theorem cell142 : basis 8 ⟨-2,-1,-1⟩ = (⟨1,0,0,-2⟩,⟨0,1,-2,0⟩) := @tick 7 ⟨-2,-1,-1⟩ (⟨1,0,0,0⟩,⟨0,-1,2,0⟩) (⟨0,-2,0,0⟩,⟨-2,0,0,0⟩) cell135 cell141

private theorem cell143 : basis 9 ⟨-3,-1,-1⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,-1,-1⟩ zeroJ (⟨1,0,0,-2⟩,⟨0,1,-2,0⟩) cell124 cell142

private theorem cell144 : basis 8 ⟨-4,1,-1⟩ = zeroJ := off 8 ⟨-4,1,-1⟩ (by decide +kernel)

private theorem cell145 : basis 5 ⟨-3,2,-2⟩ = zeroJ := off 5 ⟨-3,2,-2⟩ (by decide +kernel)

private theorem cell146 : basis 4 ⟨-1,2,-3⟩ = zeroJ := off 4 ⟨-1,2,-3⟩ (by decide +kernel)

private theorem cell147 : basis 5 ⟨-1,2,-2⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 4 ⟨-1,2,-2⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell146 cell39

private theorem cell148 : basis 6 ⟨-2,2,-2⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 5 ⟨-2,2,-2⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell145 cell147

private theorem cell149 : basis 7 ⟨-2,1,-2⟩ = (⟨0,0,-1,0⟩,⟨-2,0,0,-1⟩) := @tick 6 ⟨-2,1,-2⟩ (⟨0,0,0,0⟩,⟨0,0,0,2⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell134 cell148

private theorem cell150 : basis 8 ⟨-2,1,-1⟩ = (⟨0,-1,-2,0⟩,⟨-1,0,0,-2⟩) := @tick 7 ⟨-2,1,-1⟩ (⟨0,0,-1,0⟩,⟨-2,0,0,-1⟩) (⟨0,0,0,-2⟩,⟨0,0,2,0⟩) cell149 cell42

private theorem cell151 : basis 9 ⟨-3,1,-1⟩ = (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,1,-1⟩ zeroJ (⟨0,-1,-2,0⟩,⟨-1,0,0,-2⟩) cell144 cell150

private theorem cell152 : basis 10 ⟨-3,0,-1⟩ = (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) := @tick 9 ⟨-3,0,-1⟩ (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) cell143 cell151

private theorem cell153 : basis 8 ⟨-4,-1,1⟩ = zeroJ := off 8 ⟨-4,-1,1⟩ (by decide +kernel)

private theorem cell154 : basis 5 ⟨-3,-2,2⟩ = zeroJ := off 5 ⟨-3,-2,2⟩ (by decide +kernel)

private theorem cell155 : basis 4 ⟨-1,-2,3⟩ = zeroJ := off 4 ⟨-1,-2,3⟩ (by decide +kernel)

private theorem cell156 : basis 5 ⟨-1,-2,2⟩ = (⟨0,1,0,0⟩,⟨1,0,0,0⟩) := @tick 4 ⟨-1,-2,2⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) zeroJ cell138 cell155

private theorem cell157 : basis 6 ⟨-2,-2,2⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 5 ⟨-2,-2,2⟩ zeroJ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) cell154 cell156

private theorem cell158 : basis 7 ⟨-2,-1,2⟩ = (⟨-1,0,0,0⟩,⟨0,1,2,0⟩) := @tick 6 ⟨-2,-1,2⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,2⟩) cell157 cell46

private theorem cell159 : basis 8 ⟨-2,-1,1⟩ = (⟨0,-2,-1,0⟩,⟨-2,0,0,-1⟩) := @tick 7 ⟨-2,-1,1⟩ (⟨0,-2,0,0⟩,⟨-2,0,0,0⟩) (⟨-1,0,0,0⟩,⟨0,1,2,0⟩) cell141 cell158

private theorem cell160 : basis 9 ⟨-3,-1,1⟩ = (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,-1,1⟩ zeroJ (⟨0,-2,-1,0⟩,⟨-2,0,0,-1⟩) cell153 cell159

private theorem cell161 : basis 8 ⟨-4,1,1⟩ = zeroJ := off 8 ⟨-4,1,1⟩ (by decide +kernel)

private theorem cell162 : basis 9 ⟨-3,1,1⟩ = (⟨0,0,1,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,1,1⟩ zeroJ (⟨2,0,0,-1⟩,⟨0,2,-1,0⟩) cell161 cell50

private theorem cell163 : basis 10 ⟨-3,0,1⟩ = (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) := @tick 9 ⟨-3,0,1⟩ (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,3⟩) cell160 cell162

private theorem cell164 : basis 11 ⟨-3,0,0⟩ = (⟨0,0,0,0⟩,⟨-6,0,0,-6⟩) := @tick 10 ⟨-3,0,0⟩ (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) cell152 cell163

private theorem cell165 : basis 4 ⟨1,-2,-3⟩ = zeroJ := off 4 ⟨1,-2,-3⟩ (by decide +kernel)

private theorem cell166 : basis 3 ⟨1,-3,-1⟩ = zeroJ := off 3 ⟨1,-3,-1⟩ (by decide +kernel)

private theorem cell167 : basis 4 ⟨1,-2,-1⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 3 ⟨1,-2,-1⟩ zeroJ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) cell166 cell52

private theorem cell168 : basis 5 ⟨1,-2,-2⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 4 ⟨1,-2,-2⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell165 cell167

private theorem cell169 : basis 6 ⟨0,-2,-2⟩ = (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) := @tick 5 ⟨0,-2,-2⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell129 cell168

private theorem cell170 : basis 4 ⟨1,0,-3⟩ = zeroJ := off 4 ⟨1,0,-3⟩ (by decide +kernel)

private theorem cell171 : basis 5 ⟨1,0,-2⟩ = (⟨0,0,2,0⟩,⟨0,0,0,0⟩) := @tick 4 ⟨1,0,-2⟩ zeroJ (⟨1,0,0,1⟩,⟨0,-1,-1,0⟩) cell170 cell55

private theorem cell172 : basis 6 ⟨0,0,-2⟩ = (⟨0,0,0,-2⟩,⟨0,-2,0,0⟩) := @tick 5 ⟨0,0,-2⟩ (⟨0,0,0,0⟩,⟨0,0,-2,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,0⟩) cell133 cell171

private theorem cell173 : basis 7 ⟨0,-1,-2⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,-2⟩) := @tick 6 ⟨0,-1,-2⟩ (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) (⟨0,0,0,-2⟩,⟨0,-2,0,0⟩) cell169 cell172

private theorem cell174 : basis 3 ⟨1,-3,1⟩ = zeroJ := off 3 ⟨1,-3,1⟩ (by decide +kernel)

private theorem cell175 : basis 4 ⟨1,-2,1⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 3 ⟨1,-2,1⟩ zeroJ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) cell174 cell57

private theorem cell176 : basis 5 ⟨1,-2,0⟩ = (⟨0,1,1,0⟩,⟨1,0,0,-1⟩) := @tick 4 ⟨1,-2,0⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell167 cell175

private theorem cell177 : basis 6 ⟨0,-2,0⟩ = zeroJ := @tick 5 ⟨0,-2,0⟩ (⟨-1,0,0,-1⟩,⟨0,1,-1,0⟩) (⟨0,1,1,0⟩,⟨1,0,0,-1⟩) cell139 cell176

private theorem cell178 : basis 7 ⟨0,-1,0⟩ = (⟨0,0,0,-4⟩,⟨0,0,-4,0⟩) := @tick 6 ⟨0,-1,0⟩ zeroJ (⟨0,-4,0,0⟩,⟨0,0,0,-4⟩) cell177 cell60

private theorem cell179 : basis 8 ⟨0,-1,-1⟩ = (⟨0,-2,-4,0⟩,⟨2,0,0,4⟩) := @tick 7 ⟨0,-1,-1⟩ (⟨0,0,-2,0⟩,⟨0,0,0,-2⟩) (⟨0,0,0,-4⟩,⟨0,0,-4,0⟩) cell173 cell178

private theorem cell180 : basis 9 ⟨-1,-1,-1⟩ = (⟨3,0,0,2⟩,⟨0,-1,6,0⟩) := @tick 8 ⟨-1,-1,-1⟩ (⟨1,0,0,-2⟩,⟨0,1,-2,0⟩) (⟨0,-2,-4,0⟩,⟨2,0,0,4⟩) cell142 cell179

private theorem cell181 : basis 4 ⟨1,2,-3⟩ = zeroJ := off 4 ⟨1,2,-3⟩ (by decide +kernel)

private theorem cell182 : basis 5 ⟨1,2,-2⟩ = (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) := @tick 4 ⟨1,2,-2⟩ zeroJ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) cell181 cell62

private theorem cell183 : basis 6 ⟨0,2,-2⟩ = (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) := @tick 5 ⟨0,2,-2⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) cell147 cell182

private theorem cell184 : basis 7 ⟨0,1,-2⟩ = (⟨2,0,0,0⟩,⟨0,-2,0,0⟩) := @tick 6 ⟨0,1,-2⟩ (⟨0,0,0,-2⟩,⟨0,-2,0,0⟩) (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) cell172 cell183

private theorem cell185 : basis 8 ⟨0,1,-1⟩ = (⟨2,0,0,-4⟩,⟨0,-2,4,0⟩) := @tick 7 ⟨0,1,-1⟩ (⟨2,0,0,0⟩,⟨0,-2,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell184 cell65

private theorem cell186 : basis 9 ⟨-1,1,-1⟩ = (⟨0,-3,-2,0⟩,⟨1,0,0,-6⟩) := @tick 8 ⟨-1,1,-1⟩ (⟨0,-1,-2,0⟩,⟨-1,0,0,-2⟩) (⟨2,0,0,-4⟩,⟨0,-2,4,0⟩) cell150 cell185

private theorem cell187 : basis 10 ⟨-1,0,-1⟩ = (⟨1,0,0,-1⟩,⟨0,5,-5,0⟩) := @tick 9 ⟨-1,0,-1⟩ (⟨3,0,0,2⟩,⟨0,-1,6,0⟩) (⟨0,-3,-2,0⟩,⟨1,0,0,-6⟩) cell180 cell186

private theorem cell188 : basis 4 ⟨1,-2,3⟩ = zeroJ := off 4 ⟨1,-2,3⟩ (by decide +kernel)

private theorem cell189 : basis 5 ⟨1,-2,2⟩ = (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 4 ⟨1,-2,2⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) zeroJ cell175 cell188

private theorem cell190 : basis 6 ⟨0,-2,2⟩ = (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) := @tick 5 ⟨0,-2,2⟩ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) cell156 cell189

private theorem cell191 : basis 7 ⟨0,-1,2⟩ = (⟨0,0,2,0⟩,⟨0,0,0,2⟩) := @tick 6 ⟨0,-1,2⟩ (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) (⟨0,0,0,2⟩,⟨0,2,0,0⟩) cell190 cell68

private theorem cell192 : basis 8 ⟨0,-1,1⟩ = (⟨4,0,0,-2⟩,⟨0,-4,2,0⟩) := @tick 7 ⟨0,-1,1⟩ (⟨0,0,0,-4⟩,⟨0,0,-4,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,2⟩) cell178 cell191

private theorem cell193 : basis 9 ⟨-1,-1,1⟩ = (⟨0,-3,2,0⟩,⟨-1,0,0,-6⟩) := @tick 8 ⟨-1,-1,1⟩ (⟨0,-2,-1,0⟩,⟨-2,0,0,-1⟩) (⟨4,0,0,-2⟩,⟨0,-4,2,0⟩) cell159 cell192

private theorem cell194 : basis 10 ⟨-1,0,1⟩ = (⟨0,-1,1,0⟩,⟨5,0,0,-5⟩) := @tick 9 ⟨-1,0,1⟩ (⟨0,-3,2,0⟩,⟨-1,0,0,-6⟩) (⟨3,0,0,-2⟩,⟨0,1,6,0⟩) cell193 cell71

private theorem cell195 : basis 11 ⟨-1,0,0⟩ = (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-1,0,0⟩ (⟨1,0,0,-1⟩,⟨0,5,-5,0⟩) (⟨0,-1,1,0⟩,⟨5,0,0,-5⟩) cell187 cell194

private theorem cell196 : basis 12 ⟨-2,0,0⟩ = zeroJ := @tick 11 ⟨-2,0,0⟩ (⟨0,0,0,0⟩,⟨-6,0,0,-6⟩) (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) cell164 cell195

private theorem cell197 : basis 8 ⟨-4,3,-1⟩ = zeroJ := off 8 ⟨-4,3,-1⟩ (by decide +kernel)

private theorem cell198 : basis 6 ⟨-2,4,-2⟩ = zeroJ := off 6 ⟨-2,4,-2⟩ (by decide +kernel)

private theorem cell199 : basis 7 ⟨-2,3,-2⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 6 ⟨-2,3,-2⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell148 cell198

private theorem cell200 : basis 8 ⟨-2,3,-1⟩ = (⟨1,0,0,2⟩,⟨0,1,-2,0⟩) := @tick 7 ⟨-2,3,-1⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell199 cell73

private theorem cell201 : basis 9 ⟨-3,3,-1⟩ = (⟨0,0,3,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,3,-1⟩ zeroJ (⟨1,0,0,2⟩,⟨0,1,-2,0⟩) cell197 cell200

private theorem cell202 : basis 10 ⟨-3,2,-1⟩ = (⟨-1,0,0,-3⟩,⟨0,-3,3,0⟩) := @tick 9 ⟨-3,2,-1⟩ (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) (⟨0,0,3,0⟩,⟨0,0,0,3⟩) cell151 cell201

private theorem cell203 : basis 8 ⟨-4,3,1⟩ = zeroJ := off 8 ⟨-4,3,1⟩ (by decide +kernel)

private theorem cell204 : basis 9 ⟨-3,3,1⟩ = (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,3,1⟩ zeroJ (⟨0,2,-1,0⟩,⟨-2,0,0,-1⟩) cell203 cell76

private theorem cell205 : basis 10 ⟨-3,2,1⟩ = (⟨0,1,3,0⟩,⟨-3,0,0,3⟩) := @tick 9 ⟨-3,2,1⟩ (⟨0,0,1,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) cell162 cell204

private theorem cell206 : basis 11 ⟨-3,2,0⟩ = (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-3,2,0⟩ (⟨-1,0,0,-3⟩,⟨0,-3,3,0⟩) (⟨0,1,3,0⟩,⟨-3,0,0,3⟩) cell202 cell205

private theorem cell207 : basis 6 ⟨0,4,-2⟩ = zeroJ := off 6 ⟨0,4,-2⟩ (by decide +kernel)

private theorem cell208 : basis 7 ⟨0,3,-2⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 6 ⟨0,3,-2⟩ (⟨0,1,1,0⟩,⟨-1,0,0,1⟩) zeroJ cell183 cell207

private theorem cell209 : basis 8 ⟨0,3,-1⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 7 ⟨0,3,-1⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell208 cell78

private theorem cell210 : basis 9 ⟨-1,3,-1⟩ = (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) := @tick 8 ⟨-1,3,-1⟩ (⟨1,0,0,2⟩,⟨0,1,-2,0⟩) (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell200 cell209

private theorem cell211 : basis 10 ⟨-1,2,-1⟩ = (⟨0,-5,1,0⟩,⟨7,0,0,1⟩) := @tick 9 ⟨-1,2,-1⟩ (⟨0,-3,-2,0⟩,⟨1,0,0,-6⟩) (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) cell186 cell210

private theorem cell212 : basis 11 ⟨-1,2,0⟩ = (⟨0,-4,4,0⟩,⟨6,0,0,6⟩) := @tick 10 ⟨-1,2,0⟩ (⟨0,-5,1,0⟩,⟨7,0,0,1⟩) (⟨5,0,0,-1⟩,⟨0,7,1,0⟩) cell211 cell83

private theorem cell213 : basis 12 ⟨-2,2,0⟩ = (⟨4,0,0,-8⟩,⟨0,0,12,0⟩) := @tick 11 ⟨-2,2,0⟩ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,-4,4,0⟩,⟨6,0,0,6⟩) cell206 cell212

private theorem cell214 : basis 13 ⟨-2,1,0⟩ = (⟨0,0,-4,0⟩,⟨0,0,0,-12⟩) := @tick 12 ⟨-2,1,0⟩ zeroJ (⟨4,0,0,-8⟩,⟨0,0,12,0⟩) cell196 cell213

private theorem cell215 : basis 8 ⟨-4,-1,3⟩ = zeroJ := off 8 ⟨-4,-1,3⟩ (by decide +kernel)

private theorem cell216 : basis 7 ⟨-2,-1,4⟩ = zeroJ := off 7 ⟨-2,-1,4⟩ (by decide +kernel)

private theorem cell217 : basis 8 ⟨-2,-1,3⟩ = (⟨-1,0,0,0⟩,⟨0,3,0,0⟩) := @tick 7 ⟨-2,-1,3⟩ (⟨-1,0,0,0⟩,⟨0,1,2,0⟩) zeroJ cell158 cell216

private theorem cell218 : basis 9 ⟨-3,-1,3⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,-1,3⟩ zeroJ (⟨-1,0,0,0⟩,⟨0,3,0,0⟩) cell215 cell217

private theorem cell219 : basis 8 ⟨-4,1,3⟩ = zeroJ := off 8 ⟨-4,1,3⟩ (by decide +kernel)

private theorem cell220 : basis 9 ⟨-3,1,3⟩ = (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,1,3⟩ zeroJ (⟨0,1,0,0⟩,⟨-3,0,0,0⟩) cell219 cell85

private theorem cell221 : basis 10 ⟨-3,0,3⟩ = (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) := @tick 9 ⟨-3,0,3⟩ (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) cell218 cell220

private theorem cell222 : basis 11 ⟨-3,0,2⟩ = (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-3,0,2⟩ (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) cell163 cell221

private theorem cell223 : basis 7 ⟨0,-1,4⟩ = zeroJ := off 7 ⟨0,-1,4⟩ (by decide +kernel)

private theorem cell224 : basis 8 ⟨0,-1,3⟩ = (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) := @tick 7 ⟨0,-1,3⟩ (⟨0,0,2,0⟩,⟨0,0,0,2⟩) zeroJ cell191 cell223

private theorem cell225 : basis 9 ⟨-1,-1,3⟩ = (⟨-1,0,0,2⟩,⟨0,3,-2,0⟩) := @tick 8 ⟨-1,-1,3⟩ (⟨-1,0,0,0⟩,⟨0,3,0,0⟩) (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell217 cell224

private theorem cell226 : basis 10 ⟨-1,0,3⟩ = (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨-1,0,3⟩ (⟨-1,0,0,2⟩,⟨0,3,-2,0⟩) (⟨0,1,-2,0⟩,⟨-3,0,0,2⟩) cell225 cell88

private theorem cell227 : basis 11 ⟨-1,0,2⟩ = (⟨0,0,0,0⟩,⟨10,0,0,2⟩) := @tick 10 ⟨-1,0,2⟩ (⟨0,-1,1,0⟩,⟨5,0,0,-5⟩) (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) cell194 cell226

private theorem cell228 : basis 12 ⟨-2,0,2⟩ = (⟨4,0,0,0⟩,⟨0,0,12,0⟩) := @tick 11 ⟨-2,0,2⟩ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨10,0,0,2⟩) cell222 cell227

private theorem cell229 : basis 8 ⟨-4,3,3⟩ = zeroJ := off 8 ⟨-4,3,3⟩ (by decide +kernel)

private theorem cell230 : basis 9 ⟨-3,3,3⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) := @tick 8 ⟨-3,3,3⟩ zeroJ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) cell229 cell90

private theorem cell231 : basis 10 ⟨-3,2,3⟩ = (⟨-1,0,0,1⟩,⟨0,-3,-1,0⟩) := @tick 9 ⟨-3,2,3⟩ (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) cell220 cell230

private theorem cell232 : basis 11 ⟨-3,2,2⟩ = (⟨0,4,0,0⟩,⟨-6,0,0,-2⟩) := @tick 10 ⟨-3,2,2⟩ (⟨0,1,3,0⟩,⟨-3,0,0,3⟩) (⟨-1,0,0,1⟩,⟨0,-3,-1,0⟩) cell205 cell231

private theorem cell233 : basis 12 ⟨-2,2,2⟩ = (⟨0,4,4,0⟩,⟨-4,0,0,12⟩) := @tick 11 ⟨-2,2,2⟩ (⟨0,4,0,0⟩,⟨-6,0,0,-2⟩) (⟨6,0,0,-2⟩,⟨0,8,-4,0⟩) cell232 cell95

private theorem cell234 : basis 13 ⟨-2,1,2⟩ = (⟨4,0,0,0⟩,⟨0,12,8,0⟩) := @tick 12 ⟨-2,1,2⟩ (⟨4,0,0,0⟩,⟨0,0,12,0⟩) (⟨0,4,4,0⟩,⟨-4,0,0,12⟩) cell228 cell233

private theorem cell235 : basis 14 ⟨-2,1,1⟩ = (⟨0,-4,4,0⟩,⟨12,0,0,4⟩) := @tick 13 ⟨-2,1,1⟩ (⟨0,0,-4,0⟩,⟨0,0,0,-12⟩) (⟨4,0,0,0⟩,⟨0,12,8,0⟩) cell214 cell234

private theorem cell236 : basis 5 ⟨3,-2,-2⟩ = zeroJ := off 5 ⟨3,-2,-2⟩ (by decide +kernel)

private theorem cell237 : basis 6 ⟨2,-2,-2⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 5 ⟨2,-2,-2⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) zeroJ cell168 cell236

private theorem cell238 : basis 5 ⟨3,0,-2⟩ = zeroJ := off 5 ⟨3,0,-2⟩ (by decide +kernel)

private theorem cell239 : basis 6 ⟨2,0,-2⟩ = (⟨0,2,0,0⟩,⟨0,0,0,0⟩) := @tick 5 ⟨2,0,-2⟩ (⟨0,0,2,0⟩,⟨0,0,0,0⟩) zeroJ cell171 cell238

private theorem cell240 : basis 7 ⟨2,-1,-2⟩ = (⟨1,0,0,2⟩,⟨0,-1,0,0⟩) := @tick 6 ⟨2,-1,-2⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,2,0,0⟩,⟨0,0,0,0⟩) cell237 cell239

private theorem cell241 : basis 5 ⟨3,-2,0⟩ = zeroJ := off 5 ⟨3,-2,0⟩ (by decide +kernel)

private theorem cell242 : basis 6 ⟨2,-2,0⟩ = (⟨0,2,0,0⟩,⟨2,0,0,0⟩) := @tick 5 ⟨2,-2,0⟩ (⟨0,1,1,0⟩,⟨1,0,0,-1⟩) zeroJ cell176 cell241

private theorem cell243 : basis 7 ⟨2,-1,0⟩ = (⟨0,2,0,0⟩,⟨2,0,0,0⟩) := @tick 6 ⟨2,-1,0⟩ (⟨0,2,0,0⟩,⟨2,0,0,0⟩) zeroJ cell242 cell97

private theorem cell244 : basis 8 ⟨2,-1,-1⟩ = (⟨-1,0,0,2⟩,⟨0,-1,2,0⟩) := @tick 7 ⟨2,-1,-1⟩ (⟨1,0,0,2⟩,⟨0,-1,0,0⟩) (⟨0,2,0,0⟩,⟨2,0,0,0⟩) cell240 cell243

private theorem cell245 : basis 9 ⟨1,-1,-1⟩ = (⟨0,-6,1,0⟩,⟨-2,0,0,-3⟩) := @tick 8 ⟨1,-1,-1⟩ (⟨0,-2,-4,0⟩,⟨2,0,0,4⟩) (⟨-1,0,0,2⟩,⟨0,-1,2,0⟩) cell179 cell244

private theorem cell246 : basis 5 ⟨3,2,-2⟩ = zeroJ := off 5 ⟨3,2,-2⟩ (by decide +kernel)

private theorem cell247 : basis 6 ⟨2,2,-2⟩ = (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 5 ⟨2,2,-2⟩ (⟨0,0,0,1⟩,⟨0,0,-1,0⟩) zeroJ cell182 cell246

private theorem cell248 : basis 7 ⟨2,1,-2⟩ = (⟨0,2,-1,0⟩,⟨0,0,0,-1⟩) := @tick 6 ⟨2,1,-2⟩ (⟨0,2,0,0⟩,⟨0,0,0,0⟩) (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) cell239 cell247

private theorem cell249 : basis 8 ⟨2,1,-1⟩ = (⟨0,1,2,0⟩,⟨1,0,0,2⟩) := @tick 7 ⟨2,1,-1⟩ (⟨0,2,-1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) cell248 cell100

private theorem cell250 : basis 9 ⟨1,1,-1⟩ = (⟨6,0,0,-1⟩,⟨0,2,3,0⟩) := @tick 8 ⟨1,1,-1⟩ (⟨2,0,0,-4⟩,⟨0,-2,4,0⟩) (⟨0,1,2,0⟩,⟨1,0,0,2⟩) cell185 cell249

private theorem cell251 : basis 10 ⟨1,0,-1⟩ = (⟨0,-5,5,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨1,0,-1⟩ (⟨0,-6,1,0⟩,⟨-2,0,0,-3⟩) (⟨6,0,0,-1⟩,⟨0,2,3,0⟩) cell245 cell250

private theorem cell252 : basis 5 ⟨3,-2,2⟩ = zeroJ := off 5 ⟨3,-2,2⟩ (by decide +kernel)

private theorem cell253 : basis 6 ⟨2,-2,2⟩ = (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 5 ⟨2,-2,2⟩ (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell189 cell252

private theorem cell254 : basis 7 ⟨2,-1,2⟩ = (⟨-1,0,0,2⟩,⟨0,1,0,0⟩) := @tick 6 ⟨2,-1,2⟩ (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,2,0,0⟩,⟨0,0,0,0⟩) cell253 cell102

private theorem cell255 : basis 8 ⟨2,-1,1⟩ = (⟨0,2,1,0⟩,⟨2,0,0,1⟩) := @tick 7 ⟨2,-1,1⟩ (⟨0,2,0,0⟩,⟨2,0,0,0⟩) (⟨-1,0,0,2⟩,⟨0,1,0,0⟩) cell243 cell254

private theorem cell256 : basis 9 ⟨1,-1,1⟩ = (⟨6,0,0,1⟩,⟨0,-2,3,0⟩) := @tick 8 ⟨1,-1,1⟩ (⟨4,0,0,-2⟩,⟨0,-4,2,0⟩) (⟨0,2,1,0⟩,⟨2,0,0,1⟩) cell192 cell255

private theorem cell257 : basis 10 ⟨1,0,1⟩ = (⟨5,0,0,-5⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨1,0,1⟩ (⟨6,0,0,1⟩,⟨0,-2,3,0⟩) (⟨0,-6,-1,0⟩,⟨2,0,0,-3⟩) cell256 cell107

private theorem cell258 : basis 11 ⟨1,0,0⟩ = (⟨0,0,0,0⟩,⟨2,0,0,2⟩) := @tick 10 ⟨1,0,0⟩ (⟨0,-5,5,0⟩,⟨1,0,0,-1⟩) (⟨5,0,0,-5⟩,⟨0,1,-1,0⟩) cell251 cell257

private theorem cell259 : basis 12 ⟨0,0,0⟩ = (⟨4,0,0,0⟩,⟨0,0,4,0⟩) := @tick 11 ⟨0,0,0⟩ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,2⟩) cell195 cell258

private theorem cell260 : basis 6 ⟨2,4,-2⟩ = zeroJ := off 6 ⟨2,4,-2⟩ (by decide +kernel)

private theorem cell261 : basis 7 ⟨2,3,-2⟩ = (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 6 ⟨2,3,-2⟩ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) zeroJ cell247 cell260

private theorem cell262 : basis 8 ⟨2,3,-1⟩ = (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) := @tick 7 ⟨2,3,-1⟩ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell261 cell109

private theorem cell263 : basis 9 ⟨1,3,-1⟩ = (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) := @tick 8 ⟨1,3,-1⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) cell209 cell262

private theorem cell264 : basis 10 ⟨1,2,-1⟩ = (⟨7,0,0,1⟩,⟨0,5,-1,0⟩) := @tick 9 ⟨1,2,-1⟩ (⟨6,0,0,-1⟩,⟨0,2,3,0⟩) (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) cell250 cell263

private theorem cell265 : basis 11 ⟨1,2,0⟩ = (⟨6,0,0,-6⟩,⟨0,4,4,0⟩) := @tick 10 ⟨1,2,0⟩ (⟨7,0,0,1⟩,⟨0,5,-1,0⟩) (⟨0,-7,-1,0⟩,⟨5,0,0,-1⟩) cell264 cell114

private theorem cell266 : basis 12 ⟨0,2,0⟩ = zeroJ := @tick 11 ⟨0,2,0⟩ (⟨0,-4,4,0⟩,⟨6,0,0,6⟩) (⟨6,0,0,-6⟩,⟨0,4,4,0⟩) cell212 cell265

private theorem cell267 : basis 13 ⟨0,1,0⟩ = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) := @tick 12 ⟨0,1,0⟩ (⟨4,0,0,0⟩,⟨0,0,4,0⟩) zeroJ cell259 cell266

private theorem cell268 : basis 7 ⟨2,-1,4⟩ = zeroJ := off 7 ⟨2,-1,4⟩ (by decide +kernel)

private theorem cell269 : basis 8 ⟨2,-1,3⟩ = (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) := @tick 7 ⟨2,-1,3⟩ (⟨-1,0,0,2⟩,⟨0,1,0,0⟩) zeroJ cell254 cell268

private theorem cell270 : basis 9 ⟨1,-1,3⟩ = (⟨0,2,-3,0⟩,⟨-2,0,0,1⟩) := @tick 8 ⟨1,-1,3⟩ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) cell224 cell269

private theorem cell271 : basis 10 ⟨1,0,3⟩ = (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) := @tick 9 ⟨1,0,3⟩ (⟨0,2,-3,0⟩,⟨-2,0,0,1⟩) (⟨-2,0,0,3⟩,⟨0,2,-1,0⟩) cell270 cell117

private theorem cell272 : basis 11 ⟨1,0,2⟩ = (⟨10,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,0,2⟩ (⟨5,0,0,-5⟩,⟨0,1,-1,0⟩) (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) cell257 cell271

private theorem cell273 : basis 12 ⟨0,0,2⟩ = (⟨0,0,8,0⟩,⟨8,0,0,0⟩) := @tick 11 ⟨0,0,2⟩ (⟨0,0,0,0⟩,⟨10,0,0,2⟩) (⟨10,0,0,-2⟩,⟨0,0,0,0⟩) cell227 cell272

private theorem cell274 : basis 13 ⟨0,1,2⟩ = (⟨0,8,4,0⟩,⟨8,0,0,-4⟩) := @tick 12 ⟨0,1,2⟩ (⟨0,0,8,0⟩,⟨8,0,0,0⟩) (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) cell273 cell123

private theorem cell275 : basis 14 ⟨0,1,1⟩ = (⟨4,0,0,4⟩,⟨0,4,4,0⟩) := @tick 13 ⟨0,1,1⟩ (⟨4,0,0,0⟩,⟨0,4,0,0⟩) (⟨0,8,4,0⟩,⟨8,0,0,-4⟩) cell267 cell274

private theorem cell276 : basis 15 ⟨-1,1,1⟩ = (⟨0,0,8,0⟩,⟨8,0,0,0⟩) := @tick 14 ⟨-1,1,1⟩ (⟨0,-4,4,0⟩,⟨12,0,0,4⟩) (⟨4,0,0,4⟩,⟨0,4,4,0⟩) cell235 cell275

private theorem cell277 : basis 9 ⟨-3,5,-1⟩ = zeroJ := off 9 ⟨-3,5,-1⟩ (by decide +kernel)

private theorem cell278 : basis 10 ⟨-3,4,-1⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨-3,4,-1⟩ (⟨0,0,3,0⟩,⟨0,0,0,3⟩) zeroJ cell201 cell277

private theorem cell279 : basis 9 ⟨-3,5,1⟩ = zeroJ := off 9 ⟨-3,5,1⟩ (by decide +kernel)

private theorem cell280 : basis 10 ⟨-3,4,1⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨-3,4,1⟩ (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) zeroJ cell204 cell279

private theorem cell281 : basis 11 ⟨-3,4,0⟩ = (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-3,4,0⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell278 cell280

private theorem cell282 : basis 9 ⟨-1,5,-1⟩ = zeroJ := off 9 ⟨-1,5,-1⟩ (by decide +kernel)

private theorem cell283 : basis 10 ⟨-1,4,-1⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨-1,4,-1⟩ (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) zeroJ cell210 cell282

private theorem cell284 : basis 9 ⟨-1,5,1⟩ = zeroJ := off 9 ⟨-1,5,1⟩ (by decide +kernel)

private theorem cell285 : basis 10 ⟨-1,4,1⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨-1,4,1⟩ (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) zeroJ cell82 cell284

private theorem cell286 : basis 11 ⟨-1,4,0⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 10 ⟨-1,4,0⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell283 cell285

private theorem cell287 : basis 12 ⟨-2,4,0⟩ = zeroJ := @tick 11 ⟨-2,4,0⟩ (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell281 cell286

private theorem cell288 : basis 13 ⟨-2,3,0⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 12 ⟨-2,3,0⟩ (⟨4,0,0,-8⟩,⟨0,0,12,0⟩) zeroJ cell213 cell287

private theorem cell289 : basis 9 ⟨-3,5,3⟩ = zeroJ := off 9 ⟨-3,5,3⟩ (by decide +kernel)

private theorem cell290 : basis 10 ⟨-3,4,3⟩ = (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) := @tick 9 ⟨-3,4,3⟩ (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) zeroJ cell230 cell289

private theorem cell291 : basis 11 ⟨-3,4,2⟩ = (⟨-3,0,0,-1⟩,⟨0,-3,1,0⟩) := @tick 10 ⟨-3,4,2⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) cell280 cell290

private theorem cell292 : basis 9 ⟨-1,5,3⟩ = zeroJ := off 9 ⟨-1,5,3⟩ (by decide +kernel)

private theorem cell293 : basis 10 ⟨-1,4,3⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨-1,4,3⟩ (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) zeroJ cell93 cell292

private theorem cell294 : basis 11 ⟨-1,4,2⟩ = (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-1,4,2⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell285 cell293

private theorem cell295 : basis 12 ⟨-2,4,2⟩ = (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) := @tick 11 ⟨-2,4,2⟩ (⟨-3,0,0,-1⟩,⟨0,-3,1,0⟩) (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) cell291 cell294

private theorem cell296 : basis 13 ⟨-2,3,2⟩ = (⟨0,8,4,0⟩,⟨-16,0,0,4⟩) := @tick 12 ⟨-2,3,2⟩ (⟨0,4,4,0⟩,⟨-4,0,0,12⟩) (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) cell233 cell295

private theorem cell297 : basis 14 ⟨-2,3,1⟩ = (⟨12,0,0,4⟩,⟨0,12,-12,0⟩) := @tick 13 ⟨-2,3,1⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,8,4,0⟩,⟨-16,0,0,4⟩) cell288 cell296

private theorem cell298 : basis 9 ⟨1,5,-1⟩ = zeroJ := off 9 ⟨1,5,-1⟩ (by decide +kernel)

private theorem cell299 : basis 10 ⟨1,4,-1⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨1,4,-1⟩ (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) zeroJ cell263 cell298

private theorem cell300 : basis 9 ⟨1,5,1⟩ = zeroJ := off 9 ⟨1,5,1⟩ (by decide +kernel)

private theorem cell301 : basis 10 ⟨1,4,1⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨1,4,1⟩ (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) zeroJ cell113 cell300

private theorem cell302 : basis 11 ⟨1,4,0⟩ = (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨1,4,0⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell299 cell301

private theorem cell303 : basis 12 ⟨0,4,0⟩ = (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) := @tick 11 ⟨0,4,0⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) cell286 cell302

private theorem cell304 : basis 13 ⟨0,3,0⟩ = zeroJ := @tick 12 ⟨0,3,0⟩ zeroJ (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) cell266 cell303

private theorem cell305 : basis 9 ⟨1,5,3⟩ = zeroJ := off 9 ⟨1,5,3⟩ (by decide +kernel)

private theorem cell306 : basis 10 ⟨1,4,3⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨1,4,3⟩ (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) zeroJ cell120 cell305

private theorem cell307 : basis 11 ⟨1,4,2⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 10 ⟨1,4,2⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell301 cell306

private theorem cell308 : basis 12 ⟨0,4,2⟩ = zeroJ := @tick 11 ⟨0,4,2⟩ (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell294 cell307

private theorem cell309 : basis 13 ⟨0,3,2⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 12 ⟨0,3,2⟩ (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) zeroJ cell123 cell308

private theorem cell310 : basis 14 ⟨0,3,1⟩ = (⟨0,0,12,0⟩,⟨0,0,0,12⟩) := @tick 13 ⟨0,3,1⟩ zeroJ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell304 cell309

private theorem cell311 : basis 15 ⟨-1,3,1⟩ = (⟨8,0,0,-12⟩,⟨0,0,12,0⟩) := @tick 14 ⟨-1,3,1⟩ (⟨12,0,0,4⟩,⟨0,12,-12,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,12⟩) cell297 cell310

private theorem cell312 : basis 16 ⟨-1,2,1⟩ = (⟨0,8,-4,0⟩,⟨8,0,0,-12⟩) := @tick 15 ⟨-1,2,1⟩ (⟨0,0,8,0⟩,⟨8,0,0,0⟩) (⟨8,0,0,-12⟩,⟨0,0,12,0⟩) cell276 cell311

private theorem cell313 : basis 10 ⟨-3,0,5⟩ = zeroJ := off 10 ⟨-3,0,5⟩ (by decide +kernel)

private theorem cell314 : basis 11 ⟨-3,0,4⟩ = (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) := @tick 10 ⟨-3,0,4⟩ (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) zeroJ cell221 cell313

private theorem cell315 : basis 10 ⟨-1,0,5⟩ = zeroJ := off 10 ⟨-1,0,5⟩ (by decide +kernel)

private theorem cell316 : basis 11 ⟨-1,0,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-1,0,4⟩ (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) zeroJ cell226 cell315

private theorem cell317 : basis 12 ⟨-2,0,4⟩ = (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) := @tick 11 ⟨-2,0,4⟩ (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell314 cell316

private theorem cell318 : basis 10 ⟨-3,2,5⟩ = zeroJ := off 10 ⟨-3,2,5⟩ (by decide +kernel)

private theorem cell319 : basis 11 ⟨-3,2,4⟩ = (⟨-2,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 10 ⟨-3,2,4⟩ (⟨-1,0,0,1⟩,⟨0,-3,-1,0⟩) zeroJ cell231 cell318

private theorem cell320 : basis 10 ⟨-1,2,5⟩ = zeroJ := off 10 ⟨-1,2,5⟩ (by decide +kernel)

private theorem cell321 : basis 11 ⟨-1,2,4⟩ = (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) := @tick 10 ⟨-1,2,4⟩ (⟨0,-1,1,0⟩,⟨-5,0,0,1⟩) zeroJ cell94 cell320

private theorem cell322 : basis 12 ⟨-2,2,4⟩ = (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) := @tick 11 ⟨-2,2,4⟩ (⟨-2,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) cell319 cell321

private theorem cell323 : basis 13 ⟨-2,1,4⟩ = (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) := @tick 12 ⟨-2,1,4⟩ (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) cell317 cell322

private theorem cell324 : basis 14 ⟨-2,1,3⟩ = (⟨4,0,0,-4⟩,⟨0,20,-4,0⟩) := @tick 13 ⟨-2,1,3⟩ (⟨4,0,0,0⟩,⟨0,12,8,0⟩) (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) cell234 cell323

private theorem cell325 : basis 10 ⟨1,0,5⟩ = zeroJ := off 10 ⟨1,0,5⟩ (by decide +kernel)

private theorem cell326 : basis 11 ⟨1,0,4⟩ = (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) := @tick 10 ⟨1,0,4⟩ (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) zeroJ cell271 cell325

private theorem cell327 : basis 12 ⟨0,0,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨0,0,4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) cell316 cell326

private theorem cell328 : basis 10 ⟨1,2,5⟩ = zeroJ := off 10 ⟨1,2,5⟩ (by decide +kernel)

private theorem cell329 : basis 11 ⟨1,2,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,2,4⟩ (⟨-5,0,0,1⟩,⟨0,1,-1,0⟩) zeroJ cell121 cell328

private theorem cell330 : basis 12 ⟨0,2,4⟩ = (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) := @tick 11 ⟨0,2,4⟩ (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell321 cell329

private theorem cell331 : basis 13 ⟨0,1,4⟩ = (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) := @tick 12 ⟨0,1,4⟩ (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) cell327 cell330

private theorem cell332 : basis 14 ⟨0,1,3⟩ = (⟨0,12,0,0⟩,⟨12,0,0,0⟩) := @tick 13 ⟨0,1,3⟩ (⟨0,8,4,0⟩,⟨8,0,0,-4⟩) (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) cell274 cell331

private theorem cell333 : basis 15 ⟨-1,1,3⟩ = (⟨8,0,0,12⟩,⟨0,16,12,0⟩) := @tick 14 ⟨-1,1,3⟩ (⟨4,0,0,-4⟩,⟨0,20,-4,0⟩) (⟨0,12,0,0⟩,⟨12,0,0,0⟩) cell324 cell332

private theorem cell334 : basis 10 ⟨-3,4,5⟩ = zeroJ := off 10 ⟨-3,4,5⟩ (by decide +kernel)

private theorem cell335 : basis 11 ⟨-3,4,4⟩ = (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) := @tick 10 ⟨-3,4,4⟩ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) zeroJ cell290 cell334

private theorem cell336 : basis 10 ⟨-1,4,5⟩ = zeroJ := off 10 ⟨-1,4,5⟩ (by decide +kernel)

private theorem cell337 : basis 11 ⟨-1,4,4⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 10 ⟨-1,4,4⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) zeroJ cell293 cell336

private theorem cell338 : basis 12 ⟨-2,4,4⟩ = (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) := @tick 11 ⟨-2,4,4⟩ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell335 cell337

private theorem cell339 : basis 13 ⟨-2,3,4⟩ = (⟨-2,0,0,2⟩,⟨0,-10,-2,0⟩) := @tick 12 ⟨-2,3,4⟩ (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) cell322 cell338

private theorem cell340 : basis 14 ⟨-2,3,3⟩ = (⟨0,12,0,0⟩,⟨-20,0,0,-8⟩) := @tick 13 ⟨-2,3,3⟩ (⟨0,8,4,0⟩,⟨-16,0,0,4⟩) (⟨-2,0,0,2⟩,⟨0,-10,-2,0⟩) cell296 cell339

private theorem cell341 : basis 10 ⟨1,4,5⟩ = zeroJ := off 10 ⟨1,4,5⟩ (by decide +kernel)

private theorem cell342 : basis 11 ⟨1,4,4⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 10 ⟨1,4,4⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) zeroJ cell306 cell341

private theorem cell343 : basis 12 ⟨0,4,4⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 11 ⟨0,4,4⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell337 cell342

private theorem cell344 : basis 13 ⟨0,3,4⟩ = (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) := @tick 12 ⟨0,3,4⟩ (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell330 cell343

private theorem cell345 : basis 14 ⟨0,3,3⟩ = (⟨12,0,0,-6⟩,⟨0,12,-6,0⟩) := @tick 13 ⟨0,3,3⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) cell309 cell344

private theorem cell346 : basis 15 ⟨-1,3,3⟩ = (⟨0,12,6,0⟩,⟨-12,0,0,18⟩) := @tick 14 ⟨-1,3,3⟩ (⟨0,12,0,0⟩,⟨-20,0,0,-8⟩) (⟨12,0,0,-6⟩,⟨0,12,-6,0⟩) cell340 cell345

private theorem cell347 : basis 16 ⟨-1,2,3⟩ = (⟨-4,0,0,6⟩,⟨0,28,6,0⟩) := @tick 15 ⟨-1,2,3⟩ (⟨8,0,0,12⟩,⟨0,16,12,0⟩) (⟨0,12,6,0⟩,⟨-12,0,0,18⟩) cell333 cell346

private theorem cell348 : basis 17 ⟨-1,2,2⟩ = (⟨0,4,2,0⟩,⟨20,0,0,22⟩) := @tick 16 ⟨-1,2,2⟩ (⟨0,8,-4,0⟩,⟨8,0,0,-12⟩) (⟨-4,0,0,6⟩,⟨0,28,6,0⟩) cell312 cell347

private theorem cell349 : basis 8 ⟨4,-1,-1⟩ = zeroJ := off 8 ⟨4,-1,-1⟩ (by decide +kernel)

private theorem cell350 : basis 9 ⟨3,-1,-1⟩ = (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) := @tick 8 ⟨3,-1,-1⟩ (⟨-1,0,0,2⟩,⟨0,-1,2,0⟩) zeroJ cell244 cell349

private theorem cell351 : basis 8 ⟨4,1,-1⟩ = zeroJ := off 8 ⟨4,1,-1⟩ (by decide +kernel)

private theorem cell352 : basis 9 ⟨3,1,-1⟩ = (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) := @tick 8 ⟨3,1,-1⟩ (⟨0,1,2,0⟩,⟨1,0,0,2⟩) zeroJ cell249 cell351

private theorem cell353 : basis 10 ⟨3,0,-1⟩ = (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨3,0,-1⟩ (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) cell350 cell352

private theorem cell354 : basis 8 ⟨4,-1,1⟩ = zeroJ := off 8 ⟨4,-1,1⟩ (by decide +kernel)

private theorem cell355 : basis 9 ⟨3,-1,1⟩ = (⟨0,3,0,0⟩,⟨1,0,0,0⟩) := @tick 8 ⟨3,-1,1⟩ (⟨0,2,1,0⟩,⟨2,0,0,1⟩) zeroJ cell255 cell354

private theorem cell356 : basis 8 ⟨4,1,1⟩ = zeroJ := off 8 ⟨4,1,1⟩ (by decide +kernel)

private theorem cell357 : basis 9 ⟨3,1,1⟩ = (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 8 ⟨3,1,1⟩ (⟨-2,0,0,1⟩,⟨0,-2,1,0⟩) zeroJ cell106 cell356

private theorem cell358 : basis 10 ⟨3,0,1⟩ = (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨3,0,1⟩ (⟨0,3,0,0⟩,⟨1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) cell355 cell357

private theorem cell359 : basis 11 ⟨3,0,0⟩ = (⟨-6,0,0,6⟩,⟨0,0,0,0⟩) := @tick 10 ⟨3,0,0⟩ (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) cell353 cell358

private theorem cell360 : basis 12 ⟨2,0,0⟩ = zeroJ := @tick 11 ⟨2,0,0⟩ (⟨0,0,0,0⟩,⟨2,0,0,2⟩) (⟨-6,0,0,6⟩,⟨0,0,0,0⟩) cell258 cell359

private theorem cell361 : basis 8 ⟨4,3,-1⟩ = zeroJ := off 8 ⟨4,3,-1⟩ (by decide +kernel)

private theorem cell362 : basis 9 ⟨3,3,-1⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 8 ⟨3,3,-1⟩ (⟨-1,0,0,2⟩,⟨0,-1,-2,0⟩) zeroJ cell262 cell361

private theorem cell363 : basis 10 ⟨3,2,-1⟩ = (⟨0,3,-3,0⟩,⟨-1,0,0,-3⟩) := @tick 9 ⟨3,2,-1⟩ (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell352 cell362

private theorem cell364 : basis 8 ⟨4,3,1⟩ = zeroJ := off 8 ⟨4,3,1⟩ (by decide +kernel)

private theorem cell365 : basis 9 ⟨3,3,1⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 8 ⟨3,3,1⟩ (⟨0,2,1,0⟩,⟨-2,0,0,1⟩) zeroJ cell112 cell364

private theorem cell366 : basis 10 ⟨3,2,1⟩ = (⟨-3,0,0,3⟩,⟨0,-1,-3,0⟩) := @tick 9 ⟨3,2,1⟩ (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell357 cell365

private theorem cell367 : basis 11 ⟨3,2,0⟩ = (⟨0,0,0,0⟩,⟨2,0,0,2⟩) := @tick 10 ⟨3,2,0⟩ (⟨0,3,-3,0⟩,⟨-1,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,-1,-3,0⟩) cell363 cell366

private theorem cell368 : basis 12 ⟨2,2,0⟩ = (⟨12,0,0,0⟩,⟨0,8,4,0⟩) := @tick 11 ⟨2,2,0⟩ (⟨6,0,0,-6⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,2⟩) cell265 cell367

private theorem cell369 : basis 13 ⟨2,1,0⟩ = (⟨0,0,12,0⟩,⟨0,0,0,4⟩) := @tick 12 ⟨2,1,0⟩ zeroJ (⟨12,0,0,0⟩,⟨0,8,4,0⟩) cell360 cell368

private theorem cell370 : basis 8 ⟨4,-1,3⟩ = zeroJ := off 8 ⟨4,-1,3⟩ (by decide +kernel)

private theorem cell371 : basis 9 ⟨3,-1,3⟩ = (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) := @tick 8 ⟨3,-1,3⟩ (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell269 cell370

private theorem cell372 : basis 8 ⟨4,1,3⟩ = zeroJ := off 8 ⟨4,1,3⟩ (by decide +kernel)

private theorem cell373 : basis 9 ⟨3,1,3⟩ = (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) := @tick 8 ⟨3,1,3⟩ (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) zeroJ cell116 cell372

private theorem cell374 : basis 10 ⟨3,0,3⟩ = (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨3,0,3⟩ (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) cell371 cell373

private theorem cell375 : basis 11 ⟨3,0,2⟩ = (⟨0,0,0,0⟩,⟨2,0,0,2⟩) := @tick 10 ⟨3,0,2⟩ (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) cell358 cell374

private theorem cell376 : basis 12 ⟨2,0,2⟩ = (⟨12,0,0,0⟩,⟨0,0,4,0⟩) := @tick 11 ⟨2,0,2⟩ (⟨10,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,2⟩) cell272 cell375

private theorem cell377 : basis 8 ⟨4,3,3⟩ = zeroJ := off 8 ⟨4,3,3⟩ (by decide +kernel)

private theorem cell378 : basis 9 ⟨3,3,3⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 8 ⟨3,3,3⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell119 cell377

private theorem cell379 : basis 10 ⟨3,2,3⟩ = (⟨0,3,1,0⟩,⟨-1,0,0,1⟩) := @tick 9 ⟨3,2,3⟩ (⟨0,3,0,0⟩,⟨-1,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell373 cell378

private theorem cell380 : basis 11 ⟨3,2,2⟩ = (⟨-6,0,0,2⟩,⟨0,-4,0,0⟩) := @tick 10 ⟨3,2,2⟩ (⟨-3,0,0,3⟩,⟨0,-1,-3,0⟩) (⟨0,3,1,0⟩,⟨-1,0,0,1⟩) cell366 cell379

private theorem cell381 : basis 12 ⟨2,2,2⟩ = (⟨0,-12,-4,0⟩,⟨4,0,0,-4⟩) := @tick 11 ⟨2,2,2⟩ (⟨0,-8,-4,0⟩,⟨6,0,0,2⟩) (⟨-6,0,0,2⟩,⟨0,-4,0,0⟩) cell122 cell380

private theorem cell382 : basis 13 ⟨2,1,2⟩ = (⟨12,0,0,-8⟩,⟨0,4,0,0⟩) := @tick 12 ⟨2,1,2⟩ (⟨12,0,0,0⟩,⟨0,0,4,0⟩) (⟨0,-12,-4,0⟩,⟨4,0,0,-4⟩) cell376 cell381

private theorem cell383 : basis 14 ⟨2,1,1⟩ = (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) := @tick 13 ⟨2,1,1⟩ (⟨0,0,12,0⟩,⟨0,0,0,4⟩) (⟨12,0,0,-8⟩,⟨0,4,0,0⟩) cell369 cell382

private theorem cell384 : basis 15 ⟨1,1,1⟩ = (⟨0,0,0,8⟩,⟨0,8,0,0⟩) := @tick 14 ⟨1,1,1⟩ (⟨4,0,0,4⟩,⟨0,4,4,0⟩) (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) cell275 cell383

private theorem cell385 : basis 9 ⟨3,5,-1⟩ = zeroJ := off 9 ⟨3,5,-1⟩ (by decide +kernel)

private theorem cell386 : basis 10 ⟨3,4,-1⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨3,4,-1⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) zeroJ cell362 cell385

private theorem cell387 : basis 9 ⟨3,5,1⟩ = zeroJ := off 9 ⟨3,5,1⟩ (by decide +kernel)

private theorem cell388 : basis 10 ⟨3,4,1⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨3,4,1⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) zeroJ cell365 cell387

private theorem cell389 : basis 11 ⟨3,4,0⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 10 ⟨3,4,0⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell386 cell388

private theorem cell390 : basis 12 ⟨2,4,0⟩ = zeroJ := @tick 11 ⟨2,4,0⟩ (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell302 cell389

private theorem cell391 : basis 13 ⟨2,3,0⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 12 ⟨2,3,0⟩ (⟨12,0,0,0⟩,⟨0,8,4,0⟩) zeroJ cell368 cell390

private theorem cell392 : basis 9 ⟨3,5,3⟩ = zeroJ := off 9 ⟨3,5,3⟩ (by decide +kernel)

private theorem cell393 : basis 10 ⟨3,4,3⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 9 ⟨3,4,3⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell378 cell392

private theorem cell394 : basis 11 ⟨3,4,2⟩ = (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) := @tick 10 ⟨3,4,2⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell388 cell393

private theorem cell395 : basis 12 ⟨2,4,2⟩ = (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) := @tick 11 ⟨2,4,2⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) cell307 cell394

private theorem cell396 : basis 13 ⟨2,3,2⟩ = (⟨0,-16,-4,0⟩,⟨8,0,0,-4⟩) := @tick 12 ⟨2,3,2⟩ (⟨0,-12,-4,0⟩,⟨4,0,0,-4⟩) (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) cell381 cell395

private theorem cell397 : basis 14 ⟨2,3,1⟩ = (⟨12,0,0,-12⟩,⟨0,12,4,0⟩) := @tick 13 ⟨2,3,1⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,-16,-4,0⟩,⟨8,0,0,-4⟩) cell391 cell396

private theorem cell398 : basis 15 ⟨1,3,1⟩ = (⟨0,12,0,0⟩,⟨-12,0,0,8⟩) := @tick 14 ⟨1,3,1⟩ (⟨0,0,12,0⟩,⟨0,0,0,12⟩) (⟨12,0,0,-12⟩,⟨0,12,4,0⟩) cell310 cell397

private theorem cell399 : basis 16 ⟨1,2,1⟩ = (⟨-8,0,0,12⟩,⟨0,8,-4,0⟩) := @tick 15 ⟨1,2,1⟩ (⟨0,0,0,8⟩,⟨0,8,0,0⟩) (⟨0,12,0,0⟩,⟨-12,0,0,8⟩) cell384 cell398

private theorem cell400 : basis 10 ⟨3,0,5⟩ = zeroJ := off 10 ⟨3,0,5⟩ (by decide +kernel)

private theorem cell401 : basis 11 ⟨3,0,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 10 ⟨3,0,4⟩ (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) zeroJ cell374 cell400

private theorem cell402 : basis 12 ⟨2,0,4⟩ = (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) := @tick 11 ⟨2,0,4⟩ (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell326 cell401

private theorem cell403 : basis 10 ⟨3,2,5⟩ = zeroJ := off 10 ⟨3,2,5⟩ (by decide +kernel)

private theorem cell404 : basis 11 ⟨3,2,4⟩ = (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) := @tick 10 ⟨3,2,4⟩ (⟨0,3,1,0⟩,⟨-1,0,0,1⟩) zeroJ cell379 cell403

private theorem cell405 : basis 12 ⟨2,2,4⟩ = (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) := @tick 11 ⟨2,2,4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) cell329 cell404

private theorem cell406 : basis 13 ⟨2,1,4⟩ = (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) := @tick 12 ⟨2,1,4⟩ (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) cell402 cell405

private theorem cell407 : basis 14 ⟨2,1,3⟩ = (⟨20,0,0,-4⟩,⟨0,4,-4,0⟩) := @tick 13 ⟨2,1,3⟩ (⟨12,0,0,-8⟩,⟨0,4,0,0⟩) (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) cell382 cell406

private theorem cell408 : basis 15 ⟨1,1,3⟩ = (⟨0,12,16,0⟩,⟨12,0,0,8⟩) := @tick 14 ⟨1,1,3⟩ (⟨0,12,0,0⟩,⟨12,0,0,0⟩) (⟨20,0,0,-4⟩,⟨0,4,-4,0⟩) cell332 cell407

private theorem cell409 : basis 10 ⟨3,4,5⟩ = zeroJ := off 10 ⟨3,4,5⟩ (by decide +kernel)

private theorem cell410 : basis 11 ⟨3,4,4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 10 ⟨3,4,4⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell393 cell409

private theorem cell411 : basis 12 ⟨2,4,4⟩ = (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) := @tick 11 ⟨2,4,4⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell342 cell410

private theorem cell412 : basis 13 ⟨2,3,4⟩ = (⟨-10,0,0,2⟩,⟨0,-2,-2,0⟩) := @tick 12 ⟨2,3,4⟩ (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) cell405 cell411

private theorem cell413 : basis 14 ⟨2,3,3⟩ = (⟨0,-20,-8,0⟩,⟨12,0,0,0⟩) := @tick 13 ⟨2,3,3⟩ (⟨0,-16,-4,0⟩,⟨8,0,0,-4⟩) (⟨-10,0,0,2⟩,⟨0,-2,-2,0⟩) cell396 cell412

private theorem cell414 : basis 15 ⟨1,3,3⟩ = (⟨18,0,0,-12⟩,⟨0,6,12,0⟩) := @tick 14 ⟨1,3,3⟩ (⟨12,0,0,-6⟩,⟨0,12,-6,0⟩) (⟨0,-20,-8,0⟩,⟨12,0,0,0⟩) cell345 cell413

private theorem cell415 : basis 16 ⟨1,2,3⟩ = (⟨0,28,6,0⟩,⟨4,0,0,-6⟩) := @tick 15 ⟨1,2,3⟩ (⟨0,12,16,0⟩,⟨12,0,0,8⟩) (⟨18,0,0,-12⟩,⟨0,6,12,0⟩) cell408 cell414

private theorem cell416 : basis 17 ⟨1,2,2⟩ = (⟨-20,0,0,22⟩,⟨0,4,-2,0⟩) := @tick 16 ⟨1,2,2⟩ (⟨-8,0,0,12⟩,⟨0,8,-4,0⟩) (⟨0,28,6,0⟩,⟨4,0,0,-6⟩) cell399 cell415

private theorem cell417 : basis 18 ⟨0,2,2⟩ = (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) := @tick 17 ⟨0,2,2⟩ (⟨0,4,2,0⟩,⟨20,0,0,22⟩) (⟨-20,0,0,22⟩,⟨0,4,-2,0⟩) cell348 cell416

theorem at2 : basis 18 atPort = (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) := cell417

private theorem cell418 : basis 11 ⟨-5,-2,-2⟩ = zeroJ := off 11 ⟨-5,-2,-2⟩ (by decide +kernel)

private theorem cell419 : basis 8 ⟨-4,-3,-3⟩ = zeroJ := off 8 ⟨-4,-3,-3⟩ (by decide +kernel)

private theorem cell420 : basis 7 ⟨-2,-3,-4⟩ = zeroJ := off 7 ⟨-2,-3,-4⟩ (by decide +kernel)

private theorem cell421 : basis 6 ⟨-2,-4,-2⟩ = zeroJ := off 6 ⟨-2,-4,-2⟩ (by decide +kernel)

private theorem cell422 : basis 7 ⟨-2,-3,-2⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) := @tick 6 ⟨-2,-3,-2⟩ zeroJ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell421 cell130

private theorem cell423 : basis 8 ⟨-2,-3,-3⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 7 ⟨-2,-3,-3⟩ zeroJ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) cell420 cell422

private theorem cell424 : basis 9 ⟨-3,-3,-3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 8 ⟨-3,-3,-3⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell419 cell423

private theorem cell425 : basis 8 ⟨-4,-1,-3⟩ = zeroJ := off 8 ⟨-4,-1,-3⟩ (by decide +kernel)

private theorem cell426 : basis 7 ⟨-2,-1,-4⟩ = zeroJ := off 7 ⟨-2,-1,-4⟩ (by decide +kernel)

private theorem cell427 : basis 8 ⟨-2,-1,-3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-3⟩) := @tick 7 ⟨-2,-1,-3⟩ zeroJ (⟨1,0,0,0⟩,⟨0,-1,2,0⟩) cell426 cell135

private theorem cell428 : basis 9 ⟨-3,-1,-3⟩ = (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,-1,-3⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-3⟩) cell425 cell427

private theorem cell429 : basis 10 ⟨-3,-2,-3⟩ = (⟨0,1,-1,0⟩,⟨1,0,0,3⟩) := @tick 9 ⟨-3,-2,-3⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) cell424 cell428

private theorem cell430 : basis 8 ⟨-4,-3,-1⟩ = zeroJ := off 8 ⟨-4,-3,-1⟩ (by decide +kernel)

private theorem cell431 : basis 6 ⟨-2,-4,0⟩ = zeroJ := off 6 ⟨-2,-4,0⟩ (by decide +kernel)

private theorem cell432 : basis 7 ⟨-2,-3,0⟩ = (⟨0,0,0,2⟩,⟨0,0,2,0⟩) := @tick 6 ⟨-2,-3,0⟩ zeroJ (⟨0,0,-2,0⟩,⟨0,0,0,2⟩) cell431 cell140

private theorem cell433 : basis 8 ⟨-2,-3,-1⟩ = (⟨0,-1,2,0⟩,⟨-1,0,0,-2⟩) := @tick 7 ⟨-2,-3,-1⟩ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,2⟩,⟨0,0,2,0⟩) cell422 cell432

private theorem cell434 : basis 9 ⟨-3,-3,-1⟩ = (⟨0,0,0,-3⟩,⟨0,0,-3,0⟩) := @tick 8 ⟨-3,-3,-1⟩ zeroJ (⟨0,-1,2,0⟩,⟨-1,0,0,-2⟩) cell430 cell433

private theorem cell435 : basis 10 ⟨-3,-2,-1⟩ = (⟨3,0,0,1⟩,⟨0,-3,3,0⟩) := @tick 9 ⟨-3,-2,-1⟩ (⟨0,0,0,-3⟩,⟨0,0,-3,0⟩) (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) cell434 cell143

private theorem cell436 : basis 11 ⟨-3,-2,-2⟩ = (⟨0,0,4,0⟩,⟨-2,0,0,-6⟩) := @tick 10 ⟨-3,-2,-2⟩ (⟨0,1,-1,0⟩,⟨1,0,0,3⟩) (⟨3,0,0,1⟩,⟨0,-3,3,0⟩) cell429 cell435

private theorem cell437 : basis 12 ⟨-4,-2,-2⟩ = (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) := @tick 11 ⟨-4,-2,-2⟩ zeroJ (⟨0,0,4,0⟩,⟨-2,0,0,-6⟩) cell418 cell436

private theorem cell438 : basis 11 ⟨-5,0,-2⟩ = zeroJ := off 11 ⟨-5,0,-2⟩ (by decide +kernel)

private theorem cell439 : basis 8 ⟨-4,1,-3⟩ = zeroJ := off 8 ⟨-4,1,-3⟩ (by decide +kernel)

private theorem cell440 : basis 7 ⟨-2,1,-4⟩ = zeroJ := off 7 ⟨-2,1,-4⟩ (by decide +kernel)

private theorem cell441 : basis 8 ⟨-2,1,-3⟩ = (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) := @tick 7 ⟨-2,1,-3⟩ zeroJ (⟨0,0,-1,0⟩,⟨-2,0,0,-1⟩) cell440 cell149

private theorem cell442 : basis 9 ⟨-3,1,-3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,1,-3⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) cell439 cell441

private theorem cell443 : basis 10 ⟨-3,0,-3⟩ = (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) := @tick 9 ⟨-3,0,-3⟩ (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,3⟩) cell428 cell442

private theorem cell444 : basis 11 ⟨-3,0,-2⟩ = (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-3,0,-2⟩ (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) (⟨0,-1,1,0⟩,⟨-3,0,0,3⟩) cell443 cell152

private theorem cell445 : basis 12 ⟨-4,0,-2⟩ = zeroJ := @tick 11 ⟨-4,0,-2⟩ zeroJ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) cell438 cell444

private theorem cell446 : basis 13 ⟨-4,-1,-2⟩ = (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨-4,-1,-2⟩ (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) zeroJ cell437 cell445

private theorem cell447 : basis 11 ⟨-5,-2,0⟩ = zeroJ := off 11 ⟨-5,-2,0⟩ (by decide +kernel)

private theorem cell448 : basis 8 ⟨-4,-3,1⟩ = zeroJ := off 8 ⟨-4,-3,1⟩ (by decide +kernel)

private theorem cell449 : basis 6 ⟨-2,-4,2⟩ = zeroJ := off 6 ⟨-2,-4,2⟩ (by decide +kernel)

private theorem cell450 : basis 7 ⟨-2,-3,2⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 6 ⟨-2,-3,2⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell449 cell157

private theorem cell451 : basis 8 ⟨-2,-3,1⟩ = (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) := @tick 7 ⟨-2,-3,1⟩ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell432 cell450

private theorem cell452 : basis 9 ⟨-3,-3,1⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 8 ⟨-3,-3,1⟩ zeroJ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) cell448 cell451

private theorem cell453 : basis 10 ⟨-3,-2,1⟩ = (⟨0,-3,-1,0⟩,⟨-3,0,0,3⟩) := @tick 9 ⟨-3,-2,1⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,-1⟩,⟨0,0,-3,0⟩) cell452 cell160

private theorem cell454 : basis 11 ⟨-3,-2,0⟩ = (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-3,-2,0⟩ (⟨3,0,0,1⟩,⟨0,-3,3,0⟩) (⟨0,-3,-1,0⟩,⟨-3,0,0,3⟩) cell435 cell453

private theorem cell455 : basis 12 ⟨-4,-2,0⟩ = zeroJ := @tick 11 ⟨-4,-2,0⟩ zeroJ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) cell447 cell454

private theorem cell456 : basis 11 ⟨-5,0,0⟩ = zeroJ := off 11 ⟨-5,0,0⟩ (by decide +kernel)

private theorem cell457 : basis 12 ⟨-4,0,0⟩ = (⟨0,0,0,0⟩,⟨0,0,-12,0⟩) := @tick 11 ⟨-4,0,0⟩ zeroJ (⟨0,0,0,0⟩,⟨-6,0,0,-6⟩) cell456 cell164

private theorem cell458 : basis 13 ⟨-4,-1,0⟩ = (⟨0,0,0,0⟩,⟨0,0,0,12⟩) := @tick 12 ⟨-4,-1,0⟩ zeroJ (⟨0,0,0,0⟩,⟨0,0,-12,0⟩) cell455 cell457

private theorem cell459 : basis 14 ⟨-4,-1,-1⟩ = (⟨4,0,0,0⟩,⟨0,-8,12,0⟩) := @tick 13 ⟨-4,-1,-1⟩ (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,12⟩) cell446 cell458

private theorem cell460 : basis 7 ⟨0,-3,-4⟩ = zeroJ := off 7 ⟨0,-3,-4⟩ (by decide +kernel)

private theorem cell461 : basis 6 ⟨0,-4,-2⟩ = zeroJ := off 6 ⟨0,-4,-2⟩ (by decide +kernel)

private theorem cell462 : basis 7 ⟨0,-3,-2⟩ = (⟨0,0,0,2⟩,⟨0,0,2,0⟩) := @tick 6 ⟨0,-3,-2⟩ zeroJ (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) cell461 cell169

private theorem cell463 : basis 8 ⟨0,-3,-3⟩ = (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) := @tick 7 ⟨0,-3,-3⟩ zeroJ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) cell460 cell462

private theorem cell464 : basis 9 ⟨-1,-3,-3⟩ = (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) := @tick 8 ⟨-1,-3,-3⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) cell423 cell463

private theorem cell465 : basis 7 ⟨0,-1,-4⟩ = zeroJ := off 7 ⟨0,-1,-4⟩ (by decide +kernel)

private theorem cell466 : basis 8 ⟨0,-1,-3⟩ = (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) := @tick 7 ⟨0,-1,-3⟩ zeroJ (⟨0,0,-2,0⟩,⟨0,0,0,-2⟩) cell465 cell173

private theorem cell467 : basis 9 ⟨-1,-1,-3⟩ = (⟨0,1,2,0⟩,⟨3,0,0,2⟩) := @tick 8 ⟨-1,-1,-3⟩ (⟨0,0,1,0⟩,⟨0,0,0,-3⟩) (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) cell427 cell466

private theorem cell468 : basis 10 ⟨-1,-2,-3⟩ = (⟨1,0,0,-1⟩,⟨0,-1,5,0⟩) := @tick 9 ⟨-1,-2,-3⟩ (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) (⟨0,1,2,0⟩,⟨3,0,0,2⟩) cell464 cell467

private theorem cell469 : basis 6 ⟨0,-4,0⟩ = zeroJ := off 6 ⟨0,-4,0⟩ (by decide +kernel)

private theorem cell470 : basis 7 ⟨0,-3,0⟩ = zeroJ := @tick 6 ⟨0,-3,0⟩ zeroJ zeroJ cell469 cell177

private theorem cell471 : basis 8 ⟨0,-3,-1⟩ = (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) := @tick 7 ⟨0,-3,-1⟩ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) zeroJ cell462 cell470

private theorem cell472 : basis 9 ⟨-1,-3,-1⟩ = (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) := @tick 8 ⟨-1,-3,-1⟩ (⟨0,-1,2,0⟩,⟨-1,0,0,-2⟩) (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) cell433 cell471

private theorem cell473 : basis 10 ⟨-1,-2,-1⟩ = (⟨0,-1,5,0⟩,⟨-1,0,0,-7⟩) := @tick 9 ⟨-1,-2,-1⟩ (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) (⟨3,0,0,2⟩,⟨0,-1,6,0⟩) cell472 cell180

private theorem cell474 : basis 11 ⟨-1,-2,-2⟩ = (⟨2,0,0,-6⟩,⟨0,4,-8,0⟩) := @tick 10 ⟨-1,-2,-2⟩ (⟨1,0,0,-1⟩,⟨0,-1,5,0⟩) (⟨0,-1,5,0⟩,⟨-1,0,0,-7⟩) cell468 cell473

private theorem cell475 : basis 12 ⟨-2,-2,-2⟩ = (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) := @tick 11 ⟨-2,-2,-2⟩ (⟨0,0,4,0⟩,⟨-2,0,0,-6⟩) (⟨2,0,0,-6⟩,⟨0,4,-8,0⟩) cell436 cell474

private theorem cell476 : basis 7 ⟨0,1,-4⟩ = zeroJ := off 7 ⟨0,1,-4⟩ (by decide +kernel)

private theorem cell477 : basis 8 ⟨0,1,-3⟩ = (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) := @tick 7 ⟨0,1,-3⟩ zeroJ (⟨2,0,0,0⟩,⟨0,-2,0,0⟩) cell476 cell184

private theorem cell478 : basis 9 ⟨-1,1,-3⟩ = (⟨-1,0,0,-2⟩,⟨0,-3,-2,0⟩) := @tick 8 ⟨-1,1,-3⟩ (⟨0,0,0,1⟩,⟨0,0,-3,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) cell441 cell477

private theorem cell479 : basis 10 ⟨-1,0,-3⟩ = (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨-1,0,-3⟩ (⟨0,1,2,0⟩,⟨3,0,0,2⟩) (⟨-1,0,0,-2⟩,⟨0,-3,-2,0⟩) cell467 cell478

private theorem cell480 : basis 11 ⟨-1,0,-2⟩ = (⟨0,0,0,0⟩,⟨2,0,0,10⟩) := @tick 10 ⟨-1,0,-2⟩ (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) (⟨1,0,0,-1⟩,⟨0,5,-5,0⟩) cell479 cell187

private theorem cell481 : basis 12 ⟨-2,0,-2⟩ = (⟨4,0,0,0⟩,⟨0,0,12,0⟩) := @tick 11 ⟨-2,0,-2⟩ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,10⟩) cell444 cell480

private theorem cell482 : basis 13 ⟨-2,-1,-2⟩ = (⟨0,0,4,0⟩,⟨-8,0,0,-12⟩) := @tick 12 ⟨-2,-1,-2⟩ (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) (⟨4,0,0,0⟩,⟨0,0,12,0⟩) cell475 cell481

private theorem cell483 : basis 6 ⟨0,-4,2⟩ = zeroJ := off 6 ⟨0,-4,2⟩ (by decide +kernel)

private theorem cell484 : basis 7 ⟨0,-3,2⟩ = (⟨0,0,0,2⟩,⟨0,0,2,0⟩) := @tick 6 ⟨0,-3,2⟩ zeroJ (⟨0,1,-1,0⟩,⟨1,0,0,1⟩) cell483 cell190

private theorem cell485 : basis 8 ⟨0,-3,1⟩ = (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) := @tick 7 ⟨0,-3,1⟩ zeroJ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) cell470 cell484

private theorem cell486 : basis 9 ⟨-1,-3,1⟩ = (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) := @tick 8 ⟨-1,-3,1⟩ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) cell451 cell485

private theorem cell487 : basis 10 ⟨-1,-2,1⟩ = (⟨1,0,0,-5⟩,⟨0,-1,-7,0⟩) := @tick 9 ⟨-1,-2,1⟩ (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) (⟨0,-3,2,0⟩,⟨-1,0,0,-6⟩) cell486 cell193

private theorem cell488 : basis 11 ⟨-1,-2,0⟩ = (⟨0,4,-4,0⟩,⟨6,0,0,6⟩) := @tick 10 ⟨-1,-2,0⟩ (⟨0,-1,5,0⟩,⟨-1,0,0,-7⟩) (⟨1,0,0,-5⟩,⟨0,-1,-7,0⟩) cell473 cell487

private theorem cell489 : basis 12 ⟨-2,-2,0⟩ = (⟨4,0,0,8⟩,⟨0,0,12,0⟩) := @tick 11 ⟨-2,-2,0⟩ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) (⟨0,4,-4,0⟩,⟨6,0,0,6⟩) cell454 cell488

private theorem cell490 : basis 13 ⟨-2,-1,0⟩ = (⟨-4,0,0,0⟩,⟨0,12,0,0⟩) := @tick 12 ⟨-2,-1,0⟩ (⟨4,0,0,8⟩,⟨0,0,12,0⟩) zeroJ cell489 cell196

private theorem cell491 : basis 14 ⟨-2,-1,-1⟩ = (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) := @tick 13 ⟨-2,-1,-1⟩ (⟨0,0,4,0⟩,⟨-8,0,0,-12⟩) (⟨-4,0,0,0⟩,⟨0,12,0,0⟩) cell482 cell490

private theorem cell492 : basis 15 ⟨-3,-1,-1⟩ = (⟨4,0,0,8⟩,⟨0,4,16,0⟩) := @tick 14 ⟨-3,-1,-1⟩ (⟨4,0,0,0⟩,⟨0,-8,12,0⟩) (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) cell459 cell491

private theorem cell493 : basis 11 ⟨-5,2,-2⟩ = zeroJ := off 11 ⟨-5,2,-2⟩ (by decide +kernel)

private theorem cell494 : basis 8 ⟨-4,3,-3⟩ = zeroJ := off 8 ⟨-4,3,-3⟩ (by decide +kernel)

private theorem cell495 : basis 7 ⟨-2,3,-4⟩ = zeroJ := off 7 ⟨-2,3,-4⟩ (by decide +kernel)

private theorem cell496 : basis 8 ⟨-2,3,-3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 7 ⟨-2,3,-3⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell495 cell199

private theorem cell497 : basis 9 ⟨-3,3,-3⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 8 ⟨-3,3,-3⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell494 cell496

private theorem cell498 : basis 10 ⟨-3,2,-3⟩ = (⟨0,1,-1,0⟩,⟨-3,0,0,-1⟩) := @tick 9 ⟨-3,2,-3⟩ (⟨0,0,1,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell442 cell497

private theorem cell499 : basis 11 ⟨-3,2,-2⟩ = (⟨0,0,-4,0⟩,⟨-2,0,0,-6⟩) := @tick 10 ⟨-3,2,-2⟩ (⟨0,1,-1,0⟩,⟨-3,0,0,-1⟩) (⟨-1,0,0,-3⟩,⟨0,-3,3,0⟩) cell498 cell202

private theorem cell500 : basis 12 ⟨-4,2,-2⟩ = (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) := @tick 11 ⟨-4,2,-2⟩ zeroJ (⟨0,0,-4,0⟩,⟨-2,0,0,-6⟩) cell493 cell499

private theorem cell501 : basis 13 ⟨-4,1,-2⟩ = (⟨0,0,4,0⟩,⟨0,0,0,8⟩) := @tick 12 ⟨-4,1,-2⟩ zeroJ (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) cell445 cell500

private theorem cell502 : basis 11 ⟨-5,2,0⟩ = zeroJ := off 11 ⟨-5,2,0⟩ (by decide +kernel)

private theorem cell503 : basis 12 ⟨-4,2,0⟩ = zeroJ := @tick 11 ⟨-4,2,0⟩ zeroJ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) cell502 cell206

private theorem cell504 : basis 13 ⟨-4,1,0⟩ = (⟨0,0,0,0⟩,⟨0,-12,0,0⟩) := @tick 12 ⟨-4,1,0⟩ (⟨0,0,0,0⟩,⟨0,0,-12,0⟩) zeroJ cell457 cell503

private theorem cell505 : basis 14 ⟨-4,1,-1⟩ = (⟨0,4,0,0⟩,⟨-8,0,0,-12⟩) := @tick 13 ⟨-4,1,-1⟩ (⟨0,0,4,0⟩,⟨0,0,0,8⟩) (⟨0,0,0,0⟩,⟨0,-12,0,0⟩) cell501 cell504

private theorem cell506 : basis 7 ⟨0,3,-4⟩ = zeroJ := off 7 ⟨0,3,-4⟩ (by decide +kernel)

private theorem cell507 : basis 8 ⟨0,3,-3⟩ = (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) := @tick 7 ⟨0,3,-3⟩ zeroJ (⟨0,2,0,0⟩,⟨-2,0,0,0⟩) cell506 cell208

private theorem cell508 : basis 9 ⟨-1,3,-3⟩ = (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) := @tick 8 ⟨-1,3,-3⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) cell496 cell507

private theorem cell509 : basis 10 ⟨-1,2,-3⟩ = (⟨1,0,0,-1⟩,⟨0,-5,1,0⟩) := @tick 9 ⟨-1,2,-3⟩ (⟨-1,0,0,-2⟩,⟨0,-3,-2,0⟩) (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) cell478 cell508

private theorem cell510 : basis 11 ⟨-1,2,-2⟩ = (⟨2,0,0,-6⟩,⟨0,-4,8,0⟩) := @tick 10 ⟨-1,2,-2⟩ (⟨1,0,0,-1⟩,⟨0,-5,1,0⟩) (⟨0,-5,1,0⟩,⟨7,0,0,1⟩) cell509 cell211

private theorem cell511 : basis 12 ⟨-2,2,-2⟩ = (⟨0,-4,-4,0⟩,⟨4,0,0,-12⟩) := @tick 11 ⟨-2,2,-2⟩ (⟨0,0,-4,0⟩,⟨-2,0,0,-6⟩) (⟨2,0,0,-6⟩,⟨0,-4,8,0⟩) cell499 cell510

private theorem cell512 : basis 13 ⟨-2,1,-2⟩ = (⟨4,0,0,0⟩,⟨0,12,-8,0⟩) := @tick 12 ⟨-2,1,-2⟩ (⟨4,0,0,0⟩,⟨0,0,12,0⟩) (⟨0,-4,-4,0⟩,⟨4,0,0,-12⟩) cell481 cell511

private theorem cell513 : basis 14 ⟨-2,1,-1⟩ = (⟨4,0,0,4⟩,⟨0,4,-12,0⟩) := @tick 13 ⟨-2,1,-1⟩ (⟨4,0,0,0⟩,⟨0,12,-8,0⟩) (⟨0,0,-4,0⟩,⟨0,0,0,-12⟩) cell512 cell214

private theorem cell514 : basis 15 ⟨-3,1,-1⟩ = (⟨0,4,8,0⟩,⟨4,0,0,16⟩) := @tick 14 ⟨-3,1,-1⟩ (⟨0,4,0,0⟩,⟨-8,0,0,-12⟩) (⟨4,0,0,4⟩,⟨0,4,-12,0⟩) cell505 cell513

private theorem cell515 : basis 16 ⟨-3,0,-1⟩ = (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) := @tick 15 ⟨-3,0,-1⟩ (⟨4,0,0,8⟩,⟨0,4,16,0⟩) (⟨0,4,8,0⟩,⟨4,0,0,16⟩) cell492 cell514

private theorem cell516 : basis 11 ⟨-5,-2,2⟩ = zeroJ := off 11 ⟨-5,-2,2⟩ (by decide +kernel)

private theorem cell517 : basis 8 ⟨-4,-3,3⟩ = zeroJ := off 8 ⟨-4,-3,3⟩ (by decide +kernel)

private theorem cell518 : basis 7 ⟨-2,-3,4⟩ = zeroJ := off 7 ⟨-2,-3,4⟩ (by decide +kernel)

private theorem cell519 : basis 8 ⟨-2,-3,3⟩ = (⟨0,1,0,0⟩,⟨1,0,0,0⟩) := @tick 7 ⟨-2,-3,3⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) zeroJ cell450 cell518

private theorem cell520 : basis 9 ⟨-3,-3,3⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 8 ⟨-3,-3,3⟩ zeroJ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) cell517 cell519

private theorem cell521 : basis 10 ⟨-3,-2,3⟩ = (⟨-1,0,0,1⟩,⟨0,1,3,0⟩) := @tick 9 ⟨-3,-2,3⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,-1,0⟩,⟨0,0,0,3⟩) cell520 cell218

private theorem cell522 : basis 11 ⟨-3,-2,2⟩ = (⟨0,-4,0,0⟩,⟨-6,0,0,-2⟩) := @tick 10 ⟨-3,-2,2⟩ (⟨0,-3,-1,0⟩,⟨-3,0,0,3⟩) (⟨-1,0,0,1⟩,⟨0,1,3,0⟩) cell453 cell521

private theorem cell523 : basis 12 ⟨-4,-2,2⟩ = (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) := @tick 11 ⟨-4,-2,2⟩ zeroJ (⟨0,-4,0,0⟩,⟨-6,0,0,-2⟩) cell516 cell522

private theorem cell524 : basis 11 ⟨-5,0,2⟩ = zeroJ := off 11 ⟨-5,0,2⟩ (by decide +kernel)

private theorem cell525 : basis 12 ⟨-4,0,2⟩ = zeroJ := @tick 11 ⟨-4,0,2⟩ zeroJ (⟨2,0,0,-2⟩,⟨0,0,0,0⟩) cell524 cell222

private theorem cell526 : basis 13 ⟨-4,-1,2⟩ = (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨-4,-1,2⟩ (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) zeroJ cell523 cell525

private theorem cell527 : basis 14 ⟨-4,-1,1⟩ = (⟨0,0,4,0⟩,⟨-12,0,0,-8⟩) := @tick 13 ⟨-4,-1,1⟩ (⟨0,0,0,0⟩,⟨0,0,0,12⟩) (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) cell458 cell526

private theorem cell528 : basis 7 ⟨0,-3,4⟩ = zeroJ := off 7 ⟨0,-3,4⟩ (by decide +kernel)

private theorem cell529 : basis 8 ⟨0,-3,3⟩ = (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) := @tick 7 ⟨0,-3,3⟩ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) zeroJ cell484 cell528

private theorem cell530 : basis 9 ⟨-1,-3,3⟩ = (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) := @tick 8 ⟨-1,-3,3⟩ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) cell519 cell529

private theorem cell531 : basis 10 ⟨-1,-2,3⟩ = (⟨0,-1,1,0⟩,⟨-1,0,0,5⟩) := @tick 9 ⟨-1,-2,3⟩ (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) (⟨-1,0,0,2⟩,⟨0,3,-2,0⟩) cell530 cell225

private theorem cell532 : basis 11 ⟨-1,-2,2⟩ = (⟨6,0,0,-2⟩,⟨0,-8,4,0⟩) := @tick 10 ⟨-1,-2,2⟩ (⟨1,0,0,-5⟩,⟨0,-1,-7,0⟩) (⟨0,-1,1,0⟩,⟨-1,0,0,5⟩) cell487 cell531

private theorem cell533 : basis 12 ⟨-2,-2,2⟩ = (⟨0,-4,4,0⟩,⟨-4,0,0,-12⟩) := @tick 11 ⟨-2,-2,2⟩ (⟨0,-4,0,0⟩,⟨-6,0,0,-2⟩) (⟨6,0,0,-2⟩,⟨0,-8,4,0⟩) cell522 cell532

private theorem cell534 : basis 13 ⟨-2,-1,2⟩ = (⟨0,0,4,0⟩,⟨8,0,0,-12⟩) := @tick 12 ⟨-2,-1,2⟩ (⟨0,-4,4,0⟩,⟨-4,0,0,-12⟩) (⟨4,0,0,0⟩,⟨0,0,12,0⟩) cell533 cell228

private theorem cell535 : basis 14 ⟨-2,-1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,12,-4,0⟩) := @tick 13 ⟨-2,-1,1⟩ (⟨-4,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,0,4,0⟩,⟨8,0,0,-12⟩) cell490 cell534

private theorem cell536 : basis 15 ⟨-3,-1,1⟩ = (⟨0,4,-8,0⟩,⟨-4,0,0,16⟩) := @tick 14 ⟨-3,-1,1⟩ (⟨0,0,4,0⟩,⟨-12,0,0,-8⟩) (⟨-4,0,0,-4⟩,⟨0,12,-4,0⟩) cell527 cell535

private theorem cell537 : basis 11 ⟨-5,2,2⟩ = zeroJ := off 11 ⟨-5,2,2⟩ (by decide +kernel)

private theorem cell538 : basis 12 ⟨-4,2,2⟩ = (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) := @tick 11 ⟨-4,2,2⟩ zeroJ (⟨0,4,0,0⟩,⟨-6,0,0,-2⟩) cell537 cell232

private theorem cell539 : basis 13 ⟨-4,1,2⟩ = (⟨0,0,4,0⟩,⟨0,0,0,8⟩) := @tick 12 ⟨-4,1,2⟩ zeroJ (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) cell525 cell538

private theorem cell540 : basis 14 ⟨-4,1,1⟩ = (⟨0,0,0,-4⟩,⟨0,-12,8,0⟩) := @tick 13 ⟨-4,1,1⟩ (⟨0,0,0,0⟩,⟨0,-12,0,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,8⟩) cell504 cell539

private theorem cell541 : basis 15 ⟨-3,1,1⟩ = (⟨4,0,0,-8⟩,⟨0,-4,16,0⟩) := @tick 14 ⟨-3,1,1⟩ (⟨0,0,0,-4⟩,⟨0,-12,8,0⟩) (⟨0,-4,4,0⟩,⟨12,0,0,4⟩) cell540 cell235

private theorem cell542 : basis 16 ⟨-3,0,1⟩ = (⟨0,-4,-4,0⟩,⟨-20,0,0,-20⟩) := @tick 15 ⟨-3,0,1⟩ (⟨0,4,-8,0⟩,⟨-4,0,0,16⟩) (⟨4,0,0,-8⟩,⟨0,-4,16,0⟩) cell536 cell541

private theorem cell543 : basis 17 ⟨-3,0,0⟩ = (⟨0,0,0,0⟩,⟨0,40,-40,0⟩) := @tick 16 ⟨-3,0,0⟩ (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) (⟨0,-4,-4,0⟩,⟨-20,0,0,-20⟩) cell515 cell542

private theorem cell544 : basis 7 ⟨2,-3,-4⟩ = zeroJ := off 7 ⟨2,-3,-4⟩ (by decide +kernel)

private theorem cell545 : basis 6 ⟨2,-4,-2⟩ = zeroJ := off 6 ⟨2,-4,-2⟩ (by decide +kernel)

private theorem cell546 : basis 7 ⟨2,-3,-2⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 6 ⟨2,-3,-2⟩ zeroJ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) cell545 cell237

private theorem cell547 : basis 8 ⟨2,-3,-3⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 7 ⟨2,-3,-3⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell544 cell546

private theorem cell548 : basis 9 ⟨1,-3,-3⟩ = (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) := @tick 8 ⟨1,-3,-3⟩ (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell463 cell547

private theorem cell549 : basis 7 ⟨2,-1,-4⟩ = zeroJ := off 7 ⟨2,-1,-4⟩ (by decide +kernel)

private theorem cell550 : basis 8 ⟨2,-1,-3⟩ = (⟨0,0,3,0⟩,⟨0,0,0,-1⟩) := @tick 7 ⟨2,-1,-3⟩ zeroJ (⟨1,0,0,2⟩,⟨0,-1,0,0⟩) cell549 cell240

private theorem cell551 : basis 9 ⟨1,-1,-3⟩ = (⟨-2,0,0,-3⟩,⟨0,-2,-1,0⟩) := @tick 8 ⟨1,-1,-3⟩ (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) (⟨0,0,3,0⟩,⟨0,0,0,-1⟩) cell466 cell550

private theorem cell552 : basis 10 ⟨1,-2,-3⟩ = (⟨0,1,-5,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨1,-2,-3⟩ (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) (⟨-2,0,0,-3⟩,⟨0,-2,-1,0⟩) cell548 cell551

private theorem cell553 : basis 6 ⟨2,-4,0⟩ = zeroJ := off 6 ⟨2,-4,0⟩ (by decide +kernel)

private theorem cell554 : basis 7 ⟨2,-3,0⟩ = (⟨0,0,0,2⟩,⟨0,0,2,0⟩) := @tick 6 ⟨2,-3,0⟩ zeroJ (⟨0,2,0,0⟩,⟨2,0,0,0⟩) cell553 cell242

private theorem cell555 : basis 8 ⟨2,-3,-1⟩ = (⟨0,1,2,0⟩,⟨1,0,0,-2⟩) := @tick 7 ⟨2,-3,-1⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,2⟩,⟨0,0,2,0⟩) cell546 cell554

private theorem cell556 : basis 9 ⟨1,-3,-1⟩ = (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) := @tick 8 ⟨1,-3,-1⟩ (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) (⟨0,1,2,0⟩,⟨1,0,0,-2⟩) cell471 cell555

private theorem cell557 : basis 10 ⟨1,-2,-1⟩ = (⟨-1,0,0,-7⟩,⟨0,1,-5,0⟩) := @tick 9 ⟨1,-2,-1⟩ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) (⟨0,-6,1,0⟩,⟨-2,0,0,-3⟩) cell556 cell245

private theorem cell558 : basis 11 ⟨1,-2,-2⟩ = (⟨0,-4,-8,0⟩,⟨2,0,0,6⟩) := @tick 10 ⟨1,-2,-2⟩ (⟨0,1,-5,0⟩,⟨1,0,0,-1⟩) (⟨-1,0,0,-7⟩,⟨0,1,-5,0⟩) cell552 cell557

private theorem cell559 : basis 12 ⟨0,-2,-2⟩ = (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) := @tick 11 ⟨0,-2,-2⟩ (⟨2,0,0,-6⟩,⟨0,4,-8,0⟩) (⟨0,-4,-8,0⟩,⟨2,0,0,6⟩) cell474 cell558

private theorem cell560 : basis 7 ⟨2,1,-4⟩ = zeroJ := off 7 ⟨2,1,-4⟩ (by decide +kernel)

private theorem cell561 : basis 8 ⟨2,1,-3⟩ = (⟨0,0,0,3⟩,⟨0,0,-1,0⟩) := @tick 7 ⟨2,1,-3⟩ zeroJ (⟨0,2,-1,0⟩,⟨0,0,0,-1⟩) cell560 cell248

private theorem cell562 : basis 9 ⟨1,1,-3⟩ = (⟨0,2,3,0⟩,⟨2,0,0,1⟩) := @tick 8 ⟨1,1,-3⟩ (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) (⟨0,0,0,3⟩,⟨0,0,-1,0⟩) cell477 cell561

private theorem cell563 : basis 10 ⟨1,0,-3⟩ = (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) := @tick 9 ⟨1,0,-3⟩ (⟨-2,0,0,-3⟩,⟨0,-2,-1,0⟩) (⟨0,2,3,0⟩,⟨2,0,0,1⟩) cell551 cell562

private theorem cell564 : basis 11 ⟨1,0,-2⟩ = (⟨2,0,0,-10⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,0,-2⟩ (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) (⟨0,-5,5,0⟩,⟨1,0,0,-1⟩) cell563 cell251

private theorem cell565 : basis 12 ⟨0,0,-2⟩ = (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) := @tick 11 ⟨0,0,-2⟩ (⟨0,0,0,0⟩,⟨2,0,0,10⟩) (⟨2,0,0,-10⟩,⟨0,0,0,0⟩) cell480 cell564

private theorem cell566 : basis 13 ⟨0,-1,-2⟩ = (⟨4,0,0,8⟩,⟨0,4,-8,0⟩) := @tick 12 ⟨0,-1,-2⟩ (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) cell559 cell565

private theorem cell567 : basis 6 ⟨2,-4,2⟩ = zeroJ := off 6 ⟨2,-4,2⟩ (by decide +kernel)

private theorem cell568 : basis 7 ⟨2,-3,2⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) := @tick 6 ⟨2,-3,2⟩ zeroJ (⟨-1,0,0,0⟩,⟨0,1,0,0⟩) cell567 cell253

private theorem cell569 : basis 8 ⟨2,-3,1⟩ = (⟨-2,0,0,1⟩,⟨0,2,1,0⟩) := @tick 7 ⟨2,-3,1⟩ (⟨0,0,0,2⟩,⟨0,0,2,0⟩) (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) cell554 cell568

private theorem cell570 : basis 9 ⟨1,-3,1⟩ = (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) := @tick 8 ⟨1,-3,1⟩ (⟨0,0,2,0⟩,⟨0,0,0,-2⟩) (⟨-2,0,0,1⟩,⟨0,2,1,0⟩) cell485 cell569

private theorem cell571 : basis 10 ⟨1,-2,1⟩ = (⟨0,1,7,0⟩,⟨1,0,0,-5⟩) := @tick 9 ⟨1,-2,1⟩ (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) (⟨6,0,0,1⟩,⟨0,-2,3,0⟩) cell570 cell256

private theorem cell572 : basis 11 ⟨1,-2,0⟩ = (⟨6,0,0,-6⟩,⟨0,-4,-4,0⟩) := @tick 10 ⟨1,-2,0⟩ (⟨-1,0,0,-7⟩,⟨0,1,-5,0⟩) (⟨0,1,7,0⟩,⟨1,0,0,-5⟩) cell557 cell571

private theorem cell573 : basis 12 ⟨0,-2,0⟩ = zeroJ := @tick 11 ⟨0,-2,0⟩ (⟨0,4,-4,0⟩,⟨6,0,0,6⟩) (⟨6,0,0,-6⟩,⟨0,-4,-4,0⟩) cell488 cell572

private theorem cell574 : basis 13 ⟨0,-1,0⟩ = (⟨0,0,4,0⟩,⟨0,0,0,-4⟩) := @tick 12 ⟨0,-1,0⟩ zeroJ (⟨4,0,0,0⟩,⟨0,0,4,0⟩) cell573 cell259

private theorem cell575 : basis 14 ⟨0,-1,-1⟩ = (⟨-4,0,0,-4⟩,⟨0,-4,-4,0⟩) := @tick 13 ⟨0,-1,-1⟩ (⟨4,0,0,8⟩,⟨0,4,-8,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,-4⟩) cell566 cell574

private theorem cell576 : basis 15 ⟨-1,-1,-1⟩ = (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) := @tick 14 ⟨-1,-1,-1⟩ (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) (⟨-4,0,0,-4⟩,⟨0,-4,-4,0⟩) cell491 cell575

private theorem cell577 : basis 7 ⟨2,3,-4⟩ = zeroJ := off 7 ⟨2,3,-4⟩ (by decide +kernel)

private theorem cell578 : basis 8 ⟨2,3,-3⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) := @tick 7 ⟨2,3,-3⟩ zeroJ (⟨-1,0,0,0⟩,⟨0,-1,0,0⟩) cell577 cell261

private theorem cell579 : basis 9 ⟨1,3,-3⟩ = (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) := @tick 8 ⟨1,3,-3⟩ (⟨0,0,0,2⟩,⟨0,0,-2,0⟩) (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) cell507 cell578

private theorem cell580 : basis 10 ⟨1,2,-3⟩ = (⟨0,5,-1,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨1,2,-3⟩ (⟨0,2,3,0⟩,⟨2,0,0,1⟩) (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) cell562 cell579

private theorem cell581 : basis 11 ⟨1,2,-2⟩ = (⟨0,4,8,0⟩,⟨2,0,0,6⟩) := @tick 10 ⟨1,2,-2⟩ (⟨0,5,-1,0⟩,⟨1,0,0,-1⟩) (⟨7,0,0,1⟩,⟨0,5,-1,0⟩) cell580 cell264

private theorem cell582 : basis 12 ⟨0,2,-2⟩ = (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) := @tick 11 ⟨0,2,-2⟩ (⟨2,0,0,-6⟩,⟨0,-4,8,0⟩) (⟨0,4,8,0⟩,⟨2,0,0,6⟩) cell510 cell581

private theorem cell583 : basis 13 ⟨0,1,-2⟩ = (⟨0,-8,4,0⟩,⟨-8,0,0,-4⟩) := @tick 12 ⟨0,1,-2⟩ (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) cell565 cell582

private theorem cell584 : basis 14 ⟨0,1,-1⟩ = (⟨0,-4,4,0⟩,⟨-4,0,0,4⟩) := @tick 13 ⟨0,1,-1⟩ (⟨0,-8,4,0⟩,⟨-8,0,0,-4⟩) (⟨4,0,0,0⟩,⟨0,4,0,0⟩) cell583 cell267

private theorem cell585 : basis 15 ⟨-1,1,-1⟩ = (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) := @tick 14 ⟨-1,1,-1⟩ (⟨4,0,0,4⟩,⟨0,4,-12,0⟩) (⟨0,-4,4,0⟩,⟨-4,0,0,4⟩) cell513 cell584

private theorem cell586 : basis 16 ⟨-1,0,-1⟩ = (⟨0,-8,-8,0⟩,⟨-8,0,0,-8⟩) := @tick 15 ⟨-1,0,-1⟩ (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) cell576 cell585

private theorem cell587 : basis 7 ⟨2,-3,4⟩ = zeroJ := off 7 ⟨2,-3,4⟩ (by decide +kernel)

private theorem cell588 : basis 8 ⟨2,-3,3⟩ = (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) := @tick 7 ⟨2,-3,3⟩ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) zeroJ cell568 cell587

private theorem cell589 : basis 9 ⟨1,-3,3⟩ = (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) := @tick 8 ⟨1,-3,3⟩ (⟨-2,0,0,0⟩,⟨0,2,0,0⟩) (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) cell529 cell588

private theorem cell590 : basis 10 ⟨1,-2,3⟩ = (⟨-1,0,0,5⟩,⟨0,1,-1,0⟩) := @tick 9 ⟨1,-2,3⟩ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) (⟨0,2,-3,0⟩,⟨-2,0,0,1⟩) cell589 cell270

private theorem cell591 : basis 11 ⟨1,-2,2⟩ = (⟨0,8,4,0⟩,⟨6,0,0,2⟩) := @tick 10 ⟨1,-2,2⟩ (⟨0,1,7,0⟩,⟨1,0,0,-5⟩) (⟨-1,0,0,5⟩,⟨0,1,-1,0⟩) cell571 cell590

private theorem cell592 : basis 12 ⟨0,-2,2⟩ = (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) := @tick 11 ⟨0,-2,2⟩ (⟨6,0,0,-2⟩,⟨0,-8,4,0⟩) (⟨0,8,4,0⟩,⟨6,0,0,2⟩) cell532 cell591

private theorem cell593 : basis 13 ⟨0,-1,2⟩ = (⟨4,0,0,-8⟩,⟨0,4,8,0⟩) := @tick 12 ⟨0,-1,2⟩ (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) (⟨0,0,8,0⟩,⟨8,0,0,0⟩) cell592 cell273

private theorem cell594 : basis 14 ⟨0,-1,1⟩ = (⟨0,4,-4,0⟩,⟨4,0,0,-4⟩) := @tick 13 ⟨0,-1,1⟩ (⟨0,0,4,0⟩,⟨0,0,0,-4⟩) (⟨4,0,0,-8⟩,⟨0,4,8,0⟩) cell574 cell593

private theorem cell595 : basis 15 ⟨-1,-1,1⟩ = (⟨0,0,0,8⟩,⟨0,8,0,0⟩) := @tick 14 ⟨-1,-1,1⟩ (⟨-4,0,0,-4⟩,⟨0,12,-4,0⟩) (⟨0,4,-4,0⟩,⟨4,0,0,-4⟩) cell535 cell594

private theorem cell596 : basis 16 ⟨-1,0,1⟩ = (⟨-8,0,0,-8⟩,⟨0,8,8,0⟩) := @tick 15 ⟨-1,0,1⟩ (⟨0,0,0,8⟩,⟨0,8,0,0⟩) (⟨0,0,8,0⟩,⟨8,0,0,0⟩) cell595 cell276

private theorem cell597 : basis 17 ⟨-1,0,0⟩ = (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-1,0,0⟩ (⟨0,-8,-8,0⟩,⟨-8,0,0,-8⟩) (⟨-8,0,0,-8⟩,⟨0,8,8,0⟩) cell586 cell596

private theorem cell598 : basis 18 ⟨-2,0,0⟩ = zeroJ := @tick 17 ⟨-2,0,0⟩ (⟨0,0,0,0⟩,⟨0,40,-40,0⟩) (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) cell543 cell597

private theorem cell599 : basis 11 ⟨-5,4,-2⟩ = zeroJ := off 11 ⟨-5,4,-2⟩ (by decide +kernel)

private theorem cell600 : basis 9 ⟨-3,5,-3⟩ = zeroJ := off 9 ⟨-3,5,-3⟩ (by decide +kernel)

private theorem cell601 : basis 10 ⟨-3,4,-3⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 9 ⟨-3,4,-3⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell497 cell600

private theorem cell602 : basis 11 ⟨-3,4,-2⟩ = (⟨1,0,0,3⟩,⟨0,1,-3,0⟩) := @tick 10 ⟨-3,4,-2⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell601 cell278

private theorem cell603 : basis 12 ⟨-4,4,-2⟩ = (⟨0,0,4,0⟩,⟨0,0,0,4⟩) := @tick 11 ⟨-4,4,-2⟩ zeroJ (⟨1,0,0,3⟩,⟨0,1,-3,0⟩) cell599 cell602

private theorem cell604 : basis 13 ⟨-4,3,-2⟩ = (⟨-4,0,0,-4⟩,⟨0,-8,4,0⟩) := @tick 12 ⟨-4,3,-2⟩ (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,4⟩) cell500 cell603

private theorem cell605 : basis 11 ⟨-5,4,0⟩ = zeroJ := off 11 ⟨-5,4,0⟩ (by decide +kernel)

private theorem cell606 : basis 12 ⟨-4,4,0⟩ = (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨-4,4,0⟩ zeroJ (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) cell605 cell281

private theorem cell607 : basis 13 ⟨-4,3,0⟩ = (⟨0,0,6,0⟩,⟨0,0,0,6⟩) := @tick 12 ⟨-4,3,0⟩ zeroJ (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) cell503 cell606

private theorem cell608 : basis 14 ⟨-4,3,-1⟩ = (⟨0,0,0,-6⟩,⟨0,-4,6,0⟩) := @tick 13 ⟨-4,3,-1⟩ (⟨-4,0,0,-4⟩,⟨0,-8,4,0⟩) (⟨0,0,6,0⟩,⟨0,0,0,6⟩) cell604 cell607

private theorem cell609 : basis 9 ⟨-1,5,-3⟩ = zeroJ := off 9 ⟨-1,5,-3⟩ (by decide +kernel)

private theorem cell610 : basis 10 ⟨-1,4,-3⟩ = (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) := @tick 9 ⟨-1,4,-3⟩ (⟨0,1,2,0⟩,⟨-1,0,0,2⟩) zeroJ cell508 cell609

private theorem cell611 : basis 11 ⟨-1,4,-2⟩ = (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-1,4,-2⟩ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell610 cell283

private theorem cell612 : basis 12 ⟨-2,4,-2⟩ = (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) := @tick 11 ⟨-2,4,-2⟩ (⟨1,0,0,3⟩,⟨0,1,-3,0⟩) (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) cell602 cell611

private theorem cell613 : basis 13 ⟨-2,3,-2⟩ = (⟨0,-8,4,0⟩,⟨16,0,0,4⟩) := @tick 12 ⟨-2,3,-2⟩ (⟨0,-4,-4,0⟩,⟨4,0,0,-12⟩) (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) cell511 cell612

private theorem cell614 : basis 14 ⟨-2,3,-1⟩ = (⟨0,-4,12,0⟩,⟨12,0,0,12⟩) := @tick 13 ⟨-2,3,-1⟩ (⟨0,-8,4,0⟩,⟨16,0,0,4⟩) (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell613 cell288

private theorem cell615 : basis 15 ⟨-3,3,-1⟩ = (⟨6,0,0,-16⟩,⟨0,2,24,0⟩) := @tick 14 ⟨-3,3,-1⟩ (⟨0,0,0,-6⟩,⟨0,-4,6,0⟩) (⟨0,-4,12,0⟩,⟨12,0,0,12⟩) cell608 cell614

private theorem cell616 : basis 16 ⟨-3,2,-1⟩ = (⟨0,12,-10,0⟩,⟨-12,0,0,-22⟩) := @tick 15 ⟨-3,2,-1⟩ (⟨0,4,8,0⟩,⟨4,0,0,16⟩) (⟨6,0,0,-16⟩,⟨0,2,24,0⟩) cell514 cell615

private theorem cell617 : basis 11 ⟨-5,4,2⟩ = zeroJ := off 11 ⟨-5,4,2⟩ (by decide +kernel)

private theorem cell618 : basis 12 ⟨-4,4,2⟩ = (⟨0,0,-4,0⟩,⟨0,0,0,-4⟩) := @tick 11 ⟨-4,4,2⟩ zeroJ (⟨-3,0,0,-1⟩,⟨0,-3,1,0⟩) cell617 cell291

private theorem cell619 : basis 13 ⟨-4,3,2⟩ = (⟨-4,0,0,4⟩,⟨0,-8,-4,0⟩) := @tick 12 ⟨-4,3,2⟩ (⟨0,0,0,4⟩,⟨0,0,-8,0⟩) (⟨0,0,-4,0⟩,⟨0,0,0,-4⟩) cell538 cell618

private theorem cell620 : basis 14 ⟨-4,3,1⟩ = (⟨0,6,0,0⟩,⟨-6,0,0,-4⟩) := @tick 13 ⟨-4,3,1⟩ (⟨0,0,6,0⟩,⟨0,0,0,6⟩) (⟨-4,0,0,4⟩,⟨0,-8,-4,0⟩) cell607 cell619

private theorem cell621 : basis 15 ⟨-3,3,1⟩ = (⟨0,6,16,0⟩,⟨-2,0,0,24⟩) := @tick 14 ⟨-3,3,1⟩ (⟨0,6,0,0⟩,⟨-6,0,0,-4⟩) (⟨12,0,0,4⟩,⟨0,12,-12,0⟩) cell620 cell297

private theorem cell622 : basis 16 ⟨-3,2,1⟩ = (⟨12,0,0,-10⟩,⟨0,12,22,0⟩) := @tick 15 ⟨-3,2,1⟩ (⟨4,0,0,-8⟩,⟨0,-4,16,0⟩) (⟨0,6,16,0⟩,⟨-2,0,0,24⟩) cell541 cell621

private theorem cell623 : basis 17 ⟨-3,2,0⟩ = (⟨0,2,2,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨-3,2,0⟩ (⟨0,12,-10,0⟩,⟨-12,0,0,-22⟩) (⟨12,0,0,-10⟩,⟨0,12,22,0⟩) cell616 cell622

private theorem cell624 : basis 9 ⟨1,5,-3⟩ = zeroJ := off 9 ⟨1,5,-3⟩ (by decide +kernel)

private theorem cell625 : basis 10 ⟨1,4,-3⟩ = (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 9 ⟨1,4,-3⟩ (⟨-2,0,0,1⟩,⟨0,-2,-1,0⟩) zeroJ cell579 cell624

private theorem cell626 : basis 11 ⟨1,4,-2⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 10 ⟨1,4,-2⟩ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell625 cell299

private theorem cell627 : basis 12 ⟨0,4,-2⟩ = zeroJ := @tick 11 ⟨0,4,-2⟩ (⟨0,3,-3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell611 cell626

private theorem cell628 : basis 13 ⟨0,3,-2⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 12 ⟨0,3,-2⟩ (⟨8,0,0,-4⟩,⟨0,4,8,0⟩) zeroJ cell582 cell627

private theorem cell629 : basis 14 ⟨0,3,-1⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 13 ⟨0,3,-1⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) zeroJ cell628 cell304

private theorem cell630 : basis 15 ⟨-1,3,-1⟩ = (⟨0,8,12,0⟩,⟨0,0,0,12⟩) := @tick 14 ⟨-1,3,-1⟩ (⟨0,-4,12,0⟩,⟨12,0,0,12⟩) (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell614 cell629

private theorem cell631 : basis 16 ⟨-1,2,-1⟩ = (⟨8,0,0,-4⟩,⟨0,-8,12,0⟩) := @tick 15 ⟨-1,2,-1⟩ (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) (⟨0,8,12,0⟩,⟨0,0,0,12⟩) cell585 cell630

private theorem cell632 : basis 17 ⟨-1,2,0⟩ = (⟨12,0,0,12⟩,⟨0,4,-4,0⟩) := @tick 16 ⟨-1,2,0⟩ (⟨8,0,0,-4⟩,⟨0,-8,12,0⟩) (⟨0,8,-4,0⟩,⟨8,0,0,-12⟩) cell631 cell312

private theorem cell633 : basis 18 ⟨-2,2,0⟩ = (⟨0,4,24,0⟩,⟨20,0,0,8⟩) := @tick 17 ⟨-2,2,0⟩ (⟨0,2,2,0⟩,⟨10,0,0,-10⟩) (⟨12,0,0,12⟩,⟨0,4,-4,0⟩) cell623 cell632

private theorem cell634 : basis 19 ⟨-2,1,0⟩ = (⟨0,0,0,-20⟩,⟨0,0,28,0⟩) := @tick 18 ⟨-2,1,0⟩ zeroJ (⟨0,4,24,0⟩,⟨20,0,0,8⟩) cell598 cell633

private theorem cell635 : basis 11 ⟨-5,-2,4⟩ = zeroJ := off 11 ⟨-5,-2,4⟩ (by decide +kernel)

private theorem cell636 : basis 10 ⟨-3,-2,5⟩ = zeroJ := off 10 ⟨-3,-2,5⟩ (by decide +kernel)

private theorem cell637 : basis 11 ⟨-3,-2,4⟩ = (⟨-2,0,0,0⟩,⟨0,4,0,0⟩) := @tick 10 ⟨-3,-2,4⟩ (⟨-1,0,0,1⟩,⟨0,1,3,0⟩) zeroJ cell521 cell636

private theorem cell638 : basis 12 ⟨-4,-2,4⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,4⟩) := @tick 11 ⟨-4,-2,4⟩ zeroJ (⟨-2,0,0,0⟩,⟨0,4,0,0⟩) cell635 cell637

private theorem cell639 : basis 11 ⟨-5,0,4⟩ = zeroJ := off 11 ⟨-5,0,4⟩ (by decide +kernel)

private theorem cell640 : basis 12 ⟨-4,0,4⟩ = (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨-4,0,4⟩ zeroJ (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) cell639 cell314

private theorem cell641 : basis 13 ⟨-4,-1,4⟩ = (⟨0,-2,0,0⟩,⟨-4,0,0,6⟩) := @tick 12 ⟨-4,-1,4⟩ (⟨0,0,-2,0⟩,⟨0,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) cell638 cell640

private theorem cell642 : basis 14 ⟨-4,-1,3⟩ = (⟨4,0,0,-2⟩,⟨0,-8,2,0⟩) := @tick 13 ⟨-4,-1,3⟩ (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,-2,0,0⟩,⟨-4,0,0,6⟩) cell526 cell641

private theorem cell643 : basis 10 ⟨-1,-2,5⟩ = zeroJ := off 10 ⟨-1,-2,5⟩ (by decide +kernel)

private theorem cell644 : basis 11 ⟨-1,-2,4⟩ = (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) := @tick 10 ⟨-1,-2,4⟩ (⟨0,-1,1,0⟩,⟨-1,0,0,5⟩) zeroJ cell531 cell643

private theorem cell645 : basis 12 ⟨-2,-2,4⟩ = (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) := @tick 11 ⟨-2,-2,4⟩ (⟨-2,0,0,0⟩,⟨0,4,0,0⟩) (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) cell637 cell644

private theorem cell646 : basis 13 ⟨-2,-1,4⟩ = (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) := @tick 12 ⟨-2,-1,4⟩ (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) cell645 cell317

private theorem cell647 : basis 14 ⟨-2,-1,3⟩ = (⟨0,4,4,0⟩,⟨20,0,0,4⟩) := @tick 13 ⟨-2,-1,3⟩ (⟨0,0,4,0⟩,⟨8,0,0,-12⟩) (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) cell534 cell646

private theorem cell648 : basis 15 ⟨-3,-1,3⟩ = (⟨6,0,0,0⟩,⟨0,-6,24,0⟩) := @tick 14 ⟨-3,-1,3⟩ (⟨4,0,0,-2⟩,⟨0,-8,2,0⟩) (⟨0,4,4,0⟩,⟨20,0,0,4⟩) cell642 cell647

private theorem cell649 : basis 11 ⟨-5,2,4⟩ = zeroJ := off 11 ⟨-5,2,4⟩ (by decide +kernel)

private theorem cell650 : basis 12 ⟨-4,2,4⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,-4⟩) := @tick 11 ⟨-4,2,4⟩ zeroJ (⟨-2,0,0,0⟩,⟨0,-4,0,0⟩) cell649 cell319

private theorem cell651 : basis 13 ⟨-4,1,4⟩ = (⟨0,0,0,2⟩,⟨0,-6,-4,0⟩) := @tick 12 ⟨-4,1,4⟩ (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) (⟨0,0,-2,0⟩,⟨0,0,0,-4⟩) cell640 cell650

private theorem cell652 : basis 14 ⟨-4,1,3⟩ = (⟨0,4,2,0⟩,⟨-8,0,0,-2⟩) := @tick 13 ⟨-4,1,3⟩ (⟨0,0,4,0⟩,⟨0,0,0,8⟩) (⟨0,0,0,2⟩,⟨0,-6,-4,0⟩) cell539 cell651

private theorem cell653 : basis 15 ⟨-3,1,3⟩ = (⟨0,6,0,0⟩,⟨-6,0,0,24⟩) := @tick 14 ⟨-3,1,3⟩ (⟨0,4,2,0⟩,⟨-8,0,0,-2⟩) (⟨4,0,0,-4⟩,⟨0,20,-4,0⟩) cell652 cell324

private theorem cell654 : basis 16 ⟨-3,0,3⟩ = (⟨6,0,0,6⟩,⟨0,18,18,0⟩) := @tick 15 ⟨-3,0,3⟩ (⟨6,0,0,0⟩,⟨0,-6,24,0⟩) (⟨0,6,0,0⟩,⟨-6,0,0,24⟩) cell648 cell653

private theorem cell655 : basis 17 ⟨-3,0,2⟩ = (⟨0,-8,12,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-3,0,2⟩ (⟨0,-4,-4,0⟩,⟨-20,0,0,-20⟩) (⟨6,0,0,6⟩,⟨0,18,18,0⟩) cell542 cell654

private theorem cell656 : basis 10 ⟨1,-2,5⟩ = zeroJ := off 10 ⟨1,-2,5⟩ (by decide +kernel)

private theorem cell657 : basis 11 ⟨1,-2,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,-2,4⟩ (⟨-1,0,0,5⟩,⟨0,1,-1,0⟩) zeroJ cell590 cell656

private theorem cell658 : basis 12 ⟨0,-2,4⟩ = (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) := @tick 11 ⟨0,-2,4⟩ (⟨0,0,0,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell644 cell657

private theorem cell659 : basis 13 ⟨0,-1,4⟩ = (⟨0,-6,-6,0⟩,⟨-6,0,0,6⟩) := @tick 12 ⟨0,-1,4⟩ (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) cell658 cell327

private theorem cell660 : basis 14 ⟨0,-1,3⟩ = (⟨12,0,0,0⟩,⟨0,12,0,0⟩) := @tick 13 ⟨0,-1,3⟩ (⟨4,0,0,-8⟩,⟨0,4,8,0⟩) (⟨0,-6,-6,0⟩,⟨-6,0,0,6⟩) cell593 cell659

private theorem cell661 : basis 15 ⟨-1,-1,3⟩ = (⟨0,8,12,0⟩,⟨16,0,0,12⟩) := @tick 14 ⟨-1,-1,3⟩ (⟨0,4,4,0⟩,⟨20,0,0,4⟩) (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell647 cell660

private theorem cell662 : basis 16 ⟨-1,0,3⟩ = (⟨0,20,20,0⟩,⟨4,0,0,4⟩) := @tick 15 ⟨-1,0,3⟩ (⟨0,8,12,0⟩,⟨16,0,0,12⟩) (⟨8,0,0,12⟩,⟨0,16,12,0⟩) cell661 cell333

private theorem cell663 : basis 17 ⟨-1,0,2⟩ = (⟨0,0,0,0⟩,⟨0,16,8,0⟩) := @tick 16 ⟨-1,0,2⟩ (⟨-8,0,0,-8⟩,⟨0,8,8,0⟩) (⟨0,20,20,0⟩,⟨4,0,0,4⟩) cell596 cell662

private theorem cell664 : basis 18 ⟨-2,0,2⟩ = (⟨0,4,0,0⟩,⟨0,0,0,8⟩) := @tick 17 ⟨-2,0,2⟩ (⟨0,-8,12,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,16,8,0⟩) cell655 cell663

private theorem cell665 : basis 11 ⟨-5,4,4⟩ = zeroJ := off 11 ⟨-5,4,4⟩ (by decide +kernel)

private theorem cell666 : basis 12 ⟨-4,4,4⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 11 ⟨-4,4,4⟩ zeroJ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) cell665 cell335

private theorem cell667 : basis 13 ⟨-4,3,4⟩ = (⟨0,-2,-1,0⟩,⟨4,0,0,-1⟩) := @tick 12 ⟨-4,3,4⟩ (⟨0,0,-2,0⟩,⟨0,0,0,-4⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell650 cell666

private theorem cell668 : basis 14 ⟨-4,3,3⟩ = (⟨-8,0,0,-1⟩,⟨0,-12,3,0⟩) := @tick 13 ⟨-4,3,3⟩ (⟨-4,0,0,4⟩,⟨0,-8,-4,0⟩) (⟨0,-2,-1,0⟩,⟨4,0,0,-1⟩) cell619 cell667

private theorem cell669 : basis 15 ⟨-3,3,3⟩ = (⟨-7,0,0,12⟩,⟨0,-9,-28,0⟩) := @tick 14 ⟨-3,3,3⟩ (⟨-8,0,0,-1⟩,⟨0,-12,3,0⟩) (⟨0,12,0,0⟩,⟨-20,0,0,-8⟩) cell668 cell340

private theorem cell670 : basis 16 ⟨-3,2,3⟩ = (⟨0,6,5,0⟩,⟨-30,0,0,19⟩) := @tick 15 ⟨-3,2,3⟩ (⟨0,6,0,0⟩,⟨-6,0,0,24⟩) (⟨-7,0,0,12⟩,⟨0,-9,-28,0⟩) cell653 cell669

private theorem cell671 : basis 17 ⟨-3,2,2⟩ = (⟨22,0,0,1⟩,⟨0,34,-11,0⟩) := @tick 16 ⟨-3,2,2⟩ (⟨12,0,0,-10⟩,⟨0,12,22,0⟩) (⟨0,6,5,0⟩,⟨-30,0,0,19⟩) cell622 cell670

private theorem cell672 : basis 18 ⟨-2,2,2⟩ = (⟨21,0,0,2⟩,⟨0,23,42,0⟩) := @tick 17 ⟨-2,2,2⟩ (⟨22,0,0,1⟩,⟨0,34,-11,0⟩) (⟨0,4,2,0⟩,⟨20,0,0,22⟩) cell671 cell348

private theorem cell673 : basis 19 ⟨-2,1,2⟩ = (⟨0,4,23,0⟩,⟨-8,0,0,-19⟩) := @tick 18 ⟨-2,1,2⟩ (⟨0,4,0,0⟩,⟨0,0,0,8⟩) (⟨21,0,0,2⟩,⟨0,23,42,0⟩) cell664 cell672

private theorem cell674 : basis 20 ⟨-2,1,1⟩ = (⟨20,0,0,-19⟩,⟨0,28,-27,0⟩) := @tick 19 ⟨-2,1,1⟩ (⟨0,0,0,-20⟩,⟨0,0,28,0⟩) (⟨0,4,23,0⟩,⟨-8,0,0,-19⟩) cell634 cell673

private theorem cell675 : basis 8 ⟨4,-3,-3⟩ = zeroJ := off 8 ⟨4,-3,-3⟩ (by decide +kernel)

private theorem cell676 : basis 9 ⟨3,-3,-3⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 8 ⟨3,-3,-3⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) zeroJ cell547 cell675

private theorem cell677 : basis 8 ⟨4,-1,-3⟩ = zeroJ := off 8 ⟨4,-1,-3⟩ (by decide +kernel)

private theorem cell678 : basis 9 ⟨3,-1,-3⟩ = (⟨0,3,0,0⟩,⟨1,0,0,0⟩) := @tick 8 ⟨3,-1,-3⟩ (⟨0,0,3,0⟩,⟨0,0,0,-1⟩) zeroJ cell550 cell677

private theorem cell679 : basis 10 ⟨3,-2,-3⟩ = (⟨1,0,0,3⟩,⟨0,-1,1,0⟩) := @tick 9 ⟨3,-2,-3⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,3,0,0⟩,⟨1,0,0,0⟩) cell676 cell678

private theorem cell680 : basis 8 ⟨4,-3,-1⟩ = zeroJ := off 8 ⟨4,-3,-1⟩ (by decide +kernel)

private theorem cell681 : basis 9 ⟨3,-3,-1⟩ = (⟨0,3,0,0⟩,⟨3,0,0,0⟩) := @tick 8 ⟨3,-3,-1⟩ (⟨0,1,2,0⟩,⟨1,0,0,-2⟩) zeroJ cell555 cell680

private theorem cell682 : basis 10 ⟨3,-2,-1⟩ = (⟨0,3,-3,0⟩,⟨3,0,0,1⟩) := @tick 9 ⟨3,-2,-1⟩ (⟨0,3,0,0⟩,⟨3,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) cell681 cell350

private theorem cell683 : basis 11 ⟨3,-2,-2⟩ = (⟨-2,0,0,6⟩,⟨0,0,4,0⟩) := @tick 10 ⟨3,-2,-2⟩ (⟨1,0,0,3⟩,⟨0,-1,1,0⟩) (⟨0,3,-3,0⟩,⟨3,0,0,1⟩) cell679 cell682

private theorem cell684 : basis 12 ⟨2,-2,-2⟩ = (⟨0,-12,4,0⟩,⟨-4,0,0,-4⟩) := @tick 11 ⟨2,-2,-2⟩ (⟨0,-4,-8,0⟩,⟨2,0,0,6⟩) (⟨-2,0,0,6⟩,⟨0,0,4,0⟩) cell558 cell683

private theorem cell685 : basis 8 ⟨4,1,-3⟩ = zeroJ := off 8 ⟨4,1,-3⟩ (by decide +kernel)

private theorem cell686 : basis 9 ⟨3,1,-3⟩ = (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 8 ⟨3,1,-3⟩ (⟨0,0,0,3⟩,⟨0,0,-1,0⟩) zeroJ cell561 cell685

private theorem cell687 : basis 10 ⟨3,0,-3⟩ = (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) := @tick 9 ⟨3,0,-3⟩ (⟨0,3,0,0⟩,⟨1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) cell678 cell686

private theorem cell688 : basis 11 ⟨3,0,-2⟩ = (⟨0,0,0,0⟩,⟨2,0,0,2⟩) := @tick 10 ⟨3,0,-2⟩ (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) (⟨-3,0,0,3⟩,⟨0,1,-1,0⟩) cell687 cell353

private theorem cell689 : basis 12 ⟨2,0,-2⟩ = (⟨12,0,0,0⟩,⟨0,0,4,0⟩) := @tick 11 ⟨2,0,-2⟩ (⟨2,0,0,-10⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,2⟩) cell564 cell688

private theorem cell690 : basis 13 ⟨2,-1,-2⟩ = (⟨0,-8,12,0⟩,⟨0,0,0,-4⟩) := @tick 12 ⟨2,-1,-2⟩ (⟨0,-12,4,0⟩,⟨-4,0,0,-4⟩) (⟨12,0,0,0⟩,⟨0,0,4,0⟩) cell684 cell689

private theorem cell691 : basis 8 ⟨4,-3,1⟩ = zeroJ := off 8 ⟨4,-3,1⟩ (by decide +kernel)

private theorem cell692 : basis 9 ⟨3,-3,1⟩ = (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) := @tick 8 ⟨3,-3,1⟩ (⟨-2,0,0,1⟩,⟨0,2,1,0⟩) zeroJ cell569 cell691

private theorem cell693 : basis 10 ⟨3,-2,1⟩ = (⟨-3,0,0,3⟩,⟨0,3,1,0⟩) := @tick 9 ⟨3,-2,1⟩ (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) (⟨0,3,0,0⟩,⟨1,0,0,0⟩) cell692 cell355

private theorem cell694 : basis 11 ⟨3,-2,0⟩ = (⟨0,0,0,0⟩,⟨2,0,0,2⟩) := @tick 10 ⟨3,-2,0⟩ (⟨0,3,-3,0⟩,⟨3,0,0,1⟩) (⟨-3,0,0,3⟩,⟨0,3,1,0⟩) cell682 cell693

private theorem cell695 : basis 12 ⟨2,-2,0⟩ = (⟨12,0,0,0⟩,⟨0,-8,4,0⟩) := @tick 11 ⟨2,-2,0⟩ (⟨6,0,0,-6⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨2,0,0,2⟩) cell572 cell694

private theorem cell696 : basis 13 ⟨2,-1,0⟩ = (⟨12,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 12 ⟨2,-1,0⟩ (⟨12,0,0,0⟩,⟨0,-8,4,0⟩) zeroJ cell695 cell360

private theorem cell697 : basis 14 ⟨2,-1,-1⟩ = (⟨0,4,12,0⟩,⟨4,0,0,-4⟩) := @tick 13 ⟨2,-1,-1⟩ (⟨0,-8,12,0⟩,⟨0,0,0,-4⟩) (⟨12,0,0,0⟩,⟨0,-4,0,0⟩) cell690 cell696

private theorem cell698 : basis 15 ⟨1,-1,-1⟩ = (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) := @tick 14 ⟨1,-1,-1⟩ (⟨-4,0,0,-4⟩,⟨0,-4,-4,0⟩) (⟨0,4,12,0⟩,⟨4,0,0,-4⟩) cell575 cell697

private theorem cell699 : basis 8 ⟨4,3,-3⟩ = zeroJ := off 8 ⟨4,3,-3⟩ (by decide +kernel)

private theorem cell700 : basis 9 ⟨3,3,-3⟩ = (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) := @tick 8 ⟨3,3,-3⟩ (⟨0,0,-1,0⟩,⟨0,0,0,-1⟩) zeroJ cell578 cell699

private theorem cell701 : basis 10 ⟨3,2,-3⟩ = (⟨-3,0,0,-1⟩,⟨0,-1,1,0⟩) := @tick 9 ⟨3,2,-3⟩ (⟨-3,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) cell686 cell700

private theorem cell702 : basis 11 ⟨3,2,-2⟩ = (⟨-2,0,0,6⟩,⟨0,0,-4,0⟩) := @tick 10 ⟨3,2,-2⟩ (⟨-3,0,0,-1⟩,⟨0,-1,1,0⟩) (⟨0,3,-3,0⟩,⟨-1,0,0,-3⟩) cell701 cell363

private theorem cell703 : basis 12 ⟨2,2,-2⟩ = (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) := @tick 11 ⟨2,2,-2⟩ (⟨0,4,8,0⟩,⟨2,0,0,6⟩) (⟨-2,0,0,6⟩,⟨0,0,-4,0⟩) cell581 cell702

private theorem cell704 : basis 13 ⟨2,1,-2⟩ = (⟨12,0,0,8⟩,⟨0,4,0,0⟩) := @tick 12 ⟨2,1,-2⟩ (⟨12,0,0,0⟩,⟨0,0,4,0⟩) (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) cell689 cell703

private theorem cell705 : basis 14 ⟨2,1,-1⟩ = (⟨4,0,0,-12⟩,⟨0,4,4,0⟩) := @tick 13 ⟨2,1,-1⟩ (⟨12,0,0,8⟩,⟨0,4,0,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,4⟩) cell704 cell369

private theorem cell706 : basis 15 ⟨1,1,-1⟩ = (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) := @tick 14 ⟨1,1,-1⟩ (⟨0,-4,4,0⟩,⟨-4,0,0,4⟩) (⟨4,0,0,-12⟩,⟨0,4,4,0⟩) cell584 cell705

private theorem cell707 : basis 16 ⟨1,0,-1⟩ = (⟨8,0,0,8⟩,⟨0,-8,-8,0⟩) := @tick 15 ⟨1,0,-1⟩ (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) cell698 cell706

private theorem cell708 : basis 8 ⟨4,-3,3⟩ = zeroJ := off 8 ⟨4,-3,3⟩ (by decide +kernel)

private theorem cell709 : basis 9 ⟨3,-3,3⟩ = (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) := @tick 8 ⟨3,-3,3⟩ (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) zeroJ cell588 cell708

private theorem cell710 : basis 10 ⟨3,-2,3⟩ = (⟨0,-1,-3,0⟩,⟨-1,0,0,1⟩) := @tick 9 ⟨3,-2,3⟩ (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,1,0,0⟩) cell709 cell371

private theorem cell711 : basis 11 ⟨3,-2,2⟩ = (⟨-6,0,0,2⟩,⟨0,4,0,0⟩) := @tick 10 ⟨3,-2,2⟩ (⟨-3,0,0,3⟩,⟨0,3,1,0⟩) (⟨0,-1,-3,0⟩,⟨-1,0,0,1⟩) cell693 cell710

private theorem cell712 : basis 12 ⟨2,-2,2⟩ = (⟨0,12,-4,0⟩,⟨4,0,0,4⟩) := @tick 11 ⟨2,-2,2⟩ (⟨0,8,4,0⟩,⟨6,0,0,2⟩) (⟨-6,0,0,2⟩,⟨0,4,0,0⟩) cell591 cell711

private theorem cell713 : basis 13 ⟨2,-1,2⟩ = (⟨0,8,12,0⟩,⟨0,0,0,-4⟩) := @tick 12 ⟨2,-1,2⟩ (⟨0,12,-4,0⟩,⟨4,0,0,4⟩) (⟨12,0,0,0⟩,⟨0,0,4,0⟩) cell712 cell376

private theorem cell714 : basis 14 ⟨2,-1,1⟩ = (⟨12,0,0,-4⟩,⟨0,-4,-4,0⟩) := @tick 13 ⟨2,-1,1⟩ (⟨12,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,8,12,0⟩,⟨0,0,0,-4⟩) cell696 cell713

private theorem cell715 : basis 15 ⟨1,-1,1⟩ = (⟨0,0,8,0⟩,⟨8,0,0,0⟩) := @tick 14 ⟨1,-1,1⟩ (⟨0,4,-4,0⟩,⟨4,0,0,-4⟩) (⟨12,0,0,-4⟩,⟨0,-4,-4,0⟩) cell594 cell714

private theorem cell716 : basis 16 ⟨1,0,1⟩ = (⟨0,8,8,0⟩,⟨8,0,0,8⟩) := @tick 15 ⟨1,0,1⟩ (⟨0,0,8,0⟩,⟨8,0,0,0⟩) (⟨0,0,0,8⟩,⟨0,8,0,0⟩) cell715 cell384

private theorem cell717 : basis 17 ⟨1,0,0⟩ = (⟨0,0,0,0⟩,⟨0,-16,16,0⟩) := @tick 16 ⟨1,0,0⟩ (⟨8,0,0,8⟩,⟨0,-8,-8,0⟩) (⟨0,8,8,0⟩,⟨8,0,0,8⟩) cell707 cell716

private theorem cell718 : basis 18 ⟨0,0,0⟩ = (⟨0,-32,0,0⟩,⟨0,0,0,-32⟩) := @tick 17 ⟨0,0,0⟩ (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-16,16,0⟩) cell597 cell717

private theorem cell719 : basis 9 ⟨3,5,-3⟩ = zeroJ := off 9 ⟨3,5,-3⟩ (by decide +kernel)

private theorem cell720 : basis 10 ⟨3,4,-3⟩ = (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) := @tick 9 ⟨3,4,-3⟩ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) zeroJ cell700 cell719

private theorem cell721 : basis 11 ⟨3,4,-2⟩ = (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) := @tick 10 ⟨3,4,-2⟩ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell720 cell386

private theorem cell722 : basis 12 ⟨2,4,-2⟩ = (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) := @tick 11 ⟨2,4,-2⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) cell626 cell721

private theorem cell723 : basis 13 ⟨2,3,-2⟩ = (⟨0,16,-4,0⟩,⟨-8,0,0,-4⟩) := @tick 12 ⟨2,3,-2⟩ (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) cell703 cell722

private theorem cell724 : basis 14 ⟨2,3,-1⟩ = (⟨0,12,12,0⟩,⟨-4,0,0,12⟩) := @tick 13 ⟨2,3,-1⟩ (⟨0,16,-4,0⟩,⟨-8,0,0,-4⟩) (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell723 cell391

private theorem cell725 : basis 15 ⟨1,3,-1⟩ = (⟨12,0,0,0⟩,⟨0,12,8,0⟩) := @tick 14 ⟨1,3,-1⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,12,12,0⟩,⟨-4,0,0,12⟩) cell629 cell724

private theorem cell726 : basis 16 ⟨1,2,-1⟩ = (⟨0,-8,12,0⟩,⟨-8,0,0,4⟩) := @tick 15 ⟨1,2,-1⟩ (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) (⟨12,0,0,0⟩,⟨0,12,8,0⟩) cell706 cell725

private theorem cell727 : basis 17 ⟨1,2,0⟩ = (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) := @tick 16 ⟨1,2,0⟩ (⟨0,-8,12,0⟩,⟨-8,0,0,4⟩) (⟨-8,0,0,12⟩,⟨0,8,-4,0⟩) cell726 cell399

private theorem cell728 : basis 18 ⟨0,2,0⟩ = zeroJ := @tick 17 ⟨0,2,0⟩ (⟨12,0,0,12⟩,⟨0,4,-4,0⟩) (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) cell632 cell727

private theorem cell729 : basis 19 ⟨0,1,0⟩ = (⟨0,-32,0,0⟩,⟨32,0,0,0⟩) := @tick 18 ⟨0,1,0⟩ (⟨0,-32,0,0⟩,⟨0,0,0,-32⟩) zeroJ cell718 cell728

private theorem cell730 : basis 10 ⟨3,-2,5⟩ = zeroJ := off 10 ⟨3,-2,5⟩ (by decide +kernel)

private theorem cell731 : basis 11 ⟨3,-2,4⟩ = (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) := @tick 10 ⟨3,-2,4⟩ (⟨0,-1,-3,0⟩,⟨-1,0,0,1⟩) zeroJ cell710 cell730

private theorem cell732 : basis 12 ⟨2,-2,4⟩ = (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) := @tick 11 ⟨2,-2,4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) cell657 cell731

private theorem cell733 : basis 13 ⟨2,-1,4⟩ = (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) := @tick 12 ⟨2,-1,4⟩ (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) cell732 cell402

private theorem cell734 : basis 14 ⟨2,-1,3⟩ = (⟨0,20,4,0⟩,⟨4,0,0,4⟩) := @tick 13 ⟨2,-1,3⟩ (⟨0,8,12,0⟩,⟨0,0,0,-4⟩) (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) cell713 cell733

private theorem cell735 : basis 15 ⟨1,-1,3⟩ = (⟨12,0,0,16⟩,⟨0,12,8,0⟩) := @tick 14 ⟨1,-1,3⟩ (⟨12,0,0,0⟩,⟨0,12,0,0⟩) (⟨0,20,4,0⟩,⟨4,0,0,4⟩) cell660 cell734

private theorem cell736 : basis 16 ⟨1,0,3⟩ = (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) := @tick 15 ⟨1,0,3⟩ (⟨12,0,0,16⟩,⟨0,12,8,0⟩) (⟨0,12,16,0⟩,⟨12,0,0,8⟩) cell735 cell408

private theorem cell737 : basis 17 ⟨1,0,2⟩ = (⟨0,16,-8,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨1,0,2⟩ (⟨0,8,8,0⟩,⟨8,0,0,8⟩) (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) cell716 cell736

private theorem cell738 : basis 18 ⟨0,0,2⟩ = (⟨0,0,0,24⟩,⟨0,24,0,0⟩) := @tick 17 ⟨0,0,2⟩ (⟨0,0,0,0⟩,⟨0,16,8,0⟩) (⟨0,16,-8,0⟩,⟨0,0,0,0⟩) cell663 cell737

private theorem cell739 : basis 19 ⟨0,1,2⟩ = (⟨-24,0,0,4⟩,⟨0,24,4,0⟩) := @tick 18 ⟨0,1,2⟩ (⟨0,0,0,24⟩,⟨0,24,0,0⟩) (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) cell738 cell417

private theorem cell740 : basis 20 ⟨0,1,1⟩ = (⟨0,-32,-20,0⟩,⟨32,0,0,20⟩) := @tick 19 ⟨0,1,1⟩ (⟨0,-32,0,0⟩,⟨32,0,0,0⟩) (⟨-24,0,0,4⟩,⟨0,24,4,0⟩) cell729 cell739

private theorem cell741 : basis 21 ⟨-1,1,1⟩ = (⟨39,0,0,-12⟩,⟨0,1,52,0⟩) := @tick 20 ⟨-1,1,1⟩ (⟨20,0,0,-19⟩,⟨0,28,-27,0⟩) (⟨0,-32,-20,0⟩,⟨32,0,0,20⟩) cell674 cell740

private theorem cell742 : basis 12 ⟨-4,6,-2⟩ = zeroJ := off 12 ⟨-4,6,-2⟩ (by decide +kernel)

private theorem cell743 : basis 13 ⟨-4,5,-2⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 12 ⟨-4,5,-2⟩ (⟨0,0,4,0⟩,⟨0,0,0,4⟩) zeroJ cell603 cell742

private theorem cell744 : basis 12 ⟨-4,6,0⟩ = zeroJ := off 12 ⟨-4,6,0⟩ (by decide +kernel)

private theorem cell745 : basis 13 ⟨-4,5,0⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 12 ⟨-4,5,0⟩ (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) zeroJ cell606 cell744

private theorem cell746 : basis 14 ⟨-4,5,-1⟩ = (⟨0,4,-6,0⟩,⟨-4,0,0,-6⟩) := @tick 13 ⟨-4,5,-1⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell743 cell745

private theorem cell747 : basis 12 ⟨-2,6,-2⟩ = zeroJ := off 12 ⟨-2,6,-2⟩ (by decide +kernel)

private theorem cell748 : basis 13 ⟨-2,5,-2⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨-2,5,-2⟩ (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) zeroJ cell612 cell747

private theorem cell749 : basis 12 ⟨-2,6,0⟩ = zeroJ := off 12 ⟨-2,6,0⟩ (by decide +kernel)

private theorem cell750 : basis 13 ⟨-2,5,0⟩ = zeroJ := @tick 12 ⟨-2,5,0⟩ zeroJ zeroJ cell287 cell749

private theorem cell751 : basis 14 ⟨-2,5,-1⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 13 ⟨-2,5,-1⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) zeroJ cell748 cell750

private theorem cell752 : basis 15 ⟨-3,5,-1⟩ = (⟨0,-2,-8,0⟩,⟨2,0,0,-8⟩) := @tick 14 ⟨-3,5,-1⟩ (⟨0,4,-6,0⟩,⟨-4,0,0,-6⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell746 cell751

private theorem cell753 : basis 16 ⟨-3,4,-1⟩ = (⟨22,0,0,6⟩,⟨0,26,-6,0⟩) := @tick 15 ⟨-3,4,-1⟩ (⟨6,0,0,-16⟩,⟨0,2,24,0⟩) (⟨0,-2,-8,0⟩,⟨2,0,0,-8⟩) cell615 cell752

private theorem cell754 : basis 12 ⟨-4,6,2⟩ = zeroJ := off 12 ⟨-4,6,2⟩ (by decide +kernel)

private theorem cell755 : basis 13 ⟨-4,5,2⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 12 ⟨-4,5,2⟩ (⟨0,0,-4,0⟩,⟨0,0,0,-4⟩) zeroJ cell618 cell754

private theorem cell756 : basis 14 ⟨-4,5,1⟩ = (⟨-6,0,0,-4⟩,⟨0,-6,4,0⟩) := @tick 13 ⟨-4,5,1⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell745 cell755

private theorem cell757 : basis 12 ⟨-2,6,2⟩ = zeroJ := off 12 ⟨-2,6,2⟩ (by decide +kernel)

private theorem cell758 : basis 13 ⟨-2,5,2⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨-2,5,2⟩ (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) zeroJ cell295 cell757

private theorem cell759 : basis 14 ⟨-2,5,1⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) := @tick 13 ⟨-2,5,1⟩ zeroJ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell750 cell758

private theorem cell760 : basis 15 ⟨-3,5,1⟩ = (⟨-2,0,0,8⟩,⟨0,-2,-8,0⟩) := @tick 14 ⟨-3,5,1⟩ (⟨-6,0,0,-4⟩,⟨0,-6,4,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) cell756 cell759

private theorem cell761 : basis 16 ⟨-3,4,1⟩ = (⟨0,22,6,0⟩,⟨-26,0,0,6⟩) := @tick 15 ⟨-3,4,1⟩ (⟨0,6,16,0⟩,⟨-2,0,0,24⟩) (⟨-2,0,0,8⟩,⟨0,-2,-8,0⟩) cell621 cell760

private theorem cell762 : basis 17 ⟨-3,4,0⟩ = (⟨16,0,0,16⟩,⟨0,20,-20,0⟩) := @tick 16 ⟨-3,4,0⟩ (⟨22,0,0,6⟩,⟨0,26,-6,0⟩) (⟨0,22,6,0⟩,⟨-26,0,0,6⟩) cell753 cell761

private theorem cell763 : basis 12 ⟨0,6,-2⟩ = zeroJ := off 12 ⟨0,6,-2⟩ (by decide +kernel)

private theorem cell764 : basis 13 ⟨0,5,-2⟩ = zeroJ := @tick 12 ⟨0,5,-2⟩ zeroJ zeroJ cell627 cell763

private theorem cell765 : basis 12 ⟨0,6,0⟩ = zeroJ := off 12 ⟨0,6,0⟩ (by decide +kernel)

private theorem cell766 : basis 13 ⟨0,5,0⟩ = (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) := @tick 12 ⟨0,5,0⟩ (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) zeroJ cell303 cell765

private theorem cell767 : basis 14 ⟨0,5,-1⟩ = (⟨0,0,-12,0⟩,⟨0,0,0,-12⟩) := @tick 13 ⟨0,5,-1⟩ zeroJ (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) cell764 cell766

private theorem cell768 : basis 15 ⟨-1,5,-1⟩ = (⟨-8,0,0,12⟩,⟨0,-8,-12,0⟩) := @tick 14 ⟨-1,5,-1⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,0,-12,0⟩,⟨0,0,0,-12⟩) cell751 cell767

private theorem cell769 : basis 16 ⟨-1,4,-1⟩ = (⟨0,20,4,0⟩,⟨-12,0,0,4⟩) := @tick 15 ⟨-1,4,-1⟩ (⟨0,8,12,0⟩,⟨0,0,0,12⟩) (⟨-8,0,0,12⟩,⟨0,-8,-12,0⟩) cell630 cell768

private theorem cell770 : basis 12 ⟨0,6,2⟩ = zeroJ := off 12 ⟨0,6,2⟩ (by decide +kernel)

private theorem cell771 : basis 13 ⟨0,5,2⟩ = zeroJ := @tick 12 ⟨0,5,2⟩ zeroJ zeroJ cell308 cell770

private theorem cell772 : basis 14 ⟨0,5,1⟩ = (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) := @tick 13 ⟨0,5,1⟩ (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) zeroJ cell766 cell771

private theorem cell773 : basis 15 ⟨-1,5,1⟩ = (⟨0,-8,-12,0⟩,⟨8,0,0,-12⟩) := @tick 14 ⟨-1,5,1⟩ (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) cell759 cell772

private theorem cell774 : basis 16 ⟨-1,4,1⟩ = (⟨20,0,0,4⟩,⟨0,12,-4,0⟩) := @tick 15 ⟨-1,4,1⟩ (⟨8,0,0,-12⟩,⟨0,0,12,0⟩) (⟨0,-8,-12,0⟩,⟨8,0,0,-12⟩) cell311 cell773

private theorem cell775 : basis 17 ⟨-1,4,0⟩ = (⟨0,24,24,0⟩,⟨-16,0,0,16⟩) := @tick 16 ⟨-1,4,0⟩ (⟨0,20,4,0⟩,⟨-12,0,0,4⟩) (⟨20,0,0,4⟩,⟨0,12,-4,0⟩) cell769 cell774

private theorem cell776 : basis 18 ⟨-2,4,0⟩ = zeroJ := @tick 17 ⟨-2,4,0⟩ (⟨16,0,0,16⟩,⟨0,20,-20,0⟩) (⟨0,24,24,0⟩,⟨-16,0,0,16⟩) cell762 cell775

private theorem cell777 : basis 19 ⟨-2,3,0⟩ = (⟨0,28,0,0⟩,⟨12,0,0,0⟩) := @tick 18 ⟨-2,3,0⟩ (⟨0,4,24,0⟩,⟨20,0,0,8⟩) zeroJ cell633 cell776

private theorem cell778 : basis 12 ⟨-4,6,4⟩ = zeroJ := off 12 ⟨-4,6,4⟩ (by decide +kernel)

private theorem cell779 : basis 13 ⟨-4,5,4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 12 ⟨-4,5,4⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell666 cell778

private theorem cell780 : basis 14 ⟨-4,5,3⟩ = (⟨0,-4,1,0⟩,⟨4,0,0,1⟩) := @tick 13 ⟨-4,5,3⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell755 cell779

private theorem cell781 : basis 12 ⟨-2,6,4⟩ = zeroJ := off 12 ⟨-2,6,4⟩ (by decide +kernel)

private theorem cell782 : basis 13 ⟨-2,5,4⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 12 ⟨-2,5,4⟩ (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) zeroJ cell338 cell781

private theorem cell783 : basis 14 ⟨-2,5,3⟩ = (⟨-8,0,0,-4⟩,⟨0,-8,4,0⟩) := @tick 13 ⟨-2,5,3⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell758 cell782

private theorem cell784 : basis 15 ⟨-3,5,3⟩ = (⟨0,-3,-12,0⟩,⟨3,0,0,-12⟩) := @tick 14 ⟨-3,5,3⟩ (⟨0,-4,1,0⟩,⟨4,0,0,1⟩) (⟨-8,0,0,-4⟩,⟨0,-8,4,0⟩) cell780 cell783

private theorem cell785 : basis 16 ⟨-3,4,3⟩ = (⟨-19,0,0,9⟩,⟨0,-37,-9,0⟩) := @tick 15 ⟨-3,4,3⟩ (⟨-7,0,0,12⟩,⟨0,-9,-28,0⟩) (⟨0,-3,-12,0⟩,⟨3,0,0,-12⟩) cell669 cell784

private theorem cell786 : basis 17 ⟨-3,4,2⟩ = (⟨0,28,-10,0⟩,⟨-32,0,0,-28⟩) := @tick 16 ⟨-3,4,2⟩ (⟨0,22,6,0⟩,⟨-26,0,0,6⟩) (⟨-19,0,0,9⟩,⟨0,-37,-9,0⟩) cell761 cell785

private theorem cell787 : basis 12 ⟨0,6,4⟩ = zeroJ := off 12 ⟨0,6,4⟩ (by decide +kernel)

private theorem cell788 : basis 13 ⟨0,5,4⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 12 ⟨0,5,4⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) zeroJ cell343 cell787

private theorem cell789 : basis 14 ⟨0,5,3⟩ = (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) := @tick 13 ⟨0,5,3⟩ zeroJ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell771 cell788

private theorem cell790 : basis 15 ⟨-1,5,3⟩ = (⟨-4,0,0,6⟩,⟨0,-4,-6,0⟩) := @tick 14 ⟨-1,5,3⟩ (⟨-8,0,0,-4⟩,⟨0,-8,4,0⟩) (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) cell783 cell789

private theorem cell791 : basis 16 ⟨-1,4,3⟩ = (⟨0,18,2,0⟩,⟨-30,0,0,2⟩) := @tick 15 ⟨-1,4,3⟩ (⟨0,12,6,0⟩,⟨-12,0,0,18⟩) (⟨-4,0,0,6⟩,⟨0,-4,-6,0⟩) cell346 cell790

private theorem cell792 : basis 17 ⟨-1,4,2⟩ = (⟨16,0,0,16⟩,⟨0,8,-28,0⟩) := @tick 16 ⟨-1,4,2⟩ (⟨20,0,0,4⟩,⟨0,12,-4,0⟩) (⟨0,18,2,0⟩,⟨-30,0,0,2⟩) cell774 cell791

private theorem cell793 : basis 18 ⟨-2,4,2⟩ = (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) := @tick 17 ⟨-2,4,2⟩ (⟨0,28,-10,0⟩,⟨-32,0,0,-28⟩) (⟨16,0,0,16⟩,⟨0,8,-28,0⟩) cell786 cell792

private theorem cell794 : basis 19 ⟨-2,3,2⟩ = (⟨19,0,0,-14⟩,⟨0,65,32,0⟩) := @tick 18 ⟨-2,3,2⟩ (⟨21,0,0,2⟩,⟨0,23,42,0⟩) (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) cell672 cell793

private theorem cell795 : basis 20 ⟨-2,3,1⟩ = (⟨0,28,5,0⟩,⟨12,0,0,33⟩) := @tick 19 ⟨-2,3,1⟩ (⟨0,28,0,0⟩,⟨12,0,0,0⟩) (⟨19,0,0,-14⟩,⟨0,65,32,0⟩) cell777 cell794

private theorem cell796 : basis 12 ⟨2,6,-2⟩ = zeroJ := off 12 ⟨2,6,-2⟩ (by decide +kernel)

private theorem cell797 : basis 13 ⟨2,5,-2⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨2,5,-2⟩ (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) zeroJ cell722 cell796

private theorem cell798 : basis 12 ⟨2,6,0⟩ = zeroJ := off 12 ⟨2,6,0⟩ (by decide +kernel)

private theorem cell799 : basis 13 ⟨2,5,0⟩ = zeroJ := @tick 12 ⟨2,5,0⟩ zeroJ zeroJ cell390 cell798

private theorem cell800 : basis 14 ⟨2,5,-1⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 13 ⟨2,5,-1⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) zeroJ cell797 cell799

private theorem cell801 : basis 15 ⟨1,5,-1⟩ = (⟨0,-12,-8,0⟩,⟨12,0,0,-8⟩) := @tick 14 ⟨1,5,-1⟩ (⟨0,0,-12,0⟩,⟨0,0,0,-12⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell767 cell800

private theorem cell802 : basis 16 ⟨1,4,-1⟩ = (⟨12,0,0,-4⟩,⟨0,20,4,0⟩) := @tick 15 ⟨1,4,-1⟩ (⟨12,0,0,0⟩,⟨0,12,8,0⟩) (⟨0,-12,-8,0⟩,⟨12,0,0,-8⟩) cell725 cell801

private theorem cell803 : basis 12 ⟨2,6,2⟩ = zeroJ := off 12 ⟨2,6,2⟩ (by decide +kernel)

private theorem cell804 : basis 13 ⟨2,5,2⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 12 ⟨2,5,2⟩ (⟨-6,0,0,2⟩,⟨0,-6,-2,0⟩) zeroJ cell395 cell803

private theorem cell805 : basis 14 ⟨2,5,1⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) := @tick 13 ⟨2,5,1⟩ zeroJ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell799 cell804

private theorem cell806 : basis 15 ⟨1,5,1⟩ = (⟨-12,0,0,8⟩,⟨0,-12,-8,0⟩) := @tick 14 ⟨1,5,1⟩ (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) cell772 cell805

private theorem cell807 : basis 16 ⟨1,4,1⟩ = (⟨0,12,-4,0⟩,⟨-20,0,0,-4⟩) := @tick 15 ⟨1,4,1⟩ (⟨0,12,0,0⟩,⟨-12,0,0,8⟩) (⟨-12,0,0,8⟩,⟨0,-12,-8,0⟩) cell398 cell806

private theorem cell808 : basis 17 ⟨1,4,0⟩ = (⟨16,0,0,16⟩,⟨0,24,-24,0⟩) := @tick 16 ⟨1,4,0⟩ (⟨12,0,0,-4⟩,⟨0,20,4,0⟩) (⟨0,12,-4,0⟩,⟨-20,0,0,-4⟩) cell802 cell807

private theorem cell809 : basis 18 ⟨0,4,0⟩ = (⟨0,48,32,0⟩,⟨-32,0,0,48⟩) := @tick 17 ⟨0,4,0⟩ (⟨0,24,24,0⟩,⟨-16,0,0,16⟩) (⟨16,0,0,16⟩,⟨0,24,-24,0⟩) cell775 cell808

private theorem cell810 : basis 19 ⟨0,3,0⟩ = (⟨0,0,0,16⟩,⟨0,0,16,0⟩) := @tick 18 ⟨0,3,0⟩ zeroJ (⟨0,48,32,0⟩,⟨-32,0,0,48⟩) cell728 cell809

private theorem cell811 : basis 12 ⟨2,6,4⟩ = zeroJ := off 12 ⟨2,6,4⟩ (by decide +kernel)

private theorem cell812 : basis 13 ⟨2,5,4⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 12 ⟨2,5,4⟩ (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) zeroJ cell411 cell811

private theorem cell813 : basis 14 ⟨2,5,3⟩ = (⟨-8,0,0,4⟩,⟨0,-8,-4,0⟩) := @tick 13 ⟨2,5,3⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) cell804 cell812

private theorem cell814 : basis 15 ⟨1,5,3⟩ = (⟨0,-6,-4,0⟩,⟨6,0,0,-4⟩) := @tick 14 ⟨1,5,3⟩ (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) (⟨-8,0,0,4⟩,⟨0,-8,-4,0⟩) cell789 cell813

private theorem cell815 : basis 16 ⟨1,4,3⟩ = (⟨30,0,0,-2⟩,⟨0,18,2,0⟩) := @tick 15 ⟨1,4,3⟩ (⟨18,0,0,-12⟩,⟨0,6,12,0⟩) (⟨0,-6,-4,0⟩,⟨6,0,0,-4⟩) cell414 cell814

private theorem cell816 : basis 17 ⟨1,4,2⟩ = (⟨0,8,28,0⟩,⟨-16,0,0,16⟩) := @tick 16 ⟨1,4,2⟩ (⟨0,12,-4,0⟩,⟨-20,0,0,-4⟩) (⟨30,0,0,-2⟩,⟨0,18,2,0⟩) cell807 cell815

private theorem cell817 : basis 18 ⟨0,4,2⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨0,4,2⟩ (⟨16,0,0,16⟩,⟨0,8,-28,0⟩) (⟨0,8,28,0⟩,⟨-16,0,0,16⟩) cell792 cell816

private theorem cell818 : basis 19 ⟨0,3,2⟩ = (⟨0,8,-20,0⟩,⟨-8,0,0,-20⟩) := @tick 18 ⟨0,3,2⟩ (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell417 cell817

private theorem cell819 : basis 20 ⟨0,3,1⟩ = (⟨-16,0,0,28⟩,⟨0,16,-28,0⟩) := @tick 19 ⟨0,3,1⟩ (⟨0,0,0,16⟩,⟨0,0,16,0⟩) (⟨0,8,-20,0⟩,⟨-8,0,0,-20⟩) cell810 cell818

private theorem cell820 : basis 21 ⟨-1,3,1⟩ = (⟨0,33,12,0⟩,⟨-21,0,0,44⟩) := @tick 20 ⟨-1,3,1⟩ (⟨0,28,5,0⟩,⟨12,0,0,33⟩) (⟨-16,0,0,28⟩,⟨0,16,-28,0⟩) cell795 cell819

private theorem cell821 : basis 22 ⟨-1,2,1⟩ = (⟨51,0,0,21⟩,⟨0,53,23,0⟩) := @tick 21 ⟨-1,2,1⟩ (⟨39,0,0,-12⟩,⟨0,1,52,0⟩) (⟨0,33,12,0⟩,⟨-21,0,0,44⟩) cell741 cell820

private theorem cell822 : basis 13 ⟨-4,-1,6⟩ = zeroJ := off 13 ⟨-4,-1,6⟩ (by decide +kernel)

private theorem cell823 : basis 14 ⟨-4,-1,5⟩ = (⟨0,-2,0,0⟩,⟨-10,0,0,0⟩) := @tick 13 ⟨-4,-1,5⟩ (⟨0,-2,0,0⟩,⟨-4,0,0,6⟩) zeroJ cell641 cell822

private theorem cell824 : basis 13 ⟨-2,-1,6⟩ = zeroJ := off 13 ⟨-2,-1,6⟩ (by decide +kernel)

private theorem cell825 : basis 14 ⟨-2,-1,5⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 13 ⟨-2,-1,5⟩ (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) zeroJ cell646 cell824

private theorem cell826 : basis 15 ⟨-3,-1,5⟩ = (⟨0,-2,-8,0⟩,⟨-10,0,0,-8⟩) := @tick 14 ⟨-3,-1,5⟩ (⟨0,-2,0,0⟩,⟨-10,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell823 cell825

private theorem cell827 : basis 13 ⟨-4,1,6⟩ = zeroJ := off 13 ⟨-4,1,6⟩ (by decide +kernel)

private theorem cell828 : basis 14 ⟨-4,1,5⟩ = (⟨-2,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 13 ⟨-4,1,5⟩ (⟨0,0,0,2⟩,⟨0,-6,-4,0⟩) zeroJ cell651 cell827

private theorem cell829 : basis 13 ⟨-2,1,6⟩ = zeroJ := off 13 ⟨-2,1,6⟩ (by decide +kernel)

private theorem cell830 : basis 14 ⟨-2,1,5⟩ = (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) := @tick 13 ⟨-2,1,5⟩ (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) zeroJ cell323 cell829

private theorem cell831 : basis 15 ⟨-3,1,5⟩ = (⟨-2,0,0,-8⟩,⟨0,-10,-8,0⟩) := @tick 14 ⟨-3,1,5⟩ (⟨-2,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) cell828 cell830

private theorem cell832 : basis 16 ⟨-3,0,5⟩ = (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) := @tick 15 ⟨-3,0,5⟩ (⟨0,-2,-8,0⟩,⟨-10,0,0,-8⟩) (⟨-2,0,0,-8⟩,⟨0,-10,-8,0⟩) cell826 cell831

private theorem cell833 : basis 17 ⟨-3,0,4⟩ = (⟨0,0,0,0⟩,⟨0,36,-4,0⟩) := @tick 16 ⟨-3,0,4⟩ (⟨6,0,0,6⟩,⟨0,18,18,0⟩) (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) cell654 cell832

private theorem cell834 : basis 13 ⟨0,-1,6⟩ = zeroJ := off 13 ⟨0,-1,6⟩ (by decide +kernel)

private theorem cell835 : basis 14 ⟨0,-1,5⟩ = (⟨0,-12,0,0⟩,⟨-12,0,0,0⟩) := @tick 13 ⟨0,-1,5⟩ (⟨0,-6,-6,0⟩,⟨-6,0,0,6⟩) zeroJ cell659 cell834

private theorem cell836 : basis 15 ⟨-1,-1,5⟩ = (⟨-8,0,0,-12⟩,⟨0,-8,-12,0⟩) := @tick 14 ⟨-1,-1,5⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,-12,0,0⟩,⟨-12,0,0,0⟩) cell825 cell835

private theorem cell837 : basis 13 ⟨0,1,6⟩ = zeroJ := off 13 ⟨0,1,6⟩ (by decide +kernel)

private theorem cell838 : basis 14 ⟨0,1,5⟩ = (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) := @tick 13 ⟨0,1,5⟩ (⟨-6,0,0,6⟩,⟨0,-6,-6,0⟩) zeroJ cell331 cell837

private theorem cell839 : basis 15 ⟨-1,1,5⟩ = (⟨0,-8,-12,0⟩,⟨-8,0,0,-12⟩) := @tick 14 ⟨-1,1,5⟩ (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) cell830 cell838

private theorem cell840 : basis 16 ⟨-1,0,5⟩ = (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) := @tick 15 ⟨-1,0,5⟩ (⟨-8,0,0,-12⟩,⟨0,-8,-12,0⟩) (⟨0,-8,-12,0⟩,⟨-8,0,0,-12⟩) cell836 cell839

private theorem cell841 : basis 17 ⟨-1,0,4⟩ = (⟨0,40,8,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-1,0,4⟩ (⟨0,20,20,0⟩,⟨4,0,0,4⟩) (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) cell662 cell840

private theorem cell842 : basis 18 ⟨-2,0,4⟩ = (⟨0,0,0,32⟩,⟨0,32,0,0⟩) := @tick 17 ⟨-2,0,4⟩ (⟨0,0,0,0⟩,⟨0,36,-4,0⟩) (⟨0,40,8,0⟩,⟨0,0,0,0⟩) cell833 cell841

private theorem cell843 : basis 13 ⟨-4,3,6⟩ = zeroJ := off 13 ⟨-4,3,6⟩ (by decide +kernel)

private theorem cell844 : basis 14 ⟨-4,3,5⟩ = (⟨0,-3,0,0⟩,⟨5,0,0,0⟩) := @tick 13 ⟨-4,3,5⟩ (⟨0,-2,-1,0⟩,⟨4,0,0,-1⟩) zeroJ cell667 cell843

private theorem cell845 : basis 13 ⟨-2,3,6⟩ = zeroJ := off 13 ⟨-2,3,6⟩ (by decide +kernel)

private theorem cell846 : basis 14 ⟨-2,3,5⟩ = (⟨-4,0,0,0⟩,⟨0,-12,0,0⟩) := @tick 13 ⟨-2,3,5⟩ (⟨-2,0,0,2⟩,⟨0,-10,-2,0⟩) zeroJ cell339 cell845

private theorem cell847 : basis 15 ⟨-3,3,5⟩ = (⟨0,-3,-4,0⟩,⟨5,0,0,-12⟩) := @tick 14 ⟨-3,3,5⟩ (⟨0,-3,0,0⟩,⟨5,0,0,0⟩) (⟨-4,0,0,0⟩,⟨0,-12,0,0⟩) cell844 cell846

private theorem cell848 : basis 16 ⟨-3,2,5⟩ = (⟨6,0,0,1⟩,⟨0,-18,-7,0⟩) := @tick 15 ⟨-3,2,5⟩ (⟨-2,0,0,-8⟩,⟨0,-10,-8,0⟩) (⟨0,-3,-4,0⟩,⟨5,0,0,-12⟩) cell831 cell847

private theorem cell849 : basis 17 ⟨-3,2,4⟩ = (⟨0,11,7,0⟩,⟨-49,0,0,-11⟩) := @tick 16 ⟨-3,2,4⟩ (⟨0,6,5,0⟩,⟨-30,0,0,19⟩) (⟨6,0,0,1⟩,⟨0,-18,-7,0⟩) cell670 cell848

private theorem cell850 : basis 13 ⟨0,3,6⟩ = zeroJ := off 13 ⟨0,3,6⟩ (by decide +kernel)

private theorem cell851 : basis 14 ⟨0,3,5⟩ = (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) := @tick 13 ⟨0,3,5⟩ (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) zeroJ cell344 cell850

private theorem cell852 : basis 15 ⟨-1,3,5⟩ = (⟨-4,0,0,-6⟩,⟨0,-12,-6,0⟩) := @tick 14 ⟨-1,3,5⟩ (⟨-4,0,0,0⟩,⟨0,-12,0,0⟩) (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) cell846 cell851

private theorem cell853 : basis 16 ⟨-1,2,5⟩ = (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) := @tick 15 ⟨-1,2,5⟩ (⟨0,-8,-12,0⟩,⟨-8,0,0,-12⟩) (⟨-4,0,0,-6⟩,⟨0,-12,-6,0⟩) cell839 cell852

private theorem cell854 : basis 17 ⟨-1,2,4⟩ = (⟨-10,0,0,-10⟩,⟨0,34,-2,0⟩) := @tick 16 ⟨-1,2,4⟩ (⟨-4,0,0,6⟩,⟨0,28,6,0⟩) (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) cell347 cell853

private theorem cell855 : basis 18 ⟨-2,2,4⟩ = (⟨0,18,-20,0⟩,⟨-38,0,0,36⟩) := @tick 17 ⟨-2,2,4⟩ (⟨0,11,7,0⟩,⟨-49,0,0,-11⟩) (⟨-10,0,0,-10⟩,⟨0,34,-2,0⟩) cell849 cell854

private theorem cell856 : basis 19 ⟨-2,1,4⟩ = (⟨-32,0,0,38⟩,⟨0,32,-2,0⟩) := @tick 18 ⟨-2,1,4⟩ (⟨0,0,0,32⟩,⟨0,32,0,0⟩) (⟨0,18,-20,0⟩,⟨-38,0,0,36⟩) cell842 cell855

private theorem cell857 : basis 20 ⟨-2,1,3⟩ = (⟨0,27,6,0⟩,⟨11,0,0,34⟩) := @tick 19 ⟨-2,1,3⟩ (⟨0,4,23,0⟩,⟨-8,0,0,-19⟩) (⟨-32,0,0,38⟩,⟨0,32,-2,0⟩) cell673 cell856

private theorem cell858 : basis 13 ⟨2,-1,6⟩ = zeroJ := off 13 ⟨2,-1,6⟩ (by decide +kernel)

private theorem cell859 : basis 14 ⟨2,-1,5⟩ = (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) := @tick 13 ⟨2,-1,5⟩ (⟨-2,0,0,6⟩,⟨0,-2,-6,0⟩) zeroJ cell733 cell858

private theorem cell860 : basis 15 ⟨1,-1,5⟩ = (⟨0,-12,-8,0⟩,⟨-12,0,0,-8⟩) := @tick 14 ⟨1,-1,5⟩ (⟨0,-12,0,0⟩,⟨-12,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell835 cell859

private theorem cell861 : basis 13 ⟨2,1,6⟩ = zeroJ := off 13 ⟨2,1,6⟩ (by decide +kernel)

private theorem cell862 : basis 14 ⟨2,1,5⟩ = (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) := @tick 13 ⟨2,1,5⟩ (⟨0,-6,-2,0⟩,⟨-6,0,0,2⟩) zeroJ cell406 cell861

private theorem cell863 : basis 15 ⟨1,1,5⟩ = (⟨-12,0,0,-8⟩,⟨0,-12,-8,0⟩) := @tick 14 ⟨1,1,5⟩ (⟨-12,0,0,0⟩,⟨0,-12,0,0⟩) (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) cell838 cell862

private theorem cell864 : basis 16 ⟨1,0,5⟩ = (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) := @tick 15 ⟨1,0,5⟩ (⟨0,-12,-8,0⟩,⟨-12,0,0,-8⟩) (⟨-12,0,0,-8⟩,⟨0,-12,-8,0⟩) cell860 cell863

private theorem cell865 : basis 17 ⟨1,0,4⟩ = (⟨0,0,0,0⟩,⟨0,40,-8,0⟩) := @tick 16 ⟨1,0,4⟩ (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) cell736 cell864

private theorem cell866 : basis 18 ⟨0,0,4⟩ = (⟨0,48,0,0⟩,⟨0,0,0,48⟩) := @tick 17 ⟨0,0,4⟩ (⟨0,40,8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,40,-8,0⟩) cell841 cell865

private theorem cell867 : basis 13 ⟨2,3,6⟩ = zeroJ := off 13 ⟨2,3,6⟩ (by decide +kernel)

private theorem cell868 : basis 14 ⟨2,3,5⟩ = (⟨-12,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 13 ⟨2,3,5⟩ (⟨-10,0,0,2⟩,⟨0,-2,-2,0⟩) zeroJ cell412 cell867

private theorem cell869 : basis 15 ⟨1,3,5⟩ = (⟨0,-6,-12,0⟩,⟨-6,0,0,-4⟩) := @tick 14 ⟨1,3,5⟩ (⟨0,-6,0,0⟩,⟨-6,0,0,0⟩) (⟨-12,0,0,0⟩,⟨0,-4,0,0⟩) cell851 cell868

private theorem cell870 : basis 16 ⟨1,2,5⟩ = (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) := @tick 15 ⟨1,2,5⟩ (⟨-12,0,0,-8⟩,⟨0,-12,-8,0⟩) (⟨0,-6,-12,0⟩,⟨-6,0,0,-4⟩) cell863 cell869

private theorem cell871 : basis 17 ⟨1,2,4⟩ = (⟨0,34,2,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨1,2,4⟩ (⟨0,28,6,0⟩,⟨4,0,0,-6⟩) (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) cell415 cell870

private theorem cell872 : basis 18 ⟨0,2,4⟩ = (⟨0,0,0,32⟩,⟨0,32,0,0⟩) := @tick 17 ⟨0,2,4⟩ (⟨-10,0,0,-10⟩,⟨0,34,-2,0⟩) (⟨0,34,2,0⟩,⟨10,0,0,-10⟩) cell854 cell871

private theorem cell873 : basis 19 ⟨0,1,4⟩ = (⟨0,48,32,0⟩,⟨-48,0,0,32⟩) := @tick 18 ⟨0,1,4⟩ (⟨0,48,0,0⟩,⟨0,0,0,48⟩) (⟨0,0,0,32⟩,⟨0,32,0,0⟩) cell866 cell872

private theorem cell874 : basis 20 ⟨0,1,3⟩ = (⟨-28,0,0,16⟩,⟨0,28,-16,0⟩) := @tick 19 ⟨0,1,3⟩ (⟨-24,0,0,4⟩,⟨0,24,4,0⟩) (⟨0,48,32,0⟩,⟨-48,0,0,32⟩) cell739 cell873

private theorem cell875 : basis 21 ⟨-1,1,3⟩ = (⟨0,33,-12,0⟩,⟨-23,0,0,44⟩) := @tick 20 ⟨-1,1,3⟩ (⟨0,27,6,0⟩,⟨11,0,0,34⟩) (⟨-28,0,0,16⟩,⟨0,28,-16,0⟩) cell857 cell874

private theorem cell876 : basis 13 ⟨-4,5,6⟩ = zeroJ := off 13 ⟨-4,5,6⟩ (by decide +kernel)

private theorem cell877 : basis 14 ⟨-4,5,5⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 13 ⟨-4,5,5⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell779 cell876

private theorem cell878 : basis 13 ⟨-2,5,6⟩ = zeroJ := off 13 ⟨-2,5,6⟩ (by decide +kernel)

private theorem cell879 : basis 14 ⟨-2,5,5⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 13 ⟨-2,5,5⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) zeroJ cell782 cell878

private theorem cell880 : basis 15 ⟨-3,5,5⟩ = (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) := @tick 14 ⟨-3,5,5⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell877 cell879

private theorem cell881 : basis 16 ⟨-3,4,5⟩ = (⟨0,-7,-3,0⟩,⟨17,0,0,-3⟩) := @tick 15 ⟨-3,4,5⟩ (⟨0,-3,-4,0⟩,⟨5,0,0,-12⟩) (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) cell847 cell880

private theorem cell882 : basis 17 ⟨-3,4,4⟩ = (⟨-28,0,0,-4⟩,⟨0,-46,14,0⟩) := @tick 16 ⟨-3,4,4⟩ (⟨-19,0,0,9⟩,⟨0,-37,-9,0⟩) (⟨0,-7,-3,0⟩,⟨17,0,0,-3⟩) cell785 cell881

private theorem cell883 : basis 13 ⟨0,5,6⟩ = zeroJ := off 13 ⟨0,5,6⟩ (by decide +kernel)

private theorem cell884 : basis 14 ⟨0,5,5⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 13 ⟨0,5,5⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) zeroJ cell788 cell883

private theorem cell885 : basis 15 ⟨-1,5,5⟩ = (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) := @tick 14 ⟨-1,5,5⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell879 cell884

private theorem cell886 : basis 16 ⟨-1,4,5⟩ = (⟨2,0,0,2⟩,⟨0,-18,-2,0⟩) := @tick 15 ⟨-1,4,5⟩ (⟨-4,0,0,-6⟩,⟨0,-12,-6,0⟩) (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) cell852 cell885

private theorem cell887 : basis 17 ⟨-1,4,4⟩ = (⟨0,20,4,0⟩,⟨-32,0,0,-16⟩) := @tick 16 ⟨-1,4,4⟩ (⟨0,18,2,0⟩,⟨-30,0,0,2⟩) (⟨2,0,0,2⟩,⟨0,-18,-2,0⟩) cell791 cell886

private theorem cell888 : basis 18 ⟨-2,4,4⟩ = (⟨-24,0,0,16⟩,⟨0,-32,-48,0⟩) := @tick 17 ⟨-2,4,4⟩ (⟨-28,0,0,-4⟩,⟨0,-46,14,0⟩) (⟨0,20,4,0⟩,⟨-32,0,0,-16⟩) cell882 cell887

private theorem cell889 : basis 19 ⟨-2,3,4⟩ = (⟨0,-2,-8,0⟩,⟨-74,0,0,16⟩) := @tick 18 ⟨-2,3,4⟩ (⟨0,18,-20,0⟩,⟨-38,0,0,36⟩) (⟨-24,0,0,16⟩,⟨0,-32,-48,0⟩) cell855 cell888

private theorem cell890 : basis 20 ⟨-2,3,3⟩ = (⟨33,0,0,6⟩,⟨0,97,-58,0⟩) := @tick 19 ⟨-2,3,3⟩ (⟨19,0,0,-14⟩,⟨0,65,32,0⟩) (⟨0,-2,-8,0⟩,⟨-74,0,0,16⟩) cell794 cell889

private theorem cell891 : basis 13 ⟨2,5,6⟩ = zeroJ := off 13 ⟨2,5,6⟩ (by decide +kernel)

private theorem cell892 : basis 14 ⟨2,5,5⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 13 ⟨2,5,5⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) zeroJ cell812 cell891

private theorem cell893 : basis 15 ⟨1,5,5⟩ = (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) := @tick 14 ⟨1,5,5⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) cell884 cell892

private theorem cell894 : basis 16 ⟨1,4,5⟩ = (⟨0,-18,-2,0⟩,⟨-2,0,0,-2⟩) := @tick 15 ⟨1,4,5⟩ (⟨0,-6,-12,0⟩,⟨-6,0,0,-4⟩) (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) cell869 cell893

private theorem cell895 : basis 17 ⟨1,4,4⟩ = (⟨32,0,0,-16⟩,⟨0,20,-4,0⟩) := @tick 16 ⟨1,4,4⟩ (⟨30,0,0,-2⟩,⟨0,18,2,0⟩) (⟨0,-18,-2,0⟩,⟨-2,0,0,-2⟩) cell815 cell894

private theorem cell896 : basis 18 ⟨0,4,4⟩ = (⟨0,24,16,0⟩,⟨-16,0,0,24⟩) := @tick 17 ⟨0,4,4⟩ (⟨0,20,4,0⟩,⟨-32,0,0,-16⟩) (⟨32,0,0,-16⟩,⟨0,20,-4,0⟩) cell887 cell895

private theorem cell897 : basis 19 ⟨0,3,4⟩ = (⟨-32,0,0,8⟩,⟨0,32,8,0⟩) := @tick 18 ⟨0,3,4⟩ (⟨0,0,0,32⟩,⟨0,32,0,0⟩) (⟨0,24,16,0⟩,⟨-16,0,0,24⟩) cell872 cell896

private theorem cell898 : basis 20 ⟨0,3,3⟩ = (⟨0,-12,-24,0⟩,⟨12,0,0,24⟩) := @tick 19 ⟨0,3,3⟩ (⟨0,8,-20,0⟩,⟨-8,0,0,-20⟩) (⟨-32,0,0,8⟩,⟨0,32,8,0⟩) cell818 cell897

private theorem cell899 : basis 21 ⟨-1,3,3⟩ = (⟨27,0,0,12⟩,⟨0,39,36,0⟩) := @tick 20 ⟨-1,3,3⟩ (⟨33,0,0,6⟩,⟨0,97,-58,0⟩) (⟨0,-12,-24,0⟩,⟨12,0,0,24⟩) cell890 cell898

private theorem cell900 : basis 22 ⟨-1,2,3⟩ = (⟨0,21,39,0⟩,⟨-67,0,0,3⟩) := @tick 21 ⟨-1,2,3⟩ (⟨0,33,-12,0⟩,⟨-23,0,0,44⟩) (⟨27,0,0,12⟩,⟨0,39,36,0⟩) cell875 cell899

private theorem cell901 : basis 23 ⟨-1,2,2⟩ = (⟨30,0,0,-18⟩,⟨0,76,-64,0⟩) := @tick 22 ⟨-1,2,2⟩ (⟨51,0,0,21⟩,⟨0,53,23,0⟩) (⟨0,21,39,0⟩,⟨-67,0,0,3⟩) cell821 cell900

private theorem cell902 : basis 11 ⟨5,-2,-2⟩ = zeroJ := off 11 ⟨5,-2,-2⟩ (by decide +kernel)

private theorem cell903 : basis 12 ⟨4,-2,-2⟩ = (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) := @tick 11 ⟨4,-2,-2⟩ (⟨-2,0,0,6⟩,⟨0,0,4,0⟩) zeroJ cell683 cell902

private theorem cell904 : basis 11 ⟨5,0,-2⟩ = zeroJ := off 11 ⟨5,0,-2⟩ (by decide +kernel)

private theorem cell905 : basis 12 ⟨4,0,-2⟩ = zeroJ := @tick 11 ⟨4,0,-2⟩ (⟨0,0,0,0⟩,⟨2,0,0,2⟩) zeroJ cell688 cell904

private theorem cell906 : basis 13 ⟨4,-1,-2⟩ = (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) := @tick 12 ⟨4,-1,-2⟩ (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) zeroJ cell903 cell905

private theorem cell907 : basis 11 ⟨5,-2,0⟩ = zeroJ := off 11 ⟨5,-2,0⟩ (by decide +kernel)

private theorem cell908 : basis 12 ⟨4,-2,0⟩ = zeroJ := @tick 11 ⟨4,-2,0⟩ (⟨0,0,0,0⟩,⟨2,0,0,2⟩) zeroJ cell694 cell907

private theorem cell909 : basis 11 ⟨5,0,0⟩ = zeroJ := off 11 ⟨5,0,0⟩ (by decide +kernel)

private theorem cell910 : basis 12 ⟨4,0,0⟩ = (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) := @tick 11 ⟨4,0,0⟩ (⟨-6,0,0,6⟩,⟨0,0,0,0⟩) zeroJ cell359 cell909

private theorem cell911 : basis 13 ⟨4,-1,0⟩ = (⟨0,0,-12,0⟩,⟨0,0,0,0⟩) := @tick 12 ⟨4,-1,0⟩ zeroJ (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) cell908 cell910

private theorem cell912 : basis 14 ⟨4,-1,-1⟩ = (⟨-8,0,0,12⟩,⟨0,4,0,0⟩) := @tick 13 ⟨4,-1,-1⟩ (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) (⟨0,0,-12,0⟩,⟨0,0,0,0⟩) cell906 cell911

private theorem cell913 : basis 15 ⟨3,-1,-1⟩ = (⟨0,16,4,0⟩,⟨8,0,0,4⟩) := @tick 14 ⟨3,-1,-1⟩ (⟨0,4,12,0⟩,⟨4,0,0,-4⟩) (⟨-8,0,0,12⟩,⟨0,4,0,0⟩) cell697 cell912

private theorem cell914 : basis 11 ⟨5,2,-2⟩ = zeroJ := off 11 ⟨5,2,-2⟩ (by decide +kernel)

private theorem cell915 : basis 12 ⟨4,2,-2⟩ = (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 11 ⟨4,2,-2⟩ (⟨-2,0,0,6⟩,⟨0,0,-4,0⟩) zeroJ cell702 cell914

private theorem cell916 : basis 13 ⟨4,1,-2⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) := @tick 12 ⟨4,1,-2⟩ zeroJ (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) cell905 cell915

private theorem cell917 : basis 11 ⟨5,2,0⟩ = zeroJ := off 11 ⟨5,2,0⟩ (by decide +kernel)

private theorem cell918 : basis 12 ⟨4,2,0⟩ = zeroJ := @tick 11 ⟨4,2,0⟩ (⟨0,0,0,0⟩,⟨2,0,0,2⟩) zeroJ cell367 cell917

private theorem cell919 : basis 13 ⟨4,1,0⟩ = (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) := @tick 12 ⟨4,1,0⟩ (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) zeroJ cell910 cell918

private theorem cell920 : basis 14 ⟨4,1,-1⟩ = (⟨0,-8,-12,0⟩,⟨4,0,0,0⟩) := @tick 13 ⟨4,1,-1⟩ (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) cell916 cell919

private theorem cell921 : basis 15 ⟨3,1,-1⟩ = (⟨16,0,0,4⟩,⟨0,8,4,0⟩) := @tick 14 ⟨3,1,-1⟩ (⟨4,0,0,-12⟩,⟨0,4,4,0⟩) (⟨0,-8,-12,0⟩,⟨4,0,0,0⟩) cell705 cell920

private theorem cell922 : basis 16 ⟨3,0,-1⟩ = (⟨0,20,20,0⟩,⟨4,0,0,4⟩) := @tick 15 ⟨3,0,-1⟩ (⟨0,16,4,0⟩,⟨8,0,0,4⟩) (⟨16,0,0,4⟩,⟨0,8,4,0⟩) cell913 cell921

private theorem cell923 : basis 11 ⟨5,-2,2⟩ = zeroJ := off 11 ⟨5,-2,2⟩ (by decide +kernel)

private theorem cell924 : basis 12 ⟨4,-2,2⟩ = (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) := @tick 11 ⟨4,-2,2⟩ (⟨-6,0,0,2⟩,⟨0,4,0,0⟩) zeroJ cell711 cell923

private theorem cell925 : basis 11 ⟨5,0,2⟩ = zeroJ := off 11 ⟨5,0,2⟩ (by decide +kernel)

private theorem cell926 : basis 12 ⟨4,0,2⟩ = zeroJ := @tick 11 ⟨4,0,2⟩ (⟨0,0,0,0⟩,⟨2,0,0,2⟩) zeroJ cell375 cell925

private theorem cell927 : basis 13 ⟨4,-1,2⟩ = (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) := @tick 12 ⟨4,-1,2⟩ (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) zeroJ cell924 cell926

private theorem cell928 : basis 14 ⟨4,-1,1⟩ = (⟨0,-12,-8,0⟩,⟨0,0,0,4⟩) := @tick 13 ⟨4,-1,1⟩ (⟨0,0,-12,0⟩,⟨0,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) cell911 cell927

private theorem cell929 : basis 15 ⟨3,-1,1⟩ = (⟨16,0,0,-4⟩,⟨0,-8,4,0⟩) := @tick 14 ⟨3,-1,1⟩ (⟨12,0,0,-4⟩,⟨0,-4,-4,0⟩) (⟨0,-12,-8,0⟩,⟨0,0,0,4⟩) cell714 cell928

private theorem cell930 : basis 11 ⟨5,2,2⟩ = zeroJ := off 11 ⟨5,2,2⟩ (by decide +kernel)

private theorem cell931 : basis 12 ⟨4,2,2⟩ = (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 11 ⟨4,2,2⟩ (⟨-6,0,0,2⟩,⟨0,-4,0,0⟩) zeroJ cell380 cell930

private theorem cell932 : basis 13 ⟨4,1,2⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) := @tick 12 ⟨4,1,2⟩ zeroJ (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) cell926 cell931

private theorem cell933 : basis 14 ⟨4,1,1⟩ = (⟨-12,0,0,8⟩,⟨0,0,-4,0⟩) := @tick 13 ⟨4,1,1⟩ (⟨-12,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) cell919 cell932

private theorem cell934 : basis 15 ⟨3,1,1⟩ = (⟨0,16,-4,0⟩,⟨-8,0,0,4⟩) := @tick 14 ⟨3,1,1⟩ (⟨0,12,4,0⟩,⟨-4,0,0,4⟩) (⟨-12,0,0,8⟩,⟨0,0,-4,0⟩) cell383 cell933

private theorem cell935 : basis 16 ⟨3,0,1⟩ = (⟨20,0,0,20⟩,⟨0,-4,-4,0⟩) := @tick 15 ⟨3,0,1⟩ (⟨16,0,0,-4⟩,⟨0,-8,4,0⟩) (⟨0,16,-4,0⟩,⟨-8,0,0,4⟩) cell929 cell934

private theorem cell936 : basis 17 ⟨3,0,0⟩ = (⟨0,40,40,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨3,0,0⟩ (⟨0,20,20,0⟩,⟨4,0,0,4⟩) (⟨20,0,0,20⟩,⟨0,-4,-4,0⟩) cell922 cell935

private theorem cell937 : basis 18 ⟨2,0,0⟩ = zeroJ := @tick 17 ⟨2,0,0⟩ (⟨0,0,0,0⟩,⟨0,-16,16,0⟩) (⟨0,40,40,0⟩,⟨0,0,0,0⟩) cell717 cell936

private theorem cell938 : basis 11 ⟨5,4,-2⟩ = zeroJ := off 11 ⟨5,4,-2⟩ (by decide +kernel)

private theorem cell939 : basis 12 ⟨4,4,-2⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 11 ⟨4,4,-2⟩ (⟨0,-1,-3,0⟩,⟨1,0,0,-3⟩) zeroJ cell721 cell938

private theorem cell940 : basis 13 ⟨4,3,-2⟩ = (⟨-8,0,0,-4⟩,⟨0,-4,4,0⟩) := @tick 12 ⟨4,3,-2⟩ (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell915 cell939

private theorem cell941 : basis 11 ⟨5,4,0⟩ = zeroJ := off 11 ⟨5,4,0⟩ (by decide +kernel)

private theorem cell942 : basis 12 ⟨4,4,0⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 11 ⟨4,4,0⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) zeroJ cell389 cell941

private theorem cell943 : basis 13 ⟨4,3,0⟩ = (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) := @tick 12 ⟨4,3,0⟩ zeroJ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell918 cell942

private theorem cell944 : basis 14 ⟨4,3,-1⟩ = (⟨-4,0,0,6⟩,⟨0,0,-6,0⟩) := @tick 13 ⟨4,3,-1⟩ (⟨-8,0,0,-4⟩,⟨0,-4,4,0⟩) (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) cell940 cell943

private theorem cell945 : basis 15 ⟨3,3,-1⟩ = (⟨0,24,2,0⟩,⟨-16,0,0,6⟩) := @tick 14 ⟨3,3,-1⟩ (⟨0,12,12,0⟩,⟨-4,0,0,12⟩) (⟨-4,0,0,6⟩,⟨0,0,-6,0⟩) cell724 cell944

private theorem cell946 : basis 16 ⟨3,2,-1⟩ = (⟨12,0,0,22⟩,⟨0,12,-10,0⟩) := @tick 15 ⟨3,2,-1⟩ (⟨16,0,0,4⟩,⟨0,8,4,0⟩) (⟨0,24,2,0⟩,⟨-16,0,0,6⟩) cell921 cell945

private theorem cell947 : basis 11 ⟨5,4,2⟩ = zeroJ := off 11 ⟨5,4,2⟩ (by decide +kernel)

private theorem cell948 : basis 12 ⟨4,4,2⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 11 ⟨4,4,2⟩ (⟨0,3,1,0⟩,⟨-3,0,0,1⟩) zeroJ cell394 cell947

private theorem cell949 : basis 13 ⟨4,3,2⟩ = (⟨-8,0,0,4⟩,⟨0,-4,-4,0⟩) := @tick 12 ⟨4,3,2⟩ (⟨-8,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) cell931 cell948

private theorem cell950 : basis 14 ⟨4,3,1⟩ = (⟨0,-6,-4,0⟩,⟨6,0,0,0⟩) := @tick 13 ⟨4,3,1⟩ (⟨0,0,-6,0⟩,⟨0,0,0,-6⟩) (⟨-8,0,0,4⟩,⟨0,-4,-4,0⟩) cell943 cell949

private theorem cell951 : basis 15 ⟨3,3,1⟩ = (⟨24,0,0,-2⟩,⟨0,16,6,0⟩) := @tick 14 ⟨3,3,1⟩ (⟨12,0,0,-12⟩,⟨0,12,4,0⟩) (⟨0,-6,-4,0⟩,⟨6,0,0,0⟩) cell397 cell950

private theorem cell952 : basis 16 ⟨3,2,1⟩ = (⟨0,12,22,0⟩,⟨-12,0,0,10⟩) := @tick 15 ⟨3,2,1⟩ (⟨0,16,-4,0⟩,⟨-8,0,0,4⟩) (⟨24,0,0,-2⟩,⟨0,16,6,0⟩) cell934 cell951

private theorem cell953 : basis 17 ⟨3,2,0⟩ = (⟨-10,0,0,-10⟩,⟨0,2,-2,0⟩) := @tick 16 ⟨3,2,0⟩ (⟨12,0,0,22⟩,⟨0,12,-10,0⟩) (⟨0,12,22,0⟩,⟨-12,0,0,10⟩) cell946 cell952

private theorem cell954 : basis 18 ⟨2,2,0⟩ = (⟨0,8,-20,0⟩,⟨-24,0,0,4⟩) := @tick 17 ⟨2,2,0⟩ (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) (⟨-10,0,0,-10⟩,⟨0,2,-2,0⟩) cell727 cell953

private theorem cell955 : basis 19 ⟨2,1,0⟩ = (⟨0,0,0,28⟩,⟨0,0,-20,0⟩) := @tick 18 ⟨2,1,0⟩ zeroJ (⟨0,8,-20,0⟩,⟨-24,0,0,4⟩) cell937 cell954

private theorem cell956 : basis 11 ⟨5,-2,4⟩ = zeroJ := off 11 ⟨5,-2,4⟩ (by decide +kernel)

private theorem cell957 : basis 12 ⟨4,-2,4⟩ = (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) := @tick 11 ⟨4,-2,4⟩ (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell731 cell956

private theorem cell958 : basis 11 ⟨5,0,4⟩ = zeroJ := off 11 ⟨5,0,4⟩ (by decide +kernel)

private theorem cell959 : basis 12 ⟨4,0,4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 11 ⟨4,0,4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) zeroJ cell401 cell958

private theorem cell960 : basis 13 ⟨4,-1,4⟩ = (⟨0,-4,-6,0⟩,⟨-2,0,0,0⟩) := @tick 12 ⟨4,-1,4⟩ (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell957 cell959

private theorem cell961 : basis 14 ⟨4,-1,3⟩ = (⟨-8,0,0,2⟩,⟨0,4,-2,0⟩) := @tick 13 ⟨4,-1,3⟩ (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) (⟨0,-4,-6,0⟩,⟨-2,0,0,0⟩) cell927 cell960

private theorem cell962 : basis 15 ⟨3,-1,3⟩ = (⟨0,24,-6,0⟩,⟨0,0,0,6⟩) := @tick 14 ⟨3,-1,3⟩ (⟨0,20,4,0⟩,⟨4,0,0,4⟩) (⟨-8,0,0,2⟩,⟨0,4,-2,0⟩) cell734 cell961

private theorem cell963 : basis 11 ⟨5,2,4⟩ = zeroJ := off 11 ⟨5,2,4⟩ (by decide +kernel)

private theorem cell964 : basis 12 ⟨4,2,4⟩ = (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) := @tick 11 ⟨4,2,4⟩ (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell404 cell963

private theorem cell965 : basis 13 ⟨4,1,4⟩ = (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) := @tick 12 ⟨4,1,4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) cell959 cell964

private theorem cell966 : basis 14 ⟨4,1,3⟩ = (⟨0,-8,-2,0⟩,⟨4,0,0,2⟩) := @tick 13 ⟨4,1,3⟩ (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) cell932 cell965

private theorem cell967 : basis 15 ⟨3,1,3⟩ = (⟨24,0,0,-6⟩,⟨0,0,6,0⟩) := @tick 14 ⟨3,1,3⟩ (⟨20,0,0,-4⟩,⟨0,4,-4,0⟩) (⟨0,-8,-2,0⟩,⟨4,0,0,2⟩) cell407 cell966

private theorem cell968 : basis 16 ⟨3,0,3⟩ = (⟨0,18,18,0⟩,⟨-6,0,0,-6⟩) := @tick 15 ⟨3,0,3⟩ (⟨0,24,-6,0⟩,⟨0,0,0,6⟩) (⟨24,0,0,-6⟩,⟨0,0,6,0⟩) cell962 cell967

private theorem cell969 : basis 17 ⟨3,0,2⟩ = (⟨0,0,0,0⟩,⟨0,-8,-12,0⟩) := @tick 16 ⟨3,0,2⟩ (⟨20,0,0,20⟩,⟨0,-4,-4,0⟩) (⟨0,18,18,0⟩,⟨-6,0,0,-6⟩) cell935 cell968

private theorem cell970 : basis 18 ⟨2,0,2⟩ = (⟨0,8,0,0⟩,⟨0,0,0,4⟩) := @tick 17 ⟨2,0,2⟩ (⟨0,16,-8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-8,-12,0⟩) cell737 cell969

private theorem cell971 : basis 11 ⟨5,4,4⟩ = zeroJ := off 11 ⟨5,4,4⟩ (by decide +kernel)

private theorem cell972 : basis 12 ⟨4,4,4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 11 ⟨4,4,4⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell410 cell971

private theorem cell973 : basis 13 ⟨4,3,4⟩ = (⟨0,4,1,0⟩,⟨-2,0,0,1⟩) := @tick 12 ⟨4,3,4⟩ (⟨0,4,0,0⟩,⟨-2,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell964 cell972

private theorem cell974 : basis 14 ⟨4,3,3⟩ = (⟨-12,0,0,3⟩,⟨0,-8,-1,0⟩) := @tick 13 ⟨4,3,3⟩ (⟨-8,0,0,4⟩,⟨0,-4,-4,0⟩) (⟨0,4,1,0⟩,⟨-2,0,0,1⟩) cell949 cell973

private theorem cell975 : basis 15 ⟨3,3,3⟩ = (⟨0,-28,-9,0⟩,⟨12,0,0,-7⟩) := @tick 14 ⟨3,3,3⟩ (⟨0,-20,-8,0⟩,⟨12,0,0,0⟩) (⟨-12,0,0,3⟩,⟨0,-8,-1,0⟩) cell413 cell974

private theorem cell976 : basis 16 ⟨3,2,3⟩ = (⟨30,0,0,-19⟩,⟨0,6,5,0⟩) := @tick 15 ⟨3,2,3⟩ (⟨24,0,0,-6⟩,⟨0,0,6,0⟩) (⟨0,-28,-9,0⟩,⟨12,0,0,-7⟩) cell967 cell975

private theorem cell977 : basis 17 ⟨3,2,2⟩ = (⟨0,34,11,0⟩,⟨-22,0,0,1⟩) := @tick 16 ⟨3,2,2⟩ (⟨0,12,22,0⟩,⟨-12,0,0,10⟩) (⟨30,0,0,-19⟩,⟨0,6,5,0⟩) cell952 cell976

private theorem cell978 : basis 18 ⟨2,2,2⟩ = (⟨-42,0,0,23⟩,⟨0,2,-21,0⟩) := @tick 17 ⟨2,2,2⟩ (⟨-20,0,0,22⟩,⟨0,4,-2,0⟩) (⟨0,34,11,0⟩,⟨-22,0,0,1⟩) cell416 cell977

private theorem cell979 : basis 19 ⟨2,1,2⟩ = (⟨0,8,-19,0⟩,⟨-4,0,0,23⟩) := @tick 18 ⟨2,1,2⟩ (⟨0,8,0,0⟩,⟨0,0,0,4⟩) (⟨-42,0,0,23⟩,⟨0,2,-21,0⟩) cell970 cell978

private theorem cell980 : basis 20 ⟨2,1,1⟩ = (⟨-28,0,0,27⟩,⟨0,-20,19,0⟩) := @tick 19 ⟨2,1,1⟩ (⟨0,0,0,28⟩,⟨0,0,-20,0⟩) (⟨0,8,-19,0⟩,⟨-4,0,0,23⟩) cell955 cell979

private theorem cell981 : basis 21 ⟨1,1,1⟩ = (⟨0,-52,-1,0⟩,⟨12,0,0,-39⟩) := @tick 20 ⟨1,1,1⟩ (⟨0,-32,-20,0⟩,⟨32,0,0,20⟩) (⟨-28,0,0,27⟩,⟨0,-20,19,0⟩) cell740 cell980

private theorem cell982 : basis 12 ⟨4,6,-2⟩ = zeroJ := off 12 ⟨4,6,-2⟩ (by decide +kernel)

private theorem cell983 : basis 13 ⟨4,5,-2⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 12 ⟨4,5,-2⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) zeroJ cell939 cell982

private theorem cell984 : basis 12 ⟨4,6,0⟩ = zeroJ := off 12 ⟨4,6,0⟩ (by decide +kernel)

private theorem cell985 : basis 13 ⟨4,5,0⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 12 ⟨4,5,0⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) zeroJ cell942 cell984

private theorem cell986 : basis 14 ⟨4,5,-1⟩ = (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) := @tick 13 ⟨4,5,-1⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell983 cell985

private theorem cell987 : basis 15 ⟨3,5,-1⟩ = (⟨-8,0,0,2⟩,⟨0,-8,-2,0⟩) := @tick 14 ⟨3,5,-1⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) cell800 cell986

private theorem cell988 : basis 16 ⟨3,4,-1⟩ = (⟨0,26,-6,0⟩,⟨-22,0,0,-6⟩) := @tick 15 ⟨3,4,-1⟩ (⟨0,24,2,0⟩,⟨-16,0,0,6⟩) (⟨-8,0,0,2⟩,⟨0,-8,-2,0⟩) cell945 cell987

private theorem cell989 : basis 12 ⟨4,6,2⟩ = zeroJ := off 12 ⟨4,6,2⟩ (by decide +kernel)

private theorem cell990 : basis 13 ⟨4,5,2⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 12 ⟨4,5,2⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) zeroJ cell948 cell989

private theorem cell991 : basis 14 ⟨4,5,1⟩ = (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) := @tick 13 ⟨4,5,1⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) cell985 cell990

private theorem cell992 : basis 15 ⟨3,5,1⟩ = (⟨0,-8,-2,0⟩,⟨8,0,0,-2⟩) := @tick 14 ⟨3,5,1⟩ (⟨0,0,-8,0⟩,⟨0,0,0,-8⟩) (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) cell805 cell991

private theorem cell993 : basis 16 ⟨3,4,1⟩ = (⟨26,0,0,-6⟩,⟨0,22,6,0⟩) := @tick 15 ⟨3,4,1⟩ (⟨24,0,0,-2⟩,⟨0,16,6,0⟩) (⟨0,-8,-2,0⟩,⟨8,0,0,-2⟩) cell951 cell992

private theorem cell994 : basis 17 ⟨3,4,0⟩ = (⟨0,20,20,0⟩,⟨-16,0,0,16⟩) := @tick 16 ⟨3,4,0⟩ (⟨0,26,-6,0⟩,⟨-22,0,0,-6⟩) (⟨26,0,0,-6⟩,⟨0,22,6,0⟩) cell988 cell993

private theorem cell995 : basis 18 ⟨2,4,0⟩ = zeroJ := @tick 17 ⟨2,4,0⟩ (⟨16,0,0,16⟩,⟨0,24,-24,0⟩) (⟨0,20,20,0⟩,⟨-16,0,0,16⟩) cell808 cell994

private theorem cell996 : basis 19 ⟨2,3,0⟩ = (⟨0,-12,0,0⟩,⟨-28,0,0,0⟩) := @tick 18 ⟨2,3,0⟩ (⟨0,8,-20,0⟩,⟨-24,0,0,4⟩) zeroJ cell954 cell995

private theorem cell997 : basis 12 ⟨4,6,4⟩ = zeroJ := off 12 ⟨4,6,4⟩ (by decide +kernel)

private theorem cell998 : basis 13 ⟨4,5,4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 12 ⟨4,5,4⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell972 cell997

private theorem cell999 : basis 14 ⟨4,5,3⟩ = (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) := @tick 13 ⟨4,5,3⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell990 cell998

private theorem cell1000 : basis 15 ⟨3,5,3⟩ = (⟨-12,0,0,3⟩,⟨0,-12,-3,0⟩) := @tick 14 ⟨3,5,3⟩ (⟨-8,0,0,4⟩,⟨0,-8,-4,0⟩) (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) cell813 cell999

private theorem cell1001 : basis 16 ⟨3,4,3⟩ = (⟨0,-37,-9,0⟩,⟨19,0,0,-9⟩) := @tick 15 ⟨3,4,3⟩ (⟨0,-28,-9,0⟩,⟨12,0,0,-7⟩) (⟨-12,0,0,3⟩,⟨0,-12,-3,0⟩) cell975 cell1000

private theorem cell1002 : basis 17 ⟨3,4,2⟩ = (⟨32,0,0,-28⟩,⟨0,28,10,0⟩) := @tick 16 ⟨3,4,2⟩ (⟨26,0,0,-6⟩,⟨0,22,6,0⟩) (⟨0,-37,-9,0⟩,⟨19,0,0,-9⟩) cell993 cell1001

private theorem cell1003 : basis 18 ⟨2,4,2⟩ = (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) := @tick 17 ⟨2,4,2⟩ (⟨0,8,28,0⟩,⟨-16,0,0,16⟩) (⟨32,0,0,-28⟩,⟨0,28,10,0⟩) cell816 cell1002

private theorem cell1004 : basis 19 ⟨2,3,2⟩ = (⟨-65,0,0,32⟩,⟨0,-19,-14,0⟩) := @tick 18 ⟨2,3,2⟩ (⟨-42,0,0,23⟩,⟨0,2,-21,0⟩) (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) cell978 cell1003

private theorem cell1005 : basis 20 ⟨2,3,1⟩ = (⟨0,-12,-33,0⟩,⟨-28,0,0,-5⟩) := @tick 19 ⟨2,3,1⟩ (⟨0,-12,0,0⟩,⟨-28,0,0,0⟩) (⟨-65,0,0,32⟩,⟨0,-19,-14,0⟩) cell996 cell1004

private theorem cell1006 : basis 21 ⟨1,3,1⟩ = (⟨-44,0,0,21⟩,⟨0,-12,-33,0⟩) := @tick 20 ⟨1,3,1⟩ (⟨-16,0,0,28⟩,⟨0,16,-28,0⟩) (⟨0,-12,-33,0⟩,⟨-28,0,0,-5⟩) cell819 cell1005

private theorem cell1007 : basis 22 ⟨1,2,1⟩ = (⟨0,-53,-23,0⟩,⟨51,0,0,21⟩) := @tick 21 ⟨1,2,1⟩ (⟨0,-52,-1,0⟩,⟨12,0,0,-39⟩) (⟨-44,0,0,21⟩,⟨0,-12,-33,0⟩) cell981 cell1006

private theorem cell1008 : basis 13 ⟨4,-1,6⟩ = zeroJ := off 13 ⟨4,-1,6⟩ (by decide +kernel)

private theorem cell1009 : basis 14 ⟨4,-1,5⟩ = (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) := @tick 13 ⟨4,-1,5⟩ (⟨0,-4,-6,0⟩,⟨-2,0,0,0⟩) zeroJ cell960 cell1008

private theorem cell1010 : basis 15 ⟨3,-1,5⟩ = (⟨-8,0,0,-10⟩,⟨0,-8,-2,0⟩) := @tick 14 ⟨3,-1,5⟩ (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) cell859 cell1009

private theorem cell1011 : basis 13 ⟨4,1,6⟩ = zeroJ := off 13 ⟨4,1,6⟩ (by decide +kernel)

private theorem cell1012 : basis 14 ⟨4,1,5⟩ = (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) := @tick 13 ⟨4,1,5⟩ (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) zeroJ cell965 cell1011

private theorem cell1013 : basis 15 ⟨3,1,5⟩ = (⟨0,-8,-10,0⟩,⟨-8,0,0,-2⟩) := @tick 14 ⟨3,1,5⟩ (⟨0,-8,0,0⟩,⟨-8,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) cell862 cell1012

private theorem cell1014 : basis 16 ⟨3,0,5⟩ = (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) := @tick 15 ⟨3,0,5⟩ (⟨-8,0,0,-10⟩,⟨0,-8,-2,0⟩) (⟨0,-8,-10,0⟩,⟨-8,0,0,-2⟩) cell1010 cell1013

private theorem cell1015 : basis 17 ⟨3,0,4⟩ = (⟨0,36,4,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨3,0,4⟩ (⟨0,18,18,0⟩,⟨-6,0,0,-6⟩) (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) cell968 cell1014

private theorem cell1016 : basis 18 ⟨2,0,4⟩ = (⟨0,0,0,32⟩,⟨0,32,0,0⟩) := @tick 17 ⟨2,0,4⟩ (⟨0,0,0,0⟩,⟨0,40,-8,0⟩) (⟨0,36,4,0⟩,⟨0,0,0,0⟩) cell865 cell1015

private theorem cell1017 : basis 13 ⟨4,3,6⟩ = zeroJ := off 13 ⟨4,3,6⟩ (by decide +kernel)

private theorem cell1018 : basis 14 ⟨4,3,5⟩ = (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) := @tick 13 ⟨4,3,5⟩ (⟨0,4,1,0⟩,⟨-2,0,0,1⟩) zeroJ cell973 cell1017

private theorem cell1019 : basis 15 ⟨3,3,5⟩ = (⟨-12,0,0,5⟩,⟨0,-4,-3,0⟩) := @tick 14 ⟨3,3,5⟩ (⟨-12,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) cell868 cell1018

private theorem cell1020 : basis 16 ⟨3,2,5⟩ = (⟨0,-18,-7,0⟩,⟨-6,0,0,-1⟩) := @tick 15 ⟨3,2,5⟩ (⟨0,-8,-10,0⟩,⟨-8,0,0,-2⟩) (⟨-12,0,0,5⟩,⟨0,-4,-3,0⟩) cell1013 cell1019

private theorem cell1021 : basis 17 ⟨3,2,4⟩ = (⟨49,0,0,-11⟩,⟨0,11,-7,0⟩) := @tick 16 ⟨3,2,4⟩ (⟨30,0,0,-19⟩,⟨0,6,5,0⟩) (⟨0,-18,-7,0⟩,⟨-6,0,0,-1⟩) cell976 cell1020

private theorem cell1022 : basis 18 ⟨2,2,4⟩ = (⟨0,36,38,0⟩,⟨20,0,0,18⟩) := @tick 17 ⟨2,2,4⟩ (⟨0,34,2,0⟩,⟨10,0,0,-10⟩) (⟨49,0,0,-11⟩,⟨0,11,-7,0⟩) cell871 cell1021

private theorem cell1023 : basis 19 ⟨2,1,4⟩ = (⟨-32,0,0,-2⟩,⟨0,32,38,0⟩) := @tick 18 ⟨2,1,4⟩ (⟨0,0,0,32⟩,⟨0,32,0,0⟩) (⟨0,36,38,0⟩,⟨20,0,0,18⟩) cell1016 cell1022

private theorem cell1024 : basis 20 ⟨2,1,3⟩ = (⟨0,-11,-34,0⟩,⟨-27,0,0,-6⟩) := @tick 19 ⟨2,1,3⟩ (⟨0,8,-19,0⟩,⟨-4,0,0,23⟩) (⟨-32,0,0,-2⟩,⟨0,32,38,0⟩) cell979 cell1023

private theorem cell1025 : basis 21 ⟨1,1,3⟩ = (⟨-44,0,0,23⟩,⟨0,12,-33,0⟩) := @tick 20 ⟨1,1,3⟩ (⟨-28,0,0,16⟩,⟨0,28,-16,0⟩) (⟨0,-11,-34,0⟩,⟨-27,0,0,-6⟩) cell874 cell1024

private theorem cell1026 : basis 13 ⟨4,5,6⟩ = zeroJ := off 13 ⟨4,5,6⟩ (by decide +kernel)

private theorem cell1027 : basis 14 ⟨4,5,5⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 13 ⟨4,5,5⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell998 cell1026

private theorem cell1028 : basis 15 ⟨3,5,5⟩ = (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) := @tick 14 ⟨3,5,5⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell892 cell1027

private theorem cell1029 : basis 16 ⟨3,4,5⟩ = (⟨-17,0,0,3⟩,⟨0,-7,-3,0⟩) := @tick 15 ⟨3,4,5⟩ (⟨-12,0,0,5⟩,⟨0,-4,-3,0⟩) (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) cell1019 cell1028

private theorem cell1030 : basis 17 ⟨3,4,4⟩ = (⟨0,-46,-14,0⟩,⟨28,0,0,-4⟩) := @tick 16 ⟨3,4,4⟩ (⟨0,-37,-9,0⟩,⟨19,0,0,-9⟩) (⟨-17,0,0,3⟩,⟨0,-7,-3,0⟩) cell1001 cell1029

private theorem cell1031 : basis 18 ⟨2,4,4⟩ = (⟨48,0,0,-32⟩,⟨0,16,24,0⟩) := @tick 17 ⟨2,4,4⟩ (⟨32,0,0,-16⟩,⟨0,20,-4,0⟩) (⟨0,-46,-14,0⟩,⟨28,0,0,-4⟩) cell895 cell1030

private theorem cell1032 : basis 19 ⟨2,3,4⟩ = (⟨0,74,16,0⟩,⟨2,0,0,-8⟩) := @tick 18 ⟨2,3,4⟩ (⟨0,36,38,0⟩,⟨20,0,0,18⟩) (⟨48,0,0,-32⟩,⟨0,16,24,0⟩) cell1022 cell1031

private theorem cell1033 : basis 20 ⟨2,3,3⟩ = (⟨-97,0,0,58⟩,⟨0,-33,-6,0⟩) := @tick 19 ⟨2,3,3⟩ (⟨-65,0,0,32⟩,⟨0,-19,-14,0⟩) (⟨0,74,16,0⟩,⟨2,0,0,-8⟩) cell1004 cell1032

private theorem cell1034 : basis 21 ⟨1,3,3⟩ = (⟨0,-36,-39,0⟩,⟨-12,0,0,-27⟩) := @tick 20 ⟨1,3,3⟩ (⟨0,-12,-24,0⟩,⟨12,0,0,24⟩) (⟨-97,0,0,58⟩,⟨0,-33,-6,0⟩) cell898 cell1033

private theorem cell1035 : basis 22 ⟨1,2,3⟩ = (⟨-67,0,0,3⟩,⟨0,-21,-39,0⟩) := @tick 21 ⟨1,2,3⟩ (⟨-44,0,0,23⟩,⟨0,12,-33,0⟩) (⟨0,-36,-39,0⟩,⟨-12,0,0,-27⟩) cell1025 cell1034

private theorem cell1036 : basis 23 ⟨1,2,2⟩ = (⟨0,-76,-64,0⟩,⟨30,0,0,18⟩) := @tick 22 ⟨1,2,2⟩ (⟨0,-53,-23,0⟩,⟨51,0,0,21⟩) (⟨-67,0,0,3⟩,⟨0,-21,-39,0⟩) cell1007 cell1035

private theorem cell1037 : basis 24 ⟨0,2,2⟩ = (⟨48,0,0,-12⟩,⟨0,12,48,0⟩) := @tick 23 ⟨0,2,2⟩ (⟨30,0,0,-18⟩,⟨0,76,-64,0⟩) (⟨0,-76,-64,0⟩,⟨30,0,0,18⟩) cell901 cell1036

theorem at3 : basis 24 atPort = (⟨48,0,0,-12⟩,⟨0,12,48,0⟩) := cell1037

private theorem cell1038 : basis 14 ⟨-6,-3,-3⟩ = zeroJ := off 14 ⟨-6,-3,-3⟩ (by decide +kernel)

private theorem cell1039 : basis 11 ⟨-5,-4,-4⟩ = zeroJ := off 11 ⟨-5,-4,-4⟩ (by decide +kernel)

private theorem cell1040 : basis 10 ⟨-3,-4,-5⟩ = zeroJ := off 10 ⟨-3,-4,-5⟩ (by decide +kernel)

private theorem cell1041 : basis 9 ⟨-3,-5,-3⟩ = zeroJ := off 9 ⟨-3,-5,-3⟩ (by decide +kernel)

private theorem cell1042 : basis 10 ⟨-3,-4,-3⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 9 ⟨-3,-4,-3⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell1041 cell424

private theorem cell1043 : basis 11 ⟨-3,-4,-4⟩ = (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) := @tick 10 ⟨-3,-4,-4⟩ zeroJ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell1040 cell1042

private theorem cell1044 : basis 12 ⟨-4,-4,-4⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 11 ⟨-4,-4,-4⟩ zeroJ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) cell1039 cell1043

private theorem cell1045 : basis 11 ⟨-5,-2,-4⟩ = zeroJ := off 11 ⟨-5,-2,-4⟩ (by decide +kernel)

private theorem cell1046 : basis 10 ⟨-3,-2,-5⟩ = zeroJ := off 10 ⟨-3,-2,-5⟩ (by decide +kernel)

private theorem cell1047 : basis 11 ⟨-3,-2,-4⟩ = (⟨0,0,0,2⟩,⟨0,0,4,0⟩) := @tick 10 ⟨-3,-2,-4⟩ zeroJ (⟨0,1,-1,0⟩,⟨1,0,0,3⟩) cell1046 cell429

private theorem cell1048 : basis 12 ⟨-4,-2,-4⟩ = (⟨0,0,2,0⟩,⟨0,0,0,-4⟩) := @tick 11 ⟨-4,-2,-4⟩ zeroJ (⟨0,0,0,2⟩,⟨0,0,4,0⟩) cell1045 cell1047

private theorem cell1049 : basis 13 ⟨-4,-3,-4⟩ = (⟨-1,0,0,-2⟩,⟨0,1,-4,0⟩) := @tick 12 ⟨-4,-3,-4⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,-4⟩) cell1044 cell1048

private theorem cell1050 : basis 11 ⟨-5,-4,-2⟩ = zeroJ := off 11 ⟨-5,-4,-2⟩ (by decide +kernel)

private theorem cell1051 : basis 9 ⟨-3,-5,-1⟩ = zeroJ := off 9 ⟨-3,-5,-1⟩ (by decide +kernel)

private theorem cell1052 : basis 10 ⟨-3,-4,-1⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨-3,-4,-1⟩ zeroJ (⟨0,0,0,-3⟩,⟨0,0,-3,0⟩) cell1051 cell434

private theorem cell1053 : basis 11 ⟨-3,-4,-2⟩ = (⟨1,0,0,3⟩,⟨0,-1,3,0⟩) := @tick 10 ⟨-3,-4,-2⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1042 cell1052

private theorem cell1054 : basis 12 ⟨-4,-4,-2⟩ = (⟨0,0,4,0⟩,⟨0,0,0,-4⟩) := @tick 11 ⟨-4,-4,-2⟩ zeroJ (⟨1,0,0,3⟩,⟨0,-1,3,0⟩) cell1050 cell1053

private theorem cell1055 : basis 13 ⟨-4,-3,-2⟩ = (⟨0,4,-4,0⟩,⟨4,0,0,8⟩) := @tick 12 ⟨-4,-3,-2⟩ (⟨0,0,4,0⟩,⟨0,0,0,-4⟩) (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) cell1054 cell437

private theorem cell1056 : basis 14 ⟨-4,-3,-3⟩ = (⟨1,0,0,8⟩,⟨0,-3,12,0⟩) := @tick 13 ⟨-4,-3,-3⟩ (⟨-1,0,0,-2⟩,⟨0,1,-4,0⟩) (⟨0,4,-4,0⟩,⟨4,0,0,8⟩) cell1049 cell1055

private theorem cell1057 : basis 15 ⟨-5,-3,-3⟩ = (⟨0,0,9,0⟩,⟨0,0,0,-15⟩) := @tick 14 ⟨-5,-3,-3⟩ zeroJ (⟨1,0,0,8⟩,⟨0,-3,12,0⟩) cell1038 cell1056

private theorem cell1058 : basis 14 ⟨-6,-1,-3⟩ = zeroJ := off 14 ⟨-6,-1,-3⟩ (by decide +kernel)

private theorem cell1059 : basis 11 ⟨-5,0,-4⟩ = zeroJ := off 11 ⟨-5,0,-4⟩ (by decide +kernel)

private theorem cell1060 : basis 10 ⟨-3,0,-5⟩ = zeroJ := off 10 ⟨-3,0,-5⟩ (by decide +kernel)

private theorem cell1061 : basis 11 ⟨-3,0,-4⟩ = (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) := @tick 10 ⟨-3,0,-4⟩ zeroJ (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) cell1060 cell443

private theorem cell1062 : basis 12 ⟨-4,0,-4⟩ = (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨-4,0,-4⟩ zeroJ (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) cell1059 cell1061

private theorem cell1063 : basis 13 ⟨-4,-1,-4⟩ = (⟨0,2,0,0⟩,⟨4,0,0,6⟩) := @tick 12 ⟨-4,-1,-4⟩ (⟨0,0,2,0⟩,⟨0,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) cell1048 cell1062

private theorem cell1064 : basis 14 ⟨-4,-1,-3⟩ = (⟨0,2,4,0⟩,⟨-2,0,0,-8⟩) := @tick 13 ⟨-4,-1,-3⟩ (⟨0,2,0,0⟩,⟨4,0,0,6⟩) (⟨4,0,0,0⟩,⟨0,-8,0,0⟩) cell1063 cell446

private theorem cell1065 : basis 15 ⟨-5,-1,-3⟩ = (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,-1,-3⟩ zeroJ (⟨0,2,4,0⟩,⟨-2,0,0,-8⟩) cell1058 cell1064

private theorem cell1066 : basis 16 ⟨-5,-2,-3⟩ = (⟨0,9,-2,0⟩,⟨15,0,0,10⟩) := @tick 15 ⟨-5,-2,-3⟩ (⟨0,0,9,0⟩,⟨0,0,0,-15⟩) (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) cell1057 cell1065

private theorem cell1067 : basis 14 ⟨-6,-3,-1⟩ = zeroJ := off 14 ⟨-6,-3,-1⟩ (by decide +kernel)

private theorem cell1068 : basis 11 ⟨-5,-4,0⟩ = zeroJ := off 11 ⟨-5,-4,0⟩ (by decide +kernel)

private theorem cell1069 : basis 9 ⟨-3,-5,1⟩ = zeroJ := off 9 ⟨-3,-5,1⟩ (by decide +kernel)

private theorem cell1070 : basis 10 ⟨-3,-4,1⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨-3,-4,1⟩ zeroJ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1069 cell452

private theorem cell1071 : basis 11 ⟨-3,-4,0⟩ = (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-3,-4,0⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1052 cell1070

private theorem cell1072 : basis 12 ⟨-4,-4,0⟩ = (⟨0,0,0,-6⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨-4,-4,0⟩ zeroJ (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) cell1068 cell1071

private theorem cell1073 : basis 13 ⟨-4,-3,0⟩ = (⟨6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 12 ⟨-4,-3,0⟩ (⟨0,0,0,-6⟩,⟨0,0,-6,0⟩) zeroJ cell1072 cell455

private theorem cell1074 : basis 14 ⟨-4,-3,-1⟩ = (⟨0,0,6,0⟩,⟨-4,0,0,-6⟩) := @tick 13 ⟨-4,-3,-1⟩ (⟨0,4,-4,0⟩,⟨4,0,0,8⟩) (⟨6,0,0,0⟩,⟨0,-6,0,0⟩) cell1055 cell1073

private theorem cell1075 : basis 15 ⟨-5,-3,-1⟩ = (⟨0,0,0,-6⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,-3,-1⟩ zeroJ (⟨0,0,6,0⟩,⟨-4,0,0,-6⟩) cell1067 cell1074

private theorem cell1076 : basis 14 ⟨-6,-1,-1⟩ = zeroJ := off 14 ⟨-6,-1,-1⟩ (by decide +kernel)

private theorem cell1077 : basis 15 ⟨-5,-1,-1⟩ = (⟨0,0,4,0⟩,⟨0,0,0,-20⟩) := @tick 14 ⟨-5,-1,-1⟩ zeroJ (⟨4,0,0,0⟩,⟨0,-8,12,0⟩) cell1076 cell459

private theorem cell1078 : basis 16 ⟨-5,-2,-1⟩ = (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) := @tick 15 ⟨-5,-2,-1⟩ (⟨0,0,0,-6⟩,⟨0,0,-10,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,-20⟩) cell1075 cell1077

private theorem cell1079 : basis 17 ⟨-5,-2,-2⟩ = (⟨0,7,2,0⟩,⟨5,0,0,10⟩) := @tick 16 ⟨-5,-2,-2⟩ (⟨0,9,-2,0⟩,⟨15,0,0,10⟩) (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) cell1066 cell1078

private theorem cell1080 : basis 10 ⟨-1,-4,-5⟩ = zeroJ := off 10 ⟨-1,-4,-5⟩ (by decide +kernel)

private theorem cell1081 : basis 9 ⟨-1,-5,-3⟩ = zeroJ := off 9 ⟨-1,-5,-3⟩ (by decide +kernel)

private theorem cell1082 : basis 10 ⟨-1,-4,-3⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨-1,-4,-3⟩ zeroJ (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) cell1081 cell464

private theorem cell1083 : basis 11 ⟨-1,-4,-4⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 10 ⟨-1,-4,-4⟩ zeroJ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1080 cell1082

private theorem cell1084 : basis 12 ⟨-2,-4,-4⟩ = (⟨0,-1,3,0⟩,⟨-1,0,0,-3⟩) := @tick 11 ⟨-2,-4,-4⟩ (⟨0,0,-1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1043 cell1083

private theorem cell1085 : basis 10 ⟨-1,-2,-5⟩ = zeroJ := off 10 ⟨-1,-2,-5⟩ (by decide +kernel)

private theorem cell1086 : basis 11 ⟨-1,-2,-4⟩ = (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) := @tick 10 ⟨-1,-2,-4⟩ zeroJ (⟨1,0,0,-1⟩,⟨0,-1,5,0⟩) cell1085 cell468

private theorem cell1087 : basis 12 ⟨-2,-2,-4⟩ = (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) := @tick 11 ⟨-2,-2,-4⟩ (⟨0,0,0,2⟩,⟨0,0,4,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) cell1047 cell1086

private theorem cell1088 : basis 13 ⟨-2,-3,-4⟩ = (⟨0,2,-2,0⟩,⟨2,0,0,10⟩) := @tick 12 ⟨-2,-3,-4⟩ (⟨0,-1,3,0⟩,⟨-1,0,0,-3⟩) (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) cell1084 cell1087

private theorem cell1089 : basis 9 ⟨-1,-5,-1⟩ = zeroJ := off 9 ⟨-1,-5,-1⟩ (by decide +kernel)

private theorem cell1090 : basis 10 ⟨-1,-4,-1⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨-1,-4,-1⟩ zeroJ (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) cell1089 cell472

private theorem cell1091 : basis 11 ⟨-1,-4,-2⟩ = (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-1,-4,-2⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1082 cell1090

private theorem cell1092 : basis 12 ⟨-2,-4,-2⟩ = (⟨-2,0,0,-6⟩,⟨0,2,-6,0⟩) := @tick 11 ⟨-2,-4,-2⟩ (⟨1,0,0,3⟩,⟨0,-1,3,0⟩) (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) cell1053 cell1091

private theorem cell1093 : basis 13 ⟨-2,-3,-2⟩ = (⟨4,0,0,8⟩,⟨0,-4,16,0⟩) := @tick 12 ⟨-2,-3,-2⟩ (⟨-2,0,0,-6⟩,⟨0,2,-6,0⟩) (⟨0,4,-4,0⟩,⟨4,0,0,12⟩) cell1092 cell475

private theorem cell1094 : basis 14 ⟨-2,-3,-3⟩ = (⟨0,0,12,0⟩,⟨-8,0,0,-20⟩) := @tick 13 ⟨-2,-3,-3⟩ (⟨0,2,-2,0⟩,⟨2,0,0,10⟩) (⟨4,0,0,8⟩,⟨0,-4,16,0⟩) cell1088 cell1093

private theorem cell1095 : basis 15 ⟨-3,-3,-3⟩ = (⟨-7,0,0,-12⟩,⟨0,9,-28,0⟩) := @tick 14 ⟨-3,-3,-3⟩ (⟨1,0,0,8⟩,⟨0,-3,12,0⟩) (⟨0,0,12,0⟩,⟨-8,0,0,-20⟩) cell1056 cell1094

private theorem cell1096 : basis 10 ⟨-1,0,-5⟩ = zeroJ := off 10 ⟨-1,0,-5⟩ (by decide +kernel)

private theorem cell1097 : basis 11 ⟨-1,0,-4⟩ = (⟨0,0,0,6⟩,⟨0,0,0,0⟩) := @tick 10 ⟨-1,0,-4⟩ zeroJ (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) cell1096 cell479

private theorem cell1098 : basis 12 ⟨-2,0,-4⟩ = (⟨0,0,6,0⟩,⟨6,0,0,0⟩) := @tick 11 ⟨-2,0,-4⟩ (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) (⟨0,0,0,6⟩,⟨0,0,0,0⟩) cell1061 cell1097

private theorem cell1099 : basis 13 ⟨-2,-1,-4⟩ = (⟨-2,0,0,-6⟩,⟨0,-2,6,0⟩) := @tick 12 ⟨-2,-1,-4⟩ (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) (⟨0,0,6,0⟩,⟨6,0,0,0⟩) cell1087 cell1098

private theorem cell1100 : basis 14 ⟨-2,-1,-3⟩ = (⟨4,0,0,-4⟩,⟨0,4,-20,0⟩) := @tick 13 ⟨-2,-1,-3⟩ (⟨-2,0,0,-6⟩,⟨0,-2,6,0⟩) (⟨0,0,4,0⟩,⟨-8,0,0,-12⟩) cell1099 cell482

private theorem cell1101 : basis 15 ⟨-3,-1,-3⟩ = (⟨0,6,0,0⟩,⟨6,0,0,24⟩) := @tick 14 ⟨-3,-1,-3⟩ (⟨0,2,4,0⟩,⟨-2,0,0,-8⟩) (⟨4,0,0,-4⟩,⟨0,4,-20,0⟩) cell1064 cell1100

private theorem cell1102 : basis 16 ⟨-3,-2,-3⟩ = (⟨5,0,0,6⟩,⟨0,-19,30,0⟩) := @tick 15 ⟨-3,-2,-3⟩ (⟨-7,0,0,-12⟩,⟨0,9,-28,0⟩) (⟨0,6,0,0⟩,⟨6,0,0,24⟩) cell1095 cell1101

private theorem cell1103 : basis 9 ⟨-1,-5,1⟩ = zeroJ := off 9 ⟨-1,-5,1⟩ (by decide +kernel)

private theorem cell1104 : basis 10 ⟨-1,-4,1⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨-1,-4,1⟩ zeroJ (⟨-1,0,0,-2⟩,⟨0,1,-2,0⟩) cell1103 cell486

private theorem cell1105 : basis 11 ⟨-1,-4,0⟩ = (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) := @tick 10 ⟨-1,-4,0⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1090 cell1104

private theorem cell1106 : basis 12 ⟨-2,-4,0⟩ = zeroJ := @tick 11 ⟨-2,-4,0⟩ (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) cell1071 cell1105

private theorem cell1107 : basis 13 ⟨-2,-3,0⟩ = (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) := @tick 12 ⟨-2,-3,0⟩ zeroJ (⟨4,0,0,8⟩,⟨0,0,12,0⟩) cell1106 cell489

private theorem cell1108 : basis 14 ⟨-2,-3,-1⟩ = (⟨-4,0,0,-12⟩,⟨0,12,-12,0⟩) := @tick 13 ⟨-2,-3,-1⟩ (⟨4,0,0,8⟩,⟨0,-4,16,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) cell1093 cell1107

private theorem cell1109 : basis 15 ⟨-3,-3,-1⟩ = (⟨0,6,-16,0⟩,⟨2,0,0,24⟩) := @tick 14 ⟨-3,-3,-1⟩ (⟨0,0,6,0⟩,⟨-4,0,0,-6⟩) (⟨-4,0,0,-12⟩,⟨0,12,-12,0⟩) cell1074 cell1108

private theorem cell1110 : basis 16 ⟨-3,-2,-1⟩ = (⟨0,-10,12,0⟩,⟨-22,0,0,-12⟩) := @tick 15 ⟨-3,-2,-1⟩ (⟨0,6,-16,0⟩,⟨2,0,0,24⟩) (⟨4,0,0,8⟩,⟨0,4,16,0⟩) cell1109 cell492

private theorem cell1111 : basis 17 ⟨-3,-2,-2⟩ = (⟨-1,0,0,-22⟩,⟨0,11,-34,0⟩) := @tick 16 ⟨-3,-2,-2⟩ (⟨5,0,0,6⟩,⟨0,-19,30,0⟩) (⟨0,-10,12,0⟩,⟨-22,0,0,-12⟩) cell1102 cell1110

private theorem cell1112 : basis 18 ⟨-4,-2,-2⟩ = (⟨0,9,-23,0⟩,⟨-5,0,0,45⟩) := @tick 17 ⟨-4,-2,-2⟩ (⟨0,7,2,0⟩,⟨5,0,0,10⟩) (⟨-1,0,0,-22⟩,⟨0,11,-34,0⟩) cell1079 cell1111

private theorem cell1113 : basis 14 ⟨-6,1,-3⟩ = zeroJ := off 14 ⟨-6,1,-3⟩ (by decide +kernel)

private theorem cell1114 : basis 11 ⟨-5,2,-4⟩ = zeroJ := off 11 ⟨-5,2,-4⟩ (by decide +kernel)

private theorem cell1115 : basis 10 ⟨-3,2,-5⟩ = zeroJ := off 10 ⟨-3,2,-5⟩ (by decide +kernel)

private theorem cell1116 : basis 11 ⟨-3,2,-4⟩ = (⟨0,0,0,2⟩,⟨0,0,-4,0⟩) := @tick 10 ⟨-3,2,-4⟩ zeroJ (⟨0,1,-1,0⟩,⟨-3,0,0,-1⟩) cell1115 cell498

private theorem cell1117 : basis 12 ⟨-4,2,-4⟩ = (⟨0,0,2,0⟩,⟨0,0,0,4⟩) := @tick 11 ⟨-4,2,-4⟩ zeroJ (⟨0,0,0,2⟩,⟨0,0,-4,0⟩) cell1114 cell1116

private theorem cell1118 : basis 13 ⟨-4,1,-4⟩ = (⟨0,0,0,-2⟩,⟨0,-6,4,0⟩) := @tick 12 ⟨-4,1,-4⟩ (⟨0,0,0,0⟩,⟨0,0,-6,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,4⟩) cell1062 cell1117

private theorem cell1119 : basis 14 ⟨-4,1,-3⟩ = (⟨2,0,0,-4⟩,⟨0,-2,8,0⟩) := @tick 13 ⟨-4,1,-3⟩ (⟨0,0,0,-2⟩,⟨0,-6,4,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,8⟩) cell1118 cell501

private theorem cell1120 : basis 15 ⟨-5,1,-3⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,1,-3⟩ zeroJ (⟨2,0,0,-4⟩,⟨0,-2,8,0⟩) cell1113 cell1119

private theorem cell1121 : basis 16 ⟨-5,0,-3⟩ = (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) := @tick 15 ⟨-5,0,-3⟩ (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) cell1065 cell1120

private theorem cell1122 : basis 14 ⟨-6,1,-1⟩ = zeroJ := off 14 ⟨-6,1,-1⟩ (by decide +kernel)

private theorem cell1123 : basis 15 ⟨-5,1,-1⟩ = (⟨0,0,0,4⟩,⟨0,0,-20,0⟩) := @tick 14 ⟨-5,1,-1⟩ zeroJ (⟨0,4,0,0⟩,⟨-8,0,0,-12⟩) cell1122 cell505

private theorem cell1124 : basis 16 ⟨-5,0,-1⟩ = (⟨0,4,4,0⟩,⟨20,0,0,20⟩) := @tick 15 ⟨-5,0,-1⟩ (⟨0,0,4,0⟩,⟨0,0,0,-20⟩) (⟨0,0,0,4⟩,⟨0,0,-20,0⟩) cell1077 cell1123

private theorem cell1125 : basis 17 ⟨-5,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,-20,40,0⟩) := @tick 16 ⟨-5,0,-2⟩ (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) (⟨0,4,4,0⟩,⟨20,0,0,20⟩) cell1121 cell1124

private theorem cell1126 : basis 10 ⟨-1,2,-5⟩ = zeroJ := off 10 ⟨-1,2,-5⟩ (by decide +kernel)

private theorem cell1127 : basis 11 ⟨-1,2,-4⟩ = (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) := @tick 10 ⟨-1,2,-4⟩ zeroJ (⟨1,0,0,-1⟩,⟨0,-5,1,0⟩) cell1126 cell509

private theorem cell1128 : basis 12 ⟨-2,2,-4⟩ = (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) := @tick 11 ⟨-2,2,-4⟩ (⟨0,0,0,2⟩,⟨0,0,-4,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) cell1116 cell1127

private theorem cell1129 : basis 13 ⟨-2,1,-4⟩ = (⟨0,6,-2,0⟩,⟨6,0,0,2⟩) := @tick 12 ⟨-2,1,-4⟩ (⟨0,0,6,0⟩,⟨6,0,0,0⟩) (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) cell1098 cell1128

private theorem cell1130 : basis 14 ⟨-2,1,-3⟩ = (⟨0,4,4,0⟩,⟨4,0,0,20⟩) := @tick 13 ⟨-2,1,-3⟩ (⟨0,6,-2,0⟩,⟨6,0,0,2⟩) (⟨4,0,0,0⟩,⟨0,12,-8,0⟩) cell1129 cell512

private theorem cell1131 : basis 15 ⟨-3,1,-3⟩ = (⟨6,0,0,0⟩,⟨0,6,24,0⟩) := @tick 14 ⟨-3,1,-3⟩ (⟨2,0,0,-4⟩,⟨0,-2,8,0⟩) (⟨0,4,4,0⟩,⟨4,0,0,20⟩) cell1119 cell1130

private theorem cell1132 : basis 16 ⟨-3,0,-3⟩ = (⟨0,6,6,0⟩,⟨-18,0,0,-18⟩) := @tick 15 ⟨-3,0,-3⟩ (⟨0,6,0,0⟩,⟨6,0,0,24⟩) (⟨6,0,0,0⟩,⟨0,6,24,0⟩) cell1101 cell1131

private theorem cell1133 : basis 17 ⟨-3,0,-2⟩ = (⟨0,12,-8,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-3,0,-2⟩ (⟨0,6,6,0⟩,⟨-18,0,0,-18⟩) (⟨-4,0,0,-4⟩,⟨0,20,20,0⟩) cell1132 cell515

private theorem cell1134 : basis 18 ⟨-4,0,-2⟩ = (⟨0,0,0,20⟩,⟨0,20,0,0⟩) := @tick 17 ⟨-4,0,-2⟩ (⟨0,0,0,0⟩,⟨0,-20,40,0⟩) (⟨0,12,-8,0⟩,⟨0,0,0,0⟩) cell1125 cell1133

private theorem cell1135 : basis 19 ⟨-4,-1,-2⟩ = (⟨0,-14,20,0⟩,⟨-50,0,0,20⟩) := @tick 18 ⟨-4,-1,-2⟩ (⟨0,9,-23,0⟩,⟨-5,0,0,45⟩) (⟨0,0,0,20⟩,⟨0,20,0,0⟩) cell1112 cell1134

private theorem cell1136 : basis 14 ⟨-6,-3,1⟩ = zeroJ := off 14 ⟨-6,-3,1⟩ (by decide +kernel)

private theorem cell1137 : basis 11 ⟨-5,-4,2⟩ = zeroJ := off 11 ⟨-5,-4,2⟩ (by decide +kernel)

private theorem cell1138 : basis 9 ⟨-3,-5,3⟩ = zeroJ := off 9 ⟨-3,-5,3⟩ (by decide +kernel)

private theorem cell1139 : basis 10 ⟨-3,-4,3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 9 ⟨-3,-4,3⟩ zeroJ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) cell1138 cell520

private theorem cell1140 : basis 11 ⟨-3,-4,2⟩ = (⟨-3,0,0,-1⟩,⟨0,3,-1,0⟩) := @tick 10 ⟨-3,-4,2⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell1070 cell1139

private theorem cell1141 : basis 12 ⟨-4,-4,2⟩ = (⟨0,0,-4,0⟩,⟨0,0,0,4⟩) := @tick 11 ⟨-4,-4,2⟩ zeroJ (⟨-3,0,0,-1⟩,⟨0,3,-1,0⟩) cell1137 cell1140

private theorem cell1142 : basis 13 ⟨-4,-3,2⟩ = (⟨0,-4,-4,0⟩,⟨-4,0,0,8⟩) := @tick 12 ⟨-4,-3,2⟩ (⟨0,0,-4,0⟩,⟨0,0,0,4⟩) (⟨0,0,0,-4⟩,⟨0,0,-8,0⟩) cell1141 cell523

private theorem cell1143 : basis 14 ⟨-4,-3,1⟩ = (⟨6,0,0,0⟩,⟨0,-6,4,0⟩) := @tick 13 ⟨-4,-3,1⟩ (⟨6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,-4,-4,0⟩,⟨-4,0,0,8⟩) cell1073 cell1142

private theorem cell1144 : basis 15 ⟨-5,-3,1⟩ = (⟨0,0,6,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,-3,1⟩ zeroJ (⟨6,0,0,0⟩,⟨0,-6,4,0⟩) cell1136 cell1143

private theorem cell1145 : basis 14 ⟨-6,-1,1⟩ = zeroJ := off 14 ⟨-6,-1,1⟩ (by decide +kernel)

private theorem cell1146 : basis 15 ⟨-5,-1,1⟩ = (⟨0,0,0,-4⟩,⟨0,0,-20,0⟩) := @tick 14 ⟨-5,-1,1⟩ zeroJ (⟨0,0,4,0⟩,⟨-12,0,0,-8⟩) cell1145 cell527

private theorem cell1147 : basis 16 ⟨-5,-2,1⟩ = (⟨0,6,-4,0⟩,⟨10,0,0,20⟩) := @tick 15 ⟨-5,-2,1⟩ (⟨0,0,6,0⟩,⟨0,0,0,-10⟩) (⟨0,0,0,-4⟩,⟨0,0,-20,0⟩) cell1144 cell1146

private theorem cell1148 : basis 17 ⟨-5,-2,0⟩ = (⟨10,0,0,10⟩,⟨0,-30,30,0⟩) := @tick 16 ⟨-5,-2,0⟩ (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) (⟨0,6,-4,0⟩,⟨10,0,0,20⟩) cell1078 cell1147

private theorem cell1149 : basis 9 ⟨-1,-5,3⟩ = zeroJ := off 9 ⟨-1,-5,3⟩ (by decide +kernel)

private theorem cell1150 : basis 10 ⟨-1,-4,3⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨-1,-4,3⟩ zeroJ (⟨0,1,-2,0⟩,⟨1,0,0,2⟩) cell1149 cell530

private theorem cell1151 : basis 11 ⟨-1,-4,2⟩ = (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨-1,-4,2⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1104 cell1150

private theorem cell1152 : basis 12 ⟨-2,-4,2⟩ = (⟨-2,0,0,-6⟩,⟨0,2,-6,0⟩) := @tick 11 ⟨-2,-4,2⟩ (⟨-3,0,0,-1⟩,⟨0,3,-1,0⟩) (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) cell1140 cell1151

private theorem cell1153 : basis 13 ⟨-2,-3,2⟩ = (⟨4,0,0,-8⟩,⟨0,-4,-16,0⟩) := @tick 12 ⟨-2,-3,2⟩ (⟨-2,0,0,-6⟩,⟨0,2,-6,0⟩) (⟨0,-4,4,0⟩,⟨-4,0,0,-12⟩) cell1152 cell533

private theorem cell1154 : basis 14 ⟨-2,-3,1⟩ = (⟨0,12,-4,0⟩,⟨12,0,0,12⟩) := @tick 13 ⟨-2,-3,1⟩ (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) (⟨4,0,0,-8⟩,⟨0,-4,-16,0⟩) cell1107 cell1153

private theorem cell1155 : basis 15 ⟨-3,-3,1⟩ = (⟨6,0,0,16⟩,⟨0,-2,24,0⟩) := @tick 14 ⟨-3,-3,1⟩ (⟨6,0,0,0⟩,⟨0,-6,4,0⟩) (⟨0,12,-4,0⟩,⟨12,0,0,12⟩) cell1143 cell1154

private theorem cell1156 : basis 16 ⟨-3,-2,1⟩ = (⟨-10,0,0,12⟩,⟨0,22,12,0⟩) := @tick 15 ⟨-3,-2,1⟩ (⟨6,0,0,16⟩,⟨0,-2,24,0⟩) (⟨0,4,-8,0⟩,⟨-4,0,0,16⟩) cell1155 cell536

private theorem cell1157 : basis 17 ⟨-3,-2,0⟩ = (⟨0,2,2,0⟩,⟨-10,0,0,10⟩) := @tick 16 ⟨-3,-2,0⟩ (⟨0,-10,12,0⟩,⟨-22,0,0,-12⟩) (⟨-10,0,0,12⟩,⟨0,22,12,0⟩) cell1110 cell1156

private theorem cell1158 : basis 18 ⟨-4,-2,0⟩ = zeroJ := @tick 17 ⟨-4,-2,0⟩ (⟨10,0,0,10⟩,⟨0,-30,30,0⟩) (⟨0,2,2,0⟩,⟨-10,0,0,10⟩) cell1148 cell1157

private theorem cell1159 : basis 14 ⟨-6,1,1⟩ = zeroJ := off 14 ⟨-6,1,1⟩ (by decide +kernel)

private theorem cell1160 : basis 15 ⟨-5,1,1⟩ = (⟨0,0,-4,0⟩,⟨0,0,0,-20⟩) := @tick 14 ⟨-5,1,1⟩ zeroJ (⟨0,0,0,-4⟩,⟨0,-12,8,0⟩) cell1159 cell540

private theorem cell1161 : basis 16 ⟨-5,0,1⟩ = (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) := @tick 15 ⟨-5,0,1⟩ (⟨0,0,0,-4⟩,⟨0,0,-20,0⟩) (⟨0,0,-4,0⟩,⟨0,0,0,-20⟩) cell1146 cell1160

private theorem cell1162 : basis 17 ⟨-5,0,0⟩ = (⟨0,8,8,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-5,0,0⟩ (⟨0,4,4,0⟩,⟨20,0,0,20⟩) (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) cell1124 cell1161

private theorem cell1163 : basis 18 ⟨-4,0,0⟩ = (⟨0,16,0,0⟩,⟨0,0,0,80⟩) := @tick 17 ⟨-4,0,0⟩ (⟨0,8,8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,40,-40,0⟩) cell1162 cell543

private theorem cell1164 : basis 19 ⟨-4,-1,0⟩ = (⟨0,0,0,16⟩,⟨0,0,80,0⟩) := @tick 18 ⟨-4,-1,0⟩ zeroJ (⟨0,16,0,0⟩,⟨0,0,0,80⟩) cell1158 cell1163

private theorem cell1165 : basis 20 ⟨-4,-1,-1⟩ = (⟨0,6,16,0⟩,⟨-70,0,0,-80⟩) := @tick 19 ⟨-4,-1,-1⟩ (⟨0,-14,20,0⟩,⟨-50,0,0,20⟩) (⟨0,0,0,16⟩,⟨0,0,80,0⟩) cell1135 cell1164

private theorem cell1166 : basis 10 ⟨1,-4,-5⟩ = zeroJ := off 10 ⟨1,-4,-5⟩ (by decide +kernel)

private theorem cell1167 : basis 9 ⟨1,-5,-3⟩ = zeroJ := off 9 ⟨1,-5,-3⟩ (by decide +kernel)

private theorem cell1168 : basis 10 ⟨1,-4,-3⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨1,-4,-3⟩ zeroJ (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) cell1167 cell548

private theorem cell1169 : basis 11 ⟨1,-4,-4⟩ = (⟨0,0,3,0⟩,⟨0,0,0,-3⟩) := @tick 10 ⟨1,-4,-4⟩ zeroJ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1166 cell1168

private theorem cell1170 : basis 12 ⟨0,-4,-4⟩ = (⟨-3,0,0,-3⟩,⟨0,3,-3,0⟩) := @tick 11 ⟨0,-4,-4⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,3,0⟩,⟨0,0,0,-3⟩) cell1083 cell1169

private theorem cell1171 : basis 10 ⟨1,-2,-5⟩ = zeroJ := off 10 ⟨1,-2,-5⟩ (by decide +kernel)

private theorem cell1172 : basis 11 ⟨1,-2,-4⟩ = (⟨0,0,0,6⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,-2,-4⟩ zeroJ (⟨0,1,-5,0⟩,⟨1,0,0,-1⟩) cell1171 cell552

private theorem cell1173 : basis 12 ⟨0,-2,-4⟩ = (⟨0,0,6,0⟩,⟨6,0,0,0⟩) := @tick 11 ⟨0,-2,-4⟩ (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) (⟨0,0,0,6⟩,⟨0,0,0,0⟩) cell1086 cell1172

private theorem cell1174 : basis 13 ⟨0,-3,-4⟩ = (⟨0,0,0,-6⟩,⟨0,0,6,0⟩) := @tick 12 ⟨0,-3,-4⟩ (⟨-3,0,0,-3⟩,⟨0,3,-3,0⟩) (⟨0,0,6,0⟩,⟨6,0,0,0⟩) cell1170 cell1173

private theorem cell1175 : basis 9 ⟨1,-5,-1⟩ = zeroJ := off 9 ⟨1,-5,-1⟩ (by decide +kernel)

private theorem cell1176 : basis 10 ⟨1,-4,-1⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨1,-4,-1⟩ zeroJ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) cell1175 cell556

private theorem cell1177 : basis 11 ⟨1,-4,-2⟩ = (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) := @tick 10 ⟨1,-4,-2⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1168 cell1176

private theorem cell1178 : basis 12 ⟨0,-4,-2⟩ = zeroJ := @tick 11 ⟨0,-4,-2⟩ (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) cell1091 cell1177

private theorem cell1179 : basis 13 ⟨0,-3,-2⟩ = (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) := @tick 12 ⟨0,-3,-2⟩ zeroJ (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) cell1178 cell559

private theorem cell1180 : basis 14 ⟨0,-3,-3⟩ = (⟨6,0,0,-12⟩,⟨0,6,-12,0⟩) := @tick 13 ⟨0,-3,-3⟩ (⟨0,0,0,-6⟩,⟨0,0,6,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) cell1174 cell1179

private theorem cell1181 : basis 15 ⟨-1,-3,-3⟩ = (⟨0,12,-6,0⟩,⟨12,0,0,18⟩) := @tick 14 ⟨-1,-3,-3⟩ (⟨0,0,12,0⟩,⟨-8,0,0,-20⟩) (⟨6,0,0,-12⟩,⟨0,6,-12,0⟩) cell1094 cell1180

private theorem cell1182 : basis 10 ⟨1,0,-5⟩ = zeroJ := off 10 ⟨1,0,-5⟩ (by decide +kernel)

private theorem cell1183 : basis 11 ⟨1,0,-4⟩ = (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) := @tick 10 ⟨1,0,-4⟩ zeroJ (⟨1,0,0,-1⟩,⟨0,-3,3,0⟩) cell1182 cell563

private theorem cell1184 : basis 12 ⟨0,0,-4⟩ = (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) := @tick 11 ⟨0,0,-4⟩ (⟨0,0,0,6⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) cell1097 cell1183

private theorem cell1185 : basis 13 ⟨0,-1,-4⟩ = (⟨0,6,-6,0⟩,⟨6,0,0,6⟩) := @tick 12 ⟨0,-1,-4⟩ (⟨0,0,6,0⟩,⟨6,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) cell1173 cell1184

private theorem cell1186 : basis 14 ⟨0,-1,-3⟩ = (⟨0,0,12,0⟩,⟨0,0,0,12⟩) := @tick 13 ⟨0,-1,-3⟩ (⟨0,6,-6,0⟩,⟨6,0,0,6⟩) (⟨4,0,0,8⟩,⟨0,4,-8,0⟩) cell1185 cell566

private theorem cell1187 : basis 15 ⟨-1,-1,-3⟩ = (⟨8,0,0,-12⟩,⟨0,-16,12,0⟩) := @tick 14 ⟨-1,-1,-3⟩ (⟨4,0,0,-4⟩,⟨0,4,-20,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,12⟩) cell1100 cell1186

private theorem cell1188 : basis 16 ⟨-1,-2,-3⟩ = (⟨0,6,-4,0⟩,⟨-6,0,0,-28⟩) := @tick 15 ⟨-1,-2,-3⟩ (⟨0,12,-6,0⟩,⟨12,0,0,18⟩) (⟨8,0,0,-12⟩,⟨0,-16,12,0⟩) cell1181 cell1187

private theorem cell1189 : basis 9 ⟨1,-5,1⟩ = zeroJ := off 9 ⟨1,-5,1⟩ (by decide +kernel)

private theorem cell1190 : basis 10 ⟨1,-4,1⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨1,-4,1⟩ zeroJ (⟨0,2,-1,0⟩,⟨2,0,0,1⟩) cell1189 cell570

private theorem cell1191 : basis 11 ⟨1,-4,0⟩ = (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) := @tick 10 ⟨1,-4,0⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1176 cell1190

private theorem cell1192 : basis 12 ⟨0,-4,0⟩ = (⟨-6,0,0,-6⟩,⟨0,6,-6,0⟩) := @tick 11 ⟨0,-4,0⟩ (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) cell1105 cell1191

private theorem cell1193 : basis 13 ⟨0,-3,0⟩ = zeroJ := @tick 12 ⟨0,-3,0⟩ (⟨-6,0,0,-6⟩,⟨0,6,-6,0⟩) zeroJ cell1192 cell573

private theorem cell1194 : basis 14 ⟨0,-3,-1⟩ = (⟨0,12,0,0⟩,⟨12,0,0,0⟩) := @tick 13 ⟨0,-3,-1⟩ (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) zeroJ cell1179 cell1193

private theorem cell1195 : basis 15 ⟨-1,-3,-1⟩ = (⟨8,0,0,12⟩,⟨0,0,12,0⟩) := @tick 14 ⟨-1,-3,-1⟩ (⟨-4,0,0,-12⟩,⟨0,12,-12,0⟩) (⟨0,12,0,0⟩,⟨12,0,0,0⟩) cell1108 cell1194

private theorem cell1196 : basis 16 ⟨-1,-2,-1⟩ = (⟨-4,0,0,8⟩,⟨0,12,-8,0⟩) := @tick 15 ⟨-1,-2,-1⟩ (⟨8,0,0,12⟩,⟨0,0,12,0⟩) (⟨0,0,-8,0⟩,⟨-8,0,0,0⟩) cell1195 cell576

private theorem cell1197 : basis 17 ⟨-1,-2,-2⟩ = (⟨0,2,4,0⟩,⟨22,0,0,20⟩) := @tick 16 ⟨-1,-2,-2⟩ (⟨0,6,-4,0⟩,⟨-6,0,0,-28⟩) (⟨-4,0,0,8⟩,⟨0,12,-8,0⟩) cell1188 cell1196

private theorem cell1198 : basis 18 ⟨-2,-2,-2⟩ = (⟨21,0,0,-2⟩,⟨0,-23,42,0⟩) := @tick 17 ⟨-2,-2,-2⟩ (⟨-1,0,0,-22⟩,⟨0,11,-34,0⟩) (⟨0,2,4,0⟩,⟨22,0,0,20⟩) cell1111 cell1197

private theorem cell1199 : basis 10 ⟨1,2,-5⟩ = zeroJ := off 10 ⟨1,2,-5⟩ (by decide +kernel)

private theorem cell1200 : basis 11 ⟨1,2,-4⟩ = (⟨0,0,0,6⟩,⟨0,0,0,0⟩) := @tick 10 ⟨1,2,-4⟩ zeroJ (⟨0,5,-1,0⟩,⟨1,0,0,-1⟩) cell1199 cell580

private theorem cell1201 : basis 12 ⟨0,2,-4⟩ = (⟨0,0,6,0⟩,⟨6,0,0,0⟩) := @tick 11 ⟨0,2,-4⟩ (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) (⟨0,0,0,6⟩,⟨0,0,0,0⟩) cell1127 cell1200

private theorem cell1202 : basis 13 ⟨0,1,-4⟩ = (⟨-6,0,0,-6⟩,⟨0,-6,6,0⟩) := @tick 12 ⟨0,1,-4⟩ (⟨-6,0,0,0⟩,⟨0,0,-6,0⟩) (⟨0,0,6,0⟩,⟨6,0,0,0⟩) cell1184 cell1201

private theorem cell1203 : basis 14 ⟨0,1,-3⟩ = (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) := @tick 13 ⟨0,1,-3⟩ (⟨-6,0,0,-6⟩,⟨0,-6,6,0⟩) (⟨0,-8,4,0⟩,⟨-8,0,0,-4⟩) cell1202 cell583

private theorem cell1204 : basis 15 ⟨-1,1,-3⟩ = (⟨0,8,-12,0⟩,⟨-16,0,0,12⟩) := @tick 14 ⟨-1,1,-3⟩ (⟨0,4,4,0⟩,⟨4,0,0,20⟩) (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) cell1130 cell1203

private theorem cell1205 : basis 16 ⟨-1,0,-3⟩ = (⟨20,0,0,20⟩,⟨0,-4,-4,0⟩) := @tick 15 ⟨-1,0,-3⟩ (⟨8,0,0,-12⟩,⟨0,-16,12,0⟩) (⟨0,8,-12,0⟩,⟨-16,0,0,12⟩) cell1187 cell1204

private theorem cell1206 : basis 17 ⟨-1,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,-8,-16,0⟩) := @tick 16 ⟨-1,0,-2⟩ (⟨20,0,0,20⟩,⟨0,-4,-4,0⟩) (⟨0,-8,-8,0⟩,⟨-8,0,0,-8⟩) cell1205 cell586

private theorem cell1207 : basis 18 ⟨-2,0,-2⟩ = (⟨0,4,0,0⟩,⟨0,0,0,8⟩) := @tick 17 ⟨-2,0,-2⟩ (⟨0,12,-8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-8,-16,0⟩) cell1133 cell1206

private theorem cell1208 : basis 19 ⟨-2,-1,-2⟩ = (⟨23,0,0,4⟩,⟨0,19,8,0⟩) := @tick 18 ⟨-2,-1,-2⟩ (⟨21,0,0,-2⟩,⟨0,-23,42,0⟩) (⟨0,4,0,0⟩,⟨0,0,0,8⟩) cell1198 cell1207

private theorem cell1209 : basis 9 ⟨1,-5,3⟩ = zeroJ := off 9 ⟨1,-5,3⟩ (by decide +kernel)

private theorem cell1210 : basis 10 ⟨1,-4,3⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨1,-4,3⟩ zeroJ (⟨-2,0,0,-1⟩,⟨0,2,-1,0⟩) cell1209 cell589

private theorem cell1211 : basis 11 ⟨1,-4,2⟩ = (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) := @tick 10 ⟨1,-4,2⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1190 cell1210

private theorem cell1212 : basis 12 ⟨0,-4,2⟩ = zeroJ := @tick 11 ⟨0,-4,2⟩ (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) cell1151 cell1211

private theorem cell1213 : basis 13 ⟨0,-3,2⟩ = (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) := @tick 12 ⟨0,-3,2⟩ zeroJ (⟨8,0,0,4⟩,⟨0,-4,8,0⟩) cell1212 cell592

private theorem cell1214 : basis 14 ⟨0,-3,1⟩ = (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) := @tick 13 ⟨0,-3,1⟩ zeroJ (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) cell1193 cell1213

private theorem cell1215 : basis 15 ⟨-1,-3,1⟩ = (⟨0,8,-12,0⟩,⟨0,0,0,12⟩) := @tick 14 ⟨-1,-3,1⟩ (⟨0,12,-4,0⟩,⟨12,0,0,12⟩) (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) cell1154 cell1214

private theorem cell1216 : basis 16 ⟨-1,-2,1⟩ = (⟨0,-4,8,0⟩,⟨-12,0,0,8⟩) := @tick 15 ⟨-1,-2,1⟩ (⟨0,8,-12,0⟩,⟨0,0,0,12⟩) (⟨0,0,0,8⟩,⟨0,8,0,0⟩) cell1215 cell595

private theorem cell1217 : basis 17 ⟨-1,-2,0⟩ = (⟨-12,0,0,-12⟩,⟨0,4,-4,0⟩) := @tick 16 ⟨-1,-2,0⟩ (⟨-4,0,0,8⟩,⟨0,12,-8,0⟩) (⟨0,-4,8,0⟩,⟨-12,0,0,8⟩) cell1196 cell1216

private theorem cell1218 : basis 18 ⟨-2,-2,0⟩ = (⟨0,4,-24,0⟩,⟨-20,0,0,8⟩) := @tick 17 ⟨-2,-2,0⟩ (⟨0,2,2,0⟩,⟨-10,0,0,10⟩) (⟨-12,0,0,-12⟩,⟨0,4,-4,0⟩) cell1157 cell1217

private theorem cell1219 : basis 19 ⟨-2,-1,0⟩ = (⟨0,-20,0,0⟩,⟨-28,0,0,0⟩) := @tick 18 ⟨-2,-1,0⟩ (⟨0,4,-24,0⟩,⟨-20,0,0,8⟩) zeroJ cell1218 cell598

private theorem cell1220 : basis 20 ⟨-2,-1,-1⟩ = (⟨19,0,0,-20⟩,⟨0,27,-28,0⟩) := @tick 19 ⟨-2,-1,-1⟩ (⟨23,0,0,4⟩,⟨0,19,8,0⟩) (⟨0,-20,0,0⟩,⟨-28,0,0,0⟩) cell1208 cell1219

private theorem cell1221 : basis 21 ⟨-3,-1,-1⟩ = (⟨0,22,-1,0⟩,⟨10,0,0,55⟩) := @tick 20 ⟨-3,-1,-1⟩ (⟨0,6,16,0⟩,⟨-70,0,0,-80⟩) (⟨19,0,0,-20⟩,⟨0,27,-28,0⟩) cell1165 cell1220

private theorem cell1222 : basis 14 ⟨-6,3,-3⟩ = zeroJ := off 14 ⟨-6,3,-3⟩ (by decide +kernel)

private theorem cell1223 : basis 11 ⟨-5,4,-4⟩ = zeroJ := off 11 ⟨-5,4,-4⟩ (by decide +kernel)

private theorem cell1224 : basis 10 ⟨-3,4,-5⟩ = zeroJ := off 10 ⟨-3,4,-5⟩ (by decide +kernel)

private theorem cell1225 : basis 11 ⟨-3,4,-4⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 10 ⟨-3,4,-4⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell1224 cell601

private theorem cell1226 : basis 12 ⟨-4,4,-4⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 11 ⟨-4,4,-4⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell1223 cell1225

private theorem cell1227 : basis 13 ⟨-4,3,-4⟩ = (⟨0,2,-1,0⟩,⟨-4,0,0,-1⟩) := @tick 12 ⟨-4,3,-4⟩ (⟨0,0,2,0⟩,⟨0,0,0,4⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell1117 cell1226

private theorem cell1228 : basis 14 ⟨-4,3,-3⟩ = (⟨0,1,-8,0⟩,⟨-3,0,0,-12⟩) := @tick 13 ⟨-4,3,-3⟩ (⟨0,2,-1,0⟩,⟨-4,0,0,-1⟩) (⟨-4,0,0,-4⟩,⟨0,-8,4,0⟩) cell1227 cell604

private theorem cell1229 : basis 15 ⟨-5,3,-3⟩ = (⟨0,0,0,9⟩,⟨0,0,-15,0⟩) := @tick 14 ⟨-5,3,-3⟩ zeroJ (⟨0,1,-8,0⟩,⟨-3,0,0,-12⟩) cell1222 cell1228

private theorem cell1230 : basis 16 ⟨-5,2,-3⟩ = (⟨0,-2,9,0⟩,⟨10,0,0,15⟩) := @tick 15 ⟨-5,2,-3⟩ (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) (⟨0,0,0,9⟩,⟨0,0,-15,0⟩) cell1120 cell1229

private theorem cell1231 : basis 14 ⟨-6,3,-1⟩ = zeroJ := off 14 ⟨-6,3,-1⟩ (by decide +kernel)

private theorem cell1232 : basis 15 ⟨-5,3,-1⟩ = (⟨0,0,-6,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,3,-1⟩ zeroJ (⟨0,0,0,-6⟩,⟨0,-4,6,0⟩) cell1231 cell608

private theorem cell1233 : basis 16 ⟨-5,2,-1⟩ = (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) := @tick 15 ⟨-5,2,-1⟩ (⟨0,0,0,4⟩,⟨0,0,-20,0⟩) (⟨0,0,-6,0⟩,⟨0,0,0,-10⟩) cell1123 cell1232

private theorem cell1234 : basis 17 ⟨-5,2,-2⟩ = (⟨0,7,2,0⟩,⟨-5,0,0,-10⟩) := @tick 16 ⟨-5,2,-2⟩ (⟨0,-2,9,0⟩,⟨10,0,0,15⟩) (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) cell1230 cell1233

private theorem cell1235 : basis 10 ⟨-1,4,-5⟩ = zeroJ := off 10 ⟨-1,4,-5⟩ (by decide +kernel)

private theorem cell1236 : basis 11 ⟨-1,4,-4⟩ = (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) := @tick 10 ⟨-1,4,-4⟩ zeroJ (⟨0,3,0,0⟩,⟨-3,0,0,0⟩) cell1235 cell610

private theorem cell1237 : basis 12 ⟨-2,4,-4⟩ = (⟨0,1,3,0⟩,⟨-1,0,0,3⟩) := @tick 11 ⟨-2,4,-4⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) cell1225 cell1236

private theorem cell1238 : basis 13 ⟨-2,3,-4⟩ = (⟨-2,0,0,-2⟩,⟨0,-10,2,0⟩) := @tick 12 ⟨-2,3,-4⟩ (⟨-2,0,0,0⟩,⟨0,-4,-6,0⟩) (⟨0,1,3,0⟩,⟨-1,0,0,3⟩) cell1128 cell1237

private theorem cell1239 : basis 14 ⟨-2,3,-3⟩ = (⟨0,0,0,-12⟩,⟨0,-8,20,0⟩) := @tick 13 ⟨-2,3,-3⟩ (⟨-2,0,0,-2⟩,⟨0,-10,2,0⟩) (⟨0,-8,4,0⟩,⟨16,0,0,4⟩) cell1238 cell613

private theorem cell1240 : basis 15 ⟨-3,3,-3⟩ = (⟨0,-7,-12,0⟩,⟨9,0,0,-28⟩) := @tick 14 ⟨-3,3,-3⟩ (⟨0,1,-8,0⟩,⟨-3,0,0,-12⟩) (⟨0,0,0,-12⟩,⟨0,-8,20,0⟩) cell1228 cell1239

private theorem cell1241 : basis 16 ⟨-3,2,-3⟩ = (⟨6,0,0,5⟩,⟨0,30,-19,0⟩) := @tick 15 ⟨-3,2,-3⟩ (⟨6,0,0,0⟩,⟨0,6,24,0⟩) (⟨0,-7,-12,0⟩,⟨9,0,0,-28⟩) cell1131 cell1240

private theorem cell1242 : basis 17 ⟨-3,2,-2⟩ = (⟨1,0,0,22⟩,⟨0,11,-34,0⟩) := @tick 16 ⟨-3,2,-2⟩ (⟨6,0,0,5⟩,⟨0,30,-19,0⟩) (⟨0,12,-10,0⟩,⟨-12,0,0,-22⟩) cell1241 cell616

private theorem cell1243 : basis 18 ⟨-4,2,-2⟩ = (⟨0,9,23,0⟩,⟨5,0,0,45⟩) := @tick 17 ⟨-4,2,-2⟩ (⟨0,7,2,0⟩,⟨-5,0,0,-10⟩) (⟨1,0,0,22⟩,⟨0,11,-34,0⟩) cell1234 cell1242

private theorem cell1244 : basis 19 ⟨-4,1,-2⟩ = (⟨-20,0,0,-14⟩,⟨0,20,50,0⟩) := @tick 18 ⟨-4,1,-2⟩ (⟨0,0,0,20⟩,⟨0,20,0,0⟩) (⟨0,9,23,0⟩,⟨5,0,0,45⟩) cell1134 cell1243

private theorem cell1245 : basis 14 ⟨-6,3,1⟩ = zeroJ := off 14 ⟨-6,3,1⟩ (by decide +kernel)

private theorem cell1246 : basis 15 ⟨-5,3,1⟩ = (⟨0,0,0,6⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,3,1⟩ zeroJ (⟨0,6,0,0⟩,⟨-6,0,0,-4⟩) cell1245 cell620

private theorem cell1247 : basis 16 ⟨-5,2,1⟩ = (⟨0,-4,6,0⟩,⟨20,0,0,10⟩) := @tick 15 ⟨-5,2,1⟩ (⟨0,0,-4,0⟩,⟨0,0,0,-20⟩) (⟨0,0,0,6⟩,⟨0,0,-10,0⟩) cell1160 cell1246

private theorem cell1248 : basis 17 ⟨-5,2,0⟩ = (⟨-10,0,0,-10⟩,⟨0,-30,30,0⟩) := @tick 16 ⟨-5,2,0⟩ (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) (⟨0,-4,6,0⟩,⟨20,0,0,10⟩) cell1233 cell1247

private theorem cell1249 : basis 18 ⟨-4,2,0⟩ = zeroJ := @tick 17 ⟨-4,2,0⟩ (⟨-10,0,0,-10⟩,⟨0,-30,30,0⟩) (⟨0,2,2,0⟩,⟨10,0,0,-10⟩) cell1248 cell623

private theorem cell1250 : basis 19 ⟨-4,1,0⟩ = (⟨0,16,0,0⟩,⟨-80,0,0,0⟩) := @tick 18 ⟨-4,1,0⟩ (⟨0,16,0,0⟩,⟨0,0,0,80⟩) zeroJ cell1163 cell1249

private theorem cell1251 : basis 20 ⟨-4,1,-1⟩ = (⟨-6,0,0,16⟩,⟨0,70,-80,0⟩) := @tick 19 ⟨-4,1,-1⟩ (⟨-20,0,0,-14⟩,⟨0,20,50,0⟩) (⟨0,16,0,0⟩,⟨-80,0,0,0⟩) cell1244 cell1250

private theorem cell1252 : basis 10 ⟨1,4,-5⟩ = zeroJ := off 10 ⟨1,4,-5⟩ (by decide +kernel)

private theorem cell1253 : basis 11 ⟨1,4,-4⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,-3⟩) := @tick 10 ⟨1,4,-4⟩ zeroJ (⟨-3,0,0,0⟩,⟨0,-3,0,0⟩) cell1252 cell625

private theorem cell1254 : basis 12 ⟨0,4,-4⟩ = (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) := @tick 11 ⟨0,4,-4⟩ (⟨0,0,0,3⟩,⟨0,0,-3,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,-3⟩) cell1236 cell1253

private theorem cell1255 : basis 13 ⟨0,3,-4⟩ = (⟨0,6,0,0⟩,⟨6,0,0,0⟩) := @tick 12 ⟨0,3,-4⟩ (⟨0,0,6,0⟩,⟨6,0,0,0⟩) (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) cell1201 cell1254

private theorem cell1256 : basis 14 ⟨0,3,-3⟩ = (⟨0,6,12,0⟩,⟨6,0,0,12⟩) := @tick 13 ⟨0,3,-3⟩ (⟨0,6,0,0⟩,⟨6,0,0,0⟩) (⟨12,0,0,0⟩,⟨0,12,0,0⟩) cell1255 cell628

private theorem cell1257 : basis 15 ⟨-1,3,-3⟩ = (⟨12,0,0,-6⟩,⟨0,12,18,0⟩) := @tick 14 ⟨-1,3,-3⟩ (⟨0,0,0,-12⟩,⟨0,-8,20,0⟩) (⟨0,6,12,0⟩,⟨6,0,0,12⟩) cell1239 cell1256

private theorem cell1258 : basis 16 ⟨-1,2,-3⟩ = (⟨0,-4,6,0⟩,⟨-28,0,0,-6⟩) := @tick 15 ⟨-1,2,-3⟩ (⟨0,8,-12,0⟩,⟨-16,0,0,12⟩) (⟨12,0,0,-6⟩,⟨0,12,18,0⟩) cell1204 cell1257

private theorem cell1259 : basis 17 ⟨-1,2,-2⟩ = (⟨0,2,4,0⟩,⟨-22,0,0,-20⟩) := @tick 16 ⟨-1,2,-2⟩ (⟨0,-4,6,0⟩,⟨-28,0,0,-6⟩) (⟨8,0,0,-4⟩,⟨0,-8,12,0⟩) cell1258 cell631

private theorem cell1260 : basis 18 ⟨-2,2,-2⟩ = (⟨-21,0,0,-2⟩,⟨0,-23,-42,0⟩) := @tick 17 ⟨-2,2,-2⟩ (⟨1,0,0,22⟩,⟨0,11,-34,0⟩) (⟨0,2,4,0⟩,⟨-22,0,0,-20⟩) cell1242 cell1259

private theorem cell1261 : basis 19 ⟨-2,1,-2⟩ = (⟨0,4,-23,0⟩,⟨-8,0,0,19⟩) := @tick 18 ⟨-2,1,-2⟩ (⟨0,4,0,0⟩,⟨0,0,0,8⟩) (⟨-21,0,0,-2⟩,⟨0,-23,-42,0⟩) cell1207 cell1260

private theorem cell1262 : basis 20 ⟨-2,1,-1⟩ = (⟨0,-19,-20,0⟩,⟨-27,0,0,-28⟩) := @tick 19 ⟨-2,1,-1⟩ (⟨0,4,-23,0⟩,⟨-8,0,0,19⟩) (⟨0,0,0,-20⟩,⟨0,0,28,0⟩) cell1261 cell634

private theorem cell1263 : basis 21 ⟨-3,1,-1⟩ = (⟨-22,0,0,1⟩,⟨0,-10,-55,0⟩) := @tick 20 ⟨-3,1,-1⟩ (⟨-6,0,0,16⟩,⟨0,70,-80,0⟩) (⟨0,-19,-20,0⟩,⟨-27,0,0,-28⟩) cell1251 cell1262

private theorem cell1264 : basis 22 ⟨-3,0,-1⟩ = (⟨0,21,-21,0⟩,⟨-45,0,0,45⟩) := @tick 21 ⟨-3,0,-1⟩ (⟨0,22,-1,0⟩,⟨10,0,0,55⟩) (⟨-22,0,0,1⟩,⟨0,-10,-55,0⟩) cell1221 cell1263

private theorem cell1265 : basis 14 ⟨-6,-3,3⟩ = zeroJ := off 14 ⟨-6,-3,3⟩ (by decide +kernel)

private theorem cell1266 : basis 11 ⟨-5,-4,4⟩ = zeroJ := off 11 ⟨-5,-4,4⟩ (by decide +kernel)

private theorem cell1267 : basis 10 ⟨-3,-4,5⟩ = zeroJ := off 10 ⟨-3,-4,5⟩ (by decide +kernel)

private theorem cell1268 : basis 11 ⟨-3,-4,4⟩ = (⟨0,1,0,0⟩,⟨1,0,0,0⟩) := @tick 10 ⟨-3,-4,4⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) zeroJ cell1139 cell1267

private theorem cell1269 : basis 12 ⟨-4,-4,4⟩ = (⟨0,0,0,1⟩,⟨0,0,1,0⟩) := @tick 11 ⟨-4,-4,4⟩ zeroJ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) cell1266 cell1268

private theorem cell1270 : basis 13 ⟨-4,-3,4⟩ = (⟨-1,0,0,2⟩,⟨0,1,4,0⟩) := @tick 12 ⟨-4,-3,4⟩ (⟨0,0,0,1⟩,⟨0,0,1,0⟩) (⟨0,0,-2,0⟩,⟨0,0,0,4⟩) cell1269 cell638

private theorem cell1271 : basis 14 ⟨-4,-3,3⟩ = (⟨0,-8,1,0⟩,⟨-12,0,0,-3⟩) := @tick 13 ⟨-4,-3,3⟩ (⟨0,-4,-4,0⟩,⟨-4,0,0,8⟩) (⟨-1,0,0,2⟩,⟨0,1,4,0⟩) cell1142 cell1270

private theorem cell1272 : basis 15 ⟨-5,-3,3⟩ = (⟨0,0,0,-9⟩,⟨0,0,-15,0⟩) := @tick 14 ⟨-5,-3,3⟩ zeroJ (⟨0,-8,1,0⟩,⟨-12,0,0,-3⟩) cell1265 cell1271

private theorem cell1273 : basis 14 ⟨-6,-1,3⟩ = zeroJ := off 14 ⟨-6,-1,3⟩ (by decide +kernel)

private theorem cell1274 : basis 15 ⟨-5,-1,3⟩ = (⟨0,0,2,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,-1,3⟩ zeroJ (⟨4,0,0,-2⟩,⟨0,-8,2,0⟩) cell1273 cell642

private theorem cell1275 : basis 16 ⟨-5,-2,3⟩ = (⟨9,0,0,-2⟩,⟨0,-15,-10,0⟩) := @tick 15 ⟨-5,-2,3⟩ (⟨0,0,0,-9⟩,⟨0,0,-15,0⟩) (⟨0,0,2,0⟩,⟨0,0,0,-10⟩) cell1272 cell1274

private theorem cell1276 : basis 17 ⟨-5,-2,2⟩ = (⟨0,2,7,0⟩,⟨-10,0,0,-5⟩) := @tick 16 ⟨-5,-2,2⟩ (⟨0,6,-4,0⟩,⟨10,0,0,20⟩) (⟨9,0,0,-2⟩,⟨0,-15,-10,0⟩) cell1147 cell1275

private theorem cell1277 : basis 10 ⟨-1,-4,5⟩ = zeroJ := off 10 ⟨-1,-4,5⟩ (by decide +kernel)

private theorem cell1278 : basis 11 ⟨-1,-4,4⟩ = (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) := @tick 10 ⟨-1,-4,4⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) zeroJ cell1150 cell1277

private theorem cell1279 : basis 12 ⟨-2,-4,4⟩ = (⟨0,1,-3,0⟩,⟨1,0,0,3⟩) := @tick 11 ⟨-2,-4,4⟩ (⟨0,1,0,0⟩,⟨1,0,0,0⟩) (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) cell1268 cell1278

private theorem cell1280 : basis 13 ⟨-2,-3,4⟩ = (⟨0,-2,-2,0⟩,⟨-2,0,0,10⟩) := @tick 12 ⟨-2,-3,4⟩ (⟨0,1,-3,0⟩,⟨1,0,0,3⟩) (⟨-2,0,0,0⟩,⟨0,4,-6,0⟩) cell1279 cell645

private theorem cell1281 : basis 14 ⟨-2,-3,3⟩ = (⟨12,0,0,0⟩,⟨0,-20,8,0⟩) := @tick 13 ⟨-2,-3,3⟩ (⟨4,0,0,-8⟩,⟨0,-4,-16,0⟩) (⟨0,-2,-2,0⟩,⟨-2,0,0,10⟩) cell1153 cell1280

private theorem cell1282 : basis 15 ⟨-3,-3,3⟩ = (⟨0,-7,12,0⟩,⟨-9,0,0,-28⟩) := @tick 14 ⟨-3,-3,3⟩ (⟨0,-8,1,0⟩,⟨-12,0,0,-3⟩) (⟨12,0,0,0⟩,⟨0,-20,8,0⟩) cell1271 cell1281

private theorem cell1283 : basis 16 ⟨-3,-2,3⟩ = (⟨0,5,6,0⟩,⟨19,0,0,-30⟩) := @tick 15 ⟨-3,-2,3⟩ (⟨0,-7,12,0⟩,⟨-9,0,0,-28⟩) (⟨6,0,0,0⟩,⟨0,-6,24,0⟩) cell1282 cell648

private theorem cell1284 : basis 17 ⟨-3,-2,2⟩ = (⟨-22,0,0,-1⟩,⟨0,34,-11,0⟩) := @tick 16 ⟨-3,-2,2⟩ (⟨-10,0,0,12⟩,⟨0,22,12,0⟩) (⟨0,5,6,0⟩,⟨19,0,0,-30⟩) cell1156 cell1283

private theorem cell1285 : basis 18 ⟨-4,-2,2⟩ = (⟨0,9,-23,0⟩,⟨-5,0,0,45⟩) := @tick 17 ⟨-4,-2,2⟩ (⟨0,2,7,0⟩,⟨-10,0,0,-5⟩) (⟨-22,0,0,-1⟩,⟨0,34,-11,0⟩) cell1276 cell1284

private theorem cell1286 : basis 14 ⟨-6,1,3⟩ = zeroJ := off 14 ⟨-6,1,3⟩ (by decide +kernel)

private theorem cell1287 : basis 15 ⟨-5,1,3⟩ = (⟨0,0,0,2⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,1,3⟩ zeroJ (⟨0,4,2,0⟩,⟨-8,0,0,-2⟩) cell1286 cell652

private theorem cell1288 : basis 16 ⟨-5,0,3⟩ = (⟨0,2,2,0⟩,⟨10,0,0,10⟩) := @tick 15 ⟨-5,0,3⟩ (⟨0,0,2,0⟩,⟨0,0,0,-10⟩) (⟨0,0,0,2⟩,⟨0,0,-10,0⟩) cell1274 cell1287

private theorem cell1289 : basis 17 ⟨-5,0,2⟩ = (⟨0,0,0,0⟩,⟨0,-40,20,0⟩) := @tick 16 ⟨-5,0,2⟩ (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) (⟨0,2,2,0⟩,⟨10,0,0,10⟩) cell1161 cell1288

private theorem cell1290 : basis 18 ⟨-4,0,2⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨-4,0,2⟩ (⟨0,0,0,0⟩,⟨0,-40,20,0⟩) (⟨0,-8,12,0⟩,⟨0,0,0,0⟩) cell1289 cell655

private theorem cell1291 : basis 19 ⟨-4,-1,2⟩ = (⟨0,-14,-20,0⟩,⟨-50,0,0,-20⟩) := @tick 18 ⟨-4,-1,2⟩ (⟨0,9,-23,0⟩,⟨-5,0,0,45⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell1285 cell1290

private theorem cell1292 : basis 20 ⟨-4,-1,1⟩ = (⟨-16,0,0,6⟩,⟨0,80,-70,0⟩) := @tick 19 ⟨-4,-1,1⟩ (⟨0,0,0,16⟩,⟨0,0,80,0⟩) (⟨0,-14,-20,0⟩,⟨-50,0,0,-20⟩) cell1164 cell1291

private theorem cell1293 : basis 10 ⟨1,-4,5⟩ = zeroJ := off 10 ⟨1,-4,5⟩ (by decide +kernel)

private theorem cell1294 : basis 11 ⟨1,-4,4⟩ = (⟨0,-3,0,0⟩,⟨-3,0,0,0⟩) := @tick 10 ⟨1,-4,4⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) zeroJ cell1210 cell1293

private theorem cell1295 : basis 12 ⟨0,-4,4⟩ = (⟨-3,0,0,-3⟩,⟨0,3,-3,0⟩) := @tick 11 ⟨0,-4,4⟩ (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) (⟨0,-3,0,0⟩,⟨-3,0,0,0⟩) cell1278 cell1294

private theorem cell1296 : basis 13 ⟨0,-3,4⟩ = (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) := @tick 12 ⟨0,-3,4⟩ (⟨-3,0,0,-3⟩,⟨0,3,-3,0⟩) (⟨0,0,-6,0⟩,⟨-6,0,0,0⟩) cell1295 cell658

private theorem cell1297 : basis 14 ⟨0,-3,3⟩ = (⟨0,12,6,0⟩,⟨12,0,0,6⟩) := @tick 13 ⟨0,-3,3⟩ (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) cell1213 cell1296

private theorem cell1298 : basis 15 ⟨-1,-3,3⟩ = (⟨12,0,0,6⟩,⟨0,-12,18,0⟩) := @tick 14 ⟨-1,-3,3⟩ (⟨12,0,0,0⟩,⟨0,-20,8,0⟩) (⟨0,12,6,0⟩,⟨12,0,0,6⟩) cell1281 cell1297

private theorem cell1299 : basis 16 ⟨-1,-2,3⟩ = (⟨6,0,0,-4⟩,⟨0,6,28,0⟩) := @tick 15 ⟨-1,-2,3⟩ (⟨12,0,0,6⟩,⟨0,-12,18,0⟩) (⟨0,8,12,0⟩,⟨16,0,0,12⟩) cell1298 cell661

private theorem cell1300 : basis 17 ⟨-1,-2,2⟩ = (⟨0,4,2,0⟩,⟨-20,0,0,-22⟩) := @tick 16 ⟨-1,-2,2⟩ (⟨0,-4,8,0⟩,⟨-12,0,0,8⟩) (⟨6,0,0,-4⟩,⟨0,6,28,0⟩) cell1216 cell1299

private theorem cell1301 : basis 18 ⟨-2,-2,2⟩ = (⟨-21,0,0,2⟩,⟨0,23,-42,0⟩) := @tick 17 ⟨-2,-2,2⟩ (⟨-22,0,0,-1⟩,⟨0,34,-11,0⟩) (⟨0,4,2,0⟩,⟨-20,0,0,-22⟩) cell1284 cell1300

private theorem cell1302 : basis 19 ⟨-2,-1,2⟩ = (⟨-23,0,0,4⟩,⟨0,-19,8,0⟩) := @tick 18 ⟨-2,-1,2⟩ (⟨-21,0,0,2⟩,⟨0,23,-42,0⟩) (⟨0,4,0,0⟩,⟨0,0,0,8⟩) cell1301 cell664

private theorem cell1303 : basis 20 ⟨-2,-1,1⟩ = (⟨0,-20,-19,0⟩,⟨-28,0,0,-27⟩) := @tick 19 ⟨-2,-1,1⟩ (⟨0,-20,0,0⟩,⟨-28,0,0,0⟩) (⟨-23,0,0,4⟩,⟨0,-19,8,0⟩) cell1219 cell1302

private theorem cell1304 : basis 21 ⟨-3,-1,1⟩ = (⟨-22,0,0,-1⟩,⟨0,10,-55,0⟩) := @tick 20 ⟨-3,-1,1⟩ (⟨-16,0,0,6⟩,⟨0,80,-70,0⟩) (⟨0,-20,-19,0⟩,⟨-28,0,0,-27⟩) cell1292 cell1303

private theorem cell1305 : basis 14 ⟨-6,3,3⟩ = zeroJ := off 14 ⟨-6,3,3⟩ (by decide +kernel)

private theorem cell1306 : basis 15 ⟨-5,3,3⟩ = (⟨0,0,-9,0⟩,⟨0,0,0,-15⟩) := @tick 14 ⟨-5,3,3⟩ zeroJ (⟨-8,0,0,-1⟩,⟨0,-12,3,0⟩) cell1305 cell668

private theorem cell1307 : basis 16 ⟨-5,2,3⟩ = (⟨-2,0,0,9⟩,⟨0,-10,-15,0⟩) := @tick 15 ⟨-5,2,3⟩ (⟨0,0,0,2⟩,⟨0,0,-10,0⟩) (⟨0,0,-9,0⟩,⟨0,0,0,-15⟩) cell1287 cell1306

private theorem cell1308 : basis 17 ⟨-5,2,2⟩ = (⟨0,2,7,0⟩,⟨10,0,0,5⟩) := @tick 16 ⟨-5,2,2⟩ (⟨0,-4,6,0⟩,⟨20,0,0,10⟩) (⟨-2,0,0,9⟩,⟨0,-10,-15,0⟩) cell1247 cell1307

private theorem cell1309 : basis 18 ⟨-4,2,2⟩ = (⟨0,9,23,0⟩,⟨5,0,0,45⟩) := @tick 17 ⟨-4,2,2⟩ (⟨0,2,7,0⟩,⟨10,0,0,5⟩) (⟨22,0,0,1⟩,⟨0,34,-11,0⟩) cell1308 cell671

private theorem cell1310 : basis 19 ⟨-4,1,2⟩ = (⟨20,0,0,-14⟩,⟨0,-20,50,0⟩) := @tick 18 ⟨-4,1,2⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,9,23,0⟩,⟨5,0,0,45⟩) cell1290 cell1309

private theorem cell1311 : basis 20 ⟨-4,1,1⟩ = (⟨0,16,6,0⟩,⟨-80,0,0,-70⟩) := @tick 19 ⟨-4,1,1⟩ (⟨0,16,0,0⟩,⟨-80,0,0,0⟩) (⟨20,0,0,-14⟩,⟨0,-20,50,0⟩) cell1250 cell1310

private theorem cell1312 : basis 21 ⟨-3,1,1⟩ = (⟨0,22,1,0⟩,⟨-10,0,0,55⟩) := @tick 20 ⟨-3,1,1⟩ (⟨0,16,6,0⟩,⟨-80,0,0,-70⟩) (⟨20,0,0,-19⟩,⟨0,28,-27,0⟩) cell1311 cell674

private theorem cell1313 : basis 22 ⟨-3,0,1⟩ = (⟨-21,0,0,21⟩,⟨0,-45,45,0⟩) := @tick 21 ⟨-3,0,1⟩ (⟨-22,0,0,-1⟩,⟨0,10,-55,0⟩) (⟨0,22,1,0⟩,⟨-10,0,0,55⟩) cell1304 cell1312

private theorem cell1314 : basis 23 ⟨-3,0,0⟩ = (⟨0,0,0,0⟩,⟨-90,0,0,-90⟩) := @tick 22 ⟨-3,0,0⟩ (⟨0,21,-21,0⟩,⟨-45,0,0,45⟩) (⟨-21,0,0,21⟩,⟨0,-45,45,0⟩) cell1264 cell1313

private theorem cell1315 : basis 10 ⟨3,-4,-5⟩ = zeroJ := off 10 ⟨3,-4,-5⟩ (by decide +kernel)

private theorem cell1316 : basis 9 ⟨3,-5,-3⟩ = zeroJ := off 9 ⟨3,-5,-3⟩ (by decide +kernel)

private theorem cell1317 : basis 10 ⟨3,-4,-3⟩ = (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) := @tick 9 ⟨3,-4,-3⟩ zeroJ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) cell1316 cell676

private theorem cell1318 : basis 11 ⟨3,-4,-4⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 10 ⟨3,-4,-4⟩ zeroJ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) cell1315 cell1317

private theorem cell1319 : basis 12 ⟨2,-4,-4⟩ = (⟨0,3,-1,0⟩,⟨3,0,0,1⟩) := @tick 11 ⟨2,-4,-4⟩ (⟨0,0,3,0⟩,⟨0,0,0,-3⟩) (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell1169 cell1318

private theorem cell1320 : basis 10 ⟨3,-2,-5⟩ = zeroJ := off 10 ⟨3,-2,-5⟩ (by decide +kernel)

private theorem cell1321 : basis 11 ⟨3,-2,-4⟩ = (⟨0,0,4,0⟩,⟨0,0,0,-2⟩) := @tick 10 ⟨3,-2,-4⟩ zeroJ (⟨1,0,0,3⟩,⟨0,-1,1,0⟩) cell1320 cell679

private theorem cell1322 : basis 12 ⟨2,-2,-4⟩ = (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) := @tick 11 ⟨2,-2,-4⟩ (⟨0,0,0,6⟩,⟨0,0,0,0⟩) (⟨0,0,4,0⟩,⟨0,0,0,-2⟩) cell1172 cell1321

private theorem cell1323 : basis 13 ⟨2,-3,-4⟩ = (⟨0,2,-10,0⟩,⟨2,0,0,2⟩) := @tick 12 ⟨2,-3,-4⟩ (⟨0,3,-1,0⟩,⟨3,0,0,1⟩) (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) cell1319 cell1322

private theorem cell1324 : basis 9 ⟨3,-5,-1⟩ = zeroJ := off 9 ⟨3,-5,-1⟩ (by decide +kernel)

private theorem cell1325 : basis 10 ⟨3,-4,-1⟩ = (⟨0,0,0,3⟩,⟨0,0,3,0⟩) := @tick 9 ⟨3,-4,-1⟩ zeroJ (⟨0,3,0,0⟩,⟨3,0,0,0⟩) cell1324 cell681

private theorem cell1326 : basis 11 ⟨3,-4,-2⟩ = (⟨0,1,3,0⟩,⟨1,0,0,-3⟩) := @tick 10 ⟨3,-4,-2⟩ (⟨0,0,1,0⟩,⟨0,0,0,-1⟩) (⟨0,0,0,3⟩,⟨0,0,3,0⟩) cell1317 cell1325

private theorem cell1327 : basis 12 ⟨2,-4,-2⟩ = (⟨-6,0,0,-2⟩,⟨0,6,-2,0⟩) := @tick 11 ⟨2,-4,-2⟩ (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) (⟨0,1,3,0⟩,⟨1,0,0,-3⟩) cell1177 cell1326

private theorem cell1328 : basis 13 ⟨2,-3,-2⟩ = (⟨-4,0,0,-16⟩,⟨0,4,-8,0⟩) := @tick 12 ⟨2,-3,-2⟩ (⟨-6,0,0,-2⟩,⟨0,6,-2,0⟩) (⟨0,-12,4,0⟩,⟨-4,0,0,-4⟩) cell1327 cell684

private theorem cell1329 : basis 14 ⟨2,-3,-3⟩ = (⟨0,-8,-20,0⟩,⟨0,0,0,12⟩) := @tick 13 ⟨2,-3,-3⟩ (⟨0,2,-10,0⟩,⟨2,0,0,2⟩) (⟨-4,0,0,-16⟩,⟨0,4,-8,0⟩) cell1323 cell1328

private theorem cell1330 : basis 15 ⟨1,-3,-3⟩ = (⟨18,0,0,12⟩,⟨0,-6,12,0⟩) := @tick 14 ⟨1,-3,-3⟩ (⟨6,0,0,-12⟩,⟨0,6,-12,0⟩) (⟨0,-8,-20,0⟩,⟨0,0,0,12⟩) cell1180 cell1329

private theorem cell1331 : basis 10 ⟨3,0,-5⟩ = zeroJ := off 10 ⟨3,0,-5⟩ (by decide +kernel)

private theorem cell1332 : basis 11 ⟨3,0,-4⟩ = (⟨0,0,0,6⟩,⟨0,0,0,0⟩) := @tick 10 ⟨3,0,-4⟩ zeroJ (⟨0,3,-3,0⟩,⟨1,0,0,-1⟩) cell1331 cell687

private theorem cell1333 : basis 12 ⟨2,0,-4⟩ = (⟨0,0,6,0⟩,⟨6,0,0,0⟩) := @tick 11 ⟨2,0,-4⟩ (⟨0,0,0,0⟩,⟨0,0,0,-6⟩) (⟨0,0,0,6⟩,⟨0,0,0,0⟩) cell1183 cell1332

private theorem cell1334 : basis 13 ⟨2,-1,-4⟩ = (⟨-2,0,0,-6⟩,⟨0,-2,6,0⟩) := @tick 12 ⟨2,-1,-4⟩ (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) (⟨0,0,6,0⟩,⟨6,0,0,0⟩) cell1322 cell1333

private theorem cell1335 : basis 14 ⟨2,-1,-3⟩ = (⟨4,0,0,-20⟩,⟨0,4,-4,0⟩) := @tick 13 ⟨2,-1,-3⟩ (⟨-2,0,0,-6⟩,⟨0,-2,6,0⟩) (⟨0,-8,12,0⟩,⟨0,0,0,-4⟩) cell1334 cell690

private theorem cell1336 : basis 15 ⟨1,-1,-3⟩ = (⟨0,12,-16,0⟩,⟨-12,0,0,8⟩) := @tick 14 ⟨1,-1,-3⟩ (⟨0,0,12,0⟩,⟨0,0,0,12⟩) (⟨4,0,0,-20⟩,⟨0,4,-4,0⟩) cell1186 cell1335

private theorem cell1337 : basis 16 ⟨1,-2,-3⟩ = (⟨6,0,0,28⟩,⟨0,6,-4,0⟩) := @tick 15 ⟨1,-2,-3⟩ (⟨18,0,0,12⟩,⟨0,-6,12,0⟩) (⟨0,12,-16,0⟩,⟨-12,0,0,8⟩) cell1330 cell1336

private theorem cell1338 : basis 9 ⟨3,-5,1⟩ = zeroJ := off 9 ⟨3,-5,1⟩ (by decide +kernel)

private theorem cell1339 : basis 10 ⟨3,-4,1⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) := @tick 9 ⟨3,-4,1⟩ zeroJ (⟨-3,0,0,0⟩,⟨0,3,0,0⟩) cell1338 cell692

private theorem cell1340 : basis 11 ⟨3,-4,0⟩ = (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) := @tick 10 ⟨3,-4,0⟩ (⟨0,0,0,3⟩,⟨0,0,3,0⟩) (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) cell1325 cell1339

private theorem cell1341 : basis 12 ⟨2,-4,0⟩ = zeroJ := @tick 11 ⟨2,-4,0⟩ (⟨0,-3,3,0⟩,⟨-3,0,0,-3⟩) (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) cell1191 cell1340

private theorem cell1342 : basis 13 ⟨2,-3,0⟩ = (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) := @tick 12 ⟨2,-3,0⟩ zeroJ (⟨12,0,0,0⟩,⟨0,-8,4,0⟩) cell1341 cell695

private theorem cell1343 : basis 14 ⟨2,-3,-1⟩ = (⟨12,0,0,-12⟩,⟨0,-4,-12,0⟩) := @tick 13 ⟨2,-3,-1⟩ (⟨-4,0,0,-16⟩,⟨0,4,-8,0⟩) (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) cell1328 cell1342

private theorem cell1344 : basis 15 ⟨1,-3,-1⟩ = (⟨0,12,0,0⟩,⟨12,0,0,8⟩) := @tick 14 ⟨1,-3,-1⟩ (⟨0,12,0,0⟩,⟨12,0,0,0⟩) (⟨12,0,0,-12⟩,⟨0,-4,-12,0⟩) cell1194 cell1343

private theorem cell1345 : basis 16 ⟨1,-2,-1⟩ = (⟨0,12,-8,0⟩,⟨4,0,0,-8⟩) := @tick 15 ⟨1,-2,-1⟩ (⟨0,12,0,0⟩,⟨12,0,0,8⟩) (⟨0,0,0,-8⟩,⟨0,-8,0,0⟩) cell1344 cell698

private theorem cell1346 : basis 17 ⟨1,-2,-2⟩ = (⟨-22,0,0,20⟩,⟨0,2,-4,0⟩) := @tick 16 ⟨1,-2,-2⟩ (⟨6,0,0,28⟩,⟨0,6,-4,0⟩) (⟨0,12,-8,0⟩,⟨4,0,0,-8⟩) cell1337 cell1345

private theorem cell1347 : basis 18 ⟨0,-2,-2⟩ = (⟨0,6,-2,0⟩,⟨2,0,0,6⟩) := @tick 17 ⟨0,-2,-2⟩ (⟨0,2,4,0⟩,⟨22,0,0,20⟩) (⟨-22,0,0,20⟩,⟨0,2,-4,0⟩) cell1197 cell1346

private theorem cell1348 : basis 10 ⟨3,2,-5⟩ = zeroJ := off 10 ⟨3,2,-5⟩ (by decide +kernel)

private theorem cell1349 : basis 11 ⟨3,2,-4⟩ = (⟨0,0,-4,0⟩,⟨0,0,0,-2⟩) := @tick 10 ⟨3,2,-4⟩ zeroJ (⟨-3,0,0,-1⟩,⟨0,-1,1,0⟩) cell1348 cell701

private theorem cell1350 : basis 12 ⟨2,2,-4⟩ = (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) := @tick 11 ⟨2,2,-4⟩ (⟨0,0,0,6⟩,⟨0,0,0,0⟩) (⟨0,0,-4,0⟩,⟨0,0,0,-2⟩) cell1200 cell1349

private theorem cell1351 : basis 13 ⟨2,1,-4⟩ = (⟨0,6,-2,0⟩,⟨6,0,0,2⟩) := @tick 12 ⟨2,1,-4⟩ (⟨0,0,6,0⟩,⟨6,0,0,0⟩) (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) cell1333 cell1350

private theorem cell1352 : basis 14 ⟨2,1,-3⟩ = (⟨0,4,20,0⟩,⟨4,0,0,4⟩) := @tick 13 ⟨2,1,-3⟩ (⟨0,6,-2,0⟩,⟨6,0,0,2⟩) (⟨12,0,0,8⟩,⟨0,4,0,0⟩) cell1351 cell704

private theorem cell1353 : basis 15 ⟨1,1,-3⟩ = (⟨12,0,0,-16⟩,⟨0,-12,8,0⟩) := @tick 14 ⟨1,1,-3⟩ (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) (⟨0,4,20,0⟩,⟨4,0,0,4⟩) cell1203 cell1352

private theorem cell1354 : basis 16 ⟨1,0,-3⟩ = (⟨0,-4,-4,0⟩,⟨-20,0,0,-20⟩) := @tick 15 ⟨1,0,-3⟩ (⟨0,12,-16,0⟩,⟨-12,0,0,8⟩) (⟨12,0,0,-16⟩,⟨0,-12,8,0⟩) cell1336 cell1353

private theorem cell1355 : basis 17 ⟨1,0,-2⟩ = (⟨0,-8,16,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨1,0,-2⟩ (⟨0,-4,-4,0⟩,⟨-20,0,0,-20⟩) (⟨8,0,0,8⟩,⟨0,-8,-8,0⟩) cell1354 cell707

private theorem cell1356 : basis 18 ⟨0,0,-2⟩ = (⟨0,0,0,-24⟩,⟨0,-24,0,0⟩) := @tick 17 ⟨0,0,-2⟩ (⟨0,0,0,0⟩,⟨0,-8,-16,0⟩) (⟨0,-8,16,0⟩,⟨0,0,0,0⟩) cell1206 cell1355

private theorem cell1357 : basis 19 ⟨0,-1,-2⟩ = (⟨0,4,-24,0⟩,⟨-4,0,0,-24⟩) := @tick 18 ⟨0,-1,-2⟩ (⟨0,6,-2,0⟩,⟨2,0,0,6⟩) (⟨0,0,0,-24⟩,⟨0,-24,0,0⟩) cell1347 cell1356

private theorem cell1358 : basis 9 ⟨3,-5,3⟩ = zeroJ := off 9 ⟨3,-5,3⟩ (by decide +kernel)

private theorem cell1359 : basis 10 ⟨3,-4,3⟩ = (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) := @tick 9 ⟨3,-4,3⟩ zeroJ (⟨0,-1,0,0⟩,⟨-1,0,0,0⟩) cell1358 cell709

private theorem cell1360 : basis 11 ⟨3,-4,2⟩ = (⟨0,-3,-1,0⟩,⟨-3,0,0,1⟩) := @tick 10 ⟨3,-4,2⟩ (⟨0,0,-3,0⟩,⟨0,0,0,3⟩) (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) cell1339 cell1359

private theorem cell1361 : basis 12 ⟨2,-4,2⟩ = (⟨-6,0,0,-2⟩,⟨0,6,-2,0⟩) := @tick 11 ⟨2,-4,2⟩ (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) (⟨0,-3,-1,0⟩,⟨-3,0,0,1⟩) cell1211 cell1360

private theorem cell1362 : basis 13 ⟨2,-3,2⟩ = (⟨-4,0,0,16⟩,⟨0,4,8,0⟩) := @tick 12 ⟨2,-3,2⟩ (⟨-6,0,0,-2⟩,⟨0,6,-2,0⟩) (⟨0,12,-4,0⟩,⟨4,0,0,4⟩) cell1361 cell712

private theorem cell1363 : basis 14 ⟨2,-3,1⟩ = (⟨0,12,12,0⟩,⟨12,0,0,-4⟩) := @tick 13 ⟨2,-3,1⟩ (⟨0,0,12,0⟩,⟨0,0,0,-12⟩) (⟨-4,0,0,16⟩,⟨0,4,8,0⟩) cell1342 cell1362

private theorem cell1364 : basis 15 ⟨1,-3,1⟩ = (⟨12,0,0,0⟩,⟨0,-12,8,0⟩) := @tick 14 ⟨1,-3,1⟩ (⟨0,0,0,-12⟩,⟨0,0,-12,0⟩) (⟨0,12,12,0⟩,⟨12,0,0,-4⟩) cell1214 cell1363

private theorem cell1365 : basis 16 ⟨1,-2,1⟩ = (⟨12,0,0,-8⟩,⟨0,-4,8,0⟩) := @tick 15 ⟨1,-2,1⟩ (⟨12,0,0,0⟩,⟨0,-12,8,0⟩) (⟨0,0,8,0⟩,⟨8,0,0,0⟩) cell1364 cell715

private theorem cell1366 : basis 17 ⟨1,-2,0⟩ = (⟨0,4,4,0⟩,⟨12,0,0,-12⟩) := @tick 16 ⟨1,-2,0⟩ (⟨0,12,-8,0⟩,⟨4,0,0,-8⟩) (⟨12,0,0,-8⟩,⟨0,-4,8,0⟩) cell1345 cell1365

private theorem cell1367 : basis 18 ⟨0,-2,0⟩ = zeroJ := @tick 17 ⟨0,-2,0⟩ (⟨-12,0,0,-12⟩,⟨0,4,-4,0⟩) (⟨0,4,4,0⟩,⟨12,0,0,-12⟩) cell1217 cell1366

private theorem cell1368 : basis 19 ⟨0,-1,0⟩ = (⟨0,0,0,-32⟩,⟨0,0,-32,0⟩) := @tick 18 ⟨0,-1,0⟩ zeroJ (⟨0,-32,0,0⟩,⟨0,0,0,-32⟩) cell1367 cell718

private theorem cell1369 : basis 20 ⟨0,-1,-1⟩ = (⟨0,-20,-32,0⟩,⟨20,0,0,32⟩) := @tick 19 ⟨0,-1,-1⟩ (⟨0,4,-24,0⟩,⟨-4,0,0,-24⟩) (⟨0,0,0,-32⟩,⟨0,0,-32,0⟩) cell1357 cell1368

private theorem cell1370 : basis 21 ⟨-1,-1,-1⟩ = (⟨39,0,0,12⟩,⟨0,-1,52,0⟩) := @tick 20 ⟨-1,-1,-1⟩ (⟨19,0,0,-20⟩,⟨0,27,-28,0⟩) (⟨0,-20,-32,0⟩,⟨20,0,0,32⟩) cell1220 cell1369

private theorem cell1371 : basis 10 ⟨3,4,-5⟩ = zeroJ := off 10 ⟨3,4,-5⟩ (by decide +kernel)

private theorem cell1372 : basis 11 ⟨3,4,-4⟩ = (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) := @tick 10 ⟨3,4,-4⟩ zeroJ (⟨0,-1,0,0⟩,⟨1,0,0,0⟩) cell1371 cell720

private theorem cell1373 : basis 12 ⟨2,4,-4⟩ = (⟨0,-3,-1,0⟩,⟨3,0,0,-1⟩) := @tick 11 ⟨2,4,-4⟩ (⟨0,0,-3,0⟩,⟨0,0,0,-3⟩) (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) cell1253 cell1372

private theorem cell1374 : basis 13 ⟨2,3,-4⟩ = (⟨-10,0,0,-2⟩,⟨0,-2,2,0⟩) := @tick 12 ⟨2,3,-4⟩ (⟨-6,0,0,4⟩,⟨0,0,-2,0⟩) (⟨0,-3,-1,0⟩,⟨3,0,0,-1⟩) cell1350 cell1373

private theorem cell1375 : basis 14 ⟨2,3,-3⟩ = (⟨-8,0,0,20⟩,⟨0,0,-12,0⟩) := @tick 13 ⟨2,3,-3⟩ (⟨-10,0,0,-2⟩,⟨0,-2,2,0⟩) (⟨0,16,-4,0⟩,⟨-8,0,0,-4⟩) cell1374 cell723

private theorem cell1376 : basis 15 ⟨1,3,-3⟩ = (⟨0,18,12,0⟩,⟨-6,0,0,12⟩) := @tick 14 ⟨1,3,-3⟩ (⟨0,6,12,0⟩,⟨6,0,0,12⟩) (⟨-8,0,0,20⟩,⟨0,0,-12,0⟩) cell1256 cell1375

private theorem cell1377 : basis 16 ⟨1,2,-3⟩ = (⟨28,0,0,6⟩,⟨0,-4,6,0⟩) := @tick 15 ⟨1,2,-3⟩ (⟨12,0,0,-16⟩,⟨0,-12,8,0⟩) (⟨0,18,12,0⟩,⟨-6,0,0,12⟩) cell1353 cell1376

private theorem cell1378 : basis 17 ⟨1,2,-2⟩ = (⟨22,0,0,-20⟩,⟨0,2,-4,0⟩) := @tick 16 ⟨1,2,-2⟩ (⟨28,0,0,6⟩,⟨0,-4,6,0⟩) (⟨0,-8,12,0⟩,⟨-8,0,0,4⟩) cell1377 cell726

private theorem cell1379 : basis 18 ⟨0,2,-2⟩ = (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) := @tick 17 ⟨0,2,-2⟩ (⟨0,2,4,0⟩,⟨-22,0,0,-20⟩) (⟨22,0,0,-20⟩,⟨0,2,-4,0⟩) cell1259 cell1378

private theorem cell1380 : basis 19 ⟨0,1,-2⟩ = (⟨24,0,0,4⟩,⟨0,-24,4,0⟩) := @tick 18 ⟨0,1,-2⟩ (⟨0,0,0,-24⟩,⟨0,-24,0,0⟩) (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) cell1356 cell1379

private theorem cell1381 : basis 20 ⟨0,1,-1⟩ = (⟨20,0,0,-32⟩,⟨0,-20,32,0⟩) := @tick 19 ⟨0,1,-1⟩ (⟨24,0,0,4⟩,⟨0,-24,4,0⟩) (⟨0,-32,0,0⟩,⟨32,0,0,0⟩) cell1380 cell729

private theorem cell1382 : basis 21 ⟨-1,1,-1⟩ = (⟨0,-39,-12,0⟩,⟨1,0,0,-52⟩) := @tick 20 ⟨-1,1,-1⟩ (⟨0,-19,-20,0⟩,⟨-27,0,0,-28⟩) (⟨20,0,0,-32⟩,⟨0,-20,32,0⟩) cell1262 cell1381

private theorem cell1383 : basis 22 ⟨-1,0,-1⟩ = (⟨27,0,0,-27⟩,⟨0,51,-51,0⟩) := @tick 21 ⟨-1,0,-1⟩ (⟨39,0,0,12⟩,⟨0,-1,52,0⟩) (⟨0,-39,-12,0⟩,⟨1,0,0,-52⟩) cell1370 cell1382

private theorem cell1384 : basis 10 ⟨3,-4,5⟩ = zeroJ := off 10 ⟨3,-4,5⟩ (by decide +kernel)

private theorem cell1385 : basis 11 ⟨3,-4,4⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 10 ⟨3,-4,4⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) zeroJ cell1359 cell1384

private theorem cell1386 : basis 12 ⟨2,-4,4⟩ = (⟨0,-3,1,0⟩,⟨-3,0,0,-1⟩) := @tick 11 ⟨2,-4,4⟩ (⟨0,-3,0,0⟩,⟨-3,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) cell1294 cell1385

private theorem cell1387 : basis 13 ⟨2,-3,4⟩ = (⟨0,-2,-10,0⟩,⟨-2,0,0,2⟩) := @tick 12 ⟨2,-3,4⟩ (⟨0,-3,1,0⟩,⟨-3,0,0,-1⟩) (⟨-6,0,0,-4⟩,⟨0,0,-2,0⟩) cell1386 cell732

private theorem cell1388 : basis 14 ⟨2,-3,3⟩ = (⟨-20,0,0,8⟩,⟨0,12,0,0⟩) := @tick 13 ⟨2,-3,3⟩ (⟨-4,0,0,16⟩,⟨0,4,8,0⟩) (⟨0,-2,-10,0⟩,⟨-2,0,0,2⟩) cell1362 cell1387

private theorem cell1389 : basis 15 ⟨1,-3,3⟩ = (⟨0,18,-12,0⟩,⟨6,0,0,12⟩) := @tick 14 ⟨1,-3,3⟩ (⟨0,12,6,0⟩,⟨12,0,0,6⟩) (⟨-20,0,0,8⟩,⟨0,12,0,0⟩) cell1297 cell1388

private theorem cell1390 : basis 16 ⟨1,-2,3⟩ = (⟨0,6,28,0⟩,⟨-6,0,0,4⟩) := @tick 15 ⟨1,-2,3⟩ (⟨0,18,-12,0⟩,⟨6,0,0,12⟩) (⟨12,0,0,16⟩,⟨0,12,8,0⟩) cell1389 cell735

private theorem cell1391 : basis 17 ⟨1,-2,2⟩ = (⟨20,0,0,-22⟩,⟨0,4,-2,0⟩) := @tick 16 ⟨1,-2,2⟩ (⟨12,0,0,-8⟩,⟨0,-4,8,0⟩) (⟨0,6,28,0⟩,⟨-6,0,0,4⟩) cell1365 cell1390

private theorem cell1392 : basis 18 ⟨0,-2,2⟩ = (⟨0,6,-2,0⟩,⟨2,0,0,6⟩) := @tick 17 ⟨0,-2,2⟩ (⟨0,4,2,0⟩,⟨-20,0,0,-22⟩) (⟨20,0,0,-22⟩,⟨0,4,-2,0⟩) cell1300 cell1391

private theorem cell1393 : basis 19 ⟨0,-1,2⟩ = (⟨0,4,24,0⟩,⟨-4,0,0,24⟩) := @tick 18 ⟨0,-1,2⟩ (⟨0,6,-2,0⟩,⟨2,0,0,6⟩) (⟨0,0,0,24⟩,⟨0,24,0,0⟩) cell1392 cell738

private theorem cell1394 : basis 20 ⟨0,-1,1⟩ = (⟨32,0,0,-20⟩,⟨0,-32,20,0⟩) := @tick 19 ⟨0,-1,1⟩ (⟨0,0,0,-32⟩,⟨0,0,-32,0⟩) (⟨0,4,24,0⟩,⟨-4,0,0,24⟩) cell1368 cell1393

private theorem cell1395 : basis 21 ⟨-1,-1,1⟩ = (⟨0,-39,12,0⟩,⟨-1,0,0,-52⟩) := @tick 20 ⟨-1,-1,1⟩ (⟨0,-20,-19,0⟩,⟨-28,0,0,-27⟩) (⟨32,0,0,-20⟩,⟨0,-32,20,0⟩) cell1303 cell1394

private theorem cell1396 : basis 22 ⟨-1,0,1⟩ = (⟨0,-27,27,0⟩,⟨51,0,0,-51⟩) := @tick 21 ⟨-1,0,1⟩ (⟨0,-39,12,0⟩,⟨-1,0,0,-52⟩) (⟨39,0,0,-12⟩,⟨0,1,52,0⟩) cell1395 cell741

private theorem cell1397 : basis 23 ⟨-1,0,0⟩ = (⟨54,0,0,-54⟩,⟨0,0,0,0⟩) := @tick 22 ⟨-1,0,0⟩ (⟨27,0,0,-27⟩,⟨0,51,-51,0⟩) (⟨0,-27,27,0⟩,⟨51,0,0,-51⟩) cell1383 cell1396

private theorem cell1398 : basis 24 ⟨-2,0,0⟩ = zeroJ := @tick 23 ⟨-2,0,0⟩ (⟨0,0,0,0⟩,⟨-90,0,0,-90⟩) (⟨54,0,0,-54⟩,⟨0,0,0,0⟩) cell1314 cell1397

private theorem cell1399 : basis 14 ⟨-6,5,-3⟩ = zeroJ := off 14 ⟨-6,5,-3⟩ (by decide +kernel)

private theorem cell1400 : basis 12 ⟨-4,6,-4⟩ = zeroJ := off 12 ⟨-4,6,-4⟩ (by decide +kernel)

private theorem cell1401 : basis 13 ⟨-4,5,-4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 12 ⟨-4,5,-4⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell1226 cell1400

private theorem cell1402 : basis 14 ⟨-4,5,-3⟩ = (⟨1,0,0,4⟩,⟨0,1,-4,0⟩) := @tick 13 ⟨-4,5,-3⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) cell1401 cell743

private theorem cell1403 : basis 15 ⟨-5,5,-3⟩ = (⟨0,0,5,0⟩,⟨0,0,0,5⟩) := @tick 14 ⟨-5,5,-3⟩ zeroJ (⟨1,0,0,4⟩,⟨0,1,-4,0⟩) cell1399 cell1402

private theorem cell1404 : basis 16 ⟨-5,4,-3⟩ = (⟨-9,0,0,-5⟩,⟨0,-15,5,0⟩) := @tick 15 ⟨-5,4,-3⟩ (⟨0,0,0,9⟩,⟨0,0,-15,0⟩) (⟨0,0,5,0⟩,⟨0,0,0,5⟩) cell1229 cell1403

private theorem cell1405 : basis 14 ⟨-6,5,-1⟩ = zeroJ := off 14 ⟨-6,5,-1⟩ (by decide +kernel)

private theorem cell1406 : basis 15 ⟨-5,5,-1⟩ = (⟨0,0,0,10⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,5,-1⟩ zeroJ (⟨0,4,-6,0⟩,⟨-4,0,0,-6⟩) cell1405 cell746

private theorem cell1407 : basis 16 ⟨-5,4,-1⟩ = (⟨0,-6,10,0⟩,⟨10,0,0,10⟩) := @tick 15 ⟨-5,4,-1⟩ (⟨0,0,-6,0⟩,⟨0,0,0,-10⟩) (⟨0,0,0,10⟩,⟨0,0,-10,0⟩) cell1232 cell1406

private theorem cell1408 : basis 17 ⟨-5,4,-2⟩ = (⟨-4,0,0,-16⟩,⟨0,-10,20,0⟩) := @tick 16 ⟨-5,4,-2⟩ (⟨-9,0,0,-5⟩,⟨0,-15,5,0⟩) (⟨0,-6,10,0⟩,⟨10,0,0,10⟩) cell1404 cell1407

private theorem cell1409 : basis 12 ⟨-2,6,-4⟩ = zeroJ := off 12 ⟨-2,6,-4⟩ (by decide +kernel)

private theorem cell1410 : basis 13 ⟨-2,5,-4⟩ = (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) := @tick 12 ⟨-2,5,-4⟩ (⟨0,1,3,0⟩,⟨-1,0,0,3⟩) zeroJ cell1237 cell1409

private theorem cell1411 : basis 14 ⟨-2,5,-3⟩ = (⟨0,4,-8,0⟩,⟨-4,0,0,-8⟩) := @tick 13 ⟨-2,5,-3⟩ (⟨0,4,0,0⟩,⟨-4,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell1410 cell748

private theorem cell1412 : basis 15 ⟨-3,5,-3⟩ = (⟨-3,0,0,12⟩,⟨0,-3,-12,0⟩) := @tick 14 ⟨-3,5,-3⟩ (⟨1,0,0,4⟩,⟨0,1,-4,0⟩) (⟨0,4,-8,0⟩,⟨-4,0,0,-8⟩) cell1402 cell1411

private theorem cell1413 : basis 16 ⟨-3,4,-3⟩ = (⟨0,-19,9,0⟩,⟨37,0,0,9⟩) := @tick 15 ⟨-3,4,-3⟩ (⟨0,-7,-12,0⟩,⟨9,0,0,-28⟩) (⟨-3,0,0,12⟩,⟨0,-3,-12,0⟩) cell1240 cell1412

private theorem cell1414 : basis 17 ⟨-3,4,-2⟩ = (⟨0,-10,28,0⟩,⟨28,0,0,32⟩) := @tick 16 ⟨-3,4,-2⟩ (⟨0,-19,9,0⟩,⟨37,0,0,9⟩) (⟨22,0,0,6⟩,⟨0,26,-6,0⟩) cell1413 cell753

private theorem cell1415 : basis 18 ⟨-4,4,-2⟩ = (⟨12,0,0,-38⟩,⟨0,10,60,0⟩) := @tick 17 ⟨-4,4,-2⟩ (⟨-4,0,0,-16⟩,⟨0,-10,20,0⟩) (⟨0,-10,28,0⟩,⟨28,0,0,32⟩) cell1408 cell1414

private theorem cell1416 : basis 19 ⟨-4,3,-2⟩ = (⟨0,32,-26,0⟩,⟨-40,0,0,-50⟩) := @tick 18 ⟨-4,3,-2⟩ (⟨0,9,23,0⟩,⟨5,0,0,45⟩) (⟨12,0,0,-38⟩,⟨0,10,60,0⟩) cell1243 cell1415

private theorem cell1417 : basis 14 ⟨-6,5,1⟩ = zeroJ := off 14 ⟨-6,5,1⟩ (by decide +kernel)

private theorem cell1418 : basis 15 ⟨-5,5,1⟩ = (⟨0,0,-10,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,5,1⟩ zeroJ (⟨-6,0,0,-4⟩,⟨0,-6,4,0⟩) cell1417 cell756

private theorem cell1419 : basis 16 ⟨-5,4,1⟩ = (⟨-6,0,0,10⟩,⟨0,-10,-10,0⟩) := @tick 15 ⟨-5,4,1⟩ (⟨0,0,0,6⟩,⟨0,0,-10,0⟩) (⟨0,0,-10,0⟩,⟨0,0,0,-10⟩) cell1246 cell1418

private theorem cell1420 : basis 17 ⟨-5,4,0⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-5,4,0⟩ (⟨0,-6,10,0⟩,⟨10,0,0,10⟩) (⟨-6,0,0,10⟩,⟨0,-10,-10,0⟩) cell1407 cell1419

private theorem cell1421 : basis 18 ⟨-4,4,0⟩ = (⟨0,8,32,0⟩,⟨0,0,0,40⟩) := @tick 17 ⟨-4,4,0⟩ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨16,0,0,16⟩,⟨0,20,-20,0⟩) cell1420 cell762

private theorem cell1422 : basis 19 ⟨-4,3,0⟩ = (⟨0,0,0,-24⟩,⟨0,0,40,0⟩) := @tick 18 ⟨-4,3,0⟩ zeroJ (⟨0,8,32,0⟩,⟨0,0,0,40⟩) cell1249 cell1421

private theorem cell1423 : basis 20 ⟨-4,3,-1⟩ = (⟨0,6,-24,0⟩,⟨10,0,0,-40⟩) := @tick 19 ⟨-4,3,-1⟩ (⟨0,32,-26,0⟩,⟨-40,0,0,-50⟩) (⟨0,0,0,-24⟩,⟨0,0,40,0⟩) cell1416 cell1422

private theorem cell1424 : basis 12 ⟨0,6,-4⟩ = zeroJ := off 12 ⟨0,6,-4⟩ (by decide +kernel)

private theorem cell1425 : basis 13 ⟨0,5,-4⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 12 ⟨0,5,-4⟩ (⟨-3,0,0,3⟩,⟨0,-3,-3,0⟩) zeroJ cell1254 cell1424

private theorem cell1426 : basis 14 ⟨0,5,-3⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 13 ⟨0,5,-3⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) zeroJ cell1425 cell764

private theorem cell1427 : basis 15 ⟨-1,5,-3⟩ = (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) := @tick 14 ⟨-1,5,-3⟩ (⟨0,4,-8,0⟩,⟨-4,0,0,-8⟩) (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell1411 cell1426

private theorem cell1428 : basis 16 ⟨-1,4,-3⟩ = (⟨18,0,0,2⟩,⟨0,30,-2,0⟩) := @tick 15 ⟨-1,4,-3⟩ (⟨12,0,0,-6⟩,⟨0,12,18,0⟩) (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) cell1257 cell1427

private theorem cell1429 : basis 17 ⟨-1,4,-2⟩ = (⟨16,0,0,16⟩,⟨0,28,-8,0⟩) := @tick 16 ⟨-1,4,-2⟩ (⟨18,0,0,2⟩,⟨0,30,-2,0⟩) (⟨0,20,4,0⟩,⟨-12,0,0,4⟩) cell1428 cell769

private theorem cell1430 : basis 18 ⟨-2,4,-2⟩ = (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) := @tick 17 ⟨-2,4,-2⟩ (⟨0,-10,28,0⟩,⟨28,0,0,32⟩) (⟨16,0,0,16⟩,⟨0,28,-8,0⟩) cell1414 cell1429

private theorem cell1431 : basis 19 ⟨-2,3,-2⟩ = (⟨-19,0,0,-14⟩,⟨0,-65,32,0⟩) := @tick 18 ⟨-2,3,-2⟩ (⟨-21,0,0,-2⟩,⟨0,-23,-42,0⟩) (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) cell1260 cell1430

private theorem cell1432 : basis 20 ⟨-2,3,-1⟩ = (⟨-5,0,0,28⟩,⟨0,-33,12,0⟩) := @tick 19 ⟨-2,3,-1⟩ (⟨-19,0,0,-14⟩,⟨0,-65,32,0⟩) (⟨0,28,0,0⟩,⟨12,0,0,0⟩) cell1431 cell777

private theorem cell1433 : basis 21 ⟨-3,3,-1⟩ = (⟨0,-18,23,0⟩,⟨50,0,0,-45⟩) := @tick 20 ⟨-3,3,-1⟩ (⟨0,6,-24,0⟩,⟨10,0,0,-40⟩) (⟨-5,0,0,28⟩,⟨0,-33,12,0⟩) cell1423 cell1432

private theorem cell1434 : basis 22 ⟨-3,2,-1⟩ = (⟨-23,0,0,-41⟩,⟨0,-65,5,0⟩) := @tick 21 ⟨-3,2,-1⟩ (⟨-22,0,0,1⟩,⟨0,-10,-55,0⟩) (⟨0,-18,23,0⟩,⟨50,0,0,-45⟩) cell1263 cell1433

private theorem cell1435 : basis 14 ⟨-6,5,3⟩ = zeroJ := off 14 ⟨-6,5,3⟩ (by decide +kernel)

private theorem cell1436 : basis 15 ⟨-5,5,3⟩ = (⟨0,0,0,-5⟩,⟨0,0,5,0⟩) := @tick 14 ⟨-5,5,3⟩ zeroJ (⟨0,-4,1,0⟩,⟨4,0,0,1⟩) cell1435 cell780

private theorem cell1437 : basis 16 ⟨-5,4,3⟩ = (⟨0,-9,-5,0⟩,⟨15,0,0,-5⟩) := @tick 15 ⟨-5,4,3⟩ (⟨0,0,-9,0⟩,⟨0,0,0,-15⟩) (⟨0,0,0,-5⟩,⟨0,0,5,0⟩) cell1306 cell1436

private theorem cell1438 : basis 17 ⟨-5,4,2⟩ = (⟨-16,0,0,-4⟩,⟨0,-20,10,0⟩) := @tick 16 ⟨-5,4,2⟩ (⟨-6,0,0,10⟩,⟨0,-10,-10,0⟩) (⟨0,-9,-5,0⟩,⟨15,0,0,-5⟩) cell1419 cell1437

private theorem cell1439 : basis 18 ⟨-4,4,2⟩ = (⟨-12,0,0,38⟩,⟨0,-10,-60,0⟩) := @tick 17 ⟨-4,4,2⟩ (⟨-16,0,0,-4⟩,⟨0,-20,10,0⟩) (⟨0,28,-10,0⟩,⟨-32,0,0,-28⟩) cell1438 cell786

private theorem cell1440 : basis 19 ⟨-4,3,2⟩ = (⟨0,32,26,0⟩,⟨-40,0,0,50⟩) := @tick 18 ⟨-4,3,2⟩ (⟨0,9,23,0⟩,⟨5,0,0,45⟩) (⟨-12,0,0,38⟩,⟨0,-10,-60,0⟩) cell1309 cell1439

private theorem cell1441 : basis 20 ⟨-4,3,1⟩ = (⟨24,0,0,6⟩,⟨0,40,10,0⟩) := @tick 19 ⟨-4,3,1⟩ (⟨0,0,0,-24⟩,⟨0,0,40,0⟩) (⟨0,32,26,0⟩,⟨-40,0,0,50⟩) cell1422 cell1440

private theorem cell1442 : basis 21 ⟨-3,3,1⟩ = (⟨18,0,0,23⟩,⟨0,50,45,0⟩) := @tick 20 ⟨-3,3,1⟩ (⟨24,0,0,6⟩,⟨0,40,10,0⟩) (⟨0,28,5,0⟩,⟨12,0,0,33⟩) cell1441 cell795

private theorem cell1443 : basis 22 ⟨-3,2,1⟩ = (⟨0,23,41,0⟩,⟨-65,0,0,5⟩) := @tick 21 ⟨-3,2,1⟩ (⟨0,22,1,0⟩,⟨-10,0,0,55⟩) (⟨18,0,0,23⟩,⟨0,50,45,0⟩) cell1312 cell1442

private theorem cell1444 : basis 23 ⟨-3,2,0⟩ = (⟨18,0,0,-18⟩,⟨0,-60,-60,0⟩) := @tick 22 ⟨-3,2,0⟩ (⟨-23,0,0,-41⟩,⟨0,-65,5,0⟩) (⟨0,23,41,0⟩,⟨-65,0,0,5⟩) cell1434 cell1443

private theorem cell1445 : basis 12 ⟨2,6,-4⟩ = zeroJ := off 12 ⟨2,6,-4⟩ (by decide +kernel)

private theorem cell1446 : basis 13 ⟨2,5,-4⟩ = (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) := @tick 12 ⟨2,5,-4⟩ (⟨0,-3,-1,0⟩,⟨3,0,0,-1⟩) zeroJ cell1373 cell1445

private theorem cell1447 : basis 14 ⟨2,5,-3⟩ = (⟨0,-4,-8,0⟩,⟨4,0,0,-8⟩) := @tick 13 ⟨2,5,-3⟩ (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,-8,0,0⟩) cell1446 cell797

private theorem cell1448 : basis 15 ⟨1,5,-3⟩ = (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) := @tick 14 ⟨1,5,-3⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,-4,-8,0⟩,⟨4,0,0,-8⟩) cell1426 cell1447

private theorem cell1449 : basis 16 ⟨1,4,-3⟩ = (⟨0,30,-2,0⟩,⟨-18,0,0,-2⟩) := @tick 15 ⟨1,4,-3⟩ (⟨0,18,12,0⟩,⟨-6,0,0,12⟩) (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) cell1376 cell1448

private theorem cell1450 : basis 17 ⟨1,4,-2⟩ = (⟨0,28,8,0⟩,⟨-16,0,0,16⟩) := @tick 16 ⟨1,4,-2⟩ (⟨0,30,-2,0⟩,⟨-18,0,0,-2⟩) (⟨12,0,0,-4⟩,⟨0,20,4,0⟩) cell1449 cell802

private theorem cell1451 : basis 18 ⟨0,4,-2⟩ = (⟨0,0,0,20⟩,⟨0,20,0,0⟩) := @tick 17 ⟨0,4,-2⟩ (⟨16,0,0,16⟩,⟨0,28,-8,0⟩) (⟨0,28,8,0⟩,⟨-16,0,0,16⟩) cell1429 cell1450

private theorem cell1452 : basis 19 ⟨0,3,-2⟩ = (⟨0,8,20,0⟩,⟨-8,0,0,20⟩) := @tick 18 ⟨0,3,-2⟩ (⟨0,6,2,0⟩,⟨-2,0,0,6⟩) (⟨0,0,0,20⟩,⟨0,20,0,0⟩) cell1379 cell1451

private theorem cell1453 : basis 20 ⟨0,3,-1⟩ = (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) := @tick 19 ⟨0,3,-1⟩ (⟨0,8,20,0⟩,⟨-8,0,0,20⟩) (⟨0,0,0,16⟩,⟨0,0,16,0⟩) cell1452 cell810

private theorem cell1454 : basis 21 ⟨-1,3,-1⟩ = (⟨-33,0,0,12⟩,⟨0,-21,-44,0⟩) := @tick 20 ⟨-1,3,-1⟩ (⟨-5,0,0,28⟩,⟨0,-33,12,0⟩) (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) cell1432 cell1453

private theorem cell1455 : basis 22 ⟨-1,2,-1⟩ = (⟨0,-51,-21,0⟩,⟨53,0,0,23⟩) := @tick 21 ⟨-1,2,-1⟩ (⟨0,-39,-12,0⟩,⟨1,0,0,-52⟩) (⟨-33,0,0,12⟩,⟨0,-21,-44,0⟩) cell1382 cell1454

private theorem cell1456 : basis 23 ⟨-1,2,0⟩ = (⟨0,-72,72,0⟩,⟨30,0,0,30⟩) := @tick 22 ⟨-1,2,0⟩ (⟨0,-51,-21,0⟩,⟨53,0,0,23⟩) (⟨51,0,0,21⟩,⟨0,53,23,0⟩) cell1455 cell821

private theorem cell1457 : basis 24 ⟨-2,2,0⟩ = (⟨36,0,0,-144⟩,⟨0,-120,60,0⟩) := @tick 23 ⟨-2,2,0⟩ (⟨18,0,0,-18⟩,⟨0,-60,-60,0⟩) (⟨0,-72,72,0⟩,⟨30,0,0,30⟩) cell1444 cell1456

private theorem cell1458 : basis 25 ⟨-2,1,0⟩ = (⟨0,0,-108,0⟩,⟨0,0,0,-180⟩) := @tick 24 ⟨-2,1,0⟩ zeroJ (⟨36,0,0,-144⟩,⟨0,-120,60,0⟩) cell1398 cell1457

private theorem cell1459 : basis 14 ⟨-6,-3,5⟩ = zeroJ := off 14 ⟨-6,-3,5⟩ (by decide +kernel)

private theorem cell1460 : basis 13 ⟨-4,-3,6⟩ = zeroJ := off 13 ⟨-4,-3,6⟩ (by decide +kernel)

private theorem cell1461 : basis 14 ⟨-4,-3,5⟩ = (⟨-3,0,0,0⟩,⟨0,5,0,0⟩) := @tick 13 ⟨-4,-3,5⟩ (⟨-1,0,0,2⟩,⟨0,1,4,0⟩) zeroJ cell1270 cell1460

private theorem cell1462 : basis 15 ⟨-5,-3,5⟩ = (⟨0,0,-3,0⟩,⟨0,0,0,5⟩) := @tick 14 ⟨-5,-3,5⟩ zeroJ (⟨-3,0,0,0⟩,⟨0,5,0,0⟩) cell1459 cell1461

private theorem cell1463 : basis 14 ⟨-6,-1,5⟩ = zeroJ := off 14 ⟨-6,-1,5⟩ (by decide +kernel)

private theorem cell1464 : basis 15 ⟨-5,-1,5⟩ = (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) := @tick 14 ⟨-5,-1,5⟩ zeroJ (⟨0,-2,0,0⟩,⟨-10,0,0,0⟩) cell1463 cell823

private theorem cell1465 : basis 16 ⟨-5,-2,5⟩ = (⟨0,-3,-2,0⟩,⟨-5,0,0,10⟩) := @tick 15 ⟨-5,-2,5⟩ (⟨0,0,-3,0⟩,⟨0,0,0,5⟩) (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) cell1462 cell1464

private theorem cell1466 : basis 17 ⟨-5,-2,4⟩ = (⟨11,0,0,-1⟩,⟨0,-25,5,0⟩) := @tick 16 ⟨-5,-2,4⟩ (⟨9,0,0,-2⟩,⟨0,-15,-10,0⟩) (⟨0,-3,-2,0⟩,⟨-5,0,0,10⟩) cell1275 cell1465

private theorem cell1467 : basis 13 ⟨-2,-3,6⟩ = zeroJ := off 13 ⟨-2,-3,6⟩ (by decide +kernel)

private theorem cell1468 : basis 14 ⟨-2,-3,5⟩ = (⟨0,-4,0,0⟩,⟨-12,0,0,0⟩) := @tick 13 ⟨-2,-3,5⟩ (⟨0,-2,-2,0⟩,⟨-2,0,0,10⟩) zeroJ cell1280 cell1467

private theorem cell1469 : basis 15 ⟨-3,-3,5⟩ = (⟨-3,0,0,-4⟩,⟨0,5,-12,0⟩) := @tick 14 ⟨-3,-3,5⟩ (⟨-3,0,0,0⟩,⟨0,5,0,0⟩) (⟨0,-4,0,0⟩,⟨-12,0,0,0⟩) cell1461 cell1468

private theorem cell1470 : basis 16 ⟨-3,-2,5⟩ = (⟨1,0,0,6⟩,⟨0,-7,-18,0⟩) := @tick 15 ⟨-3,-2,5⟩ (⟨-3,0,0,-4⟩,⟨0,5,-12,0⟩) (⟨0,-2,-8,0⟩,⟨-10,0,0,-8⟩) cell1469 cell826

private theorem cell1471 : basis 17 ⟨-3,-2,4⟩ = (⟨0,11,7,0⟩,⟨49,0,0,11⟩) := @tick 16 ⟨-3,-2,4⟩ (⟨0,5,6,0⟩,⟨19,0,0,-30⟩) (⟨1,0,0,6⟩,⟨0,-7,-18,0⟩) cell1283 cell1470

private theorem cell1472 : basis 18 ⟨-4,-2,4⟩ = (⟨12,0,0,4⟩,⟨0,-20,60,0⟩) := @tick 17 ⟨-4,-2,4⟩ (⟨11,0,0,-1⟩,⟨0,-25,5,0⟩) (⟨0,11,7,0⟩,⟨49,0,0,11⟩) cell1466 cell1471

private theorem cell1473 : basis 14 ⟨-6,1,5⟩ = zeroJ := off 14 ⟨-6,1,5⟩ (by decide +kernel)

private theorem cell1474 : basis 15 ⟨-5,1,5⟩ = (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) := @tick 14 ⟨-5,1,5⟩ zeroJ (⟨-2,0,0,0⟩,⟨0,-10,0,0⟩) cell1473 cell828

private theorem cell1475 : basis 16 ⟨-5,0,5⟩ = (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) := @tick 15 ⟨-5,0,5⟩ (⟨0,0,0,-2⟩,⟨0,0,-10,0⟩) (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) cell1464 cell1474

private theorem cell1476 : basis 17 ⟨-5,0,4⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-5,0,4⟩ (⟨0,2,2,0⟩,⟨10,0,0,10⟩) (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) cell1288 cell1475

private theorem cell1477 : basis 18 ⟨-4,0,4⟩ = (⟨0,8,0,0⟩,⟨0,0,0,40⟩) := @tick 17 ⟨-4,0,4⟩ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,36,-4,0⟩) cell1476 cell833

private theorem cell1478 : basis 19 ⟨-4,-1,4⟩ = (⟨8,0,0,8⟩,⟨0,40,40,0⟩) := @tick 18 ⟨-4,-1,4⟩ (⟨12,0,0,4⟩,⟨0,-20,60,0⟩) (⟨0,8,0,0⟩,⟨0,0,0,40⟩) cell1472 cell1477

private theorem cell1479 : basis 20 ⟨-4,-1,3⟩ = (⟨0,-34,16,0⟩,⟨-30,0,0,0⟩) := @tick 19 ⟨-4,-1,3⟩ (⟨0,-14,-20,0⟩,⟨-50,0,0,-20⟩) (⟨8,0,0,8⟩,⟨0,40,40,0⟩) cell1291 cell1478

private theorem cell1480 : basis 13 ⟨0,-3,6⟩ = zeroJ := off 13 ⟨0,-3,6⟩ (by decide +kernel)

private theorem cell1481 : basis 14 ⟨0,-3,5⟩ = (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 13 ⟨0,-3,5⟩ (⟨0,0,0,6⟩,⟨0,0,-6,0⟩) zeroJ cell1296 cell1480

private theorem cell1482 : basis 15 ⟨-1,-3,5⟩ = (⟨0,-4,-6,0⟩,⟨-12,0,0,-6⟩) := @tick 14 ⟨-1,-3,5⟩ (⟨0,-4,0,0⟩,⟨-12,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) cell1468 cell1481

private theorem cell1483 : basis 16 ⟨-1,-2,5⟩ = (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) := @tick 15 ⟨-1,-2,5⟩ (⟨0,-4,-6,0⟩,⟨-12,0,0,-6⟩) (⟨-8,0,0,-12⟩,⟨0,-8,-12,0⟩) cell1482 cell836

private theorem cell1484 : basis 17 ⟨-1,-2,4⟩ = (⟨10,0,0,10⟩,⟨0,34,-2,0⟩) := @tick 16 ⟨-1,-2,4⟩ (⟨6,0,0,-4⟩,⟨0,6,28,0⟩) (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) cell1299 cell1483

private theorem cell1485 : basis 18 ⟨-2,-2,4⟩ = (⟨0,18,20,0⟩,⟨38,0,0,36⟩) := @tick 17 ⟨-2,-2,4⟩ (⟨0,11,7,0⟩,⟨49,0,0,11⟩) (⟨10,0,0,10⟩,⟨0,34,-2,0⟩) cell1471 cell1484

private theorem cell1486 : basis 19 ⟨-2,-1,4⟩ = (⟨0,38,32,0⟩,⟨2,0,0,32⟩) := @tick 18 ⟨-2,-1,4⟩ (⟨0,18,20,0⟩,⟨38,0,0,36⟩) (⟨0,0,0,32⟩,⟨0,32,0,0⟩) cell1485 cell842

private theorem cell1487 : basis 20 ⟨-2,-1,3⟩ = (⟨-27,0,0,6⟩,⟨0,-11,34,0⟩) := @tick 19 ⟨-2,-1,3⟩ (⟨-23,0,0,4⟩,⟨0,-19,8,0⟩) (⟨0,38,32,0⟩,⟨2,0,0,32⟩) cell1302 cell1486

private theorem cell1488 : basis 21 ⟨-3,-1,3⟩ = (⟨0,-18,-21,0⟩,⟨-30,0,0,-45⟩) := @tick 20 ⟨-3,-1,3⟩ (⟨0,-34,16,0⟩,⟨-30,0,0,0⟩) (⟨-27,0,0,6⟩,⟨0,-11,34,0⟩) cell1479 cell1487

private theorem cell1489 : basis 14 ⟨-6,3,5⟩ = zeroJ := off 14 ⟨-6,3,5⟩ (by decide +kernel)

private theorem cell1490 : basis 15 ⟨-5,3,5⟩ = (⟨0,0,0,-3⟩,⟨0,0,5,0⟩) := @tick 14 ⟨-5,3,5⟩ zeroJ (⟨0,-3,0,0⟩,⟨5,0,0,0⟩) cell1489 cell844

private theorem cell1491 : basis 16 ⟨-5,2,5⟩ = (⟨0,-2,-3,0⟩,⟨10,0,0,-5⟩) := @tick 15 ⟨-5,2,5⟩ (⟨0,0,-2,0⟩,⟨0,0,0,-10⟩) (⟨0,0,0,-3⟩,⟨0,0,5,0⟩) cell1474 cell1490

private theorem cell1492 : basis 17 ⟨-5,2,4⟩ = (⟨-11,0,0,1⟩,⟨0,-25,5,0⟩) := @tick 16 ⟨-5,2,4⟩ (⟨-2,0,0,9⟩,⟨0,-10,-15,0⟩) (⟨0,-2,-3,0⟩,⟨10,0,0,-5⟩) cell1307 cell1491

private theorem cell1493 : basis 18 ⟨-4,2,4⟩ = (⟨-12,0,0,4⟩,⟨0,-20,-60,0⟩) := @tick 17 ⟨-4,2,4⟩ (⟨-11,0,0,1⟩,⟨0,-25,5,0⟩) (⟨0,11,7,0⟩,⟨-49,0,0,-11⟩) cell1492 cell849

private theorem cell1494 : basis 19 ⟨-4,1,4⟩ = (⟨0,8,-8,0⟩,⟨-40,0,0,40⟩) := @tick 18 ⟨-4,1,4⟩ (⟨0,8,0,0⟩,⟨0,0,0,40⟩) (⟨-12,0,0,4⟩,⟨0,-20,-60,0⟩) cell1477 cell1493

private theorem cell1495 : basis 20 ⟨-4,1,3⟩ = (⟨34,0,0,16⟩,⟨0,30,0,0⟩) := @tick 19 ⟨-4,1,3⟩ (⟨20,0,0,-14⟩,⟨0,-20,50,0⟩) (⟨0,8,-8,0⟩,⟨-40,0,0,40⟩) cell1310 cell1494

private theorem cell1496 : basis 21 ⟨-3,1,3⟩ = (⟨18,0,0,21⟩,⟨0,30,45,0⟩) := @tick 20 ⟨-3,1,3⟩ (⟨34,0,0,16⟩,⟨0,30,0,0⟩) (⟨0,27,6,0⟩,⟨11,0,0,34⟩) cell1495 cell857

private theorem cell1497 : basis 22 ⟨-3,0,3⟩ = (⟨0,-39,39,0⟩,⟨15,0,0,-15⟩) := @tick 21 ⟨-3,0,3⟩ (⟨0,-18,-21,0⟩,⟨-30,0,0,-45⟩) (⟨18,0,0,21⟩,⟨0,30,45,0⟩) cell1488 cell1496

private theorem cell1498 : basis 23 ⟨-3,0,2⟩ = (⟨-42,0,0,-78⟩,⟨0,0,0,0⟩) := @tick 22 ⟨-3,0,2⟩ (⟨-21,0,0,21⟩,⟨0,-45,45,0⟩) (⟨0,-39,39,0⟩,⟨15,0,0,-15⟩) cell1313 cell1497

private theorem cell1499 : basis 13 ⟨2,-3,6⟩ = zeroJ := off 13 ⟨2,-3,6⟩ (by decide +kernel)

private theorem cell1500 : basis 14 ⟨2,-3,5⟩ = (⟨0,-12,0,0⟩,⟨-4,0,0,0⟩) := @tick 13 ⟨2,-3,5⟩ (⟨0,-2,-10,0⟩,⟨-2,0,0,2⟩) zeroJ cell1387 cell1499

private theorem cell1501 : basis 15 ⟨1,-3,5⟩ = (⟨-6,0,0,-12⟩,⟨0,-6,-4,0⟩) := @tick 14 ⟨1,-3,5⟩ (⟨-6,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,-12,0,0⟩,⟨-4,0,0,0⟩) cell1481 cell1500

private theorem cell1502 : basis 16 ⟨1,-2,5⟩ = (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) := @tick 15 ⟨1,-2,5⟩ (⟨-6,0,0,-12⟩,⟨0,-6,-4,0⟩) (⟨0,-12,-8,0⟩,⟨-12,0,0,-8⟩) cell1501 cell860

private theorem cell1503 : basis 17 ⟨1,-2,4⟩ = (⟨0,34,2,0⟩,⟨-10,0,0,10⟩) := @tick 16 ⟨1,-2,4⟩ (⟨0,6,28,0⟩,⟨-6,0,0,4⟩) (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) cell1390 cell1502

private theorem cell1504 : basis 18 ⟨0,-2,4⟩ = (⟨0,0,0,32⟩,⟨0,32,0,0⟩) := @tick 17 ⟨0,-2,4⟩ (⟨10,0,0,10⟩,⟨0,34,-2,0⟩) (⟨0,34,2,0⟩,⟨-10,0,0,10⟩) cell1484 cell1503

private theorem cell1505 : basis 19 ⟨0,-1,4⟩ = (⟨-32,0,0,48⟩,⟨0,32,48,0⟩) := @tick 18 ⟨0,-1,4⟩ (⟨0,0,0,32⟩,⟨0,32,0,0⟩) (⟨0,48,0,0⟩,⟨0,0,0,48⟩) cell1504 cell866

private theorem cell1506 : basis 20 ⟨0,-1,3⟩ = (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) := @tick 19 ⟨0,-1,3⟩ (⟨0,4,24,0⟩,⟨-4,0,0,24⟩) (⟨-32,0,0,48⟩,⟨0,32,48,0⟩) cell1393 cell1505

private theorem cell1507 : basis 21 ⟨-1,-1,3⟩ = (⟨-33,0,0,12⟩,⟨0,23,-44,0⟩) := @tick 20 ⟨-1,-1,3⟩ (⟨-27,0,0,6⟩,⟨0,-11,34,0⟩) (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) cell1487 cell1506

private theorem cell1508 : basis 22 ⟨-1,0,3⟩ = (⟨-45,0,0,45⟩,⟨0,-21,21,0⟩) := @tick 21 ⟨-1,0,3⟩ (⟨-33,0,0,12⟩,⟨0,23,-44,0⟩) (⟨0,33,-12,0⟩,⟨-23,0,0,44⟩) cell1507 cell875

private theorem cell1509 : basis 23 ⟨-1,0,2⟩ = (⟨0,0,0,0⟩,⟨102,0,0,-42⟩) := @tick 22 ⟨-1,0,2⟩ (⟨0,-27,27,0⟩,⟨51,0,0,-51⟩) (⟨-45,0,0,45⟩,⟨0,-21,21,0⟩) cell1396 cell1508

private theorem cell1510 : basis 24 ⟨-2,0,2⟩ = (⟨36,0,0,0⟩,⟨0,0,60,0⟩) := @tick 23 ⟨-2,0,2⟩ (⟨-42,0,0,-78⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨102,0,0,-42⟩) cell1498 cell1509

private theorem cell1511 : basis 14 ⟨-6,5,5⟩ = zeroJ := off 14 ⟨-6,5,5⟩ (by decide +kernel)

private theorem cell1512 : basis 15 ⟨-5,5,5⟩ = (⟨0,0,1,0⟩,⟨0,0,0,1⟩) := @tick 14 ⟨-5,5,5⟩ zeroJ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell1511 cell877

private theorem cell1513 : basis 16 ⟨-5,4,5⟩ = (⟨3,0,0,-1⟩,⟨0,5,1,0⟩) := @tick 15 ⟨-5,4,5⟩ (⟨0,0,0,-3⟩,⟨0,0,5,0⟩) (⟨0,0,1,0⟩,⟨0,0,0,1⟩) cell1490 cell1512

private theorem cell1514 : basis 17 ⟨-5,4,4⟩ = (⟨0,-14,2,0⟩,⟨20,0,0,4⟩) := @tick 16 ⟨-5,4,4⟩ (⟨0,-9,-5,0⟩,⟨15,0,0,-5⟩) (⟨3,0,0,-1⟩,⟨0,5,1,0⟩) cell1437 cell1513

private theorem cell1515 : basis 18 ⟨-4,4,4⟩ = (⟨0,-12,-32,0⟩,⟨16,0,0,-60⟩) := @tick 17 ⟨-4,4,4⟩ (⟨0,-14,2,0⟩,⟨20,0,0,4⟩) (⟨-28,0,0,-4⟩,⟨0,-46,14,0⟩) cell1514 cell882

private theorem cell1516 : basis 19 ⟨-4,3,4⟩ = (⟨-16,0,0,20⟩,⟨0,-80,-44,0⟩) := @tick 18 ⟨-4,3,4⟩ (⟨-12,0,0,4⟩,⟨0,-20,-60,0⟩) (⟨0,-12,-32,0⟩,⟨16,0,0,-60⟩) cell1493 cell1515

private theorem cell1517 : basis 20 ⟨-4,3,3⟩ = (⟨0,58,4,0⟩,⟨-90,0,0,-36⟩) := @tick 19 ⟨-4,3,3⟩ (⟨0,32,26,0⟩,⟨-40,0,0,50⟩) (⟨-16,0,0,20⟩,⟨0,-80,-44,0⟩) cell1440 cell1516

private theorem cell1518 : basis 21 ⟨-3,3,3⟩ = (⟨0,62,39,0⟩,⟨-54,0,0,155⟩) := @tick 20 ⟨-3,3,3⟩ (⟨0,58,4,0⟩,⟨-90,0,0,-36⟩) (⟨33,0,0,6⟩,⟨0,97,-58,0⟩) cell1517 cell890

private theorem cell1519 : basis 22 ⟨-3,2,3⟩ = (⟨-3,0,0,23⟩,⟨0,75,101,0⟩) := @tick 21 ⟨-3,2,3⟩ (⟨18,0,0,21⟩,⟨0,30,45,0⟩) (⟨0,62,39,0⟩,⟨-54,0,0,155⟩) cell1496 cell1518

private theorem cell1520 : basis 23 ⟨-3,2,2⟩ = (⟨0,64,20,0⟩,⟨-70,0,0,-26⟩) := @tick 22 ⟨-3,2,2⟩ (⟨0,23,41,0⟩,⟨-65,0,0,5⟩) (⟨-3,0,0,23⟩,⟨0,75,101,0⟩) cell1443 cell1519

private theorem cell1521 : basis 24 ⟨-2,2,2⟩ = (⟨0,84,12,0⟩,⟨-44,0,0,140⟩) := @tick 23 ⟨-2,2,2⟩ (⟨0,64,20,0⟩,⟨-70,0,0,-26⟩) (⟨30,0,0,-18⟩,⟨0,76,-64,0⟩) cell1520 cell901

private theorem cell1522 : basis 25 ⟨-2,1,2⟩ = (⟨36,0,0,72⟩,⟨0,60,96,0⟩) := @tick 24 ⟨-2,1,2⟩ (⟨36,0,0,0⟩,⟨0,0,60,0⟩) (⟨0,84,12,0⟩,⟨-44,0,0,140⟩) cell1510 cell1521

private theorem cell1523 : basis 26 ⟨-2,1,1⟩ = (⟨0,-108,108,0⟩,⟨180,0,0,-36⟩) := @tick 25 ⟨-2,1,1⟩ (⟨0,0,-108,0⟩,⟨0,0,0,-180⟩) (⟨36,0,0,72⟩,⟨0,60,96,0⟩) cell1458 cell1522

private theorem cell1524 : basis 11 ⟨5,-4,-4⟩ = zeroJ := off 11 ⟨5,-4,-4⟩ (by decide +kernel)

private theorem cell1525 : basis 12 ⟨4,-4,-4⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 11 ⟨4,-4,-4⟩ (⟨0,0,0,-1⟩,⟨0,0,-1,0⟩) zeroJ cell1318 cell1524

private theorem cell1526 : basis 11 ⟨5,-2,-4⟩ = zeroJ := off 11 ⟨5,-2,-4⟩ (by decide +kernel)

private theorem cell1527 : basis 12 ⟨4,-2,-4⟩ = (⟨0,4,0,0⟩,⟨2,0,0,0⟩) := @tick 11 ⟨4,-2,-4⟩ (⟨0,0,4,0⟩,⟨0,0,0,-2⟩) zeroJ cell1321 cell1526

private theorem cell1528 : basis 13 ⟨4,-3,-4⟩ = (⟨1,0,0,4⟩,⟨0,-1,2,0⟩) := @tick 12 ⟨4,-3,-4⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,4,0,0⟩,⟨2,0,0,0⟩) cell1525 cell1527

private theorem cell1529 : basis 11 ⟨5,-4,-2⟩ = zeroJ := off 11 ⟨5,-4,-2⟩ (by decide +kernel)

private theorem cell1530 : basis 12 ⟨4,-4,-2⟩ = (⟨0,4,0,0⟩,⟨4,0,0,0⟩) := @tick 11 ⟨4,-4,-2⟩ (⟨0,1,3,0⟩,⟨1,0,0,-3⟩) zeroJ cell1326 cell1529

private theorem cell1531 : basis 13 ⟨4,-3,-2⟩ = (⟨0,4,-8,0⟩,⟨4,0,0,4⟩) := @tick 12 ⟨4,-3,-2⟩ (⟨0,4,0,0⟩,⟨4,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) cell1530 cell903

private theorem cell1532 : basis 14 ⟨4,-3,-3⟩ = (⟨-3,0,0,12⟩,⟨0,1,8,0⟩) := @tick 13 ⟨4,-3,-3⟩ (⟨1,0,0,4⟩,⟨0,-1,2,0⟩) (⟨0,4,-8,0⟩,⟨4,0,0,4⟩) cell1528 cell1531

private theorem cell1533 : basis 15 ⟨3,-3,-3⟩ = (⟨0,-28,9,0⟩,⟨-12,0,0,-7⟩) := @tick 14 ⟨3,-3,-3⟩ (⟨0,-8,-20,0⟩,⟨0,0,0,12⟩) (⟨-3,0,0,12⟩,⟨0,1,8,0⟩) cell1329 cell1532

private theorem cell1534 : basis 11 ⟨5,0,-4⟩ = zeroJ := off 11 ⟨5,0,-4⟩ (by decide +kernel)

private theorem cell1535 : basis 12 ⟨4,0,-4⟩ = (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) := @tick 11 ⟨4,0,-4⟩ (⟨0,0,0,6⟩,⟨0,0,0,0⟩) zeroJ cell1332 cell1534

private theorem cell1536 : basis 13 ⟨4,-1,-4⟩ = (⟨0,4,-6,0⟩,⟨2,0,0,0⟩) := @tick 12 ⟨4,-1,-4⟩ (⟨0,4,0,0⟩,⟨2,0,0,0⟩) (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) cell1527 cell1535

private theorem cell1537 : basis 14 ⟨4,-1,-3⟩ = (⟨0,-2,-8,0⟩,⟨2,0,0,4⟩) := @tick 13 ⟨4,-1,-3⟩ (⟨0,4,-6,0⟩,⟨2,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) cell1536 cell906

private theorem cell1538 : basis 15 ⟨3,-1,-3⟩ = (⟨24,0,0,6⟩,⟨0,0,6,0⟩) := @tick 14 ⟨3,-1,-3⟩ (⟨4,0,0,-20⟩,⟨0,4,-4,0⟩) (⟨0,-2,-8,0⟩,⟨2,0,0,4⟩) cell1335 cell1537

private theorem cell1539 : basis 16 ⟨3,-2,-3⟩ = (⟨0,-19,30,0⟩,⟨-5,0,0,-6⟩) := @tick 15 ⟨3,-2,-3⟩ (⟨0,-28,9,0⟩,⟨-12,0,0,-7⟩) (⟨24,0,0,6⟩,⟨0,0,6,0⟩) cell1533 cell1538

private theorem cell1540 : basis 11 ⟨5,-4,0⟩ = zeroJ := off 11 ⟨5,-4,0⟩ (by decide +kernel)

private theorem cell1541 : basis 12 ⟨4,-4,0⟩ = (⟨-6,0,0,0⟩,⟨0,6,0,0⟩) := @tick 11 ⟨4,-4,0⟩ (⟨-3,0,0,3⟩,⟨0,3,3,0⟩) zeroJ cell1340 cell1540

private theorem cell1542 : basis 13 ⟨4,-3,0⟩ = (⟨-6,0,0,0⟩,⟨0,6,0,0⟩) := @tick 12 ⟨4,-3,0⟩ (⟨-6,0,0,0⟩,⟨0,6,0,0⟩) zeroJ cell1541 cell908

private theorem cell1543 : basis 14 ⟨4,-3,-1⟩ = (⟨0,-4,-6,0⟩,⟨0,0,0,6⟩) := @tick 13 ⟨4,-3,-1⟩ (⟨0,4,-8,0⟩,⟨4,0,0,4⟩) (⟨-6,0,0,0⟩,⟨0,6,0,0⟩) cell1531 cell1542

private theorem cell1544 : basis 15 ⟨3,-3,-1⟩ = (⟨24,0,0,2⟩,⟨0,-16,6,0⟩) := @tick 14 ⟨3,-3,-1⟩ (⟨12,0,0,-12⟩,⟨0,-4,-12,0⟩) (⟨0,-4,-6,0⟩,⟨0,0,0,6⟩) cell1343 cell1543

private theorem cell1545 : basis 16 ⟨3,-2,-1⟩ = (⟨22,0,0,12⟩,⟨0,-10,12,0⟩) := @tick 15 ⟨3,-2,-1⟩ (⟨24,0,0,2⟩,⟨0,-16,6,0⟩) (⟨0,16,4,0⟩,⟨8,0,0,4⟩) cell1544 cell913

private theorem cell1546 : basis 17 ⟨3,-2,-2⟩ = (⟨0,11,34,0⟩,⟨1,0,0,-22⟩) := @tick 16 ⟨3,-2,-2⟩ (⟨0,-19,30,0⟩,⟨-5,0,0,-6⟩) (⟨22,0,0,12⟩,⟨0,-10,12,0⟩) cell1539 cell1545

private theorem cell1547 : basis 18 ⟨2,-2,-2⟩ = (⟨-42,0,0,-23⟩,⟨0,-2,-21,0⟩) := @tick 17 ⟨2,-2,-2⟩ (⟨-22,0,0,20⟩,⟨0,2,-4,0⟩) (⟨0,11,34,0⟩,⟨1,0,0,-22⟩) cell1346 cell1546

private theorem cell1548 : basis 11 ⟨5,2,-4⟩ = zeroJ := off 11 ⟨5,2,-4⟩ (by decide +kernel)

private theorem cell1549 : basis 12 ⟨4,2,-4⟩ = (⟨0,-4,0,0⟩,⟨2,0,0,0⟩) := @tick 11 ⟨4,2,-4⟩ (⟨0,0,-4,0⟩,⟨0,0,0,-2⟩) zeroJ cell1349 cell1548

private theorem cell1550 : basis 13 ⟨4,1,-4⟩ = (⟨-6,0,0,-4⟩,⟨0,0,2,0⟩) := @tick 12 ⟨4,1,-4⟩ (⟨-6,0,0,0⟩,⟨0,0,0,0⟩) (⟨0,-4,0,0⟩,⟨2,0,0,0⟩) cell1535 cell1549

private theorem cell1551 : basis 14 ⟨4,1,-3⟩ = (⟨-2,0,0,8⟩,⟨0,2,-4,0⟩) := @tick 13 ⟨4,1,-3⟩ (⟨-6,0,0,-4⟩,⟨0,0,2,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,-4⟩) cell1550 cell916

private theorem cell1552 : basis 15 ⟨3,1,-3⟩ = (⟨0,24,6,0⟩,⟨0,0,0,6⟩) := @tick 14 ⟨3,1,-3⟩ (⟨0,4,20,0⟩,⟨4,0,0,4⟩) (⟨-2,0,0,8⟩,⟨0,2,-4,0⟩) cell1352 cell1551

private theorem cell1553 : basis 16 ⟨3,0,-3⟩ = (⟨18,0,0,18⟩,⟨0,6,6,0⟩) := @tick 15 ⟨3,0,-3⟩ (⟨24,0,0,6⟩,⟨0,0,6,0⟩) (⟨0,24,6,0⟩,⟨0,0,0,6⟩) cell1538 cell1552

private theorem cell1554 : basis 17 ⟨3,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,12,8,0⟩) := @tick 16 ⟨3,0,-2⟩ (⟨18,0,0,18⟩,⟨0,6,6,0⟩) (⟨0,20,20,0⟩,⟨4,0,0,4⟩) cell1553 cell922

private theorem cell1555 : basis 18 ⟨2,0,-2⟩ = (⟨0,8,0,0⟩,⟨0,0,0,4⟩) := @tick 17 ⟨2,0,-2⟩ (⟨0,-8,16,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,12,8,0⟩) cell1355 cell1554

private theorem cell1556 : basis 19 ⟨2,-1,-2⟩ = (⟨-19,0,0,8⟩,⟨0,-23,4,0⟩) := @tick 18 ⟨2,-1,-2⟩ (⟨-42,0,0,-23⟩,⟨0,-2,-21,0⟩) (⟨0,8,0,0⟩,⟨0,0,0,4⟩) cell1547 cell1555

private theorem cell1557 : basis 11 ⟨5,-4,2⟩ = zeroJ := off 11 ⟨5,-4,2⟩ (by decide +kernel)

private theorem cell1558 : basis 12 ⟨4,-4,2⟩ = (⟨0,-4,0,0⟩,⟨-4,0,0,0⟩) := @tick 11 ⟨4,-4,2⟩ (⟨0,-3,-1,0⟩,⟨-3,0,0,1⟩) zeroJ cell1360 cell1557

private theorem cell1559 : basis 13 ⟨4,-3,2⟩ = (⟨0,-4,-8,0⟩,⟨-4,0,0,4⟩) := @tick 12 ⟨4,-3,2⟩ (⟨0,-4,0,0⟩,⟨-4,0,0,0⟩) (⟨-8,0,0,0⟩,⟨0,4,0,0⟩) cell1558 cell924

private theorem cell1560 : basis 14 ⟨4,-3,1⟩ = (⟨-6,0,0,4⟩,⟨0,6,0,0⟩) := @tick 13 ⟨4,-3,1⟩ (⟨-6,0,0,0⟩,⟨0,6,0,0⟩) (⟨0,-4,-8,0⟩,⟨-4,0,0,4⟩) cell1542 cell1559

private theorem cell1561 : basis 15 ⟨3,-3,1⟩ = (⟨0,24,-2,0⟩,⟨16,0,0,6⟩) := @tick 14 ⟨3,-3,1⟩ (⟨0,12,12,0⟩,⟨12,0,0,-4⟩) (⟨-6,0,0,4⟩,⟨0,6,0,0⟩) cell1363 cell1560

private theorem cell1562 : basis 16 ⟨3,-2,1⟩ = (⟨0,22,12,0⟩,⟨10,0,0,-12⟩) := @tick 15 ⟨3,-2,1⟩ (⟨0,24,-2,0⟩,⟨16,0,0,6⟩) (⟨16,0,0,-4⟩,⟨0,-8,4,0⟩) cell1561 cell929

private theorem cell1563 : basis 17 ⟨3,-2,0⟩ = (⟨10,0,0,10⟩,⟨0,2,-2,0⟩) := @tick 16 ⟨3,-2,0⟩ (⟨22,0,0,12⟩,⟨0,-10,12,0⟩) (⟨0,22,12,0⟩,⟨10,0,0,-12⟩) cell1545 cell1562

private theorem cell1564 : basis 18 ⟨2,-2,0⟩ = (⟨0,8,20,0⟩,⟨24,0,0,4⟩) := @tick 17 ⟨2,-2,0⟩ (⟨0,4,4,0⟩,⟨12,0,0,-12⟩) (⟨10,0,0,10⟩,⟨0,2,-2,0⟩) cell1366 cell1563

private theorem cell1565 : basis 19 ⟨2,-1,0⟩ = (⟨0,28,0,0⟩,⟨20,0,0,0⟩) := @tick 18 ⟨2,-1,0⟩ (⟨0,8,20,0⟩,⟨24,0,0,4⟩) zeroJ cell1564 cell937

private theorem cell1566 : basis 20 ⟨2,-1,-1⟩ = (⟨-27,0,0,28⟩,⟨0,-19,20,0⟩) := @tick 19 ⟨2,-1,-1⟩ (⟨-19,0,0,8⟩,⟨0,-23,4,0⟩) (⟨0,28,0,0⟩,⟨20,0,0,0⟩) cell1556 cell1565

private theorem cell1567 : basis 21 ⟨1,-1,-1⟩ = (⟨0,-52,1,0⟩,⟨-12,0,0,-39⟩) := @tick 20 ⟨1,-1,-1⟩ (⟨0,-20,-32,0⟩,⟨20,0,0,32⟩) (⟨-27,0,0,28⟩,⟨0,-19,20,0⟩) cell1369 cell1566

private theorem cell1568 : basis 11 ⟨5,4,-4⟩ = zeroJ := off 11 ⟨5,4,-4⟩ (by decide +kernel)

private theorem cell1569 : basis 12 ⟨4,4,-4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 11 ⟨4,4,-4⟩ (⟨0,0,0,-1⟩,⟨0,0,1,0⟩) zeroJ cell1372 cell1568

private theorem cell1570 : basis 13 ⟨4,3,-4⟩ = (⟨0,-4,1,0⟩,⟨2,0,0,1⟩) := @tick 12 ⟨4,3,-4⟩ (⟨0,-4,0,0⟩,⟨2,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell1549 cell1569

private theorem cell1571 : basis 14 ⟨4,3,-3⟩ = (⟨0,-3,-12,0⟩,⟨1,0,0,-8⟩) := @tick 13 ⟨4,3,-3⟩ (⟨0,-4,1,0⟩,⟨2,0,0,1⟩) (⟨-8,0,0,-4⟩,⟨0,-4,4,0⟩) cell1570 cell940

private theorem cell1572 : basis 15 ⟨3,3,-3⟩ = (⟨-28,0,0,9⟩,⟨0,-12,-7,0⟩) := @tick 14 ⟨3,3,-3⟩ (⟨-8,0,0,20⟩,⟨0,0,-12,0⟩) (⟨0,-3,-12,0⟩,⟨1,0,0,-8⟩) cell1375 cell1571

private theorem cell1573 : basis 16 ⟨3,2,-3⟩ = (⟨0,30,-19,0⟩,⟨-6,0,0,-5⟩) := @tick 15 ⟨3,2,-3⟩ (⟨0,24,6,0⟩,⟨0,0,0,6⟩) (⟨-28,0,0,9⟩,⟨0,-12,-7,0⟩) cell1552 cell1572

private theorem cell1574 : basis 17 ⟨3,2,-2⟩ = (⟨0,11,34,0⟩,⟨-1,0,0,22⟩) := @tick 16 ⟨3,2,-2⟩ (⟨0,30,-19,0⟩,⟨-6,0,0,-5⟩) (⟨12,0,0,22⟩,⟨0,12,-10,0⟩) cell1573 cell946

private theorem cell1575 : basis 18 ⟨2,2,-2⟩ = (⟨42,0,0,-23⟩,⟨0,-2,21,0⟩) := @tick 17 ⟨2,2,-2⟩ (⟨22,0,0,-20⟩,⟨0,2,-4,0⟩) (⟨0,11,34,0⟩,⟨-1,0,0,22⟩) cell1378 cell1574

private theorem cell1576 : basis 19 ⟨2,1,-2⟩ = (⟨0,8,19,0⟩,⟨-4,0,0,-23⟩) := @tick 18 ⟨2,1,-2⟩ (⟨0,8,0,0⟩,⟨0,0,0,4⟩) (⟨42,0,0,-23⟩,⟨0,-2,21,0⟩) cell1555 cell1575

private theorem cell1577 : basis 20 ⟨2,1,-1⟩ = (⟨0,27,28,0⟩,⟨19,0,0,20⟩) := @tick 19 ⟨2,1,-1⟩ (⟨0,8,19,0⟩,⟨-4,0,0,-23⟩) (⟨0,0,0,28⟩,⟨0,0,-20,0⟩) cell1576 cell955

private theorem cell1578 : basis 21 ⟨1,1,-1⟩ = (⟨52,0,0,-1⟩,⟨0,12,39,0⟩) := @tick 20 ⟨1,1,-1⟩ (⟨20,0,0,-32⟩,⟨0,-20,32,0⟩) (⟨0,27,28,0⟩,⟨19,0,0,20⟩) cell1381 cell1577

private theorem cell1579 : basis 22 ⟨1,0,-1⟩ = (⟨0,-51,51,0⟩,⟨27,0,0,-27⟩) := @tick 21 ⟨1,0,-1⟩ (⟨0,-52,1,0⟩,⟨-12,0,0,-39⟩) (⟨52,0,0,-1⟩,⟨0,12,39,0⟩) cell1567 cell1578

private theorem cell1580 : basis 11 ⟨5,-4,4⟩ = zeroJ := off 11 ⟨5,-4,4⟩ (by decide +kernel)

private theorem cell1581 : basis 12 ⟨4,-4,4⟩ = (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) := @tick 11 ⟨4,-4,4⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) zeroJ cell1385 cell1580

private theorem cell1582 : basis 13 ⟨4,-3,4⟩ = (⟨1,0,0,-4⟩,⟨0,-1,-2,0⟩) := @tick 12 ⟨4,-3,4⟩ (⟨1,0,0,0⟩,⟨0,-1,0,0⟩) (⟨0,-4,0,0⟩,⟨-2,0,0,0⟩) cell1581 cell957

private theorem cell1583 : basis 14 ⟨4,-3,3⟩ = (⟨0,-12,-3,0⟩,⟨-8,0,0,1⟩) := @tick 13 ⟨4,-3,3⟩ (⟨0,-4,-8,0⟩,⟨-4,0,0,4⟩) (⟨1,0,0,-4⟩,⟨0,-1,-2,0⟩) cell1559 cell1582

private theorem cell1584 : basis 15 ⟨3,-3,3⟩ = (⟨-28,0,0,-9⟩,⟨0,12,-7,0⟩) := @tick 14 ⟨3,-3,3⟩ (⟨-20,0,0,8⟩,⟨0,12,0,0⟩) (⟨0,-12,-3,0⟩,⟨-8,0,0,1⟩) cell1388 cell1583

private theorem cell1585 : basis 16 ⟨3,-2,3⟩ = (⟨-19,0,0,30⟩,⟨0,5,6,0⟩) := @tick 15 ⟨3,-2,3⟩ (⟨-28,0,0,-9⟩,⟨0,12,-7,0⟩) (⟨0,24,-6,0⟩,⟨0,0,0,6⟩) cell1584 cell962

private theorem cell1586 : basis 17 ⟨3,-2,2⟩ = (⟨0,34,11,0⟩,⟨22,0,0,-1⟩) := @tick 16 ⟨3,-2,2⟩ (⟨0,22,12,0⟩,⟨10,0,0,-12⟩) (⟨-19,0,0,30⟩,⟨0,5,6,0⟩) cell1562 cell1585

private theorem cell1587 : basis 18 ⟨2,-2,2⟩ = (⟨42,0,0,23⟩,⟨0,2,21,0⟩) := @tick 17 ⟨2,-2,2⟩ (⟨20,0,0,-22⟩,⟨0,4,-2,0⟩) (⟨0,34,11,0⟩,⟨22,0,0,-1⟩) cell1391 cell1586

private theorem cell1588 : basis 19 ⟨2,-1,2⟩ = (⟨19,0,0,8⟩,⟨0,23,4,0⟩) := @tick 18 ⟨2,-1,2⟩ (⟨42,0,0,23⟩,⟨0,2,21,0⟩) (⟨0,8,0,0⟩,⟨0,0,0,4⟩) cell1587 cell970

private theorem cell1589 : basis 20 ⟨2,-1,1⟩ = (⟨0,28,27,0⟩,⟨20,0,0,19⟩) := @tick 19 ⟨2,-1,1⟩ (⟨0,28,0,0⟩,⟨20,0,0,0⟩) (⟨19,0,0,8⟩,⟨0,23,4,0⟩) cell1565 cell1588

private theorem cell1590 : basis 21 ⟨1,-1,1⟩ = (⟨52,0,0,1⟩,⟨0,-12,39,0⟩) := @tick 20 ⟨1,-1,1⟩ (⟨32,0,0,-20⟩,⟨0,-32,20,0⟩) (⟨0,28,27,0⟩,⟨20,0,0,19⟩) cell1394 cell1589

private theorem cell1591 : basis 22 ⟨1,0,1⟩ = (⟨51,0,0,-51⟩,⟨0,27,-27,0⟩) := @tick 21 ⟨1,0,1⟩ (⟨52,0,0,1⟩,⟨0,-12,39,0⟩) (⟨0,-52,-1,0⟩,⟨12,0,0,-39⟩) cell1590 cell981

private theorem cell1592 : basis 23 ⟨1,0,0⟩ = (⟨0,0,0,0⟩,⟨54,0,0,54⟩) := @tick 22 ⟨1,0,0⟩ (⟨0,-51,51,0⟩,⟨27,0,0,-27⟩) (⟨51,0,0,-51⟩,⟨0,27,-27,0⟩) cell1579 cell1591

private theorem cell1593 : basis 24 ⟨0,0,0⟩ = (⟨108,0,0,0⟩,⟨0,0,108,0⟩) := @tick 23 ⟨0,0,0⟩ (⟨54,0,0,-54⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨54,0,0,54⟩) cell1397 cell1592

private theorem cell1594 : basis 12 ⟨4,6,-4⟩ = zeroJ := off 12 ⟨4,6,-4⟩ (by decide +kernel)

private theorem cell1595 : basis 13 ⟨4,5,-4⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 12 ⟨4,5,-4⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell1569 cell1594

private theorem cell1596 : basis 14 ⟨4,5,-3⟩ = (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) := @tick 13 ⟨4,5,-3⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) (⟨0,-4,0,0⟩,⟨4,0,0,0⟩) cell1595 cell983

private theorem cell1597 : basis 15 ⟨3,5,-3⟩ = (⟨0,-12,-3,0⟩,⟨12,0,0,-3⟩) := @tick 14 ⟨3,5,-3⟩ (⟨0,-4,-8,0⟩,⟨4,0,0,-8⟩) (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) cell1447 cell1596

private theorem cell1598 : basis 16 ⟨3,4,-3⟩ = (⟨-37,0,0,-9⟩,⟨0,-19,9,0⟩) := @tick 15 ⟨3,4,-3⟩ (⟨-28,0,0,9⟩,⟨0,-12,-7,0⟩) (⟨0,-12,-3,0⟩,⟨12,0,0,-3⟩) cell1572 cell1597

private theorem cell1599 : basis 17 ⟨3,4,-2⟩ = (⟨-28,0,0,32⟩,⟨0,-10,-28,0⟩) := @tick 16 ⟨3,4,-2⟩ (⟨-37,0,0,-9⟩,⟨0,-19,9,0⟩) (⟨0,26,-6,0⟩,⟨-22,0,0,-6⟩) cell1598 cell988

private theorem cell1600 : basis 18 ⟨2,4,-2⟩ = (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) := @tick 17 ⟨2,4,-2⟩ (⟨0,28,8,0⟩,⟨-16,0,0,16⟩) (⟨-28,0,0,32⟩,⟨0,-10,-28,0⟩) cell1450 cell1599

private theorem cell1601 : basis 19 ⟨2,3,-2⟩ = (⟨65,0,0,32⟩,⟨0,19,-14,0⟩) := @tick 18 ⟨2,3,-2⟩ (⟨42,0,0,-23⟩,⟨0,-2,21,0⟩) (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) cell1575 cell1600

private theorem cell1602 : basis 20 ⟨2,3,-1⟩ = (⟨33,0,0,-12⟩,⟨0,5,-28,0⟩) := @tick 19 ⟨2,3,-1⟩ (⟨65,0,0,32⟩,⟨0,19,-14,0⟩) (⟨0,-12,0,0⟩,⟨-28,0,0,0⟩) cell1601 cell996

private theorem cell1603 : basis 21 ⟨1,3,-1⟩ = (⟨0,44,21,0⟩,⟨-12,0,0,33⟩) := @tick 20 ⟨1,3,-1⟩ (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) (⟨33,0,0,-12⟩,⟨0,5,-28,0⟩) cell1453 cell1602

private theorem cell1604 : basis 22 ⟨1,2,-1⟩ = (⟨53,0,0,23⟩,⟨0,51,21,0⟩) := @tick 21 ⟨1,2,-1⟩ (⟨52,0,0,-1⟩,⟨0,12,39,0⟩) (⟨0,44,21,0⟩,⟨-12,0,0,33⟩) cell1578 cell1603

private theorem cell1605 : basis 23 ⟨1,2,0⟩ = (⟨30,0,0,-30⟩,⟨0,72,72,0⟩) := @tick 22 ⟨1,2,0⟩ (⟨53,0,0,23⟩,⟨0,51,21,0⟩) (⟨0,-53,-23,0⟩,⟨51,0,0,21⟩) cell1604 cell1007

private theorem cell1606 : basis 24 ⟨0,2,0⟩ = zeroJ := @tick 23 ⟨0,2,0⟩ (⟨0,-72,72,0⟩,⟨30,0,0,30⟩) (⟨30,0,0,-30⟩,⟨0,72,72,0⟩) cell1456 cell1605

private theorem cell1607 : basis 25 ⟨0,1,0⟩ = (⟨108,0,0,0⟩,⟨0,108,0,0⟩) := @tick 24 ⟨0,1,0⟩ (⟨108,0,0,0⟩,⟨0,0,108,0⟩) zeroJ cell1593 cell1606

private theorem cell1608 : basis 13 ⟨4,-3,6⟩ = zeroJ := off 13 ⟨4,-3,6⟩ (by decide +kernel)

private theorem cell1609 : basis 14 ⟨4,-3,5⟩ = (⟨5,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 13 ⟨4,-3,5⟩ (⟨1,0,0,-4⟩,⟨0,-1,-2,0⟩) zeroJ cell1582 cell1608

private theorem cell1610 : basis 15 ⟨3,-3,5⟩ = (⟨0,-12,5,0⟩,⟨-4,0,0,-3⟩) := @tick 14 ⟨3,-3,5⟩ (⟨0,-12,0,0⟩,⟨-4,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,-3,0,0⟩) cell1500 cell1609

private theorem cell1611 : basis 16 ⟨3,-2,5⟩ = (⟨0,-7,-18,0⟩,⟨-1,0,0,-6⟩) := @tick 15 ⟨3,-2,5⟩ (⟨0,-12,5,0⟩,⟨-4,0,0,-3⟩) (⟨-8,0,0,-10⟩,⟨0,-8,-2,0⟩) cell1610 cell1010

private theorem cell1612 : basis 17 ⟨3,-2,4⟩ = (⟨-49,0,0,11⟩,⟨0,11,-7,0⟩) := @tick 16 ⟨3,-2,4⟩ (⟨-19,0,0,30⟩,⟨0,5,6,0⟩) (⟨0,-7,-18,0⟩,⟨-1,0,0,-6⟩) cell1585 cell1611

private theorem cell1613 : basis 18 ⟨2,-2,4⟩ = (⟨0,36,-38,0⟩,⟨-20,0,0,18⟩) := @tick 17 ⟨2,-2,4⟩ (⟨0,34,2,0⟩,⟨-10,0,0,10⟩) (⟨-49,0,0,11⟩,⟨0,11,-7,0⟩) cell1503 cell1612

private theorem cell1614 : basis 19 ⟨2,-1,4⟩ = (⟨0,-2,32,0⟩,⟨-38,0,0,32⟩) := @tick 18 ⟨2,-1,4⟩ (⟨0,36,-38,0⟩,⟨-20,0,0,18⟩) (⟨0,0,0,32⟩,⟨0,32,0,0⟩) cell1613 cell1016

private theorem cell1615 : basis 20 ⟨2,-1,3⟩ = (⟨11,0,0,-34⟩,⟨0,27,-6,0⟩) := @tick 19 ⟨2,-1,3⟩ (⟨19,0,0,8⟩,⟨0,23,4,0⟩) (⟨0,-2,32,0⟩,⟨-38,0,0,32⟩) cell1588 cell1614

private theorem cell1616 : basis 21 ⟨1,-1,3⟩ = (⟨0,44,-23,0⟩,⟨-12,0,0,33⟩) := @tick 20 ⟨1,-1,3⟩ (⟨0,28,16,0⟩,⟨-28,0,0,-16⟩) (⟨11,0,0,-34⟩,⟨0,27,-6,0⟩) cell1506 cell1615

private theorem cell1617 : basis 22 ⟨1,0,3⟩ = (⟨0,21,-21,0⟩,⟨-45,0,0,45⟩) := @tick 21 ⟨1,0,3⟩ (⟨0,44,-23,0⟩,⟨-12,0,0,33⟩) (⟨-44,0,0,23⟩,⟨0,12,-33,0⟩) cell1616 cell1025

private theorem cell1618 : basis 23 ⟨1,0,2⟩ = (⟨102,0,0,42⟩,⟨0,0,0,0⟩) := @tick 22 ⟨1,0,2⟩ (⟨51,0,0,-51⟩,⟨0,27,-27,0⟩) (⟨0,21,-21,0⟩,⟨-45,0,0,45⟩) cell1591 cell1617

private theorem cell1619 : basis 24 ⟨0,0,2⟩ = (⟨0,0,144,0⟩,⟨144,0,0,0⟩) := @tick 23 ⟨0,0,2⟩ (⟨0,0,0,0⟩,⟨102,0,0,-42⟩) (⟨102,0,0,42⟩,⟨0,0,0,0⟩) cell1509 cell1618

private theorem cell1620 : basis 25 ⟨0,1,2⟩ = (⟨0,144,36,0⟩,⟨144,0,0,-36⟩) := @tick 24 ⟨0,1,2⟩ (⟨0,0,144,0⟩,⟨144,0,0,0⟩) (⟨48,0,0,-12⟩,⟨0,12,48,0⟩) cell1619 cell1037

private theorem cell1621 : basis 26 ⟨0,1,1⟩ = (⟨108,0,0,108⟩,⟨0,108,108,0⟩) := @tick 25 ⟨0,1,1⟩ (⟨108,0,0,0⟩,⟨0,108,0,0⟩) (⟨0,144,36,0⟩,⟨144,0,0,-36⟩) cell1607 cell1620

private theorem cell1622 : basis 27 ⟨-1,1,1⟩ = (⟨0,0,216,0⟩,⟨216,0,0,0⟩) := @tick 26 ⟨-1,1,1⟩ (⟨0,-108,108,0⟩,⟨180,0,0,-36⟩) (⟨108,0,0,108⟩,⟨0,108,108,0⟩) cell1523 cell1621

private theorem cell1623 : basis 15 ⟨-5,7,-3⟩ = zeroJ := off 15 ⟨-5,7,-3⟩ (by decide +kernel)

private theorem cell1624 : basis 16 ⟨-5,6,-3⟩ = (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) := @tick 15 ⟨-5,6,-3⟩ (⟨0,0,5,0⟩,⟨0,0,0,5⟩) zeroJ cell1403 cell1623

private theorem cell1625 : basis 15 ⟨-5,7,-1⟩ = zeroJ := off 15 ⟨-5,7,-1⟩ (by decide +kernel)

private theorem cell1626 : basis 16 ⟨-5,6,-1⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨-5,6,-1⟩ (⟨0,0,0,10⟩,⟨0,0,-10,0⟩) zeroJ cell1406 cell1625

private theorem cell1627 : basis 17 ⟨-5,6,-2⟩ = (⟨0,5,-10,0⟩,⟨-5,0,0,-10⟩) := @tick 16 ⟨-5,6,-2⟩ (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1624 cell1626

private theorem cell1628 : basis 15 ⟨-3,7,-3⟩ = zeroJ := off 15 ⟨-3,7,-3⟩ (by decide +kernel)

private theorem cell1629 : basis 16 ⟨-3,6,-3⟩ = (⟨-15,0,0,0⟩,⟨0,-15,0,0⟩) := @tick 15 ⟨-3,6,-3⟩ (⟨-3,0,0,12⟩,⟨0,-3,-12,0⟩) zeroJ cell1412 cell1628

private theorem cell1630 : basis 15 ⟨-3,7,-1⟩ = zeroJ := off 15 ⟨-3,7,-1⟩ (by decide +kernel)

private theorem cell1631 : basis 16 ⟨-3,6,-1⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨-3,6,-1⟩ (⟨0,-2,-8,0⟩,⟨2,0,0,-8⟩) zeroJ cell752 cell1630

private theorem cell1632 : basis 17 ⟨-3,6,-2⟩ = (⟨-15,0,0,-10⟩,⟨0,-15,10,0⟩) := @tick 16 ⟨-3,6,-2⟩ (⟨-15,0,0,0⟩,⟨0,-15,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1629 cell1631

private theorem cell1633 : basis 18 ⟨-4,6,-2⟩ = (⟨0,-5,-25,0⟩,⟨5,0,0,-25⟩) := @tick 17 ⟨-4,6,-2⟩ (⟨0,5,-10,0⟩,⟨-5,0,0,-10⟩) (⟨-15,0,0,-10⟩,⟨0,-15,10,0⟩) cell1627 cell1632

private theorem cell1634 : basis 19 ⟨-4,5,-2⟩ = (⟨50,0,0,20⟩,⟨0,70,-20,0⟩) := @tick 18 ⟨-4,5,-2⟩ (⟨12,0,0,-38⟩,⟨0,10,60,0⟩) (⟨0,-5,-25,0⟩,⟨5,0,0,-25⟩) cell1415 cell1633

private theorem cell1635 : basis 15 ⟨-5,7,1⟩ = zeroJ := off 15 ⟨-5,7,1⟩ (by decide +kernel)

private theorem cell1636 : basis 16 ⟨-5,6,1⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨-5,6,1⟩ (⟨0,0,-10,0⟩,⟨0,0,0,-10⟩) zeroJ cell1418 cell1635

private theorem cell1637 : basis 17 ⟨-5,6,0⟩ = (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) := @tick 16 ⟨-5,6,0⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1626 cell1636

private theorem cell1638 : basis 15 ⟨-3,7,1⟩ = zeroJ := off 15 ⟨-3,7,1⟩ (by decide +kernel)

private theorem cell1639 : basis 16 ⟨-3,6,1⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨-3,6,1⟩ (⟨-2,0,0,8⟩,⟨0,-2,-8,0⟩) zeroJ cell760 cell1638

private theorem cell1640 : basis 17 ⟨-3,6,0⟩ = (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨-3,6,0⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1631 cell1639

private theorem cell1641 : basis 18 ⟨-4,6,0⟩ = zeroJ := @tick 17 ⟨-4,6,0⟩ (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) cell1637 cell1640

private theorem cell1642 : basis 19 ⟨-4,5,0⟩ = (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) := @tick 18 ⟨-4,5,0⟩ (⟨0,8,32,0⟩,⟨0,0,0,40⟩) zeroJ cell1421 cell1641

private theorem cell1643 : basis 20 ⟨-4,5,-1⟩ = (⟨30,0,0,40⟩,⟨0,50,-40,0⟩) := @tick 19 ⟨-4,5,-1⟩ (⟨50,0,0,20⟩,⟨0,70,-20,0⟩) (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) cell1634 cell1642

private theorem cell1644 : basis 15 ⟨-1,7,-3⟩ = zeroJ := off 15 ⟨-1,7,-3⟩ (by decide +kernel)

private theorem cell1645 : basis 16 ⟨-1,6,-3⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨-1,6,-3⟩ (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) zeroJ cell1427 cell1644

private theorem cell1646 : basis 15 ⟨-1,7,-1⟩ = zeroJ := off 15 ⟨-1,7,-1⟩ (by decide +kernel)

private theorem cell1647 : basis 16 ⟨-1,6,-1⟩ = (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 15 ⟨-1,6,-1⟩ (⟨-8,0,0,12⟩,⟨0,-8,-12,0⟩) zeroJ cell768 cell1646

private theorem cell1648 : basis 17 ⟨-1,6,-2⟩ = (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) := @tick 16 ⟨-1,6,-2⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) cell1645 cell1647

private theorem cell1649 : basis 18 ⟨-2,6,-2⟩ = (⟨-5,0,0,10⟩,⟨0,-5,-10,0⟩) := @tick 17 ⟨-2,6,-2⟩ (⟨-15,0,0,-10⟩,⟨0,-15,10,0⟩) (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) cell1632 cell1648

private theorem cell1650 : basis 19 ⟨-2,5,-2⟩ = (⟨0,50,5,0⟩,⟨-40,0,0,5⟩) := @tick 18 ⟨-2,5,-2⟩ (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) (⟨-5,0,0,10⟩,⟨0,-5,-10,0⟩) cell1430 cell1649

private theorem cell1651 : basis 15 ⟨-1,7,1⟩ = zeroJ := off 15 ⟨-1,7,1⟩ (by decide +kernel)

private theorem cell1652 : basis 16 ⟨-1,6,1⟩ = (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) := @tick 15 ⟨-1,6,1⟩ (⟨0,-8,-12,0⟩,⟨8,0,0,-12⟩) zeroJ cell773 cell1651

private theorem cell1653 : basis 17 ⟨-1,6,0⟩ = (⟨-20,0,0,-20⟩,⟨0,-20,20,0⟩) := @tick 16 ⟨-1,6,0⟩ (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) cell1647 cell1652

private theorem cell1654 : basis 18 ⟨-2,6,0⟩ = (⟨0,-20,-40,0⟩,⟨20,0,0,-40⟩) := @tick 17 ⟨-2,6,0⟩ (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) (⟨-20,0,0,-20⟩,⟨0,-20,20,0⟩) cell1640 cell1653

private theorem cell1655 : basis 19 ⟨-2,5,0⟩ = (⟨0,0,0,20⟩,⟨0,0,-20,0⟩) := @tick 18 ⟨-2,5,0⟩ zeroJ (⟨0,-20,-40,0⟩,⟨20,0,0,-40⟩) cell776 cell1654

private theorem cell1656 : basis 20 ⟨-2,5,-1⟩ = (⟨0,55,20,0⟩,⟨-45,0,0,20⟩) := @tick 19 ⟨-2,5,-1⟩ (⟨0,50,5,0⟩,⟨-40,0,0,5⟩) (⟨0,0,0,20⟩,⟨0,0,-20,0⟩) cell1650 cell1655

private theorem cell1657 : basis 21 ⟨-3,5,-1⟩ = (⟨-10,0,0,35⟩,⟨0,10,-25,0⟩) := @tick 20 ⟨-3,5,-1⟩ (⟨30,0,0,40⟩,⟨0,50,-40,0⟩) (⟨0,55,20,0⟩,⟨-45,0,0,20⟩) cell1643 cell1656

private theorem cell1658 : basis 22 ⟨-3,4,-1⟩ = (⟨0,5,25,0⟩,⟨95,0,0,35⟩) := @tick 21 ⟨-3,4,-1⟩ (⟨0,-18,23,0⟩,⟨50,0,0,-45⟩) (⟨-10,0,0,35⟩,⟨0,10,-25,0⟩) cell1433 cell1657

private theorem cell1659 : basis 15 ⟨-5,7,3⟩ = zeroJ := off 15 ⟨-5,7,3⟩ (by decide +kernel)

private theorem cell1660 : basis 16 ⟨-5,6,3⟩ = (⟨5,0,0,0⟩,⟨0,5,0,0⟩) := @tick 15 ⟨-5,6,3⟩ (⟨0,0,0,-5⟩,⟨0,0,5,0⟩) zeroJ cell1436 cell1659

private theorem cell1661 : basis 17 ⟨-5,6,2⟩ = (⟨0,-10,5,0⟩,⟨10,0,0,5⟩) := @tick 16 ⟨-5,6,2⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,5,0,0⟩) cell1636 cell1660

private theorem cell1662 : basis 15 ⟨-3,7,3⟩ = zeroJ := off 15 ⟨-3,7,3⟩ (by decide +kernel)

private theorem cell1663 : basis 16 ⟨-3,6,3⟩ = (⟨0,-15,0,0⟩,⟨15,0,0,0⟩) := @tick 15 ⟨-3,6,3⟩ (⟨0,-3,-12,0⟩,⟨3,0,0,-12⟩) zeroJ cell784 cell1662

private theorem cell1664 : basis 17 ⟨-3,6,2⟩ = (⟨-10,0,0,-15⟩,⟨0,-10,15,0⟩) := @tick 16 ⟨-3,6,2⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-15,0,0⟩,⟨15,0,0,0⟩) cell1639 cell1663

private theorem cell1665 : basis 18 ⟨-4,6,2⟩ = (⟨0,-5,-25,0⟩,⟨5,0,0,-25⟩) := @tick 17 ⟨-4,6,2⟩ (⟨0,-10,5,0⟩,⟨10,0,0,5⟩) (⟨-10,0,0,-15⟩,⟨0,-10,15,0⟩) cell1661 cell1664

private theorem cell1666 : basis 19 ⟨-4,5,2⟩ = (⟨-50,0,0,20⟩,⟨0,-70,-20,0⟩) := @tick 18 ⟨-4,5,2⟩ (⟨-12,0,0,38⟩,⟨0,-10,-60,0⟩) (⟨0,-5,-25,0⟩,⟨5,0,0,-25⟩) cell1439 cell1665

private theorem cell1667 : basis 20 ⟨-4,5,1⟩ = (⟨0,40,-30,0⟩,⟨-40,0,0,-50⟩) := @tick 19 ⟨-4,5,1⟩ (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) (⟨-50,0,0,20⟩,⟨0,-70,-20,0⟩) cell1642 cell1666

private theorem cell1668 : basis 15 ⟨-1,7,3⟩ = zeroJ := off 15 ⟨-1,7,3⟩ (by decide +kernel)

private theorem cell1669 : basis 16 ⟨-1,6,3⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨-1,6,3⟩ (⟨-4,0,0,6⟩,⟨0,-4,-6,0⟩) zeroJ cell790 cell1668

private theorem cell1670 : basis 17 ⟨-1,6,2⟩ = (⟨0,-20,-10,0⟩,⟨20,0,0,-10⟩) := @tick 16 ⟨-1,6,2⟩ (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1652 cell1669

private theorem cell1671 : basis 18 ⟨-2,6,2⟩ = (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) := @tick 17 ⟨-2,6,2⟩ (⟨-10,0,0,-15⟩,⟨0,-10,15,0⟩) (⟨0,-20,-10,0⟩,⟨20,0,0,-10⟩) cell1664 cell1670

private theorem cell1672 : basis 19 ⟨-2,5,2⟩ = (⟨0,50,-5,0⟩,⟨-40,0,0,-5⟩) := @tick 18 ⟨-2,5,2⟩ (⟨0,18,32,0⟩,⟨-4,0,0,36⟩) (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) cell793 cell1671

private theorem cell1673 : basis 20 ⟨-2,5,1⟩ = (⟨-20,0,0,55⟩,⟨0,-20,-45,0⟩) := @tick 19 ⟨-2,5,1⟩ (⟨0,0,0,20⟩,⟨0,0,-20,0⟩) (⟨0,50,-5,0⟩,⟨-40,0,0,-5⟩) cell1655 cell1672

private theorem cell1674 : basis 21 ⟨-3,5,1⟩ = (⟨0,10,35,0⟩,⟨10,0,0,25⟩) := @tick 20 ⟨-3,5,1⟩ (⟨0,40,-30,0⟩,⟨-40,0,0,-50⟩) (⟨-20,0,0,55⟩,⟨0,-20,-45,0⟩) cell1667 cell1673

private theorem cell1675 : basis 22 ⟨-3,4,1⟩ = (⟨-5,0,0,-25⟩,⟨0,95,35,0⟩) := @tick 21 ⟨-3,4,1⟩ (⟨18,0,0,23⟩,⟨0,50,45,0⟩) (⟨0,10,35,0⟩,⟨10,0,0,25⟩) cell1442 cell1674

private theorem cell1676 : basis 23 ⟨-3,4,0⟩ = (⟨0,30,-30,0⟩,⟨60,0,0,60⟩) := @tick 22 ⟨-3,4,0⟩ (⟨0,5,25,0⟩,⟨95,0,0,35⟩) (⟨-5,0,0,-25⟩,⟨0,95,35,0⟩) cell1658 cell1675

private theorem cell1677 : basis 15 ⟨1,7,-3⟩ = zeroJ := off 15 ⟨1,7,-3⟩ (by decide +kernel)

private theorem cell1678 : basis 16 ⟨1,6,-3⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨1,6,-3⟩ (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) zeroJ cell1448 cell1677

private theorem cell1679 : basis 15 ⟨1,7,-1⟩ = zeroJ := off 15 ⟨1,7,-1⟩ (by decide +kernel)

private theorem cell1680 : basis 16 ⟨1,6,-1⟩ = (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) := @tick 15 ⟨1,6,-1⟩ (⟨0,-12,-8,0⟩,⟨12,0,0,-8⟩) zeroJ cell801 cell1679

private theorem cell1681 : basis 17 ⟨1,6,-2⟩ = (⟨-10,0,0,-20⟩,⟨0,-10,20,0⟩) := @tick 16 ⟨1,6,-2⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) cell1678 cell1680

private theorem cell1682 : basis 18 ⟨0,6,-2⟩ = (⟨0,-30,-30,0⟩,⟨30,0,0,-30⟩) := @tick 17 ⟨0,6,-2⟩ (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) (⟨-10,0,0,-20⟩,⟨0,-10,20,0⟩) cell1648 cell1681

private theorem cell1683 : basis 19 ⟨0,5,-2⟩ = (⟨-20,0,0,0⟩,⟨0,20,0,0⟩) := @tick 18 ⟨0,5,-2⟩ (⟨0,0,0,20⟩,⟨0,20,0,0⟩) (⟨0,-30,-30,0⟩,⟨30,0,0,-30⟩) cell1451 cell1682

private theorem cell1684 : basis 15 ⟨1,7,1⟩ = zeroJ := off 15 ⟨1,7,1⟩ (by decide +kernel)

private theorem cell1685 : basis 16 ⟨1,6,1⟩ = (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 15 ⟨1,6,1⟩ (⟨-12,0,0,8⟩,⟨0,-12,-8,0⟩) zeroJ cell806 cell1684

private theorem cell1686 : basis 17 ⟨1,6,0⟩ = (⟨0,-20,-20,0⟩,⟨20,0,0,-20⟩) := @tick 16 ⟨1,6,0⟩ (⟨0,-20,0,0⟩,⟨20,0,0,0⟩) (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) cell1680 cell1685

private theorem cell1687 : basis 18 ⟨0,6,0⟩ = zeroJ := @tick 17 ⟨0,6,0⟩ (⟨-20,0,0,-20⟩,⟨0,-20,20,0⟩) (⟨0,-20,-20,0⟩,⟨20,0,0,-20⟩) cell1653 cell1686

private theorem cell1688 : basis 19 ⟨0,5,0⟩ = (⟨0,80,0,0⟩,⟨-80,0,0,0⟩) := @tick 18 ⟨0,5,0⟩ (⟨0,48,32,0⟩,⟨-32,0,0,48⟩) zeroJ cell809 cell1687

private theorem cell1689 : basis 20 ⟨0,5,-1⟩ = (⟨-20,0,0,80⟩,⟨0,20,-80,0⟩) := @tick 19 ⟨0,5,-1⟩ (⟨-20,0,0,0⟩,⟨0,20,0,0⟩) (⟨0,80,0,0⟩,⟨-80,0,0,0⟩) cell1683 cell1688

private theorem cell1690 : basis 21 ⟨-1,5,-1⟩ = (⟨0,75,60,0⟩,⟨-65,0,0,100⟩) := @tick 20 ⟨-1,5,-1⟩ (⟨0,55,20,0⟩,⟨-45,0,0,20⟩) (⟨-20,0,0,80⟩,⟨0,20,-80,0⟩) cell1656 cell1689

private theorem cell1691 : basis 22 ⟨-1,4,-1⟩ = (⟨-45,0,0,15⟩,⟨0,-65,35,0⟩) := @tick 21 ⟨-1,4,-1⟩ (⟨-33,0,0,12⟩,⟨0,-21,-44,0⟩) (⟨0,75,60,0⟩,⟨-65,0,0,100⟩) cell1454 cell1690

private theorem cell1692 : basis 15 ⟨1,7,3⟩ = zeroJ := off 15 ⟨1,7,3⟩ (by decide +kernel)

private theorem cell1693 : basis 16 ⟨1,6,3⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨1,6,3⟩ (⟨0,-6,-4,0⟩,⟨6,0,0,-4⟩) zeroJ cell814 cell1692

private theorem cell1694 : basis 17 ⟨1,6,2⟩ = (⟨-20,0,0,-10⟩,⟨0,-20,10,0⟩) := @tick 16 ⟨1,6,2⟩ (⟨-20,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1685 cell1693

private theorem cell1695 : basis 18 ⟨0,6,2⟩ = (⟨0,-30,-30,0⟩,⟨30,0,0,-30⟩) := @tick 17 ⟨0,6,2⟩ (⟨0,-20,-10,0⟩,⟨20,0,0,-10⟩) (⟨-20,0,0,-10⟩,⟨0,-20,10,0⟩) cell1670 cell1694

private theorem cell1696 : basis 19 ⟨0,5,2⟩ = (⟨20,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 18 ⟨0,5,2⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,-30,-30,0⟩,⟨30,0,0,-30⟩) cell817 cell1695

private theorem cell1697 : basis 20 ⟨0,5,1⟩ = (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) := @tick 19 ⟨0,5,1⟩ (⟨0,80,0,0⟩,⟨-80,0,0,0⟩) (⟨20,0,0,0⟩,⟨0,-20,0,0⟩) cell1688 cell1696

private theorem cell1698 : basis 21 ⟨-1,5,1⟩ = (⟨-75,0,0,60⟩,⟨0,-65,-100,0⟩) := @tick 20 ⟨-1,5,1⟩ (⟨-20,0,0,55⟩,⟨0,-20,-45,0⟩) (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) cell1673 cell1697

private theorem cell1699 : basis 22 ⟨-1,4,1⟩ = (⟨0,45,-15,0⟩,⟨-65,0,0,35⟩) := @tick 21 ⟨-1,4,1⟩ (⟨0,33,12,0⟩,⟨-21,0,0,44⟩) (⟨-75,0,0,60⟩,⟨0,-65,-100,0⟩) cell820 cell1698

private theorem cell1700 : basis 23 ⟨-1,4,0⟩ = (⟨-60,0,0,60⟩,⟨0,-30,-30,0⟩) := @tick 22 ⟨-1,4,0⟩ (⟨-45,0,0,15⟩,⟨0,-65,35,0⟩) (⟨0,45,-15,0⟩,⟨-65,0,0,35⟩) cell1691 cell1699

private theorem cell1701 : basis 24 ⟨-2,4,0⟩ = zeroJ := @tick 23 ⟨-2,4,0⟩ (⟨0,30,-30,0⟩,⟨60,0,0,60⟩) (⟨-60,0,0,60⟩,⟨0,-30,-30,0⟩) cell1676 cell1700

private theorem cell1702 : basis 25 ⟨-2,3,0⟩ = (⟨180,0,0,0⟩,⟨0,-60,0,0⟩) := @tick 24 ⟨-2,3,0⟩ (⟨36,0,0,-144⟩,⟨0,-120,60,0⟩) zeroJ cell1457 cell1701

private theorem cell1703 : basis 15 ⟨-5,7,5⟩ = zeroJ := off 15 ⟨-5,7,5⟩ (by decide +kernel)

private theorem cell1704 : basis 16 ⟨-5,6,5⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 15 ⟨-5,6,5⟩ (⟨0,0,1,0⟩,⟨0,0,0,1⟩) zeroJ cell1512 cell1703

private theorem cell1705 : basis 17 ⟨-5,6,4⟩ = (⟨5,0,0,1⟩,⟨0,5,-1,0⟩) := @tick 16 ⟨-5,6,4⟩ (⟨5,0,0,0⟩,⟨0,5,0,0⟩) (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) cell1660 cell1704

private theorem cell1706 : basis 15 ⟨-3,7,5⟩ = zeroJ := off 15 ⟨-3,7,5⟩ (by decide +kernel)

private theorem cell1707 : basis 16 ⟨-3,6,5⟩ = (⟨5,0,0,0⟩,⟨0,5,0,0⟩) := @tick 15 ⟨-3,6,5⟩ (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) zeroJ cell880 cell1706

private theorem cell1708 : basis 17 ⟨-3,6,4⟩ = (⟨0,-15,5,0⟩,⟨15,0,0,5⟩) := @tick 16 ⟨-3,6,4⟩ (⟨0,-15,0,0⟩,⟨15,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,5,0,0⟩) cell1663 cell1707

private theorem cell1709 : basis 18 ⟨-4,6,4⟩ = (⟨4,0,0,-20⟩,⟨0,4,20,0⟩) := @tick 17 ⟨-4,6,4⟩ (⟨5,0,0,1⟩,⟨0,5,-1,0⟩) (⟨0,-15,5,0⟩,⟨15,0,0,5⟩) cell1705 cell1708

private theorem cell1710 : basis 19 ⟨-4,5,4⟩ = (⟨0,-44,-16,0⟩,⟨76,0,0,-16⟩) := @tick 18 ⟨-4,5,4⟩ (⟨0,-12,-32,0⟩,⟨16,0,0,-60⟩) (⟨4,0,0,-20⟩,⟨0,4,20,0⟩) cell1515 cell1709

private theorem cell1711 : basis 20 ⟨-4,5,3⟩ = (⟨-70,0,0,-28⟩,⟨0,-90,60,0⟩) := @tick 19 ⟨-4,5,3⟩ (⟨-50,0,0,20⟩,⟨0,-70,-20,0⟩) (⟨0,-44,-16,0⟩,⟨76,0,0,-16⟩) cell1666 cell1710

private theorem cell1712 : basis 15 ⟨-1,7,5⟩ = zeroJ := off 15 ⟨-1,7,5⟩ (by decide +kernel)

private theorem cell1713 : basis 16 ⟨-1,6,5⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨-1,6,5⟩ (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) zeroJ cell885 cell1712

private theorem cell1714 : basis 17 ⟨-1,6,4⟩ = (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) := @tick 16 ⟨-1,6,4⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1669 cell1713

private theorem cell1715 : basis 18 ⟨-2,6,4⟩ = (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) := @tick 17 ⟨-2,6,4⟩ (⟨0,-15,5,0⟩,⟨15,0,0,5⟩) (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) cell1708 cell1714

private theorem cell1716 : basis 19 ⟨-2,5,4⟩ = (⟨-40,0,0,10⟩,⟨0,-80,-10,0⟩) := @tick 18 ⟨-2,5,4⟩ (⟨-24,0,0,16⟩,⟨0,-32,-48,0⟩) (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) cell888 cell1715

private theorem cell1717 : basis 20 ⟨-2,5,3⟩ = (⟨0,45,-30,0⟩,⟨-35,0,0,-70⟩) := @tick 19 ⟨-2,5,3⟩ (⟨0,50,-5,0⟩,⟨-40,0,0,-5⟩) (⟨-40,0,0,10⟩,⟨0,-80,-10,0⟩) cell1672 cell1716

private theorem cell1718 : basis 21 ⟨-3,5,3⟩ = (⟨-42,0,0,75⟩,⟨0,-30,-105,0⟩) := @tick 20 ⟨-3,5,3⟩ (⟨-70,0,0,-28⟩,⟨0,-90,60,0⟩) (⟨0,45,-30,0⟩,⟨-35,0,0,-70⟩) cell1711 cell1717

private theorem cell1719 : basis 22 ⟨-3,4,3⟩ = (⟨0,101,33,0⟩,⟨-209,0,0,75⟩) := @tick 21 ⟨-3,4,3⟩ (⟨0,62,39,0⟩,⟨-54,0,0,155⟩) (⟨-42,0,0,75⟩,⟨0,-30,-105,0⟩) cell1518 cell1718

private theorem cell1720 : basis 23 ⟨-3,4,2⟩ = (⟨20,0,0,68⟩,⟨0,130,-134,0⟩) := @tick 22 ⟨-3,4,2⟩ (⟨-5,0,0,-25⟩,⟨0,95,35,0⟩) (⟨0,101,33,0⟩,⟨-209,0,0,75⟩) cell1675 cell1719

private theorem cell1721 : basis 15 ⟨1,7,5⟩ = zeroJ := off 15 ⟨1,7,5⟩ (by decide +kernel)

private theorem cell1722 : basis 16 ⟨1,6,5⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨1,6,5⟩ (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) zeroJ cell893 cell1721

private theorem cell1723 : basis 17 ⟨1,6,4⟩ = (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨1,6,4⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1693 cell1722

private theorem cell1724 : basis 18 ⟨0,6,4⟩ = zeroJ := @tick 17 ⟨0,6,4⟩ (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) cell1714 cell1723

private theorem cell1725 : basis 19 ⟨0,5,4⟩ = (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) := @tick 18 ⟨0,5,4⟩ (⟨0,24,16,0⟩,⟨-16,0,0,24⟩) zeroJ cell896 cell1724

private theorem cell1726 : basis 20 ⟨0,5,3⟩ = (⟨20,0,0,40⟩,⟨0,-20,-40,0⟩) := @tick 19 ⟨0,5,3⟩ (⟨20,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) cell1696 cell1725

private theorem cell1727 : basis 21 ⟨-1,5,3⟩ = (⟨0,15,60,0⟩,⟨35,0,0,20⟩) := @tick 20 ⟨-1,5,3⟩ (⟨0,45,-30,0⟩,⟨-35,0,0,-70⟩) (⟨20,0,0,40⟩,⟨0,-20,-40,0⟩) cell1717 cell1726

private theorem cell1728 : basis 22 ⟨-1,4,3⟩ = (⟨15,0,0,-45⟩,⟨0,75,55,0⟩) := @tick 21 ⟨-1,4,3⟩ (⟨27,0,0,12⟩,⟨0,39,36,0⟩) (⟨0,15,60,0⟩,⟨35,0,0,20⟩) cell899 cell1727

private theorem cell1729 : basis 23 ⟨-1,4,2⟩ = (⟨0,30,-30,0⟩,⟨-100,0,0,20⟩) := @tick 22 ⟨-1,4,2⟩ (⟨0,45,-15,0⟩,⟨-65,0,0,35⟩) (⟨15,0,0,-45⟩,⟨0,75,55,0⟩) cell1699 cell1728

private theorem cell1730 : basis 24 ⟨-2,4,2⟩ = (⟨-48,0,0,60⟩,⟨0,-4,-80,0⟩) := @tick 23 ⟨-2,4,2⟩ (⟨20,0,0,68⟩,⟨0,130,-134,0⟩) (⟨0,30,-30,0⟩,⟨-100,0,0,20⟩) cell1720 cell1729

private theorem cell1731 : basis 25 ⟨-2,3,2⟩ = (⟨0,96,12,0⟩,⟨-184,0,0,76⟩) := @tick 24 ⟨-2,3,2⟩ (⟨0,84,12,0⟩,⟨-44,0,0,140⟩) (⟨-48,0,0,60⟩,⟨0,-4,-80,0⟩) cell1521 cell1730

private theorem cell1732 : basis 26 ⟨-2,3,1⟩ = (⟨180,0,0,84⟩,⟨0,-60,-108,0⟩) := @tick 25 ⟨-2,3,1⟩ (⟨180,0,0,0⟩,⟨0,-60,0,0⟩) (⟨0,96,12,0⟩,⟨-184,0,0,76⟩) cell1702 cell1731

private theorem cell1733 : basis 15 ⟨3,7,-3⟩ = zeroJ := off 15 ⟨3,7,-3⟩ (by decide +kernel)

private theorem cell1734 : basis 16 ⟨3,6,-3⟩ = (⟨0,-15,0,0⟩,⟨15,0,0,0⟩) := @tick 15 ⟨3,6,-3⟩ (⟨0,-12,-3,0⟩,⟨12,0,0,-3⟩) zeroJ cell1597 cell1733

private theorem cell1735 : basis 15 ⟨3,7,-1⟩ = zeroJ := off 15 ⟨3,7,-1⟩ (by decide +kernel)

private theorem cell1736 : basis 16 ⟨3,6,-1⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨3,6,-1⟩ (⟨-8,0,0,2⟩,⟨0,-8,-2,0⟩) zeroJ cell987 cell1735

private theorem cell1737 : basis 17 ⟨3,6,-2⟩ = (⟨0,-15,-10,0⟩,⟨15,0,0,-10⟩) := @tick 16 ⟨3,6,-2⟩ (⟨0,-15,0,0⟩,⟨15,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1734 cell1736

private theorem cell1738 : basis 18 ⟨2,6,-2⟩ = (⟨10,0,0,-5⟩,⟨0,10,5,0⟩) := @tick 17 ⟨2,6,-2⟩ (⟨-10,0,0,-20⟩,⟨0,-10,20,0⟩) (⟨0,-15,-10,0⟩,⟨15,0,0,-10⟩) cell1681 cell1737

private theorem cell1739 : basis 19 ⟨2,5,-2⟩ = (⟨0,40,5,0⟩,⟨-50,0,0,5⟩) := @tick 18 ⟨2,5,-2⟩ (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) (⟨10,0,0,-5⟩,⟨0,10,5,0⟩) cell1600 cell1738

private theorem cell1740 : basis 15 ⟨3,7,1⟩ = zeroJ := off 15 ⟨3,7,1⟩ (by decide +kernel)

private theorem cell1741 : basis 16 ⟨3,6,1⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨3,6,1⟩ (⟨0,-8,-2,0⟩,⟨8,0,0,-2⟩) zeroJ cell992 cell1740

private theorem cell1742 : basis 17 ⟨3,6,0⟩ = (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) := @tick 16 ⟨3,6,0⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1736 cell1741

private theorem cell1743 : basis 18 ⟨2,6,0⟩ = (⟨0,-40,-20,0⟩,⟨40,0,0,-20⟩) := @tick 17 ⟨2,6,0⟩ (⟨0,-20,-20,0⟩,⟨20,0,0,-20⟩) (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) cell1686 cell1742

private theorem cell1744 : basis 19 ⟨2,5,0⟩ = (⟨0,0,0,-20⟩,⟨0,0,20,0⟩) := @tick 18 ⟨2,5,0⟩ zeroJ (⟨0,-40,-20,0⟩,⟨40,0,0,-20⟩) cell995 cell1743

private theorem cell1745 : basis 20 ⟨2,5,-1⟩ = (⟨0,45,-20,0⟩,⟨-55,0,0,-20⟩) := @tick 19 ⟨2,5,-1⟩ (⟨0,40,5,0⟩,⟨-50,0,0,5⟩) (⟨0,0,0,-20⟩,⟨0,0,20,0⟩) cell1739 cell1744

private theorem cell1746 : basis 21 ⟨1,5,-1⟩ = (⟨-100,0,0,65⟩,⟨0,-60,-75,0⟩) := @tick 20 ⟨1,5,-1⟩ (⟨-20,0,0,80⟩,⟨0,20,-80,0⟩) (⟨0,45,-20,0⟩,⟨-55,0,0,-20⟩) cell1689 cell1745

private theorem cell1747 : basis 22 ⟨1,4,-1⟩ = (⟨0,65,-35,0⟩,⟨-45,0,0,15⟩) := @tick 21 ⟨1,4,-1⟩ (⟨0,44,21,0⟩,⟨-12,0,0,33⟩) (⟨-100,0,0,65⟩,⟨0,-60,-75,0⟩) cell1603 cell1746

private theorem cell1748 : basis 15 ⟨3,7,3⟩ = zeroJ := off 15 ⟨3,7,3⟩ (by decide +kernel)

private theorem cell1749 : basis 16 ⟨3,6,3⟩ = (⟨-15,0,0,0⟩,⟨0,-15,0,0⟩) := @tick 15 ⟨3,6,3⟩ (⟨-12,0,0,3⟩,⟨0,-12,-3,0⟩) zeroJ cell1000 cell1748

private theorem cell1750 : basis 17 ⟨3,6,2⟩ = (⟨0,-10,-15,0⟩,⟨10,0,0,-15⟩) := @tick 16 ⟨3,6,2⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-15,0,0,0⟩,⟨0,-15,0,0⟩) cell1741 cell1749

private theorem cell1751 : basis 18 ⟨2,6,2⟩ = (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) := @tick 17 ⟨2,6,2⟩ (⟨-20,0,0,-10⟩,⟨0,-20,10,0⟩) (⟨0,-10,-15,0⟩,⟨10,0,0,-15⟩) cell1694 cell1750

private theorem cell1752 : basis 19 ⟨2,5,2⟩ = (⟨0,40,-5,0⟩,⟨-50,0,0,-5⟩) := @tick 18 ⟨2,5,2⟩ (⟨0,36,4,0⟩,⟨-32,0,0,18⟩) (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) cell1003 cell1751

private theorem cell1753 : basis 20 ⟨2,5,1⟩ = (⟨20,0,0,45⟩,⟨0,20,-55,0⟩) := @tick 19 ⟨2,5,1⟩ (⟨0,0,0,-20⟩,⟨0,0,20,0⟩) (⟨0,40,-5,0⟩,⟨-50,0,0,-5⟩) cell1744 cell1752

private theorem cell1754 : basis 21 ⟨1,5,1⟩ = (⟨0,100,65,0⟩,⟨-60,0,0,75⟩) := @tick 20 ⟨1,5,1⟩ (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) (⟨20,0,0,45⟩,⟨0,20,-55,0⟩) cell1697 cell1753

private theorem cell1755 : basis 22 ⟨1,4,1⟩ = (⟨-65,0,0,35⟩,⟨0,-45,15,0⟩) := @tick 21 ⟨1,4,1⟩ (⟨-44,0,0,21⟩,⟨0,-12,-33,0⟩) (⟨0,100,65,0⟩,⟨-60,0,0,75⟩) cell1006 cell1754

private theorem cell1756 : basis 23 ⟨1,4,0⟩ = (⟨0,30,-30,0⟩,⟨-60,0,0,-60⟩) := @tick 22 ⟨1,4,0⟩ (⟨0,65,-35,0⟩,⟨-45,0,0,15⟩) (⟨-65,0,0,35⟩,⟨0,-45,15,0⟩) cell1747 cell1755

private theorem cell1757 : basis 24 ⟨0,4,0⟩ = (⟨-120,0,0,60⟩,⟨0,-60,-120,0⟩) := @tick 23 ⟨0,4,0⟩ (⟨-60,0,0,60⟩,⟨0,-30,-30,0⟩) (⟨0,30,-30,0⟩,⟨-60,0,0,-60⟩) cell1700 cell1756

private theorem cell1758 : basis 25 ⟨0,3,0⟩ = (⟨0,0,-60,0⟩,⟨0,0,0,60⟩) := @tick 24 ⟨0,3,0⟩ zeroJ (⟨-120,0,0,60⟩,⟨0,-60,-120,0⟩) cell1606 cell1757

private theorem cell1759 : basis 15 ⟨3,7,5⟩ = zeroJ := off 15 ⟨3,7,5⟩ (by decide +kernel)

private theorem cell1760 : basis 16 ⟨3,6,5⟩ = (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) := @tick 15 ⟨3,6,5⟩ (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) zeroJ cell1028 cell1759

private theorem cell1761 : basis 17 ⟨3,6,4⟩ = (⟨-15,0,0,5⟩,⟨0,-15,-5,0⟩) := @tick 16 ⟨3,6,4⟩ (⟨-15,0,0,0⟩,⟨0,-15,0,0⟩) (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) cell1749 cell1760

private theorem cell1762 : basis 18 ⟨2,6,4⟩ = (⟨0,-20,-10,0⟩,⟨20,0,0,-10⟩) := @tick 17 ⟨2,6,4⟩ (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) (⟨-15,0,0,5⟩,⟨0,-15,-5,0⟩) cell1723 cell1761

private theorem cell1763 : basis 19 ⟨2,5,4⟩ = (⟨80,0,0,-10⟩,⟨0,40,10,0⟩) := @tick 18 ⟨2,5,4⟩ (⟨48,0,0,-32⟩,⟨0,16,24,0⟩) (⟨0,-20,-10,0⟩,⟨20,0,0,-10⟩) cell1031 cell1762

private theorem cell1764 : basis 20 ⟨2,5,3⟩ = (⟨0,35,70,0⟩,⟨-45,0,0,30⟩) := @tick 19 ⟨2,5,3⟩ (⟨0,40,-5,0⟩,⟨-50,0,0,-5⟩) (⟨80,0,0,-10⟩,⟨0,40,10,0⟩) cell1752 cell1763

private theorem cell1765 : basis 21 ⟨1,5,3⟩ = (⟨-20,0,0,-35⟩,⟨0,-60,-15,0⟩) := @tick 20 ⟨1,5,3⟩ (⟨20,0,0,40⟩,⟨0,-20,-40,0⟩) (⟨0,35,70,0⟩,⟨-45,0,0,30⟩) cell1726 cell1764

private theorem cell1766 : basis 22 ⟨1,4,3⟩ = (⟨0,-75,-55,0⟩,⟨15,0,0,-45⟩) := @tick 21 ⟨1,4,3⟩ (⟨0,-36,-39,0⟩,⟨-12,0,0,-27⟩) (⟨-20,0,0,-35⟩,⟨0,-60,-15,0⟩) cell1034 cell1765

private theorem cell1767 : basis 23 ⟨1,4,2⟩ = (⟨-100,0,0,-20⟩,⟨0,-30,-30,0⟩) := @tick 22 ⟨1,4,2⟩ (⟨-65,0,0,35⟩,⟨0,-45,15,0⟩) (⟨0,-75,-55,0⟩,⟨15,0,0,-45⟩) cell1755 cell1766

private theorem cell1768 : basis 24 ⟨0,4,2⟩ = (⟨0,0,-120,0⟩,⟨-120,0,0,0⟩) := @tick 23 ⟨0,4,2⟩ (⟨0,30,-30,0⟩,⟨-100,0,0,20⟩) (⟨-100,0,0,-20⟩,⟨0,-30,-30,0⟩) cell1729 cell1767

private theorem cell1769 : basis 25 ⟨0,3,2⟩ = (⟨60,0,0,120⟩,⟨0,60,-120,0⟩) := @tick 24 ⟨0,3,2⟩ (⟨48,0,0,-12⟩,⟨0,12,48,0⟩) (⟨0,0,-120,0⟩,⟨-120,0,0,0⟩) cell1037 cell1768

private theorem cell1770 : basis 26 ⟨0,3,1⟩ = (⟨0,-60,180,0⟩,⟨-60,0,0,180⟩) := @tick 25 ⟨0,3,1⟩ (⟨0,0,-60,0⟩,⟨0,0,0,60⟩) (⟨60,0,0,120⟩,⟨0,60,-120,0⟩) cell1758 cell1769

private theorem cell1771 : basis 27 ⟨-1,3,1⟩ = (⟨96,0,0,-240⟩,⟨0,-168,120,0⟩) := @tick 26 ⟨-1,3,1⟩ (⟨180,0,0,84⟩,⟨0,-60,-108,0⟩) (⟨0,-60,180,0⟩,⟨-60,0,0,180⟩) cell1732 cell1770

private theorem cell1772 : basis 28 ⟨-1,2,1⟩ = (⟨0,216,-144,0⟩,⟨216,0,0,-288⟩) := @tick 27 ⟨-1,2,1⟩ (⟨0,0,216,0⟩,⟨216,0,0,0⟩) (⟨96,0,0,-240⟩,⟨0,-168,120,0⟩) cell1622 cell1771

private theorem cell1773 : basis 16 ⟨-5,-2,7⟩ = zeroJ := off 16 ⟨-5,-2,7⟩ (by decide +kernel)

private theorem cell1774 : basis 17 ⟨-5,-2,6⟩ = (⟨0,-5,0,0⟩,⟨-15,0,0,0⟩) := @tick 16 ⟨-5,-2,6⟩ (⟨0,-3,-2,0⟩,⟨-5,0,0,10⟩) zeroJ cell1465 cell1773

private theorem cell1775 : basis 16 ⟨-3,-2,7⟩ = zeroJ := off 16 ⟨-3,-2,7⟩ (by decide +kernel)

private theorem cell1776 : basis 17 ⟨-3,-2,6⟩ = (⟨-5,0,0,0⟩,⟨0,-25,0,0⟩) := @tick 16 ⟨-3,-2,6⟩ (⟨1,0,0,6⟩,⟨0,-7,-18,0⟩) zeroJ cell1470 cell1775

private theorem cell1777 : basis 18 ⟨-4,-2,6⟩ = (⟨0,-5,-5,0⟩,⟨-15,0,0,-25⟩) := @tick 17 ⟨-4,-2,6⟩ (⟨0,-5,0,0⟩,⟨-15,0,0,0⟩) (⟨-5,0,0,0⟩,⟨0,-25,0,0⟩) cell1774 cell1776

private theorem cell1778 : basis 16 ⟨-5,0,7⟩ = zeroJ := off 16 ⟨-5,0,7⟩ (by decide +kernel)

private theorem cell1779 : basis 17 ⟨-5,0,6⟩ = (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 16 ⟨-5,0,6⟩ (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) zeroJ cell1475 cell1778

private theorem cell1780 : basis 16 ⟨-3,0,7⟩ = zeroJ := off 16 ⟨-3,0,7⟩ (by decide +kernel)

private theorem cell1781 : basis 17 ⟨-3,0,6⟩ = (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨-3,0,6⟩ (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) zeroJ cell832 cell1780

private theorem cell1782 : basis 18 ⟨-4,0,6⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨-4,0,6⟩ (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) cell1779 cell1781

private theorem cell1783 : basis 19 ⟨-4,-1,6⟩ = (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) := @tick 18 ⟨-4,-1,6⟩ (⟨0,-5,-5,0⟩,⟨-15,0,0,-25⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell1777 cell1782

private theorem cell1784 : basis 20 ⟨-4,-1,5⟩ = (⟨0,0,0,10⟩,⟨0,80,-10,0⟩) := @tick 19 ⟨-4,-1,5⟩ (⟨8,0,0,8⟩,⟨0,40,40,0⟩) (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) cell1478 cell1783

private theorem cell1785 : basis 16 ⟨-1,-2,7⟩ = zeroJ := off 16 ⟨-1,-2,7⟩ (by decide +kernel)

private theorem cell1786 : basis 17 ⟨-1,-2,6⟩ = (⟨0,-30,0,0⟩,⟨-10,0,0,0⟩) := @tick 16 ⟨-1,-2,6⟩ (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) zeroJ cell1483 cell1785

private theorem cell1787 : basis 18 ⟨-2,-2,6⟩ = (⟨-5,0,0,-30⟩,⟨0,-25,-10,0⟩) := @tick 17 ⟨-2,-2,6⟩ (⟨-5,0,0,0⟩,⟨0,-25,0,0⟩) (⟨0,-30,0,0⟩,⟨-10,0,0,0⟩) cell1776 cell1786

private theorem cell1788 : basis 16 ⟨-1,0,7⟩ = zeroJ := off 16 ⟨-1,0,7⟩ (by decide +kernel)

private theorem cell1789 : basis 17 ⟨-1,0,6⟩ = (⟨0,0,0,0⟩,⟨0,-40,0,0⟩) := @tick 16 ⟨-1,0,6⟩ (⟨4,0,0,4⟩,⟨0,-20,-20,0⟩) zeroJ cell840 cell1788

private theorem cell1790 : basis 18 ⟨-2,0,6⟩ = (⟨0,-20,0,0⟩,⟨0,0,0,-40⟩) := @tick 17 ⟨-2,0,6⟩ (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-40,0,0⟩) cell1781 cell1789

private theorem cell1791 : basis 19 ⟨-2,-1,6⟩ = (⟨25,0,0,-20⟩,⟨0,-35,-40,0⟩) := @tick 18 ⟨-2,-1,6⟩ (⟨-5,0,0,-30⟩,⟨0,-25,-10,0⟩) (⟨0,-20,0,0⟩,⟨0,0,0,-40⟩) cell1787 cell1790

private theorem cell1792 : basis 20 ⟨-2,-1,5⟩ = (⟨0,70,5,0⟩,⟨-30,0,0,5⟩) := @tick 19 ⟨-2,-1,5⟩ (⟨0,38,32,0⟩,⟨2,0,0,32⟩) (⟨25,0,0,-20⟩,⟨0,-35,-40,0⟩) cell1486 cell1791

private theorem cell1793 : basis 21 ⟨-3,-1,5⟩ = (⟨-10,0,0,65⟩,⟨0,70,-25,0⟩) := @tick 20 ⟨-3,-1,5⟩ (⟨0,0,0,10⟩,⟨0,80,-10,0⟩) (⟨0,70,5,0⟩,⟨-30,0,0,5⟩) cell1784 cell1792

private theorem cell1794 : basis 16 ⟨-5,2,7⟩ = zeroJ := off 16 ⟨-5,2,7⟩ (by decide +kernel)

private theorem cell1795 : basis 17 ⟨-5,2,6⟩ = (⟨0,-5,0,0⟩,⟨15,0,0,0⟩) := @tick 16 ⟨-5,2,6⟩ (⟨0,-2,-3,0⟩,⟨10,0,0,-5⟩) zeroJ cell1491 cell1794

private theorem cell1796 : basis 16 ⟨-3,2,7⟩ = zeroJ := off 16 ⟨-3,2,7⟩ (by decide +kernel)

private theorem cell1797 : basis 17 ⟨-3,2,6⟩ = (⟨5,0,0,0⟩,⟨0,-25,0,0⟩) := @tick 16 ⟨-3,2,6⟩ (⟨6,0,0,1⟩,⟨0,-18,-7,0⟩) zeroJ cell848 cell1796

private theorem cell1798 : basis 18 ⟨-4,2,6⟩ = (⟨0,-5,5,0⟩,⟨15,0,0,-25⟩) := @tick 17 ⟨-4,2,6⟩ (⟨0,-5,0,0⟩,⟨15,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,-25,0,0⟩) cell1795 cell1797

private theorem cell1799 : basis 19 ⟨-4,1,6⟩ = (⟨20,0,0,-10⟩,⟨0,-20,-10,0⟩) := @tick 18 ⟨-4,1,6⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,-5,5,0⟩,⟨15,0,0,-25⟩) cell1782 cell1798

private theorem cell1800 : basis 20 ⟨-4,1,5⟩ = (⟨0,0,10,0⟩,⟨-80,0,0,-10⟩) := @tick 19 ⟨-4,1,5⟩ (⟨0,8,-8,0⟩,⟨-40,0,0,40⟩) (⟨20,0,0,-10⟩,⟨0,-20,-10,0⟩) cell1494 cell1799

private theorem cell1801 : basis 16 ⟨-1,2,7⟩ = zeroJ := off 16 ⟨-1,2,7⟩ (by decide +kernel)

private theorem cell1802 : basis 17 ⟨-1,2,6⟩ = (⟨0,-30,0,0⟩,⟨10,0,0,0⟩) := @tick 16 ⟨-1,2,6⟩ (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) zeroJ cell853 cell1801

private theorem cell1803 : basis 18 ⟨-2,2,6⟩ = (⟨5,0,0,-30⟩,⟨0,-25,10,0⟩) := @tick 17 ⟨-2,2,6⟩ (⟨5,0,0,0⟩,⟨0,-25,0,0⟩) (⟨0,-30,0,0⟩,⟨10,0,0,0⟩) cell1797 cell1802

private theorem cell1804 : basis 19 ⟨-2,1,6⟩ = (⟨0,-20,-25,0⟩,⟨40,0,0,-35⟩) := @tick 18 ⟨-2,1,6⟩ (⟨0,-20,0,0⟩,⟨0,0,0,-40⟩) (⟨5,0,0,-30⟩,⟨0,-25,10,0⟩) cell1790 cell1803

private theorem cell1805 : basis 20 ⟨-2,1,5⟩ = (⟨-70,0,0,5⟩,⟨0,30,5,0⟩) := @tick 19 ⟨-2,1,5⟩ (⟨-32,0,0,38⟩,⟨0,32,-2,0⟩) (⟨0,-20,-25,0⟩,⟨40,0,0,-35⟩) cell856 cell1804

private theorem cell1806 : basis 21 ⟨-3,1,5⟩ = (⟨0,10,-65,0⟩,⟨-70,0,0,25⟩) := @tick 20 ⟨-3,1,5⟩ (⟨0,0,10,0⟩,⟨-80,0,0,-10⟩) (⟨-70,0,0,5⟩,⟨0,30,5,0⟩) cell1800 cell1805

private theorem cell1807 : basis 22 ⟨-3,0,5⟩ = (⟨-75,0,0,75⟩,⟨0,45,-45,0⟩) := @tick 21 ⟨-3,0,5⟩ (⟨-10,0,0,65⟩,⟨0,70,-25,0⟩) (⟨0,10,-65,0⟩,⟨-70,0,0,25⟩) cell1793 cell1806

private theorem cell1808 : basis 23 ⟨-3,0,4⟩ = (⟨0,0,0,0⟩,⟨30,0,0,90⟩) := @tick 22 ⟨-3,0,4⟩ (⟨0,-39,39,0⟩,⟨15,0,0,-15⟩) (⟨-75,0,0,75⟩,⟨0,45,-45,0⟩) cell1497 cell1807

private theorem cell1809 : basis 16 ⟨1,-2,7⟩ = zeroJ := off 16 ⟨1,-2,7⟩ (by decide +kernel)

private theorem cell1810 : basis 17 ⟨1,-2,6⟩ = (⟨10,0,0,0⟩,⟨0,-30,0,0⟩) := @tick 16 ⟨1,-2,6⟩ (⟨6,0,0,-4⟩,⟨0,-10,-20,0⟩) zeroJ cell1502 cell1809

private theorem cell1811 : basis 18 ⟨0,-2,6⟩ = (⟨0,-30,10,0⟩,⟨-10,0,0,-30⟩) := @tick 17 ⟨0,-2,6⟩ (⟨0,-30,0,0⟩,⟨-10,0,0,0⟩) (⟨10,0,0,0⟩,⟨0,-30,0,0⟩) cell1786 cell1810

private theorem cell1812 : basis 16 ⟨1,0,7⟩ = zeroJ := off 16 ⟨1,0,7⟩ (by decide +kernel)

private theorem cell1813 : basis 17 ⟨1,0,6⟩ = (⟨0,-40,0,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨1,0,6⟩ (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) zeroJ cell864 cell1812

private theorem cell1814 : basis 18 ⟨0,0,6⟩ = (⟨0,0,0,-40⟩,⟨0,-40,0,0⟩) := @tick 17 ⟨0,0,6⟩ (⟨0,0,0,0⟩,⟨0,-40,0,0⟩) (⟨0,-40,0,0⟩,⟨0,0,0,0⟩) cell1789 cell1813

private theorem cell1815 : basis 19 ⟨0,-1,6⟩ = (⟨0,-20,-40,0⟩,⟨20,0,0,-40⟩) := @tick 18 ⟨0,-1,6⟩ (⟨0,-30,10,0⟩,⟨-10,0,0,-30⟩) (⟨0,0,0,-40⟩,⟨0,-40,0,0⟩) cell1811 cell1814

private theorem cell1816 : basis 20 ⟨0,-1,5⟩ = (⟨-80,0,0,20⟩,⟨0,80,-20,0⟩) := @tick 19 ⟨0,-1,5⟩ (⟨-32,0,0,48⟩,⟨0,32,48,0⟩) (⟨0,-20,-40,0⟩,⟨20,0,0,-40⟩) cell1505 cell1815

private theorem cell1817 : basis 21 ⟨-1,-1,5⟩ = (⟨0,75,-60,0⟩,⟨-35,0,0,100⟩) := @tick 20 ⟨-1,-1,5⟩ (⟨0,70,5,0⟩,⟨-30,0,0,5⟩) (⟨-80,0,0,20⟩,⟨0,80,-20,0⟩) cell1792 cell1816

private theorem cell1818 : basis 16 ⟨1,2,7⟩ = zeroJ := off 16 ⟨1,2,7⟩ (by decide +kernel)

private theorem cell1819 : basis 17 ⟨1,2,6⟩ = (⟨-10,0,0,0⟩,⟨0,-30,0,0⟩) := @tick 16 ⟨1,2,6⟩ (⟨-4,0,0,6⟩,⟨0,-20,-10,0⟩) zeroJ cell870 cell1818

private theorem cell1820 : basis 18 ⟨0,2,6⟩ = (⟨0,-30,-10,0⟩,⟨10,0,0,-30⟩) := @tick 17 ⟨0,2,6⟩ (⟨0,-30,0,0⟩,⟨10,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-30,0,0⟩) cell1802 cell1819

private theorem cell1821 : basis 19 ⟨0,1,6⟩ = (⟨40,0,0,-20⟩,⟨0,-40,-20,0⟩) := @tick 18 ⟨0,1,6⟩ (⟨0,0,0,-40⟩,⟨0,-40,0,0⟩) (⟨0,-30,-10,0⟩,⟨10,0,0,-30⟩) cell1814 cell1820

private theorem cell1822 : basis 20 ⟨0,1,5⟩ = (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) := @tick 19 ⟨0,1,5⟩ (⟨0,48,32,0⟩,⟨-48,0,0,32⟩) (⟨40,0,0,-20⟩,⟨0,-40,-20,0⟩) cell873 cell1821

private theorem cell1823 : basis 21 ⟨-1,1,5⟩ = (⟨-75,0,0,60⟩,⟨0,35,-100,0⟩) := @tick 20 ⟨-1,1,5⟩ (⟨-70,0,0,5⟩,⟨0,30,5,0⟩) (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) cell1805 cell1822

private theorem cell1824 : basis 22 ⟨-1,0,5⟩ = (⟨0,15,-15,0⟩,⟨-135,0,0,135⟩) := @tick 21 ⟨-1,0,5⟩ (⟨0,75,-60,0⟩,⟨-35,0,0,100⟩) (⟨-75,0,0,60⟩,⟨0,35,-100,0⟩) cell1817 cell1823

private theorem cell1825 : basis 23 ⟨-1,0,4⟩ = (⟨-90,0,0,30⟩,⟨0,0,0,0⟩) := @tick 22 ⟨-1,0,4⟩ (⟨-45,0,0,45⟩,⟨0,-21,21,0⟩) (⟨0,15,-15,0⟩,⟨-135,0,0,135⟩) cell1508 cell1824

private theorem cell1826 : basis 24 ⟨-2,0,4⟩ = (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) := @tick 23 ⟨-2,0,4⟩ (⟨0,0,0,0⟩,⟨30,0,0,90⟩) (⟨-90,0,0,30⟩,⟨0,0,0,0⟩) cell1808 cell1825

private theorem cell1827 : basis 16 ⟨-5,4,7⟩ = zeroJ := off 16 ⟨-5,4,7⟩ (by decide +kernel)

private theorem cell1828 : basis 17 ⟨-5,4,6⟩ = (⟨4,0,0,0⟩,⟨0,6,0,0⟩) := @tick 16 ⟨-5,4,6⟩ (⟨3,0,0,-1⟩,⟨0,5,1,0⟩) zeroJ cell1513 cell1827

private theorem cell1829 : basis 16 ⟨-3,4,7⟩ = zeroJ := off 16 ⟨-3,4,7⟩ (by decide +kernel)

private theorem cell1830 : basis 17 ⟨-3,4,6⟩ = (⟨0,-10,0,0⟩,⟨20,0,0,0⟩) := @tick 16 ⟨-3,4,6⟩ (⟨0,-7,-3,0⟩,⟨17,0,0,-3⟩) zeroJ cell881 cell1829

private theorem cell1831 : basis 18 ⟨-4,4,6⟩ = (⟨4,0,0,-10⟩,⟨0,6,20,0⟩) := @tick 17 ⟨-4,4,6⟩ (⟨4,0,0,0⟩,⟨0,6,0,0⟩) (⟨0,-10,0,0⟩,⟨20,0,0,0⟩) cell1828 cell1830

private theorem cell1832 : basis 19 ⟨-4,3,6⟩ = (⟨0,0,-6,0⟩,⟨40,0,0,-14⟩) := @tick 18 ⟨-4,3,6⟩ (⟨0,-5,5,0⟩,⟨15,0,0,-25⟩) (⟨4,0,0,-10⟩,⟨0,6,20,0⟩) cell1798 cell1831

private theorem cell1833 : basis 20 ⟨-4,3,5⟩ = (⟨-36,0,0,6⟩,⟨0,-124,26,0⟩) := @tick 19 ⟨-4,3,5⟩ (⟨-16,0,0,20⟩,⟨0,-80,-44,0⟩) (⟨0,0,-6,0⟩,⟨40,0,0,-14⟩) cell1516 cell1832

private theorem cell1834 : basis 16 ⟨-1,4,7⟩ = zeroJ := off 16 ⟨-1,4,7⟩ (by decide +kernel)

private theorem cell1835 : basis 17 ⟨-1,4,6⟩ = (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 16 ⟨-1,4,6⟩ (⟨2,0,0,2⟩,⟨0,-18,-2,0⟩) zeroJ cell886 cell1834

private theorem cell1836 : basis 18 ⟨-2,4,6⟩ = (⟨0,-10,0,0⟩,⟨20,0,0,-20⟩) := @tick 17 ⟨-2,4,6⟩ (⟨0,-10,0,0⟩,⟨20,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) cell1830 cell1835

private theorem cell1837 : basis 19 ⟨-2,3,6⟩ = (⟨35,0,0,-10⟩,⟨0,-15,0,0⟩) := @tick 18 ⟨-2,3,6⟩ (⟨5,0,0,-30⟩,⟨0,-25,10,0⟩) (⟨0,-10,0,0⟩,⟨20,0,0,-20⟩) cell1803 cell1836

private theorem cell1838 : basis 20 ⟨-2,3,5⟩ = (⟨0,-10,25,0⟩,⟨-90,0,0,-15⟩) := @tick 19 ⟨-2,3,5⟩ (⟨0,-2,-8,0⟩,⟨-74,0,0,16⟩) (⟨35,0,0,-10⟩,⟨0,-15,0,0⟩) cell889 cell1837

private theorem cell1839 : basis 21 ⟨-3,3,5⟩ = (⟨-42,0,0,-35⟩,⟨0,-98,-105,0⟩) := @tick 20 ⟨-3,3,5⟩ (⟨-36,0,0,6⟩,⟨0,-124,26,0⟩) (⟨0,-10,25,0⟩,⟨-90,0,0,-15⟩) cell1833 cell1838

private theorem cell1840 : basis 22 ⟨-3,2,5⟩ = (⟨0,-55,-77,0⟩,⟨-95,0,0,7⟩) := @tick 21 ⟨-3,2,5⟩ (⟨0,10,-65,0⟩,⟨-70,0,0,25⟩) (⟨-42,0,0,-35⟩,⟨0,-98,-105,0⟩) cell1806 cell1839

private theorem cell1841 : basis 23 ⟨-3,2,4⟩ = (⟨-26,0,0,22⟩,⟨0,176,-88,0⟩) := @tick 22 ⟨-3,2,4⟩ (⟨-3,0,0,23⟩,⟨0,75,101,0⟩) (⟨0,-55,-77,0⟩,⟨-95,0,0,7⟩) cell1519 cell1840

private theorem cell1842 : basis 16 ⟨1,4,7⟩ = zeroJ := off 16 ⟨1,4,7⟩ (by decide +kernel)

private theorem cell1843 : basis 17 ⟨1,4,6⟩ = (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨1,4,6⟩ (⟨0,-18,-2,0⟩,⟨-2,0,0,-2⟩) zeroJ cell894 cell1842

private theorem cell1844 : basis 18 ⟨0,4,6⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨0,4,6⟩ (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) cell1835 cell1843

private theorem cell1845 : basis 19 ⟨0,3,6⟩ = (⟨0,-40,-20,0⟩,⟨40,0,0,-20⟩) := @tick 18 ⟨0,3,6⟩ (⟨0,-30,-10,0⟩,⟨10,0,0,-30⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell1820 cell1844

private theorem cell1846 : basis 20 ⟨0,3,5⟩ = (⟨-40,0,0,-20⟩,⟨0,40,20,0⟩) := @tick 19 ⟨0,3,5⟩ (⟨-32,0,0,8⟩,⟨0,32,8,0⟩) (⟨0,-40,-20,0⟩,⟨40,0,0,-20⟩) cell897 cell1845

private theorem cell1847 : basis 21 ⟨-1,3,5⟩ = (⟨0,15,-60,0⟩,⟨-75,0,0,20⟩) := @tick 20 ⟨-1,3,5⟩ (⟨0,-10,25,0⟩,⟨-90,0,0,-15⟩) (⟨-40,0,0,-20⟩,⟨0,40,20,0⟩) cell1838 cell1846

private theorem cell1848 : basis 22 ⟨-1,2,5⟩ = (⟨-135,0,0,75⟩,⟨0,-65,-55,0⟩) := @tick 21 ⟨-1,2,5⟩ (⟨-75,0,0,60⟩,⟨0,35,-100,0⟩) (⟨0,15,-60,0⟩,⟨-75,0,0,20⟩) cell1823 cell1847

private theorem cell1849 : basis 23 ⟨-1,2,4⟩ = (⟨0,60,-60,0⟩,⟨-70,0,0,-10⟩) := @tick 22 ⟨-1,2,4⟩ (⟨0,21,39,0⟩,⟨-67,0,0,3⟩) (⟨-135,0,0,75⟩,⟨0,-65,-55,0⟩) cell900 cell1848

private theorem cell1850 : basis 24 ⟨-2,2,4⟩ = (⟨-48,0,0,120⟩,⟨0,88,-80,0⟩) := @tick 23 ⟨-2,2,4⟩ (⟨-26,0,0,22⟩,⟨0,176,-88,0⟩) (⟨0,60,-60,0⟩,⟨-70,0,0,-10⟩) cell1841 cell1849

private theorem cell1851 : basis 25 ⟨-2,1,4⟩ = (⟨0,-60,72,0⟩,⟨-60,0,0,168⟩) := @tick 24 ⟨-2,1,4⟩ (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) (⟨-48,0,0,120⟩,⟨0,88,-80,0⟩) cell1826 cell1850

private theorem cell1852 : basis 26 ⟨-2,1,3⟩ = (⟨-36,0,0,-132⟩,⟨0,156,108,0⟩) := @tick 25 ⟨-2,1,3⟩ (⟨36,0,0,72⟩,⟨0,60,96,0⟩) (⟨0,-60,72,0⟩,⟨-60,0,0,168⟩) cell1522 cell1851

private theorem cell1853 : basis 16 ⟨3,-2,7⟩ = zeroJ := off 16 ⟨3,-2,7⟩ (by decide +kernel)

private theorem cell1854 : basis 17 ⟨3,-2,6⟩ = (⟨0,-25,0,0⟩,⟨5,0,0,0⟩) := @tick 16 ⟨3,-2,6⟩ (⟨0,-7,-18,0⟩,⟨-1,0,0,-6⟩) zeroJ cell1611 cell1853

private theorem cell1855 : basis 18 ⟨2,-2,6⟩ = (⟨10,0,0,-25⟩,⟨0,-30,5,0⟩) := @tick 17 ⟨2,-2,6⟩ (⟨10,0,0,0⟩,⟨0,-30,0,0⟩) (⟨0,-25,0,0⟩,⟨5,0,0,0⟩) cell1810 cell1854

private theorem cell1856 : basis 16 ⟨3,0,7⟩ = zeroJ := off 16 ⟨3,0,7⟩ (by decide +kernel)

private theorem cell1857 : basis 17 ⟨3,0,6⟩ = (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 16 ⟨3,0,6⟩ (⟨2,0,0,2⟩,⟨0,-10,-10,0⟩) zeroJ cell1014 cell1856

private theorem cell1858 : basis 18 ⟨2,0,6⟩ = (⟨0,-40,0,0⟩,⟨0,0,0,-20⟩) := @tick 17 ⟨2,0,6⟩ (⟨0,-40,0,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) cell1813 cell1857

private theorem cell1859 : basis 19 ⟨2,-1,6⟩ = (⟨35,0,0,-40⟩,⟨0,-25,-20,0⟩) := @tick 18 ⟨2,-1,6⟩ (⟨10,0,0,-25⟩,⟨0,-30,5,0⟩) (⟨0,-40,0,0⟩,⟨0,0,0,-20⟩) cell1855 cell1858

private theorem cell1860 : basis 20 ⟨2,-1,5⟩ = (⟨0,30,-5,0⟩,⟨-70,0,0,-5⟩) := @tick 19 ⟨2,-1,5⟩ (⟨0,-2,32,0⟩,⟨-38,0,0,32⟩) (⟨35,0,0,-40⟩,⟨0,-25,-20,0⟩) cell1614 cell1859

private theorem cell1861 : basis 21 ⟨1,-1,5⟩ = (⟨-100,0,0,35⟩,⟨0,60,-75,0⟩) := @tick 20 ⟨1,-1,5⟩ (⟨-80,0,0,20⟩,⟨0,80,-20,0⟩) (⟨0,30,-5,0⟩,⟨-70,0,0,-5⟩) cell1816 cell1860

private theorem cell1862 : basis 16 ⟨3,2,7⟩ = zeroJ := off 16 ⟨3,2,7⟩ (by decide +kernel)

private theorem cell1863 : basis 17 ⟨3,2,6⟩ = (⟨0,-25,0,0⟩,⟨-5,0,0,0⟩) := @tick 16 ⟨3,2,6⟩ (⟨0,-18,-7,0⟩,⟨-6,0,0,-1⟩) zeroJ cell1020 cell1862

private theorem cell1864 : basis 18 ⟨2,2,6⟩ = (⟨-10,0,0,-25⟩,⟨0,-30,-5,0⟩) := @tick 17 ⟨2,2,6⟩ (⟨-10,0,0,0⟩,⟨0,-30,0,0⟩) (⟨0,-25,0,0⟩,⟨-5,0,0,0⟩) cell1819 cell1863

private theorem cell1865 : basis 19 ⟨2,1,6⟩ = (⟨0,-40,-35,0⟩,⟨20,0,0,-25⟩) := @tick 18 ⟨2,1,6⟩ (⟨0,-40,0,0⟩,⟨0,0,0,-20⟩) (⟨-10,0,0,-25⟩,⟨0,-30,-5,0⟩) cell1858 cell1864

private theorem cell1866 : basis 20 ⟨2,1,5⟩ = (⟨-30,0,0,-5⟩,⟨0,70,-5,0⟩) := @tick 19 ⟨2,1,5⟩ (⟨-32,0,0,-2⟩,⟨0,32,38,0⟩) (⟨0,-40,-35,0⟩,⟨20,0,0,-25⟩) cell1023 cell1865

private theorem cell1867 : basis 21 ⟨1,1,5⟩ = (⟨0,100,-35,0⟩,⟨-60,0,0,75⟩) := @tick 20 ⟨1,1,5⟩ (⟨0,80,20,0⟩,⟨-80,0,0,-20⟩) (⟨-30,0,0,-5⟩,⟨0,70,-5,0⟩) cell1822 cell1866

private theorem cell1868 : basis 22 ⟨1,0,5⟩ = (⟨-135,0,0,135⟩,⟨0,-15,15,0⟩) := @tick 21 ⟨1,0,5⟩ (⟨-100,0,0,35⟩,⟨0,60,-75,0⟩) (⟨0,100,-35,0⟩,⟨-60,0,0,75⟩) cell1861 cell1867

private theorem cell1869 : basis 23 ⟨1,0,4⟩ = (⟨0,0,0,0⟩,⟨-90,0,0,-30⟩) := @tick 22 ⟨1,0,4⟩ (⟨0,21,-21,0⟩,⟨-45,0,0,45⟩) (⟨-135,0,0,135⟩,⟨0,-15,15,0⟩) cell1617 cell1868

private theorem cell1870 : basis 24 ⟨0,0,4⟩ = (⟨-120,0,0,0⟩,⟨0,0,-120,0⟩) := @tick 23 ⟨0,0,4⟩ (⟨-90,0,0,30⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-90,0,0,-30⟩) cell1825 cell1869

private theorem cell1871 : basis 16 ⟨3,4,7⟩ = zeroJ := off 16 ⟨3,4,7⟩ (by decide +kernel)

private theorem cell1872 : basis 17 ⟨3,4,6⟩ = (⟨-20,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 16 ⟨3,4,6⟩ (⟨-17,0,0,3⟩,⟨0,-7,-3,0⟩) zeroJ cell1029 cell1871

private theorem cell1873 : basis 18 ⟨2,4,6⟩ = (⟨0,-20,-20,0⟩,⟨0,0,0,-10⟩) := @tick 17 ⟨2,4,6⟩ (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) (⟨-20,0,0,0⟩,⟨0,-10,0,0⟩) cell1843 cell1872

private theorem cell1874 : basis 19 ⟨2,3,6⟩ = (⟨15,0,0,0⟩,⟨0,-35,-10,0⟩) := @tick 18 ⟨2,3,6⟩ (⟨-10,0,0,-25⟩,⟨0,-30,-5,0⟩) (⟨0,-20,-20,0⟩,⟨0,0,0,-10⟩) cell1864 cell1873

private theorem cell1875 : basis 20 ⟨2,3,5⟩ = (⟨0,90,15,0⟩,⟨10,0,0,-25⟩) := @tick 19 ⟨2,3,5⟩ (⟨0,74,16,0⟩,⟨2,0,0,-8⟩) (⟨15,0,0,0⟩,⟨0,-35,-10,0⟩) cell1032 cell1874

private theorem cell1876 : basis 21 ⟨1,3,5⟩ = (⟨-20,0,0,75⟩,⟨0,60,-15,0⟩) := @tick 20 ⟨1,3,5⟩ (⟨-40,0,0,-20⟩,⟨0,40,20,0⟩) (⟨0,90,15,0⟩,⟨10,0,0,-25⟩) cell1846 cell1875

private theorem cell1877 : basis 22 ⟨1,2,5⟩ = (⟨0,65,55,0⟩,⟨-135,0,0,75⟩) := @tick 21 ⟨1,2,5⟩ (⟨0,100,-35,0⟩,⟨-60,0,0,75⟩) (⟨-20,0,0,75⟩,⟨0,60,-15,0⟩) cell1867 cell1876

private theorem cell1878 : basis 23 ⟨1,2,4⟩ = (⟨-70,0,0,10⟩,⟨0,-60,-60,0⟩) := @tick 22 ⟨1,2,4⟩ (⟨-67,0,0,3⟩,⟨0,-21,-39,0⟩) (⟨0,65,55,0⟩,⟨-135,0,0,75⟩) cell1035 cell1877

private theorem cell1879 : basis 24 ⟨0,2,4⟩ = (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) := @tick 23 ⟨0,2,4⟩ (⟨0,60,-60,0⟩,⟨-70,0,0,-10⟩) (⟨-70,0,0,10⟩,⟨0,-60,-60,0⟩) cell1849 cell1878

private theorem cell1880 : basis 25 ⟨0,1,4⟩ = (⟨-120,0,0,60⟩,⟨0,-120,-60,0⟩) := @tick 24 ⟨0,1,4⟩ (⟨-120,0,0,0⟩,⟨0,0,-120,0⟩) (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) cell1870 cell1879

private theorem cell1881 : basis 26 ⟨0,1,3⟩ = (⟨0,180,-60,0⟩,⟨180,0,0,-60⟩) := @tick 25 ⟨0,1,3⟩ (⟨0,144,36,0⟩,⟨144,0,0,-36⟩) (⟨-120,0,0,60⟩,⟨0,-120,-60,0⟩) cell1620 cell1880

private theorem cell1882 : basis 27 ⟨-1,1,3⟩ = (⟨96,0,0,240⟩,⟨0,264,120,0⟩) := @tick 26 ⟨-1,1,3⟩ (⟨-36,0,0,-132⟩,⟨0,156,108,0⟩) (⟨0,180,-60,0⟩,⟨180,0,0,-60⟩) cell1852 cell1881

private theorem cell1883 : basis 16 ⟨-5,6,7⟩ = zeroJ := off 16 ⟨-5,6,7⟩ (by decide +kernel)

private theorem cell1884 : basis 17 ⟨-5,6,6⟩ = (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) := @tick 16 ⟨-5,6,6⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) zeroJ cell1704 cell1883

private theorem cell1885 : basis 16 ⟨-3,6,7⟩ = zeroJ := off 16 ⟨-3,6,7⟩ (by decide +kernel)

private theorem cell1886 : basis 17 ⟨-3,6,6⟩ = (⟨5,0,0,0⟩,⟨0,5,0,0⟩) := @tick 16 ⟨-3,6,6⟩ (⟨5,0,0,0⟩,⟨0,5,0,0⟩) zeroJ cell1707 cell1885

private theorem cell1887 : basis 18 ⟨-4,6,6⟩ = (⟨0,1,5,0⟩,⟨-1,0,0,5⟩) := @tick 17 ⟨-4,6,6⟩ (⟨0,1,0,0⟩,⟨-1,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,5,0,0⟩) cell1884 cell1886

private theorem cell1888 : basis 19 ⟨-4,5,6⟩ = (⟨14,0,0,-4⟩,⟨0,26,4,0⟩) := @tick 18 ⟨-4,5,6⟩ (⟨4,0,0,-10⟩,⟨0,6,20,0⟩) (⟨0,1,5,0⟩,⟨-1,0,0,5⟩) cell1831 cell1887

private theorem cell1889 : basis 20 ⟨-4,5,5⟩ = (⟨0,-60,10,0⟩,⟨92,0,0,22⟩) := @tick 19 ⟨-4,5,5⟩ (⟨0,-44,-16,0⟩,⟨76,0,0,-16⟩) (⟨14,0,0,-4⟩,⟨0,26,4,0⟩) cell1710 cell1888

private theorem cell1890 : basis 16 ⟨-1,6,7⟩ = zeroJ := off 16 ⟨-1,6,7⟩ (by decide +kernel)

private theorem cell1891 : basis 17 ⟨-1,6,6⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 16 ⟨-1,6,6⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) zeroJ cell1713 cell1890

private theorem cell1892 : basis 18 ⟨-2,6,6⟩ = (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) := @tick 17 ⟨-2,6,6⟩ (⟨5,0,0,0⟩,⟨0,5,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1886 cell1891

private theorem cell1893 : basis 19 ⟨-2,5,6⟩ = (⟨0,-10,-5,0⟩,⟨40,0,0,-5⟩) := @tick 18 ⟨-2,5,6⟩ (⟨0,-10,0,0⟩,⟨20,0,0,-20⟩) (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) cell1836 cell1892

private theorem cell1894 : basis 20 ⟨-2,5,5⟩ = (⟨-50,0,0,-5⟩,⟨0,-90,35,0⟩) := @tick 19 ⟨-2,5,5⟩ (⟨-40,0,0,10⟩,⟨0,-80,-10,0⟩) (⟨0,-10,-5,0⟩,⟨40,0,0,-5⟩) cell1716 cell1893

private theorem cell1895 : basis 21 ⟨-3,5,5⟩ = (⟨0,-50,-55,0⟩,⟨70,0,0,-125⟩) := @tick 20 ⟨-3,5,5⟩ (⟨0,-60,10,0⟩,⟨92,0,0,22⟩) (⟨-50,0,0,-5⟩,⟨0,-90,35,0⟩) cell1889 cell1894

private theorem cell1896 : basis 22 ⟨-3,4,5⟩ = (⟨-7,0,0,5⟩,⟨0,-203,-55,0⟩) := @tick 21 ⟨-3,4,5⟩ (⟨-42,0,0,-35⟩,⟨0,-98,-105,0⟩) (⟨0,-50,-55,0⟩,⟨70,0,0,-125⟩) cell1839 cell1895

private theorem cell1897 : basis 23 ⟨-3,4,4⟩ = (⟨0,134,-2,0⟩,⟨-284,0,0,-148⟩) := @tick 22 ⟨-3,4,4⟩ (⟨0,101,33,0⟩,⟨-209,0,0,75⟩) (⟨-7,0,0,5⟩,⟨0,-203,-55,0⟩) cell1719 cell1896

private theorem cell1898 : basis 16 ⟨1,6,7⟩ = zeroJ := off 16 ⟨1,6,7⟩ (by decide +kernel)

private theorem cell1899 : basis 17 ⟨1,6,6⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 16 ⟨1,6,6⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) zeroJ cell1722 cell1898

private theorem cell1900 : basis 18 ⟨0,6,6⟩ = (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) := @tick 17 ⟨0,6,6⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1891 cell1899

private theorem cell1901 : basis 19 ⟨0,5,6⟩ = (⟨20,0,0,0⟩,⟨0,-20,0,0⟩) := @tick 18 ⟨0,5,6⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) cell1844 cell1900

private theorem cell1902 : basis 20 ⟨0,5,5⟩ = (⟨0,40,20,0⟩,⟨-40,0,0,-20⟩) := @tick 19 ⟨0,5,5⟩ (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) (⟨20,0,0,0⟩,⟨0,-20,0,0⟩) cell1725 cell1901

private theorem cell1903 : basis 21 ⟨-1,5,5⟩ = (⟨-45,0,0,20⟩,⟨0,-55,-60,0⟩) := @tick 20 ⟨-1,5,5⟩ (⟨-50,0,0,-5⟩,⟨0,-90,35,0⟩) (⟨0,40,20,0⟩,⟨-40,0,0,-20⟩) cell1894 cell1902

private theorem cell1904 : basis 22 ⟨-1,4,5⟩ = (⟨0,-45,-25,0⟩,⟨-95,0,0,5⟩) := @tick 21 ⟨-1,4,5⟩ (⟨0,15,-60,0⟩,⟨-75,0,0,20⟩) (⟨-45,0,0,20⟩,⟨0,-55,-60,0⟩) cell1847 cell1903

private theorem cell1905 : basis 23 ⟨-1,4,4⟩ = (⟨60,0,0,-20⟩,⟨0,130,-90,0⟩) := @tick 22 ⟨-1,4,4⟩ (⟨15,0,0,-45⟩,⟨0,75,55,0⟩) (⟨0,-45,-25,0⟩,⟨-95,0,0,5⟩) cell1728 cell1904

private theorem cell1906 : basis 24 ⟨-2,4,4⟩ = (⟨0,132,40,0⟩,⟨-136,0,0,220⟩) := @tick 23 ⟨-2,4,4⟩ (⟨0,134,-2,0⟩,⟨-284,0,0,-148⟩) (⟨60,0,0,-20⟩,⟨0,130,-90,0⟩) cell1897 cell1905

private theorem cell1907 : basis 25 ⟨-2,3,4⟩ = (⟨-168,0,0,92⟩,⟨0,8,84,0⟩) := @tick 24 ⟨-2,3,4⟩ (⟨-48,0,0,120⟩,⟨0,88,-80,0⟩) (⟨0,132,40,0⟩,⟨-136,0,0,220⟩) cell1850 cell1906

private theorem cell1908 : basis 26 ⟨-2,3,3⟩ = (⟨0,108,-76,0⟩,⟨-260,0,0,-76⟩) := @tick 25 ⟨-2,3,3⟩ (⟨0,96,12,0⟩,⟨-184,0,0,76⟩) (⟨-168,0,0,92⟩,⟨0,8,84,0⟩) cell1731 cell1907

private theorem cell1909 : basis 16 ⟨3,6,7⟩ = zeroJ := off 16 ⟨3,6,7⟩ (by decide +kernel)

private theorem cell1910 : basis 17 ⟨3,6,6⟩ = (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) := @tick 16 ⟨3,6,6⟩ (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) zeroJ cell1760 cell1909

private theorem cell1911 : basis 18 ⟨2,6,6⟩ = (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) := @tick 17 ⟨2,6,6⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) cell1899 cell1910

private theorem cell1912 : basis 19 ⟨2,5,6⟩ = (⟨0,-40,-5,0⟩,⟨10,0,0,-5⟩) := @tick 18 ⟨2,5,6⟩ (⟨0,-20,-20,0⟩,⟨0,0,0,-10⟩) (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) cell1873 cell1911

private theorem cell1913 : basis 20 ⟨2,5,5⟩ = (⟨90,0,0,-35⟩,⟨0,50,5,0⟩) := @tick 19 ⟨2,5,5⟩ (⟨80,0,0,-10⟩,⟨0,40,10,0⟩) (⟨0,-40,-5,0⟩,⟨10,0,0,-5⟩) cell1763 cell1912

private theorem cell1914 : basis 21 ⟨1,5,5⟩ = (⟨0,60,55,0⟩,⟨-20,0,0,45⟩) := @tick 20 ⟨1,5,5⟩ (⟨0,40,20,0⟩,⟨-40,0,0,-20⟩) (⟨90,0,0,-35⟩,⟨0,50,5,0⟩) cell1902 cell1913

private theorem cell1915 : basis 22 ⟨1,4,5⟩ = (⟨-95,0,0,5⟩,⟨0,45,25,0⟩) := @tick 21 ⟨1,4,5⟩ (⟨-20,0,0,75⟩,⟨0,60,-15,0⟩) (⟨0,60,55,0⟩,⟨-20,0,0,45⟩) cell1876 cell1914

private theorem cell1916 : basis 23 ⟨1,4,4⟩ = (⟨0,-130,-90,0⟩,⟨60,0,0,20⟩) := @tick 22 ⟨1,4,4⟩ (⟨0,-75,-55,0⟩,⟨15,0,0,-45⟩) (⟨-95,0,0,5⟩,⟨0,45,25,0⟩) cell1766 cell1915

private theorem cell1917 : basis 24 ⟨0,4,4⟩ = (⟨80,0,0,-40⟩,⟨0,40,80,0⟩) := @tick 23 ⟨0,4,4⟩ (⟨60,0,0,-20⟩,⟨0,130,-90,0⟩) (⟨0,-130,-90,0⟩,⟨60,0,0,20⟩) cell1905 cell1916

private theorem cell1918 : basis 25 ⟨0,3,4⟩ = (⟨0,-60,40,0⟩,⟨-60,0,0,-40⟩) := @tick 24 ⟨0,3,4⟩ (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) (⟨80,0,0,-40⟩,⟨0,40,80,0⟩) cell1879 cell1917

private theorem cell1919 : basis 26 ⟨0,3,3⟩ = (⟨-60,0,0,-100⟩,⟨0,-60,-100,0⟩) := @tick 25 ⟨0,3,3⟩ (⟨60,0,0,120⟩,⟨0,60,-120,0⟩) (⟨0,-60,40,0⟩,⟨-60,0,0,-40⟩) cell1769 cell1918

private theorem cell1920 : basis 27 ⟨-1,3,3⟩ = (⟨0,32,-160,0⟩,⟨-184,0,0,40⟩) := @tick 26 ⟨-1,3,3⟩ (⟨0,108,-76,0⟩,⟨-260,0,0,-76⟩) (⟨-60,0,0,-100⟩,⟨0,-60,-100,0⟩) cell1908 cell1919

private theorem cell1921 : basis 28 ⟨-1,2,3⟩ = (⟨-144,0,0,192⟩,⟨0,384,-144,0⟩) := @tick 27 ⟨-1,2,3⟩ (⟨96,0,0,240⟩,⟨0,264,120,0⟩) (⟨0,32,-160,0⟩,⟨-184,0,0,40⟩) cell1882 cell1920

private theorem cell1922 : basis 29 ⟨-1,2,2⟩ = (⟨0,72,48,0⟩,⟨504,0,0,528⟩) := @tick 28 ⟨-1,2,2⟩ (⟨0,216,-144,0⟩,⟨216,0,0,-288⟩) (⟨-144,0,0,192⟩,⟨0,384,-144,0⟩) cell1772 cell1921

private theorem cell1923 : basis 14 ⟨6,-3,-3⟩ = zeroJ := off 14 ⟨6,-3,-3⟩ (by decide +kernel)

private theorem cell1924 : basis 15 ⟨5,-3,-3⟩ = (⟨-15,0,0,0⟩,⟨0,9,0,0⟩) := @tick 14 ⟨5,-3,-3⟩ (⟨-3,0,0,12⟩,⟨0,1,8,0⟩) zeroJ cell1532 cell1923

private theorem cell1925 : basis 14 ⟨6,-1,-3⟩ = zeroJ := off 14 ⟨6,-1,-3⟩ (by decide +kernel)

private theorem cell1926 : basis 15 ⟨5,-1,-3⟩ = (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) := @tick 14 ⟨5,-1,-3⟩ (⟨0,-2,-8,0⟩,⟨2,0,0,4⟩) zeroJ cell1537 cell1925

private theorem cell1927 : basis 16 ⟨5,-2,-3⟩ = (⟨-15,0,0,-10⟩,⟨0,9,-2,0⟩) := @tick 15 ⟨5,-2,-3⟩ (⟨-15,0,0,0⟩,⟨0,9,0,0⟩) (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) cell1924 cell1926

private theorem cell1928 : basis 14 ⟨6,-3,-1⟩ = zeroJ := off 14 ⟨6,-3,-1⟩ (by decide +kernel)

private theorem cell1929 : basis 15 ⟨5,-3,-1⟩ = (⟨0,-10,0,0⟩,⟨-6,0,0,0⟩) := @tick 14 ⟨5,-3,-1⟩ (⟨0,-4,-6,0⟩,⟨0,0,0,6⟩) zeroJ cell1543 cell1928

private theorem cell1930 : basis 14 ⟨6,-1,-1⟩ = zeroJ := off 14 ⟨6,-1,-1⟩ (by decide +kernel)

private theorem cell1931 : basis 15 ⟨5,-1,-1⟩ = (⟨-20,0,0,0⟩,⟨0,4,0,0⟩) := @tick 14 ⟨5,-1,-1⟩ (⟨-8,0,0,12⟩,⟨0,4,0,0⟩) zeroJ cell912 cell1930

private theorem cell1932 : basis 16 ⟨5,-2,-1⟩ = (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) := @tick 15 ⟨5,-2,-1⟩ (⟨0,-10,0,0⟩,⟨-6,0,0,0⟩) (⟨-20,0,0,0⟩,⟨0,4,0,0⟩) cell1929 cell1931

private theorem cell1933 : basis 17 ⟨5,-2,-2⟩ = (⟨-5,0,0,10⟩,⟨0,7,-2,0⟩) := @tick 16 ⟨5,-2,-2⟩ (⟨-15,0,0,-10⟩,⟨0,9,-2,0⟩) (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) cell1927 cell1932

private theorem cell1934 : basis 18 ⟨4,-2,-2⟩ = (⟨0,45,5,0⟩,⟨23,0,0,9⟩) := @tick 17 ⟨4,-2,-2⟩ (⟨0,11,34,0⟩,⟨1,0,0,-22⟩) (⟨-5,0,0,10⟩,⟨0,7,-2,0⟩) cell1546 cell1933

private theorem cell1935 : basis 14 ⟨6,1,-3⟩ = zeroJ := off 14 ⟨6,1,-3⟩ (by decide +kernel)

private theorem cell1936 : basis 15 ⟨5,1,-3⟩ = (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) := @tick 14 ⟨5,1,-3⟩ (⟨-2,0,0,8⟩,⟨0,2,-4,0⟩) zeroJ cell1551 cell1935

private theorem cell1937 : basis 16 ⟨5,0,-3⟩ = (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) := @tick 15 ⟨5,0,-3⟩ (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) cell1926 cell1936

private theorem cell1938 : basis 14 ⟨6,1,-1⟩ = zeroJ := off 14 ⟨6,1,-1⟩ (by decide +kernel)

private theorem cell1939 : basis 15 ⟨5,1,-1⟩ = (⟨0,-20,0,0⟩,⟨4,0,0,0⟩) := @tick 14 ⟨5,1,-1⟩ (⟨0,-8,-12,0⟩,⟨4,0,0,0⟩) zeroJ cell920 cell1938

private theorem cell1940 : basis 16 ⟨5,0,-1⟩ = (⟨-20,0,0,-20⟩,⟨0,4,4,0⟩) := @tick 15 ⟨5,0,-1⟩ (⟨-20,0,0,0⟩,⟨0,4,0,0⟩) (⟨0,-20,0,0⟩,⟨4,0,0,0⟩) cell1931 cell1939

private theorem cell1941 : basis 17 ⟨5,0,-2⟩ = (⟨0,-20,-40,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨5,0,-2⟩ (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) (⟨-20,0,0,-20⟩,⟨0,4,4,0⟩) cell1937 cell1940

private theorem cell1942 : basis 18 ⟨4,0,-2⟩ = (⟨0,0,0,20⟩,⟨0,20,0,0⟩) := @tick 17 ⟨4,0,-2⟩ (⟨0,0,0,0⟩,⟨0,12,8,0⟩) (⟨0,-20,-40,0⟩,⟨0,0,0,0⟩) cell1554 cell1941

private theorem cell1943 : basis 19 ⟨4,-1,-2⟩ = (⟨0,50,20,0⟩,⟨14,0,0,20⟩) := @tick 18 ⟨4,-1,-2⟩ (⟨0,45,5,0⟩,⟨23,0,0,9⟩) (⟨0,0,0,20⟩,⟨0,20,0,0⟩) cell1934 cell1942

private theorem cell1944 : basis 14 ⟨6,-3,1⟩ = zeroJ := off 14 ⟨6,-3,1⟩ (by decide +kernel)

private theorem cell1945 : basis 15 ⟨5,-3,1⟩ = (⟨-10,0,0,0⟩,⟨0,6,0,0⟩) := @tick 14 ⟨5,-3,1⟩ (⟨-6,0,0,4⟩,⟨0,6,0,0⟩) zeroJ cell1560 cell1944

private theorem cell1946 : basis 14 ⟨6,-1,1⟩ = zeroJ := off 14 ⟨6,-1,1⟩ (by decide +kernel)

private theorem cell1947 : basis 15 ⟨5,-1,1⟩ = (⟨0,-20,0,0⟩,⟨-4,0,0,0⟩) := @tick 14 ⟨5,-1,1⟩ (⟨0,-12,-8,0⟩,⟨0,0,0,4⟩) zeroJ cell928 cell1946

private theorem cell1948 : basis 16 ⟨5,-2,1⟩ = (⟨-10,0,0,-20⟩,⟨0,6,-4,0⟩) := @tick 15 ⟨5,-2,1⟩ (⟨-10,0,0,0⟩,⟨0,6,0,0⟩) (⟨0,-20,0,0⟩,⟨-4,0,0,0⟩) cell1945 cell1947

private theorem cell1949 : basis 17 ⟨5,-2,0⟩ = (⟨0,-30,-30,0⟩,⟨-10,0,0,10⟩) := @tick 16 ⟨5,-2,0⟩ (⟨0,-10,-20,0⟩,⟨-6,0,0,4⟩) (⟨-10,0,0,-20⟩,⟨0,6,-4,0⟩) cell1932 cell1948

private theorem cell1950 : basis 18 ⟨4,-2,0⟩ = zeroJ := @tick 17 ⟨4,-2,0⟩ (⟨10,0,0,10⟩,⟨0,2,-2,0⟩) (⟨0,-30,-30,0⟩,⟨-10,0,0,10⟩) cell1563 cell1949

private theorem cell1951 : basis 14 ⟨6,1,1⟩ = zeroJ := off 14 ⟨6,1,1⟩ (by decide +kernel)

private theorem cell1952 : basis 15 ⟨5,1,1⟩ = (⟨-20,0,0,0⟩,⟨0,-4,0,0⟩) := @tick 14 ⟨5,1,1⟩ (⟨-12,0,0,8⟩,⟨0,0,-4,0⟩) zeroJ cell933 cell1951

private theorem cell1953 : basis 16 ⟨5,0,1⟩ = (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) := @tick 15 ⟨5,0,1⟩ (⟨0,-20,0,0⟩,⟨-4,0,0,0⟩) (⟨-20,0,0,0⟩,⟨0,-4,0,0⟩) cell1947 cell1952

private theorem cell1954 : basis 17 ⟨5,0,0⟩ = (⟨0,0,0,0⟩,⟨0,8,-8,0⟩) := @tick 16 ⟨5,0,0⟩ (⟨-20,0,0,-20⟩,⟨0,4,4,0⟩) (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) cell1940 cell1953

private theorem cell1955 : basis 18 ⟨4,0,0⟩ = (⟨0,80,0,0⟩,⟨0,0,0,16⟩) := @tick 17 ⟨4,0,0⟩ (⟨0,40,40,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,8,-8,0⟩) cell936 cell1954

private theorem cell1956 : basis 19 ⟨4,-1,0⟩ = (⟨0,0,0,80⟩,⟨0,0,16,0⟩) := @tick 18 ⟨4,-1,0⟩ zeroJ (⟨0,80,0,0⟩,⟨0,0,0,16⟩) cell1950 cell1955

private theorem cell1957 : basis 20 ⟨4,-1,-1⟩ = (⟨0,70,80,0⟩,⟨-6,0,0,-16⟩) := @tick 19 ⟨4,-1,-1⟩ (⟨0,50,20,0⟩,⟨14,0,0,20⟩) (⟨0,0,0,80⟩,⟨0,0,16,0⟩) cell1943 cell1956

private theorem cell1958 : basis 21 ⟨3,-1,-1⟩ = (⟨-55,0,0,-10⟩,⟨0,1,-22,0⟩) := @tick 20 ⟨3,-1,-1⟩ (⟨-27,0,0,28⟩,⟨0,-19,20,0⟩) (⟨0,70,80,0⟩,⟨-6,0,0,-16⟩) cell1566 cell1957

private theorem cell1959 : basis 14 ⟨6,3,-3⟩ = zeroJ := off 14 ⟨6,3,-3⟩ (by decide +kernel)

private theorem cell1960 : basis 15 ⟨5,3,-3⟩ = (⟨0,-15,0,0⟩,⟨9,0,0,0⟩) := @tick 14 ⟨5,3,-3⟩ (⟨0,-3,-12,0⟩,⟨1,0,0,-8⟩) zeroJ cell1571 cell1959

private theorem cell1961 : basis 16 ⟨5,2,-3⟩ = (⟨-10,0,0,-15⟩,⟨0,-2,9,0⟩) := @tick 15 ⟨5,2,-3⟩ (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) (⟨0,-15,0,0⟩,⟨9,0,0,0⟩) cell1936 cell1960

private theorem cell1962 : basis 14 ⟨6,3,-1⟩ = zeroJ := off 14 ⟨6,3,-1⟩ (by decide +kernel)

private theorem cell1963 : basis 15 ⟨5,3,-1⟩ = (⟨-10,0,0,0⟩,⟨0,-6,0,0⟩) := @tick 14 ⟨5,3,-1⟩ (⟨-4,0,0,6⟩,⟨0,0,-6,0⟩) zeroJ cell944 cell1962

private theorem cell1964 : basis 16 ⟨5,2,-1⟩ = (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) := @tick 15 ⟨5,2,-1⟩ (⟨0,-20,0,0⟩,⟨4,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-6,0,0⟩) cell1939 cell1963

private theorem cell1965 : basis 17 ⟨5,2,-2⟩ = (⟨5,0,0,-10⟩,⟨0,7,-2,0⟩) := @tick 16 ⟨5,2,-2⟩ (⟨-10,0,0,-15⟩,⟨0,-2,9,0⟩) (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) cell1961 cell1964

private theorem cell1966 : basis 18 ⟨4,2,-2⟩ = (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) := @tick 17 ⟨4,2,-2⟩ (⟨0,11,34,0⟩,⟨-1,0,0,22⟩) (⟨5,0,0,-10⟩,⟨0,7,-2,0⟩) cell1574 cell1965

private theorem cell1967 : basis 19 ⟨4,1,-2⟩ = (⟨-20,0,0,50⟩,⟨0,20,-14,0⟩) := @tick 18 ⟨4,1,-2⟩ (⟨0,0,0,20⟩,⟨0,20,0,0⟩) (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) cell1942 cell1966

private theorem cell1968 : basis 14 ⟨6,3,1⟩ = zeroJ := off 14 ⟨6,3,1⟩ (by decide +kernel)

private theorem cell1969 : basis 15 ⟨5,3,1⟩ = (⟨0,-10,0,0⟩,⟨6,0,0,0⟩) := @tick 14 ⟨5,3,1⟩ (⟨0,-6,-4,0⟩,⟨6,0,0,0⟩) zeroJ cell950 cell1968

private theorem cell1970 : basis 16 ⟨5,2,1⟩ = (⟨-20,0,0,-10⟩,⟨0,-4,6,0⟩) := @tick 15 ⟨5,2,1⟩ (⟨-20,0,0,0⟩,⟨0,-4,0,0⟩) (⟨0,-10,0,0⟩,⟨6,0,0,0⟩) cell1952 cell1969

private theorem cell1971 : basis 17 ⟨5,2,0⟩ = (⟨0,-30,-30,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨5,2,0⟩ (⟨0,-20,-10,0⟩,⟨4,0,0,-6⟩) (⟨-20,0,0,-10⟩,⟨0,-4,6,0⟩) cell1964 cell1970

private theorem cell1972 : basis 18 ⟨4,2,0⟩ = zeroJ := @tick 17 ⟨4,2,0⟩ (⟨-10,0,0,-10⟩,⟨0,2,-2,0⟩) (⟨0,-30,-30,0⟩,⟨10,0,0,-10⟩) cell953 cell1971

private theorem cell1973 : basis 19 ⟨4,1,0⟩ = (⟨0,80,0,0⟩,⟨-16,0,0,0⟩) := @tick 18 ⟨4,1,0⟩ (⟨0,80,0,0⟩,⟨0,0,0,16⟩) zeroJ cell1955 cell1972

private theorem cell1974 : basis 20 ⟨4,1,-1⟩ = (⟨-70,0,0,80⟩,⟨0,6,-16,0⟩) := @tick 19 ⟨4,1,-1⟩ (⟨-20,0,0,50⟩,⟨0,20,-14,0⟩) (⟨0,80,0,0⟩,⟨-16,0,0,0⟩) cell1967 cell1973

private theorem cell1975 : basis 21 ⟨3,1,-1⟩ = (⟨0,55,10,0⟩,⟨-1,0,0,22⟩) := @tick 20 ⟨3,1,-1⟩ (⟨0,27,28,0⟩,⟨19,0,0,20⟩) (⟨-70,0,0,80⟩,⟨0,6,-16,0⟩) cell1577 cell1974

private theorem cell1976 : basis 22 ⟨3,0,-1⟩ = (⟨-45,0,0,45⟩,⟨0,-21,21,0⟩) := @tick 21 ⟨3,0,-1⟩ (⟨-55,0,0,-10⟩,⟨0,1,-22,0⟩) (⟨0,55,10,0⟩,⟨-1,0,0,22⟩) cell1958 cell1975

private theorem cell1977 : basis 14 ⟨6,-3,3⟩ = zeroJ := off 14 ⟨6,-3,3⟩ (by decide +kernel)

private theorem cell1978 : basis 15 ⟨5,-3,3⟩ = (⟨0,-15,0,0⟩,⟨-9,0,0,0⟩) := @tick 14 ⟨5,-3,3⟩ (⟨0,-12,-3,0⟩,⟨-8,0,0,1⟩) zeroJ cell1583 cell1977

private theorem cell1979 : basis 14 ⟨6,-1,3⟩ = zeroJ := off 14 ⟨6,-1,3⟩ (by decide +kernel)

private theorem cell1980 : basis 15 ⟨5,-1,3⟩ = (⟨-10,0,0,0⟩,⟨0,2,0,0⟩) := @tick 14 ⟨5,-1,3⟩ (⟨-8,0,0,2⟩,⟨0,4,-2,0⟩) zeroJ cell961 cell1979

private theorem cell1981 : basis 16 ⟨5,-2,3⟩ = (⟨0,-15,-10,0⟩,⟨-9,0,0,2⟩) := @tick 15 ⟨5,-2,3⟩ (⟨0,-15,0,0⟩,⟨-9,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,2,0,0⟩) cell1978 cell1980

private theorem cell1982 : basis 17 ⟨5,-2,2⟩ = (⟨10,0,0,-5⟩,⟨0,2,-7,0⟩) := @tick 16 ⟨5,-2,2⟩ (⟨-10,0,0,-20⟩,⟨0,6,-4,0⟩) (⟨0,-15,-10,0⟩,⟨-9,0,0,2⟩) cell1948 cell1981

private theorem cell1983 : basis 18 ⟨4,-2,2⟩ = (⟨0,45,5,0⟩,⟨23,0,0,9⟩) := @tick 17 ⟨4,-2,2⟩ (⟨0,34,11,0⟩,⟨22,0,0,-1⟩) (⟨10,0,0,-5⟩,⟨0,2,-7,0⟩) cell1586 cell1982

private theorem cell1984 : basis 14 ⟨6,1,3⟩ = zeroJ := off 14 ⟨6,1,3⟩ (by decide +kernel)

private theorem cell1985 : basis 15 ⟨5,1,3⟩ = (⟨0,-10,0,0⟩,⟨2,0,0,0⟩) := @tick 14 ⟨5,1,3⟩ (⟨0,-8,-2,0⟩,⟨4,0,0,2⟩) zeroJ cell966 cell1984

private theorem cell1986 : basis 16 ⟨5,0,3⟩ = (⟨-10,0,0,-10⟩,⟨0,2,2,0⟩) := @tick 15 ⟨5,0,3⟩ (⟨-10,0,0,0⟩,⟨0,2,0,0⟩) (⟨0,-10,0,0⟩,⟨2,0,0,0⟩) cell1980 cell1985

private theorem cell1987 : basis 17 ⟨5,0,2⟩ = (⟨0,-40,-20,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨5,0,2⟩ (⟨0,-20,-20,0⟩,⟨-4,0,0,-4⟩) (⟨-10,0,0,-10⟩,⟨0,2,2,0⟩) cell1953 cell1986

private theorem cell1988 : basis 18 ⟨4,0,2⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨4,0,2⟩ (⟨0,0,0,0⟩,⟨0,-8,-12,0⟩) (⟨0,-40,-20,0⟩,⟨0,0,0,0⟩) cell969 cell1987

private theorem cell1989 : basis 19 ⟨4,-1,2⟩ = (⟨0,50,-20,0⟩,⟨14,0,0,-20⟩) := @tick 18 ⟨4,-1,2⟩ (⟨0,45,5,0⟩,⟨23,0,0,9⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell1983 cell1988

private theorem cell1990 : basis 20 ⟨4,-1,1⟩ = (⟨-80,0,0,70⟩,⟨0,16,-6,0⟩) := @tick 19 ⟨4,-1,1⟩ (⟨0,0,0,80⟩,⟨0,0,16,0⟩) (⟨0,50,-20,0⟩,⟨14,0,0,-20⟩) cell1956 cell1989

private theorem cell1991 : basis 21 ⟨3,-1,1⟩ = (⟨0,55,-10,0⟩,⟨1,0,0,22⟩) := @tick 20 ⟨3,-1,1⟩ (⟨0,28,27,0⟩,⟨20,0,0,19⟩) (⟨-80,0,0,70⟩,⟨0,16,-6,0⟩) cell1589 cell1990

private theorem cell1992 : basis 14 ⟨6,3,3⟩ = zeroJ := off 14 ⟨6,3,3⟩ (by decide +kernel)

private theorem cell1993 : basis 15 ⟨5,3,3⟩ = (⟨-15,0,0,0⟩,⟨0,-9,0,0⟩) := @tick 14 ⟨5,3,3⟩ (⟨-12,0,0,3⟩,⟨0,-8,-1,0⟩) zeroJ cell974 cell1992

private theorem cell1994 : basis 16 ⟨5,2,3⟩ = (⟨0,-10,-15,0⟩,⟨2,0,0,-9⟩) := @tick 15 ⟨5,2,3⟩ (⟨0,-10,0,0⟩,⟨2,0,0,0⟩) (⟨-15,0,0,0⟩,⟨0,-9,0,0⟩) cell1985 cell1993

private theorem cell1995 : basis 17 ⟨5,2,2⟩ = (⟨-10,0,0,5⟩,⟨0,2,-7,0⟩) := @tick 16 ⟨5,2,2⟩ (⟨-20,0,0,-10⟩,⟨0,-4,6,0⟩) (⟨0,-10,-15,0⟩,⟨2,0,0,-9⟩) cell1970 cell1994

private theorem cell1996 : basis 18 ⟨4,2,2⟩ = (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) := @tick 17 ⟨4,2,2⟩ (⟨0,34,11,0⟩,⟨-22,0,0,1⟩) (⟨-10,0,0,5⟩,⟨0,2,-7,0⟩) cell977 cell1995

private theorem cell1997 : basis 19 ⟨4,1,2⟩ = (⟨20,0,0,50⟩,⟨0,-20,-14,0⟩) := @tick 18 ⟨4,1,2⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) cell1988 cell1996

private theorem cell1998 : basis 20 ⟨4,1,1⟩ = (⟨0,80,70,0⟩,⟨-16,0,0,-6⟩) := @tick 19 ⟨4,1,1⟩ (⟨0,80,0,0⟩,⟨-16,0,0,0⟩) (⟨20,0,0,50⟩,⟨0,-20,-14,0⟩) cell1973 cell1997

private theorem cell1999 : basis 21 ⟨3,1,1⟩ = (⟨-55,0,0,10⟩,⟨0,-1,-22,0⟩) := @tick 20 ⟨3,1,1⟩ (⟨-28,0,0,27⟩,⟨0,-20,19,0⟩) (⟨0,80,70,0⟩,⟨-16,0,0,-6⟩) cell980 cell1998

private theorem cell2000 : basis 22 ⟨3,0,1⟩ = (⟨0,45,-45,0⟩,⟨-21,0,0,21⟩) := @tick 21 ⟨3,0,1⟩ (⟨0,55,-10,0⟩,⟨1,0,0,22⟩) (⟨-55,0,0,10⟩,⟨0,-1,-22,0⟩) cell1991 cell1999

private theorem cell2001 : basis 23 ⟨3,0,0⟩ = (⟨-90,0,0,90⟩,⟨0,0,0,0⟩) := @tick 22 ⟨3,0,0⟩ (⟨-45,0,0,45⟩,⟨0,-21,21,0⟩) (⟨0,45,-45,0⟩,⟨-21,0,0,21⟩) cell1976 cell2000

private theorem cell2002 : basis 24 ⟨2,0,0⟩ = zeroJ := @tick 23 ⟨2,0,0⟩ (⟨0,0,0,0⟩,⟨54,0,0,54⟩) (⟨-90,0,0,90⟩,⟨0,0,0,0⟩) cell1592 cell2001

private theorem cell2003 : basis 14 ⟨6,5,-3⟩ = zeroJ := off 14 ⟨6,5,-3⟩ (by decide +kernel)

private theorem cell2004 : basis 15 ⟨5,5,-3⟩ = (⟨5,0,0,0⟩,⟨0,5,0,0⟩) := @tick 14 ⟨5,5,-3⟩ (⟨1,0,0,-4⟩,⟨0,1,4,0⟩) zeroJ cell1596 cell2003

private theorem cell2005 : basis 16 ⟨5,4,-3⟩ = (⟨0,-15,5,0⟩,⟨9,0,0,5⟩) := @tick 15 ⟨5,4,-3⟩ (⟨0,-15,0,0⟩,⟨9,0,0,0⟩) (⟨5,0,0,0⟩,⟨0,5,0,0⟩) cell1960 cell2004

private theorem cell2006 : basis 14 ⟨6,5,-1⟩ = zeroJ := off 14 ⟨6,5,-1⟩ (by decide +kernel)

private theorem cell2007 : basis 15 ⟨5,5,-1⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 14 ⟨5,5,-1⟩ (⟨0,-4,-6,0⟩,⟨4,0,0,-6⟩) zeroJ cell986 cell2006

private theorem cell2008 : basis 16 ⟨5,4,-1⟩ = (⟨-10,0,0,-10⟩,⟨0,-6,10,0⟩) := @tick 15 ⟨5,4,-1⟩ (⟨-10,0,0,0⟩,⟨0,-6,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell1963 cell2007

private theorem cell2009 : basis 17 ⟨5,4,-2⟩ = (⟨0,-10,-20,0⟩,⟨4,0,0,-16⟩) := @tick 16 ⟨5,4,-2⟩ (⟨0,-15,5,0⟩,⟨9,0,0,5⟩) (⟨-10,0,0,-10⟩,⟨0,-6,10,0⟩) cell2005 cell2008

private theorem cell2010 : basis 18 ⟨4,4,-2⟩ = (⟨-60,0,0,10⟩,⟨0,-38,-12,0⟩) := @tick 17 ⟨4,4,-2⟩ (⟨-28,0,0,32⟩,⟨0,-10,-28,0⟩) (⟨0,-10,-20,0⟩,⟨4,0,0,-16⟩) cell1599 cell2009

private theorem cell2011 : basis 19 ⟨4,3,-2⟩ = (⟨0,40,-50,0⟩,⟨-32,0,0,-26⟩) := @tick 18 ⟨4,3,-2⟩ (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) (⟨-60,0,0,10⟩,⟨0,-38,-12,0⟩) cell1966 cell2010

private theorem cell2012 : basis 14 ⟨6,5,1⟩ = zeroJ := off 14 ⟨6,5,1⟩ (by decide +kernel)

private theorem cell2013 : basis 15 ⟨5,5,1⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 14 ⟨5,5,1⟩ (⟨-6,0,0,4⟩,⟨0,-6,-4,0⟩) zeroJ cell991 cell2012

private theorem cell2014 : basis 16 ⟨5,4,1⟩ = (⟨0,-10,-10,0⟩,⟨6,0,0,-10⟩) := @tick 15 ⟨5,4,1⟩ (⟨0,-10,0,0⟩,⟨6,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell1969 cell2013

private theorem cell2015 : basis 17 ⟨5,4,0⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := @tick 16 ⟨5,4,0⟩ (⟨-10,0,0,-10⟩,⟨0,-6,10,0⟩) (⟨0,-10,-10,0⟩,⟨6,0,0,-10⟩) cell2008 cell2014

private theorem cell2016 : basis 18 ⟨4,4,0⟩ = (⟨0,40,0,0⟩,⟨-32,0,0,8⟩) := @tick 17 ⟨4,4,0⟩ (⟨0,20,20,0⟩,⟨-16,0,0,16⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) cell994 cell2015

private theorem cell2017 : basis 19 ⟨4,3,0⟩ = (⟨0,0,0,40⟩,⟨0,0,-24,0⟩) := @tick 18 ⟨4,3,0⟩ zeroJ (⟨0,40,0,0⟩,⟨-32,0,0,8⟩) cell1972 cell2016

private theorem cell2018 : basis 20 ⟨4,3,-1⟩ = (⟨0,-10,40,0⟩,⟨-6,0,0,24⟩) := @tick 19 ⟨4,3,-1⟩ (⟨0,40,-50,0⟩,⟨-32,0,0,-26⟩) (⟨0,0,0,40⟩,⟨0,0,-24,0⟩) cell2011 cell2017

private theorem cell2019 : basis 21 ⟨3,3,-1⟩ = (⟨45,0,0,-50⟩,⟨0,-23,18,0⟩) := @tick 20 ⟨3,3,-1⟩ (⟨33,0,0,-12⟩,⟨0,5,-28,0⟩) (⟨0,-10,40,0⟩,⟨-6,0,0,24⟩) cell1602 cell2018

private theorem cell2020 : basis 22 ⟨3,2,-1⟩ = (⟨0,65,-5,0⟩,⟨-23,0,0,-41⟩) := @tick 21 ⟨3,2,-1⟩ (⟨0,55,10,0⟩,⟨-1,0,0,22⟩) (⟨45,0,0,-50⟩,⟨0,-23,18,0⟩) cell1975 cell2019

private theorem cell2021 : basis 14 ⟨6,5,3⟩ = zeroJ := off 14 ⟨6,5,3⟩ (by decide +kernel)

private theorem cell2022 : basis 15 ⟨5,5,3⟩ = (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) := @tick 14 ⟨5,5,3⟩ (⟨0,4,1,0⟩,⟨-4,0,0,1⟩) zeroJ cell999 cell2021

private theorem cell2023 : basis 16 ⟨5,4,3⟩ = (⟨-15,0,0,5⟩,⟨0,-9,-5,0⟩) := @tick 15 ⟨5,4,3⟩ (⟨-15,0,0,0⟩,⟨0,-9,0,0⟩) (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) cell1993 cell2022

private theorem cell2024 : basis 17 ⟨5,4,2⟩ = (⟨0,-20,-10,0⟩,⟨16,0,0,-4⟩) := @tick 16 ⟨5,4,2⟩ (⟨0,-10,-10,0⟩,⟨6,0,0,-10⟩) (⟨-15,0,0,5⟩,⟨0,-9,-5,0⟩) cell2014 cell2023

private theorem cell2025 : basis 18 ⟨4,4,2⟩ = (⟨60,0,0,-10⟩,⟨0,38,12,0⟩) := @tick 17 ⟨4,4,2⟩ (⟨32,0,0,-28⟩,⟨0,28,10,0⟩) (⟨0,-20,-10,0⟩,⟨16,0,0,-4⟩) cell1002 cell2024

private theorem cell2026 : basis 19 ⟨4,3,2⟩ = (⟨0,40,50,0⟩,⟨-32,0,0,26⟩) := @tick 18 ⟨4,3,2⟩ (⟨0,45,-5,0⟩,⟨-23,0,0,9⟩) (⟨60,0,0,-10⟩,⟨0,38,12,0⟩) cell1996 cell2025

private theorem cell2027 : basis 20 ⟨4,3,1⟩ = (⟨-40,0,0,-10⟩,⟨0,-24,-6,0⟩) := @tick 19 ⟨4,3,1⟩ (⟨0,0,0,40⟩,⟨0,0,-24,0⟩) (⟨0,40,50,0⟩,⟨-32,0,0,26⟩) cell2017 cell2026

private theorem cell2028 : basis 21 ⟨3,3,1⟩ = (⟨0,-45,-50,0⟩,⟨-23,0,0,-18⟩) := @tick 20 ⟨3,3,1⟩ (⟨0,-12,-33,0⟩,⟨-28,0,0,-5⟩) (⟨-40,0,0,-10⟩,⟨0,-24,-6,0⟩) cell1005 cell2027

private theorem cell2029 : basis 22 ⟨3,2,1⟩ = (⟨-65,0,0,5⟩,⟨0,-23,-41,0⟩) := @tick 21 ⟨3,2,1⟩ (⟨-55,0,0,10⟩,⟨0,-1,-22,0⟩) (⟨0,-45,-50,0⟩,⟨-23,0,0,-18⟩) cell1999 cell2028

private theorem cell2030 : basis 23 ⟨3,2,0⟩ = (⟨0,60,-60,0⟩,⟨18,0,0,18⟩) := @tick 22 ⟨3,2,0⟩ (⟨0,65,-5,0⟩,⟨-23,0,0,-41⟩) (⟨-65,0,0,5⟩,⟨0,-23,-41,0⟩) cell2020 cell2029

private theorem cell2031 : basis 24 ⟨2,2,0⟩ = (⟨60,0,0,120⟩,⟨0,144,36,0⟩) := @tick 23 ⟨2,2,0⟩ (⟨30,0,0,-30⟩,⟨0,72,72,0⟩) (⟨0,60,-60,0⟩,⟨18,0,0,18⟩) cell1605 cell2030

private theorem cell2032 : basis 25 ⟨2,1,0⟩ = (⟨0,0,180,0⟩,⟨0,0,0,108⟩) := @tick 24 ⟨2,1,0⟩ zeroJ (⟨60,0,0,120⟩,⟨0,144,36,0⟩) cell2002 cell2031

private theorem cell2033 : basis 14 ⟨6,-3,5⟩ = zeroJ := off 14 ⟨6,-3,5⟩ (by decide +kernel)

private theorem cell2034 : basis 15 ⟨5,-3,5⟩ = (⟨5,0,0,0⟩,⟨0,-3,0,0⟩) := @tick 14 ⟨5,-3,5⟩ (⟨5,0,0,0⟩,⟨0,-3,0,0⟩) zeroJ cell1609 cell2033

private theorem cell2035 : basis 14 ⟨6,-1,5⟩ = zeroJ := off 14 ⟨6,-1,5⟩ (by decide +kernel)

private theorem cell2036 : basis 15 ⟨5,-1,5⟩ = (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) := @tick 14 ⟨5,-1,5⟩ (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) zeroJ cell1009 cell2035

private theorem cell2037 : basis 16 ⟨5,-2,5⟩ = (⟨5,0,0,-10⟩,⟨0,-3,-2,0⟩) := @tick 15 ⟨5,-2,5⟩ (⟨5,0,0,0⟩,⟨0,-3,0,0⟩) (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) cell2034 cell2036

private theorem cell2038 : basis 17 ⟨5,-2,4⟩ = (⟨0,-25,-5,0⟩,⟨-11,0,0,-1⟩) := @tick 16 ⟨5,-2,4⟩ (⟨0,-15,-10,0⟩,⟨-9,0,0,2⟩) (⟨5,0,0,-10⟩,⟨0,-3,-2,0⟩) cell1981 cell2037

private theorem cell2039 : basis 18 ⟨4,-2,4⟩ = (⟨-60,0,0,-20⟩,⟨0,4,-12,0⟩) := @tick 17 ⟨4,-2,4⟩ (⟨-49,0,0,11⟩,⟨0,11,-7,0⟩) (⟨0,-25,-5,0⟩,⟨-11,0,0,-1⟩) cell1612 cell2038

private theorem cell2040 : basis 14 ⟨6,1,5⟩ = zeroJ := off 14 ⟨6,1,5⟩ (by decide +kernel)

private theorem cell2041 : basis 15 ⟨5,1,5⟩ = (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) := @tick 14 ⟨5,1,5⟩ (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) zeroJ cell1012 cell2040

private theorem cell2042 : basis 16 ⟨5,0,5⟩ = (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) := @tick 15 ⟨5,0,5⟩ (⟨0,-10,0,0⟩,⟨-2,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) cell2036 cell2041

private theorem cell2043 : basis 17 ⟨5,0,4⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := @tick 16 ⟨5,0,4⟩ (⟨-10,0,0,-10⟩,⟨0,2,2,0⟩) (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) cell1986 cell2042

private theorem cell2044 : basis 18 ⟨4,0,4⟩ = (⟨0,40,0,0⟩,⟨0,0,0,8⟩) := @tick 17 ⟨4,0,4⟩ (⟨0,36,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) cell1015 cell2043

private theorem cell2045 : basis 19 ⟨4,-1,4⟩ = (⟨-40,0,0,40⟩,⟨0,-8,8,0⟩) := @tick 18 ⟨4,-1,4⟩ (⟨-60,0,0,-20⟩,⟨0,4,-12,0⟩) (⟨0,40,0,0⟩,⟨0,0,0,8⟩) cell2039 cell2044

private theorem cell2046 : basis 20 ⟨4,-1,3⟩ = (⟨0,30,0,0⟩,⟨34,0,0,-16⟩) := @tick 19 ⟨4,-1,3⟩ (⟨0,50,-20,0⟩,⟨14,0,0,-20⟩) (⟨-40,0,0,40⟩,⟨0,-8,8,0⟩) cell1989 cell2045

private theorem cell2047 : basis 21 ⟨3,-1,3⟩ = (⟨45,0,0,30⟩,⟨0,21,18,0⟩) := @tick 20 ⟨3,-1,3⟩ (⟨11,0,0,-34⟩,⟨0,27,-6,0⟩) (⟨0,30,0,0⟩,⟨34,0,0,-16⟩) cell1615 cell2046

private theorem cell2048 : basis 14 ⟨6,3,5⟩ = zeroJ := off 14 ⟨6,3,5⟩ (by decide +kernel)

private theorem cell2049 : basis 15 ⟨5,3,5⟩ = (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) := @tick 14 ⟨5,3,5⟩ (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) zeroJ cell1018 cell2048

private theorem cell2050 : basis 16 ⟨5,2,5⟩ = (⟨-10,0,0,5⟩,⟨0,-2,-3,0⟩) := @tick 15 ⟨5,2,5⟩ (⟨-10,0,0,0⟩,⟨0,-2,0,0⟩) (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) cell2041 cell2049

private theorem cell2051 : basis 17 ⟨5,2,4⟩ = (⟨0,-25,-5,0⟩,⟨11,0,0,1⟩) := @tick 16 ⟨5,2,4⟩ (⟨0,-10,-15,0⟩,⟨2,0,0,-9⟩) (⟨-10,0,0,5⟩,⟨0,-2,-3,0⟩) cell1994 cell2050

private theorem cell2052 : basis 18 ⟨4,2,4⟩ = (⟨60,0,0,-20⟩,⟨0,4,12,0⟩) := @tick 17 ⟨4,2,4⟩ (⟨49,0,0,-11⟩,⟨0,11,-7,0⟩) (⟨0,-25,-5,0⟩,⟨11,0,0,1⟩) cell1021 cell2051

private theorem cell2053 : basis 19 ⟨4,1,4⟩ = (⟨0,40,40,0⟩,⟨-8,0,0,-8⟩) := @tick 18 ⟨4,1,4⟩ (⟨0,40,0,0⟩,⟨0,0,0,8⟩) (⟨60,0,0,-20⟩,⟨0,4,12,0⟩) cell2044 cell2052

private theorem cell2054 : basis 20 ⟨4,1,3⟩ = (⟨-30,0,0,0⟩,⟨0,-34,-16,0⟩) := @tick 19 ⟨4,1,3⟩ (⟨20,0,0,50⟩,⟨0,-20,-14,0⟩) (⟨0,40,40,0⟩,⟨-8,0,0,-8⟩) cell1997 cell2053

private theorem cell2055 : basis 21 ⟨3,1,3⟩ = (⟨0,-45,-30,0⟩,⟨-21,0,0,-18⟩) := @tick 20 ⟨3,1,3⟩ (⟨0,-11,-34,0⟩,⟨-27,0,0,-6⟩) (⟨-30,0,0,0⟩,⟨0,-34,-16,0⟩) cell1024 cell2054

private theorem cell2056 : basis 22 ⟨3,0,3⟩ = (⟨15,0,0,-15⟩,⟨0,39,-39,0⟩) := @tick 21 ⟨3,0,3⟩ (⟨45,0,0,30⟩,⟨0,21,18,0⟩) (⟨0,-45,-30,0⟩,⟨-21,0,0,-18⟩) cell2047 cell2055

private theorem cell2057 : basis 23 ⟨3,0,2⟩ = (⟨0,0,0,0⟩,⟨-42,0,0,78⟩) := @tick 22 ⟨3,0,2⟩ (⟨0,45,-45,0⟩,⟨-21,0,0,21⟩) (⟨15,0,0,-15⟩,⟨0,39,-39,0⟩) cell2000 cell2056

private theorem cell2058 : basis 24 ⟨2,0,2⟩ = (⟨60,0,0,0⟩,⟨0,0,36,0⟩) := @tick 23 ⟨2,0,2⟩ (⟨102,0,0,42⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-42,0,0,78⟩) cell1618 cell2057

private theorem cell2059 : basis 14 ⟨6,5,5⟩ = zeroJ := off 14 ⟨6,5,5⟩ (by decide +kernel)

private theorem cell2060 : basis 15 ⟨5,5,5⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 14 ⟨5,5,5⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell1027 cell2059

private theorem cell2061 : basis 16 ⟨5,4,5⟩ = (⟨0,5,1,0⟩,⟨-3,0,0,1⟩) := @tick 15 ⟨5,4,5⟩ (⟨0,5,0,0⟩,⟨-3,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell2049 cell2060

private theorem cell2062 : basis 17 ⟨5,4,4⟩ = (⟨-20,0,0,4⟩,⟨0,-14,-2,0⟩) := @tick 16 ⟨5,4,4⟩ (⟨-15,0,0,5⟩,⟨0,-9,-5,0⟩) (⟨0,5,1,0⟩,⟨-3,0,0,1⟩) cell2023 cell2061

private theorem cell2063 : basis 18 ⟨4,4,4⟩ = (⟨0,-60,-16,0⟩,⟨32,0,0,-12⟩) := @tick 17 ⟨4,4,4⟩ (⟨0,-46,-14,0⟩,⟨28,0,0,-4⟩) (⟨-20,0,0,4⟩,⟨0,-14,-2,0⟩) cell1030 cell2062

private theorem cell2064 : basis 19 ⟨4,3,4⟩ = (⟨80,0,0,-44⟩,⟨0,16,20,0⟩) := @tick 18 ⟨4,3,4⟩ (⟨60,0,0,-20⟩,⟨0,4,12,0⟩) (⟨0,-60,-16,0⟩,⟨32,0,0,-12⟩) cell2052 cell2063

private theorem cell2065 : basis 20 ⟨4,3,3⟩ = (⟨0,90,36,0⟩,⟨-58,0,0,-4⟩) := @tick 19 ⟨4,3,3⟩ (⟨0,40,50,0⟩,⟨-32,0,0,26⟩) (⟨80,0,0,-44⟩,⟨0,16,20,0⟩) cell2026 cell2064

private theorem cell2066 : basis 21 ⟨3,3,3⟩ = (⟨-155,0,0,54⟩,⟨0,-39,-62,0⟩) := @tick 20 ⟨3,3,3⟩ (⟨-97,0,0,58⟩,⟨0,-33,-6,0⟩) (⟨0,90,36,0⟩,⟨-58,0,0,-4⟩) cell1033 cell2065

private theorem cell2067 : basis 22 ⟨3,2,3⟩ = (⟨0,-75,-101,0⟩,⟨-3,0,0,23⟩) := @tick 21 ⟨3,2,3⟩ (⟨0,-45,-30,0⟩,⟨-21,0,0,-18⟩) (⟨-155,0,0,54⟩,⟨0,-39,-62,0⟩) cell2055 cell2066

private theorem cell2068 : basis 23 ⟨3,2,2⟩ = (⟨-70,0,0,26⟩,⟨0,-64,20,0⟩) := @tick 22 ⟨3,2,2⟩ (⟨-65,0,0,5⟩,⟨0,-23,-41,0⟩) (⟨0,-75,-101,0⟩,⟨-3,0,0,23⟩) cell2029 cell2067

private theorem cell2069 : basis 24 ⟨2,2,2⟩ = (⟨0,-140,-44,0⟩,⟨12,0,0,-84⟩) := @tick 23 ⟨2,2,2⟩ (⟨0,-76,-64,0⟩,⟨30,0,0,18⟩) (⟨-70,0,0,26⟩,⟨0,-64,20,0⟩) cell1036 cell2068

private theorem cell2070 : basis 25 ⟨2,1,2⟩ = (⟨60,0,0,-96⟩,⟨0,36,-72,0⟩) := @tick 24 ⟨2,1,2⟩ (⟨60,0,0,0⟩,⟨0,0,36,0⟩) (⟨0,-140,-44,0⟩,⟨12,0,0,-84⟩) cell2058 cell2069

private theorem cell2071 : basis 26 ⟨2,1,1⟩ = (⟨0,180,-36,0⟩,⟨-108,0,0,108⟩) := @tick 25 ⟨2,1,1⟩ (⟨0,0,180,0⟩,⟨0,0,0,108⟩) (⟨60,0,0,-96⟩,⟨0,36,-72,0⟩) cell2032 cell2070

private theorem cell2072 : basis 27 ⟨1,1,1⟩ = (⟨0,0,0,216⟩,⟨0,216,0,0⟩) := @tick 26 ⟨1,1,1⟩ (⟨108,0,0,108⟩,⟨0,108,108,0⟩) (⟨0,180,-36,0⟩,⟨-108,0,0,108⟩) cell1621 cell2071

private theorem cell2073 : basis 15 ⟨5,7,-3⟩ = zeroJ := off 15 ⟨5,7,-3⟩ (by decide +kernel)

private theorem cell2074 : basis 16 ⟨5,6,-3⟩ = (⟨5,0,0,0⟩,⟨0,5,0,0⟩) := @tick 15 ⟨5,6,-3⟩ (⟨5,0,0,0⟩,⟨0,5,0,0⟩) zeroJ cell2004 cell2073

private theorem cell2075 : basis 15 ⟨5,7,-1⟩ = zeroJ := off 15 ⟨5,7,-1⟩ (by decide +kernel)

private theorem cell2076 : basis 16 ⟨5,6,-1⟩ = (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) := @tick 15 ⟨5,6,-1⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) zeroJ cell2007 cell2075

private theorem cell2077 : basis 17 ⟨5,6,-2⟩ = (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) := @tick 16 ⟨5,6,-2⟩ (⟨5,0,0,0⟩,⟨0,5,0,0⟩) (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) cell2074 cell2076

private theorem cell2078 : basis 18 ⟨4,6,-2⟩ = (⟨0,-25,-5,0⟩,⟨25,0,0,-5⟩) := @tick 17 ⟨4,6,-2⟩ (⟨0,-15,-10,0⟩,⟨15,0,0,-10⟩) (⟨5,0,0,-10⟩,⟨0,5,10,0⟩) cell1737 cell2077

private theorem cell2079 : basis 19 ⟨4,5,-2⟩ = (⟨-70,0,0,-20⟩,⟨0,-50,20,0⟩) := @tick 18 ⟨4,5,-2⟩ (⟨-60,0,0,10⟩,⟨0,-38,-12,0⟩) (⟨0,-25,-5,0⟩,⟨25,0,0,-5⟩) cell2010 cell2078

private theorem cell2080 : basis 15 ⟨5,7,1⟩ = zeroJ := off 15 ⟨5,7,1⟩ (by decide +kernel)

private theorem cell2081 : basis 16 ⟨5,6,1⟩ = (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) := @tick 15 ⟨5,6,1⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) zeroJ cell2013 cell2080

private theorem cell2082 : basis 17 ⟨5,6,0⟩ = (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) := @tick 16 ⟨5,6,0⟩ (⟨0,-10,0,0⟩,⟨10,0,0,0⟩) (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) cell2076 cell2081

private theorem cell2083 : basis 18 ⟨4,6,0⟩ = zeroJ := @tick 17 ⟨4,6,0⟩ (⟨-10,0,0,-10⟩,⟨0,-10,10,0⟩) (⟨0,-10,-10,0⟩,⟨10,0,0,-10⟩) cell1742 cell2082

private theorem cell2084 : basis 19 ⟨4,5,0⟩ = (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) := @tick 18 ⟨4,5,0⟩ (⟨0,40,0,0⟩,⟨-32,0,0,8⟩) zeroJ cell2016 cell2083

private theorem cell2085 : basis 20 ⟨4,5,-1⟩ = (⟨-50,0,0,40⟩,⟨0,-30,-40,0⟩) := @tick 19 ⟨4,5,-1⟩ (⟨-70,0,0,-20⟩,⟨0,-50,20,0⟩) (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) cell2079 cell2084

private theorem cell2086 : basis 21 ⟨3,5,-1⟩ = (⟨0,25,-10,0⟩,⟨-35,0,0,10⟩) := @tick 20 ⟨3,5,-1⟩ (⟨0,45,-20,0⟩,⟨-55,0,0,-20⟩) (⟨-50,0,0,40⟩,⟨0,-30,-40,0⟩) cell1745 cell2085

private theorem cell2087 : basis 22 ⟨3,4,-1⟩ = (⟨95,0,0,35⟩,⟨0,-5,-25,0⟩) := @tick 21 ⟨3,4,-1⟩ (⟨45,0,0,-50⟩,⟨0,-23,18,0⟩) (⟨0,25,-10,0⟩,⟨-35,0,0,10⟩) cell2019 cell2086

private theorem cell2088 : basis 15 ⟨5,7,3⟩ = zeroJ := off 15 ⟨5,7,3⟩ (by decide +kernel)

private theorem cell2089 : basis 16 ⟨5,6,3⟩ = (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) := @tick 15 ⟨5,6,3⟩ (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) zeroJ cell2022 cell2088

private theorem cell2090 : basis 17 ⟨5,6,2⟩ = (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) := @tick 16 ⟨5,6,2⟩ (⟨-10,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) cell2081 cell2089

private theorem cell2091 : basis 18 ⟨4,6,2⟩ = (⟨0,-25,-5,0⟩,⟨25,0,0,-5⟩) := @tick 17 ⟨4,6,2⟩ (⟨0,-10,-15,0⟩,⟨10,0,0,-15⟩) (⟨-10,0,0,5⟩,⟨0,-10,-5,0⟩) cell1750 cell2090

private theorem cell2092 : basis 19 ⟨4,5,2⟩ = (⟨70,0,0,-20⟩,⟨0,50,20,0⟩) := @tick 18 ⟨4,5,2⟩ (⟨60,0,0,-10⟩,⟨0,38,12,0⟩) (⟨0,-25,-5,0⟩,⟨25,0,0,-5⟩) cell2025 cell2091

private theorem cell2093 : basis 20 ⟨4,5,1⟩ = (⟨0,40,50,0⟩,⟨-40,0,0,30⟩) := @tick 19 ⟨4,5,1⟩ (⟨0,40,0,0⟩,⟨-40,0,0,0⟩) (⟨70,0,0,-20⟩,⟨0,50,20,0⟩) cell2084 cell2092

private theorem cell2094 : basis 21 ⟨3,5,1⟩ = (⟨-25,0,0,-10⟩,⟨0,-35,-10,0⟩) := @tick 20 ⟨3,5,1⟩ (⟨20,0,0,45⟩,⟨0,20,-55,0⟩) (⟨0,40,50,0⟩,⟨-40,0,0,30⟩) cell1753 cell2093

private theorem cell2095 : basis 22 ⟨3,4,1⟩ = (⟨0,-95,-35,0⟩,⟨-5,0,0,-25⟩) := @tick 21 ⟨3,4,1⟩ (⟨0,-45,-50,0⟩,⟨-23,0,0,-18⟩) (⟨-25,0,0,-10⟩,⟨0,-35,-10,0⟩) cell2028 cell2094

private theorem cell2096 : basis 23 ⟨3,4,0⟩ = (⟨60,0,0,-60⟩,⟨0,-30,-30,0⟩) := @tick 22 ⟨3,4,0⟩ (⟨95,0,0,35⟩,⟨0,-5,-25,0⟩) (⟨0,-95,-35,0⟩,⟨-5,0,0,-25⟩) cell2087 cell2095

private theorem cell2097 : basis 24 ⟨2,4,0⟩ = zeroJ := @tick 23 ⟨2,4,0⟩ (⟨0,30,-30,0⟩,⟨-60,0,0,-60⟩) (⟨60,0,0,-60⟩,⟨0,-30,-30,0⟩) cell1756 cell2096

private theorem cell2098 : basis 25 ⟨2,3,0⟩ = (⟨-60,0,0,0⟩,⟨0,180,0,0⟩) := @tick 24 ⟨2,3,0⟩ (⟨60,0,0,120⟩,⟨0,144,36,0⟩) zeroJ cell2031 cell2097

private theorem cell2099 : basis 15 ⟨5,7,5⟩ = zeroJ := off 15 ⟨5,7,5⟩ (by decide +kernel)

private theorem cell2100 : basis 16 ⟨5,6,5⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 15 ⟨5,6,5⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell2060 cell2099

private theorem cell2101 : basis 17 ⟨5,6,4⟩ = (⟨0,5,1,0⟩,⟨-5,0,0,1⟩) := @tick 16 ⟨5,6,4⟩ (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell2089 cell2100

private theorem cell2102 : basis 18 ⟨4,6,4⟩ = (⟨-20,0,0,4⟩,⟨0,-20,-4,0⟩) := @tick 17 ⟨4,6,4⟩ (⟨-15,0,0,5⟩,⟨0,-15,-5,0⟩) (⟨0,5,1,0⟩,⟨-5,0,0,1⟩) cell1761 cell2101

private theorem cell2103 : basis 19 ⟨4,5,4⟩ = (⟨0,-76,-16,0⟩,⟨44,0,0,-16⟩) := @tick 18 ⟨4,5,4⟩ (⟨0,-60,-16,0⟩,⟨32,0,0,-12⟩) (⟨-20,0,0,4⟩,⟨0,-20,-4,0⟩) cell2063 cell2102

private theorem cell2104 : basis 20 ⟨4,5,3⟩ = (⟨90,0,0,-60⟩,⟨0,70,28,0⟩) := @tick 19 ⟨4,5,3⟩ (⟨70,0,0,-20⟩,⟨0,50,20,0⟩) (⟨0,-76,-16,0⟩,⟨44,0,0,-16⟩) cell2092 cell2103

private theorem cell2105 : basis 21 ⟨3,5,3⟩ = (⟨0,105,30,0⟩,⟨-75,0,0,42⟩) := @tick 20 ⟨3,5,3⟩ (⟨0,35,70,0⟩,⟨-45,0,0,30⟩) (⟨90,0,0,-60⟩,⟨0,70,28,0⟩) cell1764 cell2104

private theorem cell2106 : basis 22 ⟨3,4,3⟩ = (⟨-209,0,0,75⟩,⟨0,-101,-33,0⟩) := @tick 21 ⟨3,4,3⟩ (⟨-155,0,0,54⟩,⟨0,-39,-62,0⟩) (⟨0,105,30,0⟩,⟨-75,0,0,42⟩) cell2066 cell2105

private theorem cell2107 : basis 23 ⟨3,4,2⟩ = (⟨0,-130,-134,0⟩,⟨20,0,0,-68⟩) := @tick 22 ⟨3,4,2⟩ (⟨0,-95,-35,0⟩,⟨-5,0,0,-25⟩) (⟨-209,0,0,75⟩,⟨0,-101,-33,0⟩) cell2095 cell2106

private theorem cell2108 : basis 24 ⟨2,4,2⟩ = (⟨-80,0,0,4⟩,⟨0,-60,-48,0⟩) := @tick 23 ⟨2,4,2⟩ (⟨-100,0,0,-20⟩,⟨0,-30,-30,0⟩) (⟨0,-130,-134,0⟩,⟨20,0,0,-68⟩) cell1767 cell2107

private theorem cell2109 : basis 25 ⟨2,3,2⟩ = (⟨0,-184,-76,0⟩,⟨96,0,0,-12⟩) := @tick 24 ⟨2,3,2⟩ (⟨0,-140,-44,0⟩,⟨12,0,0,-84⟩) (⟨-80,0,0,4⟩,⟨0,-60,-48,0⟩) cell2069 cell2108

private theorem cell2110 : basis 26 ⟨2,3,1⟩ = (⟨-60,0,0,-108⟩,⟨0,180,84,0⟩) := @tick 25 ⟨2,3,1⟩ (⟨-60,0,0,0⟩,⟨0,180,0,0⟩) (⟨0,-184,-76,0⟩,⟨96,0,0,-12⟩) cell2098 cell2109

private theorem cell2111 : basis 27 ⟨1,3,1⟩ = (⟨0,120,-168,0⟩,⟨-240,0,0,96⟩) := @tick 26 ⟨1,3,1⟩ (⟨0,-60,180,0⟩,⟨-60,0,0,180⟩) (⟨-60,0,0,-108⟩,⟨0,180,84,0⟩) cell1770 cell2110

private theorem cell2112 : basis 28 ⟨1,2,1⟩ = (⟨-216,0,0,288⟩,⟨0,216,-144,0⟩) := @tick 27 ⟨1,2,1⟩ (⟨0,0,0,216⟩,⟨0,216,0,0⟩) (⟨0,120,-168,0⟩,⟨-240,0,0,96⟩) cell2072 cell2111

private theorem cell2113 : basis 16 ⟨5,-2,7⟩ = zeroJ := off 16 ⟨5,-2,7⟩ (by decide +kernel)

private theorem cell2114 : basis 17 ⟨5,-2,6⟩ = (⟨15,0,0,0⟩,⟨0,-5,0,0⟩) := @tick 16 ⟨5,-2,6⟩ (⟨5,0,0,-10⟩,⟨0,-3,-2,0⟩) zeroJ cell2037 cell2113

private theorem cell2115 : basis 18 ⟨4,-2,6⟩ = (⟨0,-25,15,0⟩,⟨5,0,0,-5⟩) := @tick 17 ⟨4,-2,6⟩ (⟨0,-25,0,0⟩,⟨5,0,0,0⟩) (⟨15,0,0,0⟩,⟨0,-5,0,0⟩) cell1854 cell2114

private theorem cell2116 : basis 16 ⟨5,0,7⟩ = zeroJ := off 16 ⟨5,0,7⟩ (by decide +kernel)

private theorem cell2117 : basis 17 ⟨5,0,6⟩ = (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) := @tick 16 ⟨5,0,6⟩ (⟨0,-10,-10,0⟩,⟨-2,0,0,-2⟩) zeroJ cell2042 cell2116

private theorem cell2118 : basis 18 ⟨4,0,6⟩ = (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) := @tick 17 ⟨4,0,6⟩ (⟨0,0,0,0⟩,⟨0,-20,0,0⟩) (⟨0,-20,0,0⟩,⟨0,0,0,0⟩) cell1857 cell2117

private theorem cell2119 : basis 19 ⟨4,-1,6⟩ = (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) := @tick 18 ⟨4,-1,6⟩ (⟨0,-25,15,0⟩,⟨5,0,0,-5⟩) (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) cell2115 cell2118

private theorem cell2120 : basis 20 ⟨4,-1,5⟩ = (⟨-80,0,0,10⟩,⟨0,0,-10,0⟩) := @tick 19 ⟨4,-1,5⟩ (⟨-40,0,0,40⟩,⟨0,-8,8,0⟩) (⟨0,-10,-20,0⟩,⟨10,0,0,-20⟩) cell2045 cell2119

private theorem cell2121 : basis 21 ⟨3,-1,5⟩ = (⟨0,25,-70,0⟩,⟨-65,0,0,10⟩) := @tick 20 ⟨3,-1,5⟩ (⟨0,30,-5,0⟩,⟨-70,0,0,-5⟩) (⟨-80,0,0,10⟩,⟨0,0,-10,0⟩) cell1860 cell2120

private theorem cell2122 : basis 16 ⟨5,2,7⟩ = zeroJ := off 16 ⟨5,2,7⟩ (by decide +kernel)

private theorem cell2123 : basis 17 ⟨5,2,6⟩ = (⟨-15,0,0,0⟩,⟨0,-5,0,0⟩) := @tick 16 ⟨5,2,6⟩ (⟨-10,0,0,5⟩,⟨0,-2,-3,0⟩) zeroJ cell2050 cell2122

private theorem cell2124 : basis 18 ⟨4,2,6⟩ = (⟨0,-25,-15,0⟩,⟨-5,0,0,-5⟩) := @tick 17 ⟨4,2,6⟩ (⟨0,-25,0,0⟩,⟨-5,0,0,0⟩) (⟨-15,0,0,0⟩,⟨0,-5,0,0⟩) cell1863 cell2123

private theorem cell2125 : basis 19 ⟨4,1,6⟩ = (⟨20,0,0,-10⟩,⟨0,-20,-10,0⟩) := @tick 18 ⟨4,1,6⟩ (⟨0,0,0,-20⟩,⟨0,-20,0,0⟩) (⟨0,-25,-15,0⟩,⟨-5,0,0,-5⟩) cell2118 cell2124

private theorem cell2126 : basis 20 ⟨4,1,5⟩ = (⟨0,80,10,0⟩,⟨0,0,0,-10⟩) := @tick 19 ⟨4,1,5⟩ (⟨0,40,40,0⟩,⟨-8,0,0,-8⟩) (⟨20,0,0,-10⟩,⟨0,-20,-10,0⟩) cell2053 cell2125

private theorem cell2127 : basis 21 ⟨3,1,5⟩ = (⟨-25,0,0,70⟩,⟨0,65,-10,0⟩) := @tick 20 ⟨3,1,5⟩ (⟨-30,0,0,-5⟩,⟨0,70,-5,0⟩) (⟨0,80,10,0⟩,⟨0,0,0,-10⟩) cell1866 cell2126

private theorem cell2128 : basis 22 ⟨3,0,5⟩ = (⟨0,-45,45,0⟩,⟨-75,0,0,75⟩) := @tick 21 ⟨3,0,5⟩ (⟨0,25,-70,0⟩,⟨-65,0,0,10⟩) (⟨-25,0,0,70⟩,⟨0,65,-10,0⟩) cell2121 cell2127

private theorem cell2129 : basis 23 ⟨3,0,4⟩ = (⟨30,0,0,-90⟩,⟨0,0,0,0⟩) := @tick 22 ⟨3,0,4⟩ (⟨15,0,0,-15⟩,⟨0,39,-39,0⟩) (⟨0,-45,45,0⟩,⟨-75,0,0,75⟩) cell2056 cell2128

private theorem cell2130 : basis 24 ⟨2,0,4⟩ = (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) := @tick 23 ⟨2,0,4⟩ (⟨0,0,0,0⟩,⟨-90,0,0,-30⟩) (⟨30,0,0,-90⟩,⟨0,0,0,0⟩) cell1869 cell2129

private theorem cell2131 : basis 16 ⟨5,4,7⟩ = zeroJ := off 16 ⟨5,4,7⟩ (by decide +kernel)

private theorem cell2132 : basis 17 ⟨5,4,6⟩ = (⟨0,6,0,0⟩,⟨-4,0,0,0⟩) := @tick 16 ⟨5,4,6⟩ (⟨0,5,1,0⟩,⟨-3,0,0,1⟩) zeroJ cell2061 cell2131

private theorem cell2133 : basis 18 ⟨4,4,6⟩ = (⟨-20,0,0,6⟩,⟨0,-10,-4,0⟩) := @tick 17 ⟨4,4,6⟩ (⟨-20,0,0,0⟩,⟨0,-10,0,0⟩) (⟨0,6,0,0⟩,⟨-4,0,0,0⟩) cell1872 cell2132

private theorem cell2134 : basis 19 ⟨4,3,6⟩ = (⟨0,-40,-14,0⟩,⟨0,0,0,-6⟩) := @tick 18 ⟨4,3,6⟩ (⟨0,-25,-15,0⟩,⟨-5,0,0,-5⟩) (⟨-20,0,0,6⟩,⟨0,-10,-4,0⟩) cell2124 cell2133

private theorem cell2135 : basis 20 ⟨4,3,5⟩ = (⟨124,0,0,-26⟩,⟨0,36,-6,0⟩) := @tick 19 ⟨4,3,5⟩ (⟨80,0,0,-44⟩,⟨0,16,20,0⟩) (⟨0,-40,-14,0⟩,⟨0,0,0,-6⟩) cell2064 cell2134

private theorem cell2136 : basis 21 ⟨3,3,5⟩ = (⟨0,105,98,0⟩,⟨35,0,0,42⟩) := @tick 20 ⟨3,3,5⟩ (⟨0,90,15,0⟩,⟨10,0,0,-25⟩) (⟨124,0,0,-26⟩,⟨0,36,-6,0⟩) cell1875 cell2135

private theorem cell2137 : basis 22 ⟨3,2,5⟩ = (⟨-95,0,0,7⟩,⟨0,55,77,0⟩) := @tick 21 ⟨3,2,5⟩ (⟨-25,0,0,70⟩,⟨0,65,-10,0⟩) (⟨0,105,98,0⟩,⟨35,0,0,42⟩) cell2127 cell2136

private theorem cell2138 : basis 23 ⟨3,2,4⟩ = (⟨0,-176,-88,0⟩,⟨-26,0,0,-22⟩) := @tick 22 ⟨3,2,4⟩ (⟨0,-75,-101,0⟩,⟨-3,0,0,23⟩) (⟨-95,0,0,7⟩,⟨0,55,77,0⟩) cell2067 cell2137

private theorem cell2139 : basis 24 ⟨2,2,4⟩ = (⟨-80,0,0,-88⟩,⟨0,-120,-48,0⟩) := @tick 23 ⟨2,2,4⟩ (⟨-70,0,0,10⟩,⟨0,-60,-60,0⟩) (⟨0,-176,-88,0⟩,⟨-26,0,0,-22⟩) cell1878 cell2138

private theorem cell2140 : basis 25 ⟨2,1,4⟩ = (⟨0,-60,-168,0⟩,⟨-60,0,0,-72⟩) := @tick 24 ⟨2,1,4⟩ (⟨0,0,-60,0⟩,⟨-60,0,0,0⟩) (⟨-80,0,0,-88⟩,⟨0,-120,-48,0⟩) cell2130 cell2139

private theorem cell2141 : basis 26 ⟨2,1,3⟩ = (⟨156,0,0,108⟩,⟨0,-36,-132,0⟩) := @tick 25 ⟨2,1,3⟩ (⟨60,0,0,-96⟩,⟨0,36,-72,0⟩) (⟨0,-60,-168,0⟩,⟨-60,0,0,-72⟩) cell2070 cell2140

private theorem cell2142 : basis 27 ⟨1,1,3⟩ = (⟨0,120,264,0⟩,⟨240,0,0,96⟩) := @tick 26 ⟨1,1,3⟩ (⟨0,180,-60,0⟩,⟨180,0,0,-60⟩) (⟨156,0,0,108⟩,⟨0,-36,-132,0⟩) cell1881 cell2141

private theorem cell2143 : basis 16 ⟨5,6,7⟩ = zeroJ := off 16 ⟨5,6,7⟩ (by decide +kernel)

private theorem cell2144 : basis 17 ⟨5,6,6⟩ = (⟨1,0,0,0⟩,⟨0,1,0,0⟩) := @tick 16 ⟨5,6,6⟩ (⟨1,0,0,0⟩,⟨0,1,0,0⟩) zeroJ cell2100 cell2143

private theorem cell2145 : basis 18 ⟨4,6,6⟩ = (⟨0,5,1,0⟩,⟨-5,0,0,1⟩) := @tick 17 ⟨4,6,6⟩ (⟨0,5,0,0⟩,⟨-5,0,0,0⟩) (⟨1,0,0,0⟩,⟨0,1,0,0⟩) cell1910 cell2144

private theorem cell2146 : basis 19 ⟨4,5,6⟩ = (⟨-26,0,0,4⟩,⟨0,-14,-4,0⟩) := @tick 18 ⟨4,5,6⟩ (⟨-20,0,0,6⟩,⟨0,-10,-4,0⟩) (⟨0,5,1,0⟩,⟨-5,0,0,1⟩) cell2133 cell2145

private theorem cell2147 : basis 20 ⟨4,5,5⟩ = (⟨0,-92,-22,0⟩,⟨60,0,0,-10⟩) := @tick 19 ⟨4,5,5⟩ (⟨0,-76,-16,0⟩,⟨44,0,0,-16⟩) (⟨-26,0,0,4⟩,⟨0,-14,-4,0⟩) cell2103 cell2146

private theorem cell2148 : basis 21 ⟨3,5,5⟩ = (⟨125,0,0,-70⟩,⟨0,55,50,0⟩) := @tick 20 ⟨3,5,5⟩ (⟨90,0,0,-35⟩,⟨0,50,5,0⟩) (⟨0,-92,-22,0⟩,⟨60,0,0,-10⟩) cell1913 cell2147

private theorem cell2149 : basis 22 ⟨3,4,5⟩ = (⟨0,203,55,0⟩,⟨-7,0,0,5⟩) := @tick 21 ⟨3,4,5⟩ (⟨0,105,98,0⟩,⟨35,0,0,42⟩) (⟨125,0,0,-70⟩,⟨0,55,50,0⟩) cell2136 cell2148

private theorem cell2150 : basis 23 ⟨3,4,4⟩ = (⟨-284,0,0,148⟩,⟨0,-134,-2,0⟩) := @tick 22 ⟨3,4,4⟩ (⟨-209,0,0,75⟩,⟨0,-101,-33,0⟩) (⟨0,203,55,0⟩,⟨-7,0,0,5⟩) cell2106 cell2149

private theorem cell2151 : basis 24 ⟨2,4,4⟩ = (⟨0,-220,-136,0⟩,⟨40,0,0,-132⟩) := @tick 23 ⟨2,4,4⟩ (⟨0,-130,-90,0⟩,⟨60,0,0,20⟩) (⟨-284,0,0,148⟩,⟨0,-134,-2,0⟩) cell1916 cell2150

private theorem cell2152 : basis 25 ⟨2,3,4⟩ = (⟨8,0,0,-84⟩,⟨0,-168,-92,0⟩) := @tick 24 ⟨2,3,4⟩ (⟨-80,0,0,-88⟩,⟨0,-120,-48,0⟩) (⟨0,-220,-136,0⟩,⟨40,0,0,-132⟩) cell2139 cell2151

private theorem cell2153 : basis 26 ⟨2,3,3⟩ = (⟨0,-260,-76,0⟩,⟨108,0,0,-76⟩) := @tick 25 ⟨2,3,3⟩ (⟨0,-184,-76,0⟩,⟨96,0,0,-12⟩) (⟨8,0,0,-84⟩,⟨0,-168,-92,0⟩) cell2109 cell2152

private theorem cell2154 : basis 27 ⟨1,3,3⟩ = (⟨40,0,0,-184⟩,⟨0,-160,32,0⟩) := @tick 26 ⟨1,3,3⟩ (⟨-60,0,0,-100⟩,⟨0,-60,-100,0⟩) (⟨0,-260,-76,0⟩,⟨108,0,0,-76⟩) cell1919 cell2153

private theorem cell2155 : basis 28 ⟨1,2,3⟩ = (⟨0,384,-144,0⟩,⟨144,0,0,-192⟩) := @tick 27 ⟨1,2,3⟩ (⟨0,120,264,0⟩,⟨240,0,0,96⟩) (⟨40,0,0,-184⟩,⟨0,-160,32,0⟩) cell2142 cell2154

private theorem cell2156 : basis 29 ⟨1,2,2⟩ = (⟨-504,0,0,528⟩,⟨0,72,-48,0⟩) := @tick 28 ⟨1,2,2⟩ (⟨-216,0,0,288⟩,⟨0,216,-144,0⟩) (⟨0,384,-144,0⟩,⟨144,0,0,-192⟩) cell2112 cell2155

private theorem cell2157 : basis 30 ⟨0,2,2⟩ = (⟨0,120,24,0⟩,⟨-24,0,0,120⟩) := @tick 29 ⟨0,2,2⟩ (⟨0,72,48,0⟩,⟨504,0,0,528⟩) (⟨-504,0,0,528⟩,⟨0,72,-48,0⟩) cell1922 cell2156

theorem at4 : basis 30 atPort = (⟨0,120,24,0⟩,⟨-24,0,0,120⟩) := cell2157

end Astra.LocalTables096
