/-
name: APFVoid_In_that_run_a_member_and_its_reverse_leave_the_empty_room_for_any_partner_on_either_side_and_two_alike_on_both_sides_give_four_times_the_answer
title: In that run a member and its reverse leave the empty room for any partner on either side, and two alike on both sides give four times the answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 profile, cancel, fourLikes, settings, earlier: before the end the room does hold the members.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_With_the_members_brought_up_once_and_no_list_kept_outside_the_run_meets_each_pair_once_and_ends_in_the_same_room_at_the_same_three_units_as_before
import Definitions.Def_APFVoid_OneLoadingPassAndThenTheTrials

set_option autoImplicit false

noncomputable section

namespace Astra.ContactTests096

open APFPaper1.Continuation APFOne

open EmissionMultiplicity (source)

open JointReading096 (grid finalRoom Family J)

open JointFlight096 (route)

open TwoInputs096 (Phase answer)

open Line096 Once096

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

theorem profile (a b d e : Family) (ha : a.length≤2) (hb : b.length≤2)
    (hd : d.length≤2) (he : e.length≤2) :
    (∀ {g : Ctx} (v : Word Fr gTwo g), offer a b C v ↔ offer d e C v) ↔
      reading a b C=reading d e C := by
  have h (x y : Family) (hx : x.length≤2) (hy : y.length≤2) {g : Ctx} (v : Word Fr gTwo g) :
      offer x y C v ↔ InClass C gTwo source ⟨g,(route (grid 2 2 x y)).append v⟩ :=
    (sameUse _ _ _ _).trans (Complete096.every x y hx hy _ _)
  rw [measured a b ha hb,measured d e hd he,← JointReading096.raw C ok 2 2 a b d e ha hb hd he,
    ← JointReading096.allTests C ok]
  exact forall_congr' fun g => forall_congr' fun v => by rw [h a b ha hb v,h d e hd he v]

theorem cancel (x : Phase) (b : Family) (hb : b.length≤2) :
    reading [x,x+2] b C=0 ∧ reading b [x,x+2] C=0 ∧
    finalRoom (grid 2 2 [x,x+2] b)=finalRoom (grid 2 2 [] []) ∧
    finalRoom (grid 2 2 b [x,x+2])=finalRoom (grid 2 2 [] []) ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      (offer [x,x+2] b C v ↔ offer [] [] C v) ∧ (offer b [x,x+2] C v ↔ offer [] [] C v) := by
  have fits : [x,x+2].length≤2 := by simp
  have nil : ([] : Family).length≤2 := by simp
  have l := TwoFamilies096.cancelLeft C ok 2 2 x b
  have r := TwoFamilies096.cancelRight C ok 2 2 b x
  have z : J C 2 2 [] []=0 := by rw [JointReading096.pairs C ok]; rfl
  have a := (measured _ _ fits hb C).trans l
  have d := (measured _ _ hb fits C).trans r
  have k := (measured [] [] nil nil C).trans z
  exact ⟨a,d,(JointReading096.raw C ok 2 2 _ _ _ _ fits hb nil nil).mpr (l.trans z.symm),
    (JointReading096.raw C ok 2 2 _ _ _ _ hb fits nil nil).mpr (r.trans z.symm),
    fun v => ⟨(profile C ok _ _ _ _ fits hb nil nil).mpr (a.trans k.symm) v,
      (profile C ok _ _ _ _ hb fits nil nil).mpr (d.trans k.symm) v⟩⟩

theorem fourLikes (x y : Phase) : reading [x,x] [y,y] C=4*answer (x,y) := by
  rw [measured _ _ (by simp) (by simp),JointReading096.pairs C ok]
  simp [JointReading096.score]
  ring

theorem settings :
    reading [0] [0] C=1 ∧ reading [1] [0] C= -1 ∧
    reading [0] [1] C= -1 ∧ reading [1] [1] C= -1 := by
  have one (x y : Phase) : reading [x] [y] C=J C 2 2 [x] [y] :=
    measured _ _ (by simp) (by simp) _
  simp only [one]
  exact TwoFamilies096.four C ok 2 2

omit ok in
theorem earlier (x : Phase) :
    (LineWire096.tab (live [x,x+2] [])).a=Crossings096.Tile.L (some x) ∧
    live [x,x+2] [] ≠ live [] [] := by
  rw [(once _ _).2.2.2]
  refine ⟨rfl,?_⟩
  intro h
  have e := congrArg LineWire096.tab h
  rw [(once _ _).2.2.2,(once _ _).2.2.2] at e
  have k : (some x : Option Phase)=none :=
    congrArg (fun t : Line => Crossings096.payload t.a) e
  contradiction

end Astra.ContactTests096
