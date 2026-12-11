/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_hold_reading
title: In the pass world the second hold reading, said of the pass as it runs, holds on the mark exactly when the way back is there; so the way back, the undo and "places read alike" all follow from it; and it fails for the pool's own distinction in both settings
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld and the Move, Mirror and HoldReading definition files).
 The author, 2026-11-14 17:21 HST ("It sounds like we should be able to derive that!"). The second hold
 reading adopted 2026-11-14 11:33 HST, typed for a hold that need not run everywhere
 (Def_APFB02_HoldWhereItRuns), and Thm_APFB02_hold_runs_everywhere. The declared forms of
 FOUNDATION_INPUTS.json B01 to B07b are proved of the data in Thm_APFPaper5_Worlds_pass_world_eight.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
correction: Thm_APFPaper5_Worlds_pass_world_passing (pass 49) proved the two hold readings of the map `flip`
 taken at every state, and its header and the pass 49 note said the pass meets both readings. The pass runs
 only where the mark is here and the pool is held. Said of the pass as it runs, the second reading is what
 this file states. The pass 49 theorems are true as stated; the gloss was too wide.
statement: (passRuns_iff) the pass runs at a state exactly when the pool is held and, if the mark is at B,
 the way back is there. (markAtA_tells_apart) among the states where the pool is held, "the mark is at A"
 tells the states apart. (pass_reading_iff) there, the second hold reading holds of the pass as it runs
 exactly when the way back is there. (one_way_meets_eight_fails_hold_reading) without the way back the
 eight declared forms hold and that reading fails. (pass_runs_wherever_pool_held_of_reading,
 pass_undone_in_region_of_reading, passMove_undone_of_hold_reading) under the reading the pass runs at
 every state where the pool is held and every pass is undone from where it lands.
 (hold_reading_iff_undone, hold_reading_iff_read_alike) in this world the reading, the undo, and "places
 read alike admit the same words" (where the pool is held) hold or fail together.
 (pool_stays_held, joint_reading_fails) the pass never leads to a state where the pool is not held, so
 with the pool's distinction counted in the region the second reading fails in both settings.
 (one_way_stay_put_sends_two_to_one) if the one-way pass is taken to leave a state alone where it does not
 run, two states go to one. (two_way_stay_put_draws) if the pass with the way back is taken to leave a
 state alone where it does not run, "the mark is at A" read afterwards is a mix of the two distinctions,
 and the first hold reading fails.
reading: the way back is not a further sentence in this world. It follows from the second hold reading on
 the mark. And a hold that runs only on one side of another distinction of its own region does not meet
 the adopted readings, whichever way it is completed; the pass meets them only if the pool's distinction
 is not one of the distinctions of the region it moves.
not_claimed: that the reading is meant of the hold as it runs; that the pool's distinction is or is not
 part of the region a pass moves; any of this from the eight declared forms.
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld_HoldReading
import Theorems.Thm_APFPaper5_Worlds_pass_world_mirror
import Theorems.Thm_APFB02_hold_runs_everywhere

set_option autoImplicit false
open APFPaper1.Continuation APFPaper5.K3

namespace APFPaper5.Worlds.PassWorld

theorem passRuns_iff (ret : Bool) (x : G) :
    passRuns ret x ↔ x.2 = true ∧ (x.1 = false → ret = true) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨h1, h2, h3⟩ := (pass_admitted_iff ret g x).mp hg
    refine ⟨h2, fun hx => ?_⟩
    cases g
    · have h1' : x.1 = true := h1
      rw [hx] at h1'
      exact Bool.noConfusion h1'
    · exact h3 rfl
  · rintro ⟨h2, h3⟩
    cases hx : x.1
    · refine ⟨Ctx.B, (pass_admitted_iff ret Ctx.B x).mpr ⟨?_, h2, fun _ => h3 hx⟩⟩
      show (!x.1) = true
      rw [hx]
      rfl
    · exact ⟨Ctx.A, (pass_admitted_iff ret Ctx.A x).mpr ⟨hx, h2, fun e => absurd e (by decide)⟩⟩

theorem markAtA_tells_apart (x y : PoolHeld) (h : ∀ d : Unit, markAtA d x = markAtA d y) :
    x = y :=
  Subtype.ext (Prod.ext (h ()) (x.2.trans y.2.symm))

theorem pass_reading_iff (ret : Bool) :
    APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP ↔ ret = true := by
  constructor
  · intro h
    have hr : passRuns ret (occ Ctx.B) :=
      APFB02.hold_runs_everywhere markAtA (fun x : PoolHeld => passRuns ret x.1) flipP
        markAtA_tells_apart h ⟨occ Ctx.B, rfl⟩
    exact ((passRuns_iff ret (occ Ctx.B)).mp hr).2 rfl
  · intro hret S v
    refine ⟨⟨⟨(!(v ()), true), rfl⟩, (passRuns_iff ret _).mpr ⟨rfl, fun _ => hret⟩⟩, fun e _ => ?_⟩
    show (!(!(v ()))) = v e
    rw [Bool.not_not]

theorem one_way_meets_eight_fails_hold_reading :
    EightHold false {⟨Ctx.A, align false Ctx.A⟩} ∧
      ¬ APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns false x.1) flipP :=
  ⟨eight_hold false Ctx.A, fun h => Bool.noConfusion ((pass_reading_iff false).mp h)⟩

theorem pass_runs_wherever_pool_held_of_reading (ret : Bool)
    (h : APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP)
    (x : PoolHeld) : passRuns ret x.1 :=
  APFB02.hold_runs_everywhere markAtA (fun x : PoolHeld => passRuns ret x.1) flipP
    markAtA_tells_apart h x

theorem pass_undone_in_region_of_reading (ret : Bool)
    (h : APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP) :
    UndoneWhereItLands (fun u v : PoolHeld => passRuns ret u.1 ∧ v = flipP u) :=
  APFB02.hold_undone markAtA (fun x : PoolHeld => passRuns ret x.1) flipP markAtA_tells_apart h

theorem passMove_undone_of_hold_reading (ret : Bool)
    (h : APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP) :
    UndoneWhereItLands (passMove ret) := by
  have hret := (pass_reading_iff ret).mp h
  rw [hret]
  exact passMove_undone_with_the_way_back

theorem hold_reading_iff_undone (ret : Bool) :
    APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP ↔
      UndoneWhereItLands (passMove ret) := by
  constructor
  · exact passMove_undone_of_hold_reading ret
  · intro h
    refine (pass_reading_iff ret).mpr ?_
    cases ret
    · exact absurd h passMove_not_undone_without_it
    · rfl

theorem hold_reading_iff_read_alike (ret : Bool) :
    APFB02.StillHeldAfterOn markAtA (fun x : PoolHeld => passRuns ret x.1) flipP ↔
      AdmittedEitherWayWherePoolHeld ret :=
  (hold_reading_iff_undone ret).trans (where_pool_held_iff_undone ret).symm

theorem pool_stays_held (ret : Bool) (x : G) (hx : passRuns ret x) : (flip x).2 = true :=
  ((passRuns_iff ret x).mp hx).1

theorem joint_reading_fails (ret : Bool) :
    ¬ APFB02.StillHeldAfterOn readsJoint (passRuns ret) flip := by
  intro h
  obtain ⟨x, hx⟩ := h {false} (fun _ => false)
  have h1 : (flip x.1).2 = false := hx false (Finset.mem_singleton_self _)
  rw [pool_stays_held ret x.1 x.2] at h1
  exact Bool.noConfusion h1

theorem one_way_stay_put_sends_two_to_one (e : G → G)
    (h1 : ∀ x : G, passRuns false x → e x = flip x)
    (h2 : ∀ x : G, ¬ passRuns false x → e x = x) :
    e (occ Ctx.A) = e (occ Ctx.B) ∧ occ Ctx.A ≠ occ Ctx.B := by
  have ra : passRuns false (occ Ctx.A) :=
    (passRuns_iff false _).mpr ⟨rfl, fun hx => absurd hx (by decide)⟩
  have rb : ¬ passRuns false (occ Ctx.B) := fun hr =>
    Bool.noConfusion (((passRuns_iff false _).mp hr).2 rfl)
  refine ⟨?_, by decide⟩
  rw [h1 _ ra, h2 _ rb]
  rfl

theorem two_way_stay_put_draws (e : G → G)
    (h1 : ∀ x : G, passRuns true x → e x = flip x)
    (h2 : ∀ x : G, ¬ passRuns true x → e x = x) :
    ¬ APFB02.NothingDrawn readsJoint e := by
  intro h
  obtain ⟨d, b, hb⟩ := h true
  have e1 : e (true, true) = (false, true) :=
    h1 _ ((passRuns_iff true _).mpr ⟨rfl, fun _ => rfl⟩)
  have e2 : e (false, true) = (true, true) :=
    h1 _ ((passRuns_iff true _).mpr ⟨rfl, fun _ => rfl⟩)
  have e3 : e (true, false) = (true, false) :=
    h2 _ (fun hr => Bool.noConfusion ((passRuns_iff true _).mp hr).1)
  have a1 := hb (true, true)
  have a2 := hb (false, true)
  have a3 := hb (true, false)
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  cases d <;> cases b <;>
    first
      | exact absurd a1 (by decide)
      | exact absurd a2 (by decide)
      | exact absurd a3 (by decide)

end APFPaper5.Worlds.PassWorld
