/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_one_world_is_the_world_of_families_of_pairs_of_held_rings_by_two_i_on_every_joint_a_raw_joint_unit_is_one_pair_and_every_record_guard_and_step_is_kept
title: The one world is the world of families of pairs of held rings, by 2i on every joint. A raw joint unit is one
 pair, and every record, guard and step is kept
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 10:05: "Keep going", after the nineteenth packet: the joint field over pairs of
 places. Used: the joint of two ways (APFPaper6.TwoWays: pairOf, cmul, gainFirst, gainSecond, firstOpen, secondOpen,
 singlet), the joint field (APFPaper6.TwoWaysGrid: tickFirst, tickSecond, swapJ, madeF, gainPair, onlyAtJ,
 madePairF, openAt, openPairAt, zeroJ), the tied grid (APFPaper6.TiedGrid: act, runs), and the one world (APFOne:
 act, runs, turnField, turnJ, uTurn) where Seeker 146's gTwo lives; this packet's nineteenth file. Basis line: built
 against master c526a19, BASIS 58; bears on record 107 and call 8; no counted end imports it.
status: THEOREMS. Not a ruling.
statement: in words.
 A. The dictionary on joints.
  1. (one_plus_i_twice_is_two_i, pairOf_calibrated) The joint of two ways each calibrated by 1 + i is the joint
     calibrated by 2i.
  2. (one_pair_of_held_rings_is_its_raw_units_times_two_i) The product of two held rings' numbers is 2i times the
     product of their ways' raw units: a raw joint unit is one pair of held rings.
 B. Calibration by 2i commutes with every joint operation, and keeps every guard.
  3. (jscale_zero, swapJ_jscale, tickSecond_jcalib, tickFirst_jcalib, madeF_jcalib, madePairF_jcalib,
     turnField_jcalib) Scaling every joint entry by 2i commutes with the exchange of the ways, each way's record of
     the rule, each way's making, the making of the pair's mark and the one world's coupled turn.
  4. (openAt_jcalib, openPairAt_jcalib) Each way's making, and the pair's, can run on the calibrated field exactly
     where it can on the field.
  5. (tied_every_fragment_commutes, tied_runs_calib) So every fragment of the tied grid runs on the calibrated state
     exactly where it runs on the state, leaves the same records, and leaves the calibrated field.
  6. (one_world_every_fragment_commutes, one_world_runs_calib) So does every fragment of the one world: a grid
     fragment, a fragment of the marks, and the coupled step.
 C. Families of pairs.
  7. (jcalib_even, jscale_twoI_injective, even_is_calibrated) A calibrated joint has every part even; calibration
     loses nothing; and every joint with every part even is a calibrated joint.
  8. (the_tied_singlet_calibrated) The tied singlet calibrated holds 2i at one entry and −2i at another: one pair of
     held rings each, of opposite sign.
  9. (the_one_world_is_the_world_of_families_of_pairs_of_held_rings_by_two_i) Together: for every fragment and every
     state of the one world, the calibrated state runs exactly where the state runs, its step is the calibration of
     the state's step, and every joint of the calibrated field has every part even.
note: What it shows. The joint field over pairs of places, where the one world's "in step" is said, is read as
 families of pairs of held rings through one fixed factor 2i, which is 1 + i once on each way. Guards, records and
 steps are kept. Not by this file: "in step" itself sets a row of the raw joint equal to the number of one context
 (scale 1 + i), so under this calibration it reads at a mixed scale, and this file does not reconcile that; which
 family a joint holds beyond its oriented multiplicity; that a physical step is the occupant's moves done to it
 (F1, F2); any bill, native step or whole trial. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoIAJointScaledEntryByEntryTheJointFieldAndTheOneWorldsStateCalibratedAndAJointWithEveryPartEven
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step

set_option autoImplicit false

namespace APFSib.MobiusOccupant.JointCalibration

open APFPaper6 APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration

/-- A.1 One plus i, twice, is 2i. -/
theorem one_plus_i_twice_is_two_i : onePlusI * onePlusI = twoI := by
  decide

/-- A.1 The joint of two ways each calibrated by 1 + i is the joint calibrated by 2i. -/
theorem pairOf_calibrated (a b : Num4) :
    TwoWays.pairOf (scaleNum onePlusI a) (scaleNum onePlusI b) = jscale twoI (TwoWays.pairOf a b) := by
  simp only [TwoWays.pairOf, TwoWays.cmul, jscale, scaleNum_eq, onePlusI, twoI]
  refine Prod.ext ?_ ?_ <;> apply Num4.ext <;> ring

/-- A.2 A raw joint unit is one pair of held rings. -/
theorem one_pair_of_held_rings_is_its_raw_units_times_two_i (a b c d : Bool) :
    (⟨APFMark.Inside.signZ a, APFMark.Inside.signZ b⟩ : GaussianInt) *
        ⟨APFMark.Inside.signZ c, APFMark.Inside.signZ d⟩ =
      twoI * (unitOfWay a b * unitOfWay c d) := by
  rw [one_held_ring_is_its_raw_unit_times_one_plus_i, one_held_ring_is_its_raw_unit_times_one_plus_i,
    ← one_plus_i_twice_is_two_i]
  ring

theorem jscale_mk (c : GaussianInt) (A B : Num4) : jscale c (A, B) = (scaleNum c A, scaleNum c B) := rfl

/-- B.3 Scaling keeps the joint that holds nothing. -/
theorem jscale_zero (c : GaussianInt) : jscale c TwoWaysGrid.zeroJ = TwoWaysGrid.zeroJ := by
  simp only [jscale, TwoWaysGrid.zeroJ, scaleNum_eq]
  refine Prod.ext ?_ ?_ <;> apply Num4.ext <;> simp

/-- B.3 Scaling commutes with the exchange of the ways. -/
theorem swapJ_jscale (c : GaussianInt) (J : TwoWays.Joint2) :
    TwoWaysGrid.swapJ (jscale c J) = jscale c (TwoWaysGrid.swapJ J) := by
  simp only [TwoWaysGrid.swapJ, jscale, scaleNum_eq]

/-- B.3 Calibration commutes with the second way's record of the rule. -/
theorem tickSecond_jcalib (k : Fin 3) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.tickSecond k (jcalib Ψ) = jcalib (TwoWaysGrid.tickSecond k Ψ) := by
  funext p q
  simp only [TwoWaysGrid.tickSecond, jcalib, jscale, tickField_scaled]

/-- B.3 Calibration commutes with the first way's record of the rule. -/
theorem tickFirst_jcalib (k : Fin 3) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.tickFirst k (jcalib Ψ) = jcalib (TwoWaysGrid.tickFirst k Ψ) := by
  funext p q
  have e1 : (fun p' => (TwoWaysGrid.swapJ (jcalib Ψ p' q)).1) =
      fun p' => scaleNum twoI (TwoWaysGrid.swapJ (Ψ p' q)).1 :=
    funext fun p' => congrArg Prod.fst (swapJ_jscale twoI (Ψ p' q))
  have e2 : (fun p' => (TwoWaysGrid.swapJ (jcalib Ψ p' q)).2) =
      fun p' => scaleNum twoI (TwoWaysGrid.swapJ (Ψ p' q)).2 :=
    funext fun p' => congrArg Prod.snd (swapJ_jscale twoI (Ψ p' q))
  show TwoWaysGrid.swapJ (MarkGrid.tickField k (fun p' => (TwoWaysGrid.swapJ (jcalib Ψ p' q)).1) p,
      MarkGrid.tickField k (fun p' => (TwoWaysGrid.swapJ (jcalib Ψ p' q)).2) p) =
    jscale twoI (TwoWaysGrid.tickFirst k Ψ p q)
  rw [e1, e2]
  simp only [tickField_scaled]
  rw [← jscale_mk, swapJ_jscale]
  rfl

/-- B.3 Scaling commutes with the first way's making. -/
theorem gainFirst_jscale (s : Bool) (c : GaussianInt) (J : TwoWays.Joint2) :
    TwoWays.gainFirst s (jscale c J) = jscale c (TwoWays.gainFirst s J) := by
  cases s <;> simp only [TwoWays.gainFirst, jscale, scaleNum_eq] <;> refine Prod.ext ?_ ?_ <;>
    apply Num4.ext <;> simp

/-- B.3 Scaling commutes with the second way's making. -/
theorem gainSecond_jscale (s : Bool) (c : GaussianInt) (J : TwoWays.Joint2) :
    TwoWays.gainSecond s (jscale c J) = jscale c (TwoWays.gainSecond s J) := by
  simp only [TwoWays.gainSecond, jscale, partOn_scaleNum]

/-- B.3 Scaling commutes with the making of the pair's mark. -/
theorem gainPair_jscale (u : Bool) (c : GaussianInt) (J : TwoWays.Joint2) :
    TwoWaysGrid.gainPair u (jscale c J) = jscale c (TwoWaysGrid.gainPair u J) := by
  cases u <;> simp only [TwoWaysGrid.gainPair, jscale, scaleNum_eq] <;> refine Prod.ext ?_ ?_ <;>
    apply Num4.ext <;> simp

/-- B.3 Calibration commutes with each way's making. -/
theorem madeF_jcalib (w : Bool) (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madeF w p s (jcalib Ψ) = jcalib (TwoWaysGrid.madeF w p s Ψ) := by
  funext p' q
  cases w
  · simp only [TwoWaysGrid.madeF, TwoWaysGrid.madeSecondF, jcalib]
    split_ifs
    · exact gainSecond_jscale s twoI _
    · exact (jscale_zero twoI).symm
  · simp only [TwoWaysGrid.madeF, TwoWaysGrid.madeFirstF, jcalib]
    split_ifs
    · exact gainFirst_jscale s twoI _
    · exact (jscale_zero twoI).symm

/-- B.3 Calibration commutes with the making of the pair's mark. -/
theorem madePairF_jcalib (p : V3) (u : Bool) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.madePairF p u (jcalib Ψ) = jcalib (TwoWaysGrid.madePairF p u Ψ) := by
  funext p' q
  simp only [TwoWaysGrid.madePairF, TwoWaysGrid.onlyAtJ, jcalib]
  split_ifs
  · exact gainPair_jscale u twoI _
  · exact (jscale_zero twoI).symm

theorem turnInPlace_uTurn_scaleNum (c : GaussianInt) (q : Num4) :
    turnInPlace APFOne.uTurn (scaleNum c q) = scaleNum c (turnInPlace APFOne.uTurn q) := by
  rw [scaleNum_eq, scaleNum_eq]
  apply Num4.ext <;> simp [turnInPlace, qmul, APFOne.uTurn] <;> ring

/-- B.3 Calibration commutes with the one world's coupled turn. -/
theorem turnField_jcalib (Ψ : TwoWaysGrid.JField) :
    APFOne.turnField (jcalib Ψ) = jcalib (APFOne.turnField Ψ) := by
  funext p q
  simp only [APFOne.turnField, APFOne.turnJ, jcalib, jscale, turnInPlace_uTurn_scaleNum]

theorem scaleNum_twoI_eq_zero_iff (q : Num4) : scaleNum twoI q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  rw [scaleNum_eq, Num4.ext_iff, Num4.ext_iff]
  simp only [twoI]
  omega

theorem jscale_twoI_eq_zeroJ_iff (J : TwoWays.Joint2) : jscale twoI J = TwoWaysGrid.zeroJ ↔ J = TwoWaysGrid.zeroJ := by
  simp only [jscale, TwoWaysGrid.zeroJ, Prod.ext_iff, scaleNum_twoI_eq_zero_iff]

theorem sideOpen_twoI (s : Bool) (q : Num4) : MarkWorld.SideOpen s (scaleNum twoI q) ↔ MarkWorld.SideOpen s q := by
  rw [scaleNum_eq]
  cases s <;> simp only [MarkWorld.SideOpen, twoI] <;> omega

/-- B.4 Each way's making can run on the calibrated field exactly where it can on the field. -/
theorem openAt_jcalib (w : Bool) (p : V3) (s : Bool) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.openAt w p s (jcalib Ψ) ↔ TwoWaysGrid.openAt w p s Ψ := by
  cases w
  · simp only [TwoWaysGrid.openAt, TwoWaysGrid.openSecondAt, TwoWays.secondOpen, jcalib, jscale, sideOpen_twoI]
  · cases s <;>
      simp only [TwoWaysGrid.openAt, TwoWaysGrid.openFirstAt, TwoWays.firstOpen, jcalib, jscale, ne_eq,
        scaleNum_twoI_eq_zero_iff]

/-- B.4 The pair's making can run on the calibrated field exactly where it can on the field. -/
theorem openPairAt_jcalib (p : V3) (u : Bool) (Ψ : TwoWaysGrid.JField) :
    TwoWaysGrid.openPairAt p u (jcalib Ψ) ↔ TwoWaysGrid.openPairAt p u Ψ := by
  simp only [TwoWaysGrid.openPairAt, TwoWaysGrid.pairOpen, jcalib, gainPair_jscale, ne_eq,
    jscale_twoI_eq_zeroJ_iff]

/-- B.5 Every fragment of the tied grid commutes with calibration. -/
theorem tied_every_fragment_commutes {g h : TiedGrid.Ctx} (f : TiedGrid.Fr g h) (x : TiedGrid.St) :
    TiedGrid.act f (x.1, jcalib x.2) = ((TiedGrid.act f x).1, jcalib (TiedGrid.act f x).2) := by
  cases f with
  | rd => rfl
  | rdPair => rfl
  | mk w p s => simp only [TiedGrid.act, TiedGrid.made, madeF_jcalib]
  | mkPair p u => simp only [TiedGrid.act, TiedGrid.madePair, madePairF_jcalib]
  | tick1 => exact Prod.ext rfl (tickFirst_jcalib (g.1 + 1) x.2)
  | tick2 => exact Prod.ext rfl (tickSecond_jcalib (g.2 + 1) x.2)

/-- B.5 Every fragment of the tied grid runs on the calibrated state exactly where it runs on the state. -/
theorem tied_runs_calib {g h : TiedGrid.Ctx} (f : TiedGrid.Fr g h) (x : TiedGrid.St) :
    TiedGrid.runs f (x.1, jcalib x.2) ↔ TiedGrid.runs f x := by
  cases f with
  | rd => rfl
  | rdPair => rfl
  | mk w p s => exact openAt_jcalib w p s x.2
  | mkPair p u => exact openPairAt_jcalib p u x.2
  | tick1 => rfl
  | tick2 => rfl

/-- B.6 Every fragment of the one world commutes with calibration. -/
theorem one_world_every_fragment_commutes {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) :
    APFOne.act f (calibOne x) = calibOne (APFOne.act f x) := by
  cases f with
  | grid b f =>
    simp only [APFOne.act, calibOne]
    rw [tied_every_fragment_commutes]
  | marks a f => rfl
  | knockBoth a =>
    simp only [APFOne.act, calibOne]
    rw [turnField_jcalib]

/-- B.6 Every fragment of the one world runs on the calibrated state exactly where it runs on the state. -/
theorem one_world_runs_calib {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) :
    APFOne.runs f (calibOne x) ↔ APFOne.runs f x := by
  cases f with
  | grid b f => exact tied_runs_calib f x.1
  | marks a f => rfl
  | knockBoth a => rfl

/-- C.7 A calibrated joint has every part even. -/
theorem jcalib_even (J : TwoWays.Joint2) : JEven (jscale twoI J) := by
  simp only [JEven, EvenParts, jscale, scaleNum_eq, twoI]
  omega

/-- C.7 Calibration by 2i loses nothing. -/
theorem jscale_twoI_injective (J J' : TwoWays.Joint2) (h : jscale twoI J = jscale twoI J') : J = J' := by
  simp only [jscale, scaleNum_eq, twoI, Prod.mk.injEq, Num4.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  exact Prod.ext (Num4.ext (by omega) (by omega) (by omega) (by omega))
    (Num4.ext (by omega) (by omega) (by omega) (by omega))

/-- C.7 Every joint with every part even is a calibrated joint. -/
theorem even_is_calibrated (J : TwoWays.Joint2) (hJ : JEven J) : ∃ J' : TwoWays.Joint2, jscale twoI J' = J := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hJ
  refine ⟨(⟨J.1.x / 2, -(J.1.r / 2), J.1.z / 2, -(J.1.y / 2)⟩, ⟨J.2.x / 2, -(J.2.r / 2), J.2.z / 2, -(J.2.y / 2)⟩), ?_⟩
  simp only [jscale, scaleNum_eq, twoI]
  refine Prod.ext ?_ ?_ <;> apply Num4.ext <;> dsimp only <;> omega

/-- C.8 The tied singlet calibrated: 2i at one entry and −2i at another. -/
theorem the_tied_singlet_calibrated :
    jscale twoI TwoWays.singlet = (⟨0, 0, 0, 2⟩, ⟨0, -2, 0, 0⟩) := by
  simp only [jscale, scaleNum_eq, TwoWays.singlet, twoI]
  refine Prod.ext ?_ ?_ <;> apply Num4.ext <;> simp

/-- C.9 The one world is the world of families of pairs of held rings, by 2i on every joint. -/
theorem the_one_world_is_the_world_of_families_of_pairs_of_held_rings_by_two_i {g h : APFOne.Ctx}
    (f : APFOne.Fr g h) (x : APFOne.St g) :
    (APFOne.runs f (calibOne x) ↔ APFOne.runs f x) ∧ APFOne.act f (calibOne x) = calibOne (APFOne.act f x) ∧
      ∀ p q : V3, JEven ((calibOne x).1.2 p q) :=
  ⟨one_world_runs_calib f x, one_world_every_fragment_commutes f x, fun p q => jcalib_even (x.1.2 p q)⟩

end APFSib.MobiusOccupant.JointCalibration
