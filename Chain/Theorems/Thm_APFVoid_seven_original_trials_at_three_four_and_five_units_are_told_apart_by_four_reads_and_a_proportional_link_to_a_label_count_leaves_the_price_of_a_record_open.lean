/-
name: APFVoid_seven_original_trials_at_three_four_and_five_units_are_told_apart_by_four_reads_and_a_proportional_link_to_a_label_count_leaves_the_price_of_a_record_open
title: Seven original trials at three, four and five units are told apart by four reads, and a proportional link to a label count leaves the price of a record open
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. secondWrite, whole, fits, carried: seven histories, with no mark more, one or two; the second changes neither the field nor the modulators, and all serve the task.
 2. reads, separated, panelTypeCount, paidRead, compare: four reads tell the seven apart, a read that is allowed costs nothing new, and one label of 102 is enough to store the answers.
 3. freePrice, calibration, bitTest, sameBound: if so many labels are set in proportion to the allowance with an unknown price for a record, any allowance fits; and one bit for a record fits none exactly.
note: A control on reading the bound from a horizon count. The number 102 is taken as a size of alphabet, and nothing is derived of it. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_SevenOriginalTrialsTheirBillsAndACodeForTheirFourReads
import Theorems.Thm_APFVoid_makings_at_the_occupied_place_that_keep_both_opposed_outcomes_open_reuse_the_three_records_and_a_fourth_record_can_be_kept_with_the_whole_task_at_four_units
import Definitions.Def_APFVoid_MakingsAtTheOccupiedPlaceTheTwoOpposedOutcomesAndAFourthRecord

set_option autoImplicit false

namespace Astra.HorizonAllocation097

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation APFPaper6

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Five097 (packed97)

open Seeker.Chain097 (history97)

open Seeker.Derivation (flatFinish)

open Astra.CapacityReadback097 (Room)

open Astra.SaturationSource097 (make fourth wayKey oldKeys)

open Astra.SaturatedHistories (LocalWord)

private theorem packet (m : Memory) (p q : TurnRule3.V3) :
    (flatFinish m).1.2 p q =
      if p = site ∧ q = site then (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) else TwoWaysGrid.zeroJ := by
  change CornerScalar.joint _ (TwoWaysGrid.onlyAtJ site site TwoWays.singlet p q) = _
  unfold TwoWaysGrid.onlyAtJ
  split <;> rfl

private theorem secondGate (m : Memory) (s : Bool) :
    runs (writeWay false (!s)) (fourth true s m) := by
  refine ⟨site,?_⟩
  change TwoWays.secondOpen (!s) (TwoWaysGrid.madeFirstF site s (flatFinish m).1.2 site site)
  simp only [TwoWaysGrid.madeFirstF,packet,and_self,if_true]
  cases s <;> simp +decide [TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]

/-- The complementary entry is fresh although the complete joint field and
    both modulator states stay fixed during its writing. -/
theorem secondWrite (m : Memory) (s : Bool) :
    Executes step (.single (writeWay false (!s))) (ending m (.single true s)) (ending m (.double s)) ∧
    (ending m (.double s)).1.2 = (ending m (.single true s)).1.2 ∧
    (ending m (.double s)).2 = (ending m (.single true s)).2 := by
  refine ⟨⟨_,⟨secondGate m s,rfl⟩,rfl⟩,?_,rfl⟩
  funext p q
  change TwoWaysGrid.madeSecondF site (!s) (TwoWaysGrid.madeFirstF site s (flatFinish m).1.2) p q =
    TwoWaysGrid.madeFirstF site s (flatFinish m).1.2 p q
  by_cases hp : p = site <;> by_cases hq : q = site <;> cases s <;>
    simp [TwoWaysGrid.madeSecondF,TwoWaysGrid.madeFirstF,packet,hp,hq,
      TwoWays.gainSecond,TwoWays.gainFirst,MarkWorld.partOn,TwoWaysGrid.zeroJ]

theorem whole (b : Bool) (m : Memory) (x y : D) (t : Trial) :
    Executes step (trial x y t) (start site b m) (ending (packed97 x y) t) ∧
    (charge (trial x y t)).card = bill t := by
  cases t with
  | kept =>
    have high : (1 : NNReal) ≤ 2 := by norm_num
    obtain ⟨_,_,run,_,_,_,_⟩ := Seeker.Chain097.physical97 2 high
      (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 2 high) b m x y
    exact ⟨run,(CapacityReadback097.physicalTrials b m x y).2.1⟩
  | single w s =>
    obtain ⟨run,_,cost⟩ := SaturationSource097.fourthHistory b m x y w s
    exact ⟨run,cost⟩
  | double s =>
    obtain ⟨run,keys,_⟩ := SaturationSource097.fourthHistory b m x y true s
    have unit : charge (.single (writeWay false (!s))) = {wayKey false (!s)} := by
      change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,run,(secondWrite _ _).1⟩,?_⟩
    change (charge ((SaturationSource097.extended x y true s).append _)).card = 5
    rw [charge_append,keys,unit]; cases s <;> decide

theorem fits (G : NNReal) (b : Bool) (m : Memory) (x y : D) (t : Trial) :
    InClass G gTwo (start site b m) ⟨gTwo,trial x y t⟩ ↔ (bill t : NNReal) ≤ cap G gTwo := by
  obtain ⟨run,price⟩ := whole b m x y t
  change ((∃ z, Executes step _ _ z) ∧ (((charge _).card : ℕ) : NNReal) ≤ _) ↔ _
  rw [and_iff_right (show ∃ z, Executes step _ _ z from ⟨_,run⟩),price]

/-- Each color is grounded in the guard for reading the named address, with
    all preparations and both settings original. No budget enters this guard. -/
theorem reads (m : Memory) (t : Trial) (w s : Bool) :
    runs (readWay w s) (ending m t) ↔ decoded (code t) w s = true := by
  cases t with
  | kept => cases w <;> cases s <;> rfl
  | single i j => cases i <;> cases j <;> cases w <;> cases s <;> rfl
  | double i => cases i <;> cases w <;> cases s <;> rfl

private theorem recover (i : Trial) : lookup (reconstruct (code i)) = i := by
  cases i with
  | kept => rfl
  | single w s => cases w <;> cases s <;> rfl
  | double s => cases s <;> rfl

private theorem bitsUnique (i j : Trial)
    (h : ∀ w s, decoded (code i) w s = decoded (code j) w s) : i = j := by
  have eq : reconstruct (code i) = reconstruct (code j) := by
    simp only [reconstruct,h]
  exact (recover i).symm.trans ((congrArg lookup eq).trans (recover j))

theorem separated (m : Memory) (i j : Trial) :
    (∀ w s, runs (readWay w s) (ending m i) ↔ runs (readWay w s) (ending m j)) ↔ i = j := by
  constructor
  · intro same
    apply bitsUnique
    intro w s
    apply Bool.eq_iff_iff.mpr
    simpa only [reads] using same w s
  · rintro rfl; exact fun _ _ => Iff.rfl

theorem panelTypeCount (m : Memory) (k : Fin 62) : represents m k ↔ 0 < k.val := by
  constructor
  · rintro ⟨put,get,law⟩
    by_contra! none
    have eq : put .kept = put (.single true true) := by
      funext j
      have := j.isLt
      omega
    have same := (separated m .kept (.single true true)).mp
      (fun w s => (law _ w s).trans (eq ▸ (law (.single true true) w s).symm))
    cases same
  · intro pos
    exact ⟨fun t _ => code t,fun v => decoded (v ⟨0,pos⟩),reads m⟩

private theorem charged (b : Bool) (m : Memory) (x y : D) (t : Trial) :
    charge (trial x y t) = addresses t := by
  cases t with
  | kept =>
    have high : (1 : NNReal) ≤ 2 := by norm_num
    obtain ⟨_,_,_,_,_,keys,_⟩ := Seeker.Chain097.physical97 2 high
      (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 2 high) b m x y
    change charge (history97 x y) = _
    rw [keys]
    change resource gTwo (pKeepTwo site).val = _
    rw [ServingMotion.original_records]; decide
  | single w s => exact (SaturationSource097.fourthHistory b m x y w s).2.1
  | double s =>
    have unit : charge (.single (writeWay false (!s))) = {wayKey false (!s)} := by
      change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
    rw [trial,charge_append,(SaturationSource097.fourthHistory b m x y true s).2.1,unit,
      Finset.union_comm,Finset.singleton_union]
    rfl

private theorem litMember (t : Trial) (w s : Bool) :
    wayKey w s ∈ addresses t ↔ decoded (code t) w s = true := by
  cases t with
  | kept => cases w <;> cases s <;> decide
  | single i j => cases i <;> cases j <;> cases w <;> cases s <;> decide
  | double i => cases i <;> cases w <;> cases s <;> decide

/-- Positive read colors reuse their own keys. This is the admission test on the
    complete preparation, write(s), and asked-for read; negative colors cannot execute. -/
theorem paidRead (G : NNReal) (b : Bool) (m : Memory) (x y : D) (t : Trial) (w s : Bool) :
    InClass G gTwo (start site b m) ⟨gTwo,(trial x y t).append (.single (readWay w s))⟩ ↔
      decoded (code t) w s = true ∧ (bill t : NNReal) ≤ cap G gTwo := by
  let a := start site b m
  let z := ending (packed97 x y) t
  let u := (trial x y t).append (.single (readWay w s))
  obtain ⟨pre,cost⟩ := whole b m x y t
  have raw : (∃ v, Executes step u a v) ↔ decoded (code t) w s = true := by
    constructor
    · rintro ⟨v,ran⟩
      obtain ⟨mid,front,last⟩ := (executes_append step _ _ _ _).mp ran
      have eq := (Seeker.Pair083.reached83 _ front).symm.trans (Seeker.Pair083.reached83 _ pre)
      subst mid
      obtain ⟨_,⟨gate,_⟩,_⟩ := last
      exact (reads _ _ _ _).mp gate
    · intro yes
      exact ⟨z,(executes_append step _ _ _ _).mpr ⟨z,pre,z,⟨(reads _ _ _ _).mpr yes,rfl⟩,rfl⟩⟩
  have reuse (yes : decoded (code t) w s = true) : (charge u).card = bill t := by
    have member := (litMember t w s).mpr yes
    rw [← charged b m x y t] at member
    have unit : charge (.single (readWay w s)) = {wayKey w s} := by
      change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
    change (charge ((trial x y t).append _)).card = _
    rw [charge_append,unit,Finset.union_comm,Finset.singleton_union,Finset.insert_eq_of_mem member,cost]
  change ((∃ v, Executes step u a v) ∧ (((charge u).card : ℕ) : NNReal) ≤ _) ↔ _
  rw [raw]
  exact and_congr_right (fun yes => by rw [reuse yes])

theorem carried (G : NNReal) (hr : Respects G) (m : Memory) (t : Trial) :
    Seeker.Return.satisfies G hr (ending m t) := by
  have pair : (ending m t).1.1 (TiedGrid.pairRec (0,0) site false) = true := by
    cases t with
    | kept => rfl
    | single w s => cases w <;> cases s <;> rfl
    | double s => cases s <;> rfl
  have marks (i) : (dMarksTwo i).val (ending m t) = true := by
    cases t <;> exact ServingMotion.finish_side _ _
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hv with eq | more
  · subst v; exact pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp more; exact marks i

/-- A single code and the same native trials work for each grid allowance.
    For the last row the fifth unit really is admitted at G=3. -/
theorem compare (b : Bool) (m : Memory) (x y : D) (t : Trial) :
    (∀ w s, runs (readWay w s) (ending (packed97 x y) t) ↔ decoded (code t) w s = true) ∧
    (∀ G : NNReal, InClass G gTwo (start site b m) ⟨gTwo,trial x y t⟩ ↔
      (bill t : NNReal) ≤ G + 2) := by
  refine ⟨reads _ _,fun G => ?_⟩
  rw [fits]
  have total : cap G gTwo = G + 2 := by
    change G + ((1 + 1 : ℕ) : NNReal) = _
    norm_num
  rw [total]

/-- For every positive marginal, even postulating the proportional link permits
    both native allowances if the price per unit is left uncalibrated. -/
theorem freePrice (k : Fin 62) (nonempty : k.val ≠ 0) (G : NNReal) :
    ∃ h : ℝ, 0 < h ∧ linkage G k h := by
  have kpos : (0 : ℝ) < k.val := by exact_mod_cast Nat.pos_of_ne_zero nonempty
  have mpos : 0 < marginal k := mul_pos kpos (Real.log_pos (by norm_num))
  have base : cap G gTwo = G + 2 := by
    change G + ((1 + 1 : ℕ) : NNReal) = _; norm_num
  have cpos : (0 : ℝ) < (cap G gTwo : ℝ) := by rw [base]; positivity
  exact ⟨marginal k / cap G gTwo,div_pos mpos cpos,div_mul_cancel₀ _ cpos.ne'⟩

theorem calibration {G : NNReal} {k : Fin 62} {h : ℝ} (pos : 0 < h)
    (link : linkage G k h) (b : Bool) (m : Memory) (x y : D) :
    CapacityReadback097.observations (InClass G gTwo) b m x y ↔
      marginal k / 4 < h ∧ h ≤ marginal k / 3 := by
  rw [CapacityReadback097.originalInterval]
  change h * (cap G gTwo : ℝ) = marginal k at link
  rw [← link]
  constructor
  · rintro ⟨low,high⟩
    have l : (3 : ℝ) ≤ (cap G gTwo : ℝ) := by exact_mod_cast low
    have u : (cap G gTwo : ℝ) < 4 := by exact_mod_cast high
    constructor <;> nlinarith [mul_pos pos (sub_pos.mpr u),mul_nonneg pos.le (sub_nonneg.mpr l)]
  · rintro ⟨u,l⟩
    constructor
    · exact_mod_cast (show (3 : ℝ) ≤ (cap G gTwo : ℝ) by
        by_contra! small; nlinarith [mul_pos pos (sub_pos.mpr small)])
    · exact_mod_cast (show (cap G gTwo : ℝ) < 4 by
        by_contra! big; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr big)])

/-- Keeping one bit per record would make every nonempty whole-type
    allocation large enough for four. Zero whole types cannot fund three. -/
private theorem fourBits : 4 * Real.log 2 < Real.log 102 := by
  have q := Real.log_lt_log (by norm_num : 0 < (2:ℝ)^4) (by norm_num : (2:ℝ)^4 < 102)
  rwa [Real.log_pow, Nat.cast_ofNat] at q

theorem bitTest (k : Fin 62) :
    ¬ (marginal k / 4 < Real.log 2 ∧ Real.log 2 ≤ marginal k / 3) := by
  have bit : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases e : k.val = 0
  · simp [marginal,e,bit.not_ge]
  · have one : (1 : ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by omega)
    have bound := mul_le_mul_of_nonneg_right one (Real.log_pos (by norm_num : (1:ℝ)<102)).le
    simp only [one_mul] at bound
    unfold marginal
    rintro ⟨u,_⟩
    linarith [fourBits]

/-- A fixed one-type marginal and a fixed one-bit price as an upper bound
    accommodate both native allocations on the same physical fourth-record test. -/
theorem sameBound (b : Bool) (m : Memory) (x y : D) :
    Real.log 2 * (cap 1 gTwo : ℝ) ≤ marginal 1 ∧
    Real.log 2 * (cap 2 gTwo : ℝ) ≤ marginal 1 ∧
    CapacityReadback097.observations (InClass 1 gTwo) b m x y ∧
    InClass 2 gTwo (start site b m) ⟨gTwo,CapacityReadback097.extended x y⟩ := by
  have lower : cap 1 gTwo = 3 := by change 1 + ((1 + 1 : ℕ) : NNReal) = 3; norm_num
  have higher : cap 2 gTwo = 4 := by change 2 + ((1 + 1 : ℕ) : NNReal) = 4; norm_num
  have mo : marginal 1 = Real.log 102 := by unfold marginal; norm_num
  have yes := CapacityReadback097.originalControl b m x y
  refine ⟨?_,?_,yes.1,yes.2.2⟩ <;> simp only [lower,higher,mo,NNReal.coe_ofNat] <;>
    linarith [fourBits,Real.log_pos (by norm_num : (1:ℝ) < 2)]

end Astra.HorizonAllocation097
