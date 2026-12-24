/-
name: APFSib_with_one_wheel_for_each_member_set_in_gear_the_marks_grow_only_as_the_record_does_and_an_answer_of_share_nought_never_comes
title: With one wheel for each member, set in gear, the marks grow only as the record does, and an answer of share nought never comes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, members in gear, Closet 88314f727, 22 December 2026, on the author's words to him of 18:43 on the rate of growth, "Think how many qbits there are"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_way_once: N wheels of b places in gear, as in a counter, stand in one round in every way that they can, each once.
 2. the_wheel: for each trial there is a wheel with one place for each mark left when each undrawn output of its account is settled by a drawn one of the same answer.
 3. the_marks_grow_as_the_record: for each trial there is a number c so that c N marks give every string of N answers as often as by the account of the whole record. A string of share
    nought never comes, not even at the start.
 4. no_fewer_would_do: if two answers have some share, marks that give every string of N answers its share are N or more.
note: The settling before the start is a choice, and the wheels and gears are drawn for it. They are not found among the occupant's rings. That a trial is run so is a reading, and is not ruled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WheelsInGearAndTheAnswerOfTheWholeThatSaysAString
import Theorems.Thm_APFSib_cells_that_each_read_only_themselves_and_one_other_can_be_drawn_as_marks_with_a_fixed_number_of_marks_for_each_cell
import Definitions.Def_APFSib_CellsThatReadThemselvesAndOneOtherDrawnAsMarksOfThreeKinds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

section wheels

variable (b : ℕ) (hb : 1 ≤ b) (N : ℕ)

theorem digit_goes_on (i m : ℕ) : digit b hb i (m + 1) =
    if b ^ i ∣ m + 1 then (⟨((digit b hb i m).1 + 1) % b, Nat.mod_lt _ hb⟩, decide (((digit b hb i m).1 : ℕ) + 1 = b)) else ((digit b hb i m).1, false) := by
  have B0 : 0 < b ^ i := Nat.pow_pos hb
  by_cases d : b ^ i ∣ m + 1
  · rw [if_pos d]
    have e : (m + 1) / b ^ i = m / b ^ i + 1 := by rw [Nat.succ_div, if_pos d]
    refine Prod.ext (Fin.ext ?_) ?_
    · show (m + 1) / b ^ i % b = (m / b ^ i % b + 1) % b
      rw [e, Nat.mod_add_mod]
    · show decide (b ^ (i + 1) ∣ m + 1) = decide (m / b ^ i % b + 1 = b)
      rw [decide_eq_decide]
      obtain ⟨c, hc⟩ := d
      have x : c = m / b ^ i + 1 := by rw [← e, hc, Nat.mul_div_cancel_left _ B0]
      rw [hc, pow_succ, Nat.mul_dvd_mul_iff_left B0, x]
      generalize m / b ^ i = y
      have split : y + 1 = b * (y / b) + (y % b + 1) := by have := Nat.div_add_mod y b; omega
      have small := Nat.mod_lt y hb
      rw [split, Nat.dvd_add_right (Dvd.intro _ rfl)]
      have same : (b * (y / b) + (y % b + 1)) = y + 1 := split.symm
      clear split same
      generalize y % b = z at small ⊢
      exact ⟨fun h => by have := Nat.le_of_dvd (Nat.succ_pos _) h; omega, fun h => by rw [h]⟩
  · rw [if_neg d]
    have e : (m + 1) / b ^ i = m / b ^ i := by rw [Nat.succ_div, if_neg d, Nat.add_zero]
    refine Prod.ext (Fin.ext ?_) ?_
    · show (m + 1) / b ^ i % b = m / b ^ i % b; rw [e]
    · show decide (b ^ (i + 1) ∣ m + 1) = false
      rw [decide_eq_false_iff_not]; exact fun h => d ((pow_dvd_pow b (Nat.le_succ i)).trans h)

theorem digit_round (i m c : ℕ) : digit b hb i (m + b ^ (i + 1) * c) = digit b hb i m := by
  have B0 : 0 < b ^ i := Nat.pow_pos hb
  refine Prod.ext (Fin.ext ?_) ?_
  · show (m + b ^ (i + 1) * c) / b ^ i % b = m / b ^ i % b
    rw [pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ B0, Nat.add_mul_mod_self_left]
  · show decide (_ ∣ _) = decide (_ ∣ _)
    rw [decide_eq_decide]; exact (Nat.dvd_add_iff_left (Dvd.intro _ rfl)).symm

theorem stand_goes_on (q : ℕ) : stand b hb N (q + 1) = stepAll (before N) (gear b hb N) (stand b hb N q) := by
  funext i
  have drive : ((i : ℕ) = 0 ∨ (stand b hb N q (before N i)).2 = true) ↔ b ^ (i : ℕ) ∣ q + (N - i) + 1 := by
    obtain ⟨i, hi⟩ := i
    show (i = 0 ∨ decide (b ^ (i - 1 + 1) ∣ q + (N - (i - 1))) = true) ↔ b ^ i ∣ q + (N - i) + 1
    rw [decide_eq_true_iff]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · rw [show i - 1 + 1 = i by omega, show q + (N - (i - 1)) = q + (N - i) + 1 by omega]
      exact ⟨fun a => a.resolve_left (by omega), Or.inr⟩
  show digit b hb i (q + 1 + (N - i)) = gear b hb N i (stand b hb N q i) (stand b hb N q (before N i))
  rw [show q + 1 + (N - i) = q + (N - i) + 1 by omega, digit_goes_on, gear]
  exact (if_congr drive rfl rfl).symm

theorem stand_is_the_count (q : ℕ) : (stepAll (before N) (gear b hb N))^[q] (stand b hb N 0) = stand b hb N q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih, stand_goes_on]

theorem stand_comes_round (q : ℕ) : stand b hb N (q + b ^ N) = stand b hb N q := by
  funext i
  obtain ⟨c, hc⟩ := pow_dvd_pow b (show (i : ℕ) + 1 ≤ N by omega)
  show digit b hb i (q + b ^ N + (N - i)) = digit b hb i (q + (N - i))
  rw [show q + b ^ N + (N - i) = q + (N - i) + b ^ ((i : ℕ) + 1) * c by rw [← hc]; omega, digit_round]

/-- In one round the wheels stand in every way that they can, and in each of them once. -/
theorem every_way_once : Function.Bijective fun (q : Fin (b ^ N)) (i : Fin N) => (stand b hb N (q + 1) i).1 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun q q' h => ?_, by simp⟩
  have step : ∀ j ≤ N, (q : ℕ) ≡ q' [MOD b ^ j] := fun j hj => by
    induction j with
    | zero => rw [pow_zero]; exact Nat.modEq_one
    | succ j ih =>
        have a := ih (by omega)
        have d : (q + 1 + (N - j)) / b ^ j % b = (q' + 1 + (N - j)) / b ^ j % b := congrArg Fin.val (congrFun h ⟨j, by omega⟩)
        have a' : (q + 1 + (N - j) : ℕ) ≡ q' + 1 + (N - j) [MOD b ^ j] := (a.add_right 1).add_right _
        have e : (q + 1 + (N - j) : ℕ) ≡ q' + 1 + (N - j) [MOD b ^ (j + 1)] := by
          show _ % _ = _ % _
          rw [Nat.mod_pow_succ, Nat.mod_pow_succ, d, show (q + 1 + (N - j) : ℕ) % b ^ j = (q' + 1 + (N - j)) % b ^ j from a']
        exact (e.add_right_cancel' _).add_right_cancel' _
  have := step N le_rfl
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt q.2, Nat.mod_eq_of_lt q'.2] at this)

variable {N}

theorem said_theAnswer (w : Fin N → Fin k) : said N (theAnswer w) = List.ofFn w := ((every_string N).2 (List.ofFn w) (List.length_ofFn)).choose_spec.1

theorem theAnswer_iff (w : Fin N → Fin k) (z : Fin (rings k N)) :
    theAnswer w = z ↔ ∀ i : Fin N, w i = (said N z)[i.val]'(by rw [(every_string N).1 z]; exact i.2) := by
  have u := ((every_string N).2 (List.ofFn w) (List.length_ofFn)).choose_spec.2
  constructor
  · rintro rfl i; simp [said_theAnswer]
  · intro h
    refine (u z (List.ext_getElem (by rw [(every_string N).1 z, List.length_ofFn]) fun i h1 h2 => ?_)).symm
    rw [List.getElem_ofFn]; exact (h ⟨i, by simpa using h2⟩).symm

theorem wheels_howOften (N : ℕ) (r : Fin b → Fin k) (z : Fin (rings k N)) :
    (wheels b hb N r).howOften z = ((said N z).map fun o => ((Finset.univ.filter fun x => r x = o).card : ℝ) / b).prod := by
  have B1 : 1 ≤ b ^ N := Nat.one_le_pow _ _ hb
  rw [wheels, cellMarks_howOften _ _ _ _ (b ^ N) B1 (fun q => by rw [stand_is_the_count, stand_is_the_count, stand_comes_round]) z]
  simp only [stand_is_the_count]
  have len := (every_string N).1 z
  have count : ((Finset.range (b ^ N)).filter fun q => theAnswer (fun i => r (stand b hb N (q + 1) i).1) = z).card =
      ∏ i : Fin N, (Finset.univ.filter fun x => r x = (said N z)[i.val]'(by rw [len]; exact i.2)).card := by
    rw [← Fintype.card_piFinset]
    refine Finset.card_bij (fun q _ i => (stand b hb N (q + 1) i).1) (fun q hq => ?_) (fun q hq q' hq' e => ?_) fun v hv => ?_
    · rw [Fintype.mem_piFinset]; intro i
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (theAnswer_iff _ _).1 (Finset.mem_filter.1 hq).2 i⟩
    · have := (every_way_once b hb N).1 (a₁ := ⟨q, Finset.mem_range.1 (Finset.mem_filter.1 hq).1⟩) (a₂ := ⟨q', Finset.mem_range.1 (Finset.mem_filter.1 hq').1⟩) e
      exact congrArg Fin.val this
    · obtain ⟨q, hq⟩ := (every_way_once b hb N).2 v
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 q.2, (theAnswer_iff _ _).2 fun i => ?_⟩, hq⟩
      have := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hv i)).2
      rw [← hq] at this; exact this
  rw [count, Nat.cast_prod, Nat.cast_pow]
  have e : (said N z).map (fun o => ((Finset.univ.filter fun x => r x = o).card : ℝ) / b) =
      List.ofFn fun i : Fin N => ((Finset.univ.filter fun x => r x = (said N z)[i.val]'(by rw [len]; exact i.2)).card : ℝ) / b :=
    List.ext_getElem (by simp [len]) fun i h1 h2 => by simp
  rw [e, List.prod_ofFn, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- An answer with no place on the wheels never comes: not at the start, and not after. -/
theorem no_place_never_comes (N : ℕ) (r : Fin b → Fin k) (z : Fin (rings k N)) (o : Fin k) (ho : o ∈ said N z) (none : ∀ x, r x ≠ o) (t : ℕ) :
    (wheels b hb N r).comes t ≠ z := by
  rw [wheels, cellMarks_comes]
  intro h
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ho
  have := (theAnswer_iff _ _).1 h ⟨i, by rw [← (every_string N).1 z]; exact hi⟩
  exact none _ (this.trans e)

theorem wheels_card (N : ℕ) (r : Fin b → Fin k) : @Fintype.card (wheels b hb N r).ι (wheels b hb N r).fin = N * (4 * b + 4 * b ^ 2) := by
  rw [wheels, cellMarks_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

end wheels

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **66. The wheel is what is left of the account.** It has one place for each mark that is left when each undrawn output has been settled
by a drawn one of the same answer. -/
theorem the_wheel (P : Prep n) (M : Full eps (T n) k) : ∃ b : ℕ, ∃ _ : 1 ≤ b, ∃ r : Fin b → Fin k,
    (∀ o, ((Finset.univ.filter fun x => r x = o).card : ℤ) = net (accountOf (T n) M.S P.1) o) ∧
      ∀ o, ((Finset.univ.filter fun x => r x = o).card : ℝ) / b = M.of eps (T n) P o := by
  classical
  obtain ⟨G, sh⟩ := nets_and_share eps heps T hT P M
  have pos := net_nonneg eps heps T hT P M
  let h : Fin k → ℕ := fun o => (net (accountOf (T n) M.S P.1) o).toNat
  have hh : ∀ o, (h o : ℤ) = net (accountOf (T n) M.S P.1) o := fun o => Int.toNat_of_nonneg (pos o)
  have fib : ∀ o, (Finset.univ.filter fun x : Fin (∑ o, h o) => (finSigmaFinEquiv.symm x).1 = o).card = h o := fun o => by
    rw [Finset.card_filter, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ o h, if_pos (Finset.mem_univ _)]
  refine ⟨∑ o, h o, ?_, fun x => (finSigmaFinEquiv.symm x).1, fun o => by rw [fib, hh], fun o => ?_⟩
  · refine Nat.one_le_iff_ne_zero.2 fun z => G ?_
    simp only [← hh]; exact_mod_cast z
  · rw [fib, ← sh o]; simp only [← hh]; push_cast; rfl

include heps hT in
/-- **67. The marks grow as the record does, and no faster.** For any trial there is a number `c` of marks for each member that is enough,
however many members there are. With `c N` marks, all the strings of `N` answers come as often as by the account of the whole record. And
a string whose share is nought never comes, not even at the start. -/
theorem the_marks_grow_as_the_record (P : Prep n) (M : Full eps (T n) k) : ∃ c : ℕ, ∀ N : ℕ, ∃ ν : Marks (rings k N),
    @Fintype.card ν.ι ν.fin = N * c ∧
      (∀ (W : Full eps (T (rings n N)) (rings k N)) (_ : W = M.ofMany eps heps T hT N ∨ W = M.inARow eps heps T hT N) (κ : Marks (rings k N)),
        ByItsAccount eps T (many P N) W κ → ∀ z, ν.howOften z = κ.howOften z) ∧
      ∀ z, (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z = 0 → ∀ t, ν.comes t ≠ z := by
  obtain ⟨b, hb, r, -, hr⟩ := the_wheel eps heps T hT P M
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  refine ⟨4 * b + 4 * b ^ 2, fun N => ⟨wheels b hb N r, wheels_card b hb N r, fun W hW κ hκ z => ?_, fun z hz => ?_⟩⟩
  · rw [wheels_howOften, funext hr, (by_its_account eps heps T hT _ _).2 κ hκ, ← of_ofMany eps heps T hT P M N z]
    rcases hW with rfl | rfl
    · rfl
    · exact (of_inARow eps heps T hT P M N z).symm
  · rw [of_ofMany eps heps T hT P M N z, List.prod_eq_zero_iff, List.mem_map] at hz
    obtain ⟨o, ho, h⟩ := hz
    refine no_place_never_comes b hb N r z o ho fun x hx => ?_
    rw [← hr, div_eq_zero_iff, or_iff_left b0] at h
    have e := Finset.card_eq_zero.1 (by exact_mod_cast h : (Finset.univ.filter fun x => r x = o).card = 0)
    have m : x ∈ Finset.univ.filter fun x => r x = o := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    rw [e] at m; exact Finset.notMem_empty _ m

include heps hT in
/-- **68. No fewer would do, but for so many times over.** Let a trial have two answers with some share. Then any marks at all that give
every string of `N` answers its share are `N` marks or more: as many as it takes to write the string down. -/
theorem no_fewer_would_do (P : Prep n) (M : Full eps (T n) k) (o o' : Fin k) (ne : o ≠ o') (h : M.of eps (T n) P o ≠ 0) (h' : M.of eps (T n) P o' ≠ 0)
    (N : ℕ) (ν : Marks (rings k N)) (all : ∀ z, ν.howOften z = (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z) :
    N ≤ @Fintype.card ν.ι ν.fin := by
  let := ν.fin
  let := ν.dec
  let str : (Fin N → Bool) → Fin (rings k N) := fun w => theAnswer fun i => if w i then o else o'
  have come : ∀ w, ∃ t, ν.comes t = str w := fun w => by
    by_contra c
    push Not at c
    have z := ν.howOften_never _ c
    rw [all, of_ofMany eps heps T hT P M N, said_theAnswer, List.prod_eq_zero_iff, List.mem_map] at z
    obtain ⟨x, hx, zx⟩ := z
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    split_ifs at zx
    exacts [h zx, h' zx]
  choose t ht using come
  have inj : Function.Injective fun w => ν.drawnAt (t w) := fun w w' e => by
    have a : str w = str w' := by rw [← ht w, ← ht w']; exact congrArg ν.answer e
    have b := congrArg (said N) a
    simp only [str, said_theAnswer] at b
    funext i
    have c := congrFun (List.ofFn_injective b) i
    by_cases p : w i = true <;> by_cases q : w' i = true <;> simp_all
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 this

end APFSib.ClosingOnTheOccupant
