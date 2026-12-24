/-
name: APFVoid_at_one_fixed_bound_four_parts_that_fit_by_threes_and_not_together_are_four_single_records_and_what_an_earlier_word_kept_is_read_by_leaving_each_out
title: At one fixed bound, four parts that fit by threes and not together are four single records, and what an earlier word kept is read by leaving each out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. units, count_words, support: no bill is read; from what fits at three units each part is found to keep one record of its own.
 2. omission_test, read_history, rejection_count, two_positive_trials: after any run of the parts, the three without one still fit exactly when that one was not used.
 3. native_calibrated, native_fits, registered_way: four original parts are such.
 4. strict_future, same_room_nested, no_room_bill, saturated_collision, no_common_final_read: a silent read leaves the room as it was and costs a unit. Two full histories end in one and the same room with different records, and what can
    still be done tells them apart. So the bill is no function of the room.
 5. arbitrary_history, outside_control, outside_ambiguity: for any earlier word: if some trial fits, its records are read in full; if none does, some record lies outside the four, and the count is not told.
note: So the history and not the room fixes what can follow. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPartsAtOneFixedBoundAndTheTrialsThatLeaveOneOut
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories

set_option autoImplicit false

namespace Astra.Fixed097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

theorem fits_iff {k : Ctx} (w : Word Fr gTwo k) : fits w ↔ run w ∧ (charge w).card ≤ 3 := by
  change (_ ∧ ((charge w).card : NNReal) ≤ cap 1 gTwo) ↔ _
  have cap3 : cap 1 gTwo = ((3 : ℕ) : NNReal) := by
    change (1 : NNReal) + ((1 + 1 : ℕ) : NNReal) = 3
    norm_num
  rw [cap3, Nat.cast_le]
  rfl

private theorem mem_four (i : Label) : i ∈ four := by simp [four]

private theorem mem_omit (i j : Label) : j ∈ exceptFor i ↔ j ≠ i := by simp [exceptFor, mem_four]

private theorem size_omit (i : Label) : (exceptFor i).toFinset.card = 3 := by fin_cases i <;> decide

theorem word_charge (g : Menu) (xs : List Label) :
    charge (word g xs) = xs.toFinset.biUnion (fun i => charge (g i)) := by
  induction xs with
  | nil => simp [word]; rfl
  | cons i xs ih => simp [word, charge_append, ih]

private theorem mem_word (g : Menu) (xs : List Label) (r : Rec gTwo) :
    r ∈ charge (word g xs) ↔ ∃ i ∈ xs, r ∈ charge (g i) := by
  simp [word_charge]

/-- The four generators are identified by fixed-budget observations and an execution
    check on the rejected word. No input names an address or says a generator is a unit. -/
theorem units {g : Menu} (ok : calibrated g) :
    ∃ key : Label → Rec gTwo, Function.Injective key ∧ ∀ i, charge (g i) = {key i} := by
  classical
  have small (i : Label) := ((fits_iff _).mp (ok.1 i)).2
  have large : ¬ (charge (word g four)).card ≤ 3 := fun h => ok.2.2 ((fits_iff _).mpr ⟨ok.2.1,h⟩)
  have privateKey (i : Label) : ∃ r ∈ charge (g i), ∀ j, j ≠ i → r ∉ charge (g j) := by
    have diff : ¬ charge (word g four) ⊆ charge (word g (exceptFor i)) :=
      fun sub => large (le_trans (Finset.card_le_card sub) (small i))
    obtain ⟨r,hr,absent⟩ := Finset.not_subset.mp diff
    obtain ⟨j,_,hj⟩ := (mem_word _ _ _).mp hr
    have no (k : Label) (ne : k ≠ i) (hk : r ∈ charge (g k)) : False :=
      absent ((mem_word _ _ _).mpr ⟨k,(mem_omit _ _).mpr ne,hk⟩)
    have eq : j = i := by by_contra ne; exact no j ne hj
    exact ⟨r,eq ▸ hj,no⟩
  choose key kept only using privateKey
  have inj : Function.Injective key := by
    intro i j eq
    by_contra ne
    exact only i j (Ne.symm ne) (eq ▸ kept j)
  have row (i : Label) : (exceptFor i).toFinset.image key = charge (word g (exceptFor i)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      exact (mem_word _ _ _).mpr ⟨j,List.mem_toFinset.mp hj,kept j⟩
    · rw [Finset.card_image_of_injective _ inj, size_omit]
      exact small i
  refine ⟨key,inj,fun j => ?_⟩
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (kept j))
  intro r hr
  obtain ⟨i,ne⟩ : ∃ i : Label, j ≠ i := by fin_cases j <;> decide
  have inRow := (mem_word g (exceptFor i) r).mpr ⟨j,(mem_omit _ _).mpr ne,hr⟩
  rw [← row] at inRow
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp inRow
  have eq : j = k := by by_contra diff; exact only k j diff hr
  simp [eq]

theorem support {g : Menu} {key : Label → Rec gTwo} (sets : ∀ i, charge (g i) = {key i})
    (xs : List Label) : charge (word g xs) = xs.toFinset.image key := by
  ext r
  simp [mem_word, sets, eq_comm]

/-- All words over a calibrated menu count distinct generators exactly, including
    repetitions, whether or not the resulting whole word fits. -/
theorem count_words {g : Menu} (ok : calibrated g) (xs : List Label) :
    (charge (word g xs)).card = xs.toFinset.card := by
  obtain ⟨key,inj,sets⟩ := units ok
  rw [support sets,Finset.card_image_of_injective _ inj]

private theorem append_word (g : Menu) (xs ys : List Label) :
    word g (xs ++ ys) = (word g xs).append (word g ys) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,word,ih,Word.append_assoc]

private theorem union_limit (xs : List Label) (i : Label) :
    (xs ++ exceptFor i).toFinset.card ≤ 3 ↔ i ∉ xs := by
  classical
  have sub : (exceptFor i).toFinset ⊆ (xs ++ exceptFor i).toFinset := by simp
  constructor
  · intro bound hi
    have eq := Finset.eq_of_subset_of_card_le sub (by simpa only [size_omit] using bound)
    have m : i ∈ (xs ++ exceptFor i).toFinset := by simp [hi]
    rw [← eq] at m
    exact (mem_omit i i).mp (List.mem_toFinset.mp m) rfl
  · intro absent
    suffices (xs ++ exceptFor i).toFinset ⊆ (exceptFor i).toFinset by
      simpa only [size_omit] using Finset.card_le_card this
    intro j hj
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp (List.mem_toFinset.mp hj) with h | h
    · apply (mem_omit _ _).mpr
      rintro rfl
      exact absent h
    · exact h

/-- A fixed three-operation continuation tests omission even on a partially filled
    history. Material execution is a premise when the candidate menu is arbitrary. -/
theorem omission_test {g : Menu} (ok : calibrated g) (xs : List Label) (i : Label)
    (raw : run (word g (xs ++ exceptFor i))) :
    fits ((word g xs).append (word g (exceptFor i))) ↔ i ∉ xs := by
  rw [← append_word, fits_iff, and_iff_right raw, count_words ok, union_limit]

-- Original preparations. A grid read leaves the whole room unchanged.

private theorem native_keys (i : Label) : charge (native i) = {address i} := by
  fin_cases i
  · exact probe_charge .pair
  · exact probe_charge .first
  · exact probe_charge .second
  · change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl

private theorem distinct_address : Function.Injective address := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem start_ready : ready (occTwo site) := by
  constructor
  · change decide (pairAddress = pairAddress) = true; simp
  · change (TwoWaysGrid.tiedAt site site site).1.y = 1
    simp [TwoWaysGrid.tiedAt, TwoWaysGrid.onlyAtJ, TwoWays.singlet]

private theorem advance (i : Label) (s : St gTwo) (h : ready s) :
    ∃ z, Executes step (native i) s z ∧ ready z ∧
      (wayBit z = true ↔ i = 3 ∨ wayBit s = true) := by
  fin_cases i
  · exact ⟨_,⟨s,⟨h.1,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,h,by change _ ↔ (0 : Label) = 3 ∨ _; simp [wayBit]; rfl⟩
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,h,by change _ ↔ (1 : Label) = 3 ∨ _; simp [wayBit]; rfl⟩
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,h,by change _ ↔ (2 : Label) = 3 ∨ _; simp [wayBit]; rfl⟩
  · have raw : runs maker s := by
      change ∃ q, TwoWays.firstOpen true (s.1.2 site q)
      refine ⟨site, fun e => ?_⟩
      have E := congrArg Num4.y e
      rw [h.2] at E
      contradiction
    refine ⟨act maker s,⟨_,⟨raw,rfl⟩,rfl⟩,⟨?_,?_⟩,?_⟩
    · change (Function.update s.1.1 spareAddress true) pairAddress = true
      rw [Function.update_of_ne (by decide : pairAddress ≠ spareAddress)]; exact h.1
    · change (TwoWaysGrid.madeFirstF site true s.1.2 site site).1.y = 1
      simpa [TwoWaysGrid.madeFirstF, TwoWays.gainFirst] using h.2
    · change (Function.update s.1.1 spareAddress true) spareAddress = true ↔ _
      simp

private theorem sequence_run (xs : List Label) (s : St gTwo) (h : ready s) :
    ∃ z, Executes step (word native xs) s z ∧ ready z ∧
      (wayBit z = true ↔ (3 : Label) ∈ xs ∨ wayBit s = true) := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,h,by simp⟩
  | cons i xs ih =>
    obtain ⟨m,first,hm,bm⟩ := advance i s h
    obtain ⟨z,tail,hz,bz⟩ := ih m hm
    refine ⟨z,(executes_append step _ _ _ _).mpr ⟨m,first,tail⟩,hz,?_⟩
    rw [bz,bm,List.mem_cons]
    tauto

theorem registered_way (xs : List Label) :
    ∃ z, Executes step (word native xs) (occTwo site) z ∧
      (z.1.1 spareAddress = true ↔ (3 : Label) ∈ xs) := by
  obtain ⟨z,raw,_,bit⟩ := sequence_run xs _ start_ready
  have off : ¬ wayBit (occTwo site) = true := by
    change ¬ decide (spareAddress = pairAddress) = true
    decide
  exact ⟨z,raw,bit.trans ⟨fun h => h.resolve_right off,Or.inl⟩⟩

private theorem native_run (xs : List Label) : run (word native xs) :=
  (registered_way xs).imp (fun _ h => h.1)

theorem native_fits (xs : List Label) : fits (word native xs) ↔ xs.toFinset.card ≤ 3 := by
  rw [fits_iff, and_iff_right (native_run xs),support native_keys,
      Finset.card_image_of_injective _ distinct_address]

theorem native_calibrated : calibrated native := by
  refine ⟨fun i => (native_fits _).mpr (by rw [size_omit]),native_run _,?_⟩
  rw [native_fits]
  decide

/-- Read all historical records and bills on admitted words in the menu with four
    fixed omission tests. Any repetitions of labels are allowed. -/
theorem read_history (xs : List Label) (i : Label) :
    fits ((word native xs).append (word native (exceptFor i))) ↔ i ∉ xs :=
  omission_test native_calibrated xs i (native_run _)

theorem rejection_count (xs : List Label) :
    failedRows (word native xs) = xs.toFinset ∧
    (charge (word native xs)).card = (failedRows (word native xs)).card := by
  have eq : failedRows (word native xs) = xs.toFinset := by
    ext i
    simp [failedRows,failedAt,read_history]
  exact ⟨eq,eq ▸ count_words native_calibrated xs⟩

/-- On each saturated triple, both answers to membership have a positive trial.
    Repeating the whole omission triple identifies the missing key in the negative case. -/
theorem two_positive_trials (i j : Label) :
    (fits ((word native (exceptFor j)).append (word native [i])) ↔ i ≠ j) ∧
    (fits ((word native (exceptFor j)).append (word native (exceptFor i))) ↔ i = j) := by
  constructor
  · rw [← append_word,native_fits]
    fin_cases i <;> fin_cases j <;> decide
  · rw [read_history,mem_omit,not_not]

private theorem bare_at_start (z : St gTwo) :
    Executes step bare (occTwo site) z ↔ z = occTwo site := by
  constructor
  · rintro ⟨m,⟨_,em⟩,ez⟩
    change m = occTwo site at em
    change m = z at ez
    exact ez.symm.trans em
  · rintro rfl
    exact ⟨_,⟨start_ready.1,rfl⟩,rfl⟩

/-- Same raw finish. Prepending the pair read can only shrink the available future;
    this covers every original typed suffix, regardless of output context. -/
theorem same_room_nested {k : Ctx} (w : Word Fr gTwo k) :
    ((∀ z, Executes step (bare.append w) (occTwo site) z ↔ Executes step w (occTwo site) z)) ∧
    (fits (bare.append w) → fits w) := by
  have same (z) : Executes step (bare.append w) (occTwo site) z ↔ Executes step w (occTwo site) z := by
    rw [executes_append]
    simp [bare_at_start]
  refine ⟨same,?_⟩
  rw [fits_iff, fits_iff, charge_append]
  rintro ⟨⟨z,hz⟩,bound⟩
  exact ⟨⟨z,(same z).mp hz⟩,le_trans (Finset.card_le_card Finset.subset_union_right) bound⟩

theorem strict_future :
    fits (word native (exceptFor 0)) ∧ ¬ fits (bare.append (word native (exceptFor 0))) := by
  refine ⟨native_calibrated.1 _,?_⟩
  intro h
  have bound := ((fits_iff _).mp h).2
  have same : charge bare = charge (native 0) := by
    rw [native_keys]; change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  rw [charge_append,same,← charge_append] at bound
  change (charge (word native (0 :: exceptFor 0))).card ≤ 3 at bound
  rw [count_words native_calibrated] at bound
  exact (by decide : ¬ (0 :: exceptFor 0).toFinset.card ≤ 3) bound

theorem no_room_bill : ¬ ∃ f : St gTwo → ℕ, ∀ (w : LocalWord) (z : St gTwo),
    fits w → Executes step w (occTwo site) z → f z = (charge w).card := by
  rintro ⟨f,reads⟩
  have a := reads (word native []) _ ((native_fits []).mpr (by decide)) rfl
  have b := reads bare _ (by
    apply (fits_iff _).mpr
    exact ⟨⟨_,(bare_at_start _).mpr rfl⟩,by change ({_} ∪ (∅ : Finset (Rec gTwo))).card ≤ 3; simp⟩)
    ((bare_at_start _).mpr rfl)
  change f (occTwo site) = 0 at a
  change f (occTwo site) = ({_} ∪ (∅ : Finset (Rec gTwo))).card at b
  rw [Finset.union_empty,Finset.card_singleton,a] at b
  contradiction

/-- The grid actually retains this bit. A positive native read returns the raw
    room unchanged and reuses the already charged way address. -/
theorem paid_way_read (xs : List Label) (paid : fits (word native xs)) :
    (∀ z, Executes step (word native xs) (occTwo site) z →
      (z.1.1 spareAddress = true ↔ (3 : Label) ∈ xs)) ∧
    (fits ((word native xs).append readWay) ↔ (3 : Label) ∈ xs) ∧
    (∀ z t, Executes step (word native xs) (occTwo site) z → Executes step readWay z t →
      t = z) := by
  have bit (z) (h : Executes step (word native xs) (occTwo site) z) :
      z.1.1 spareAddress = true ↔ (3 : Label) ∈ xs := by
    obtain ⟨v,runV,eq⟩ := registered_way xs
    have same := (Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ runV)
    exact same ▸ eq
  have rd (z t : St gTwo) : Executes step readWay z t ↔ z.1.1 spareAddress = true ∧ t = z := by
    constructor
    · rintro ⟨m,⟨lit,eq⟩,endEq⟩
      change m = z at eq
      change m = t at endEq
      exact ⟨lit,endEq.symm.trans eq⟩
    · rintro ⟨lit,rfl⟩
      exact ⟨_,⟨lit,rfl⟩,rfl⟩
  refine ⟨bit,⟨?_,?_⟩,fun z t _ h => ((rd z t).mp h).2⟩
  · intro h
    obtain ⟨t,all⟩ := ((fits_iff _).mp h).1
    obtain ⟨z,pre,post⟩ := (executes_append step _ _ _ _).mp all
    exact (bit z pre).mp ((rd _ _).mp post).1
  · intro member
    obtain ⟨⟨z,pre⟩,bound⟩ := (fits_iff _).mp paid
    refine (fits_iff _).mpr ⟨⟨z,(executes_append step _ _ _ _).mpr
      ⟨z,pre,(rd _ _).mpr ⟨(bit z pre).mpr member,rfl⟩⟩⟩,?_⟩
    have keys : charge readWay = {address 3} := by
      change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
    have inside : address 3 ∈ charge (word native xs) := by
      rw [support native_keys]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr member)
    rwa [charge_append,keys,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr inside)]

open APFMark.Inside (twoModulators Wire)

open LawsOfForm (Expr Form)

private theorem double_swap (z : St gTwo) : act flipCells (act flipCells z) = z := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> rfl
  · funext j; fin_cases j <;> rfl

private theorem roundtrip_run (z : St gTwo) : Executes step roundTrip z z :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,double_swap z⟩

private theorem roundtrip_keys : charge roundTrip = {address 1,address 2} := by
  have loc : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators swapWire) =
      ({0,1} : Finset Place) := by
    let witness : APFMark.Inside.St twoModulators :=
      (![Form.blank, Form.cross Form.blank],fun _ => Form.cross Form.blank)
    ext i
    rw [APFMark.Words.what_a_wire_keeps]
    fin_cases i <;> constructor <;> intro _
    · decide
    · exact ⟨witness,by decide⟩
    · decide
    · exact ⟨witness,by decide⟩
  change (_ ∪ (_ ∪ ∅)) = _
  simp only [Finset.union_empty, Finset.union_self]
  change Finset.map (inrE gTwo) (APFMark.Words.keptFrag twoModulators _ _ _) = _
  rw [loc]
  decide

theorem saturated_keys :
    charge paidPair = {address 3,address 1,address 0} ∧
    charge paidSecond = {address 3,address 1,address 2} := by
  have pair : charge bare = {address 0} := by
    change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  simp only [paidPair,paidSecond,charge_append,common,support native_keys,pair,roundtrip_keys]
  decide

/-- Even the same saturated bill and the very same complete raw room permit
    different kept records. Both paid continuations distinguish the historical ledgers. -/
theorem saturated_collision :
    ∃ z, Executes step paidPair (occTwo site) z ∧ Executes step paidSecond (occTwo site) z ∧
    fits paidPair ∧ fits paidSecond ∧ (charge paidPair).card = 3 ∧ (charge paidSecond).card = 3 ∧
    (fits (paidPair.append (probe .pair)) ∧ ¬ fits (paidSecond.append (probe .pair))) ∧
    (fits (paidSecond.append (probe .second)) ∧ ¬ fits (paidPair.append (probe .second))) := by
  obtain ⟨z,pre,hz,_⟩ := sequence_run [3,1] _ start_ready
  have p : Executes step paidPair (occTwo site) z :=
    (executes_append step _ _ _ _).mpr ⟨z,pre,⟨z,⟨hz.1,rfl⟩,rfl⟩⟩
  have q : Executes step paidSecond (occTwo site) z :=
    (executes_append step _ _ _ _).mpr ⟨z,pre,roundtrip_run z⟩
  have pc : (charge paidPair).card = 3 := by rw [saturated_keys.1]; decide
  have qc : (charge paidSecond).card = 3 := by rw [saturated_keys.2]; decide
  have cp := admission_reads_record p pc hz.1
  have cq := admission_reads_record q qc hz.1
  refine ⟨z,p,q,(fits_iff _).mpr ⟨⟨z,p⟩,pc.le⟩,(fits_iff _).mpr ⟨⟨z,q⟩,qc.le⟩,pc,qc,?_,?_⟩
  · exact ⟨(cp .pair).mpr (by rw [saturated_keys.1]; decide),
      fun f => (by rw [saturated_keys.2]; decide : record .pair ∉ charge paidSecond) ((cq _).mp f)⟩
  · exact ⟨(cq .second).mpr (by rw [saturated_keys.2]; decide),
      fun f => (by rw [saturated_keys.1]; decide : record .second ∉ charge paidPair) ((cp _).mp f)⟩

/-- A fixed reader run on both saturated preparations receives the same endpoint.
    Even a subsequent common original word has the same raw outcome whenever it runs on both. -/
theorem no_common_final_read {k : Ctx} (w : Word Fr gTwo k) (a b : St k)
    (ha : Executes step (paidPair.append w) (occTwo site) a)
    (hb : Executes step (paidSecond.append w) (occTwo site) b) : a = b := by
  obtain ⟨z,p,q,_⟩ := saturated_collision
  obtain ⟨x,px,ax⟩ := (executes_append step _ _ _ _).mp ha
  obtain ⟨y,qy,by'⟩ := (executes_append step _ _ _ _).mp hb
  have ex := (Seeker.Pair083.reached83 _ px).symm.trans (Seeker.Pair083.reached83 _ p)
  have ey := (Seeker.Pair083.reached83 _ qy).symm.trans (Seeker.Pair083.reached83 _ q)
  subst x; subst y
  exact (Seeker.Pair083.reached83 _ ax).symm.trans (Seeker.Pair083.reached83 _ by')

/-- A successful row certifies coverage for an arbitrary admitted history.
    If all four materially executable trials fail, some kept record is outside the pool. -/
theorem arbitrary_history {g : Menu} (ok : calibrated g) (w : LocalWord) (paid : fits w)
    (raw : ∀ i, run (w.append (word g (exceptFor i)))) :
    ∃ key : Label → Rec gTwo, Function.Injective key ∧ (∀ i, charge (g i) = {key i}) ∧
      (∀ i, fits (w.append (word g (exceptFor i))) ↔
        charge w ⊆ Finset.univ.image key ∧ key i ∉ charge w) ∧
      ((∃ i, fits (w.append (word g (exceptFor i)))) ↔ charge w ⊆ Finset.univ.image key) ∧
      ((∀ i, ¬ fits (w.append (word g (exceptFor i)))) ↔
        ∃ r ∈ charge w, r ∉ Finset.univ.image key) ∧
      ((∃ i, fits (w.append (word g (exceptFor i)))) →
        (failedAt g w).image key = charge w ∧ (failedAt g w).card = (charge w).card) := by
  classical
  obtain ⟨key,inj,sets⟩ := units ok
  let pool := Finset.univ.image key
  have poolCard : pool.card = 4 := by
    simp only [pool,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have rowMem (i : Label) (r : Rec gTwo) : r ∈ charge (word g (exceptFor i)) ↔
      r ∈ pool ∧ r ≠ key i := by
    rw [support sets,Finset.mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        fun e => ((mem_omit _ _).mp (List.mem_toFinset.mp hj)) (inj e)⟩
    · rintro ⟨h,ne⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨j,List.mem_toFinset.mpr ((mem_omit _ _).mpr (fun e => ne (congrArg key e))),rfl⟩
  have rowTest (i : Label) : fits (w.append (word g (exceptFor i))) ↔
      charge w ⊆ pool ∧ key i ∉ charge w := by
    rw [fits_iff,and_iff_right (raw i),charge_append]
    have full := (count_words ok (exceptFor i)).trans (size_omit i)
    constructor
    · intro bound
      have eq := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := charge w)
        (s₂ := charge (word g (exceptFor i)))) (bound.trans full.ge)
      have sub : charge w ⊆ charge (word g (exceptFor i)) := Finset.subset_union_left.trans eq.symm.subset
      exact ⟨fun r hr => ((rowMem _ _).mp (sub hr)).1,fun h => ((rowMem _ _).mp (sub h)).2 rfl⟩
    · rintro ⟨inside,absent⟩
      have sub : charge w ⊆ charge (word g (exceptFor i)) := by
        intro r hr
        exact (rowMem _ _).mpr ⟨inside hr,fun e => absent (e ▸ hr)⟩
      rw [Finset.union_eq_right.mpr sub,full]
  have missing : ∃ i, key i ∉ charge w := by
    by_contra! all
    have sub : pool ⊆ charge w := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact all i
    have bound := (Finset.card_le_card sub).trans (((fits_iff _).mp paid).2)
    rw [poolCard] at bound
    contradiction
  have covered : (∃ i, fits (w.append (word g (exceptFor i)))) ↔ charge w ⊆ pool := by
    constructor
    · rintro ⟨i,h⟩; exact ((rowTest i).mp h).1
    · intro h
      obtain ⟨i,miss⟩ := missing
      exact ⟨i,(rowTest i).mpr ⟨h,miss⟩⟩
  refine ⟨key,inj,sets,rowTest,covered,?_,?_⟩
  · simpa only [not_exists,Finset.not_subset] using not_congr covered
  · intro success
    have inside := covered.mp success
    have fail (i : Label) : i ∈ failedAt g w ↔ key i ∈ charge w := by
      simp [failedAt,rowTest,inside]
    have same : (failedAt g w).image key = charge w := by
      ext r
      constructor
      · intro hr
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
        exact (fail i).mp hi
      · intro hr
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (inside hr)
        exact Finset.mem_image_of_mem _ ((fail i).mpr hr)
    exact ⟨same,by rw [← same, Finset.card_image_of_injective _ inj]⟩

/-- Concrete sufficient control for histories outside the four-operation grammar. -/
theorem raw_trials_of_endpoint {w : LocalWord} {z : St gTwo} (pre : Executes step w (occTwo site) z)
    (pairLit : z.1.1 pairAddress = true) (field : (z.1.2 site site).1.y = 1) (i : Label) :
    run (w.append (word native (exceptFor i))) := by
  obtain ⟨t,post,_⟩ := sequence_run (exceptFor i) z ⟨pairLit,field⟩
  exact ⟨t,(executes_append step _ _ _ _).mpr ⟨z,pre,post⟩⟩

theorem outside_control : fits otherWay ∧ (charge otherWay).card = 1 ∧
    ∀ i, run (otherWay.append (word native (exceptFor i))) ∧
      ¬ fits (otherWay.append (word native (exceptFor i))) := by
  let f : Fr gTwo gTwo := .grid _ (.mk (0,0) false site false)
  let z := act f (occTwo site)
  have rawF : runs f (occTwo site) := by
    change ∃ p, TwoWays.secondOpen false ((occTwo site).1.2 p site)
    exact ⟨site, Or.inl (Or.inl (by rw [start_ready.2]; decide))⟩
  have pre : Executes step otherWay (occTwo site) z := ⟨z,⟨rawF,rfl⟩,rfl⟩
  have hz : ready z := by
    constructor
    · change (Function.update (occTwo site).1.1 (TiedGrid.wayRec false (0,0) site false) true) pairAddress = true
      rw [Function.update_of_ne (by decide : pairAddress ≠ TiedGrid.wayRec false (0,0) site false)]
      exact start_ready.1
    · change (TwoWaysGrid.madeSecondF site false (occTwo site).1.2 site site).1.y = 1
      simpa [TwoWaysGrid.madeSecondF, TwoWays.gainSecond, MarkWorld.partOn] using start_ready.2
  have keys : charge otherWay = {Sum.inl (TiedGrid.wayRec false (0,0) site false)} := by
    change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  have one : (charge otherWay).card = 1 := by rw [keys,Finset.card_singleton]
  refine ⟨(fits_iff _).mpr ⟨⟨z,pre⟩,by omega⟩,one,fun i => ⟨raw_trials_of_endpoint pre hz.1 hz.2 i,?_⟩⟩
  intro success
  have bound := ((fits_iff _).mp success).2
  rw [charge_append,keys,support native_keys] at bound
  fin_cases i <;> revert bound <;> decide

/-- The four-failure pattern occurs with two different bills at one and the same
    raw endpoint. Adding the initial silent pair read raises the bill by one. -/
theorem outside_ambiguity :
    ∃ z, Executes step otherWay (occTwo site) z ∧ Executes step (bare.append otherWay) (occTwo site) z ∧
      fits otherWay ∧ fits (bare.append otherWay) ∧ (charge otherWay).card = 1 ∧
      (charge (bare.append otherWay)).card = 2 ∧
      ∀ i, run (otherWay.append (word native (exceptFor i))) ∧
        run ((bare.append otherWay).append (word native (exceptFor i))) ∧
        ¬ fits (otherWay.append (word native (exceptFor i))) ∧
        ¬ fits ((bare.append otherWay).append (word native (exceptFor i))) := by
  obtain ⟨paid,one,tests⟩ := outside_control
  obtain ⟨z,hz⟩ := ((fits_iff _).mp paid).1
  have add := ((same_room_nested otherWay).1 z).mpr hz
  have two : (charge (bare.append otherWay)).card = 2 := by
    rw [charge_append]
    change (({_} ∪ (∅ : Finset (Rec gTwo))) ∪ ({_} ∪ ∅)).card = 2
    decide
  refine ⟨z,hz,add,paid,(fits_iff _).mpr ⟨⟨z,add⟩,two.le.trans (by decide)⟩,one,two,?_⟩
  intro i
  obtain ⟨⟨t,raw⟩,no⟩ := tests i
  rw [Word.append_assoc]
  exact ⟨⟨t,raw⟩,⟨t,((same_room_nested _).1 t).mpr raw⟩,no,fun h => no ((same_room_nested _).2 h)⟩

end Astra.Fixed097
