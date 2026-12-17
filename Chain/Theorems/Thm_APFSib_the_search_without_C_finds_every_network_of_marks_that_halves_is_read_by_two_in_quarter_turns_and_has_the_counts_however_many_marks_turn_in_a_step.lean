/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_the_search_without_C_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_and_has_the_counts_however_many_marks_turn_in_a_step
title: The search without C finds every network of marks that halves, is read by two marks in quarter turns and
 has the counts two knocks on, however many marks turn in a step
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16 Pacific, "Do both" (a direction; not a ruling). Used: this packet's
 first, second and sixth definition files, and the lemmas of the C search's theorem file.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. For any n, any network w of n marks (crosses over any sets), held states h and marks p, q:
 if w halves (A), p and q read the held states (B) in quarter turns (Q), and every way a mark reads is read as
 often two knocks on, then searchNext n is true (searchNext_finds). No condition is put on how many marks turn in
 a step. The steps:
 1. testBit_fullNext, testBit_blockedNext, markOkNext_of_made, feasibleNext_of_made: points that a network makes
    (each state with the state its step takes it to) pass the check.
 2. markOkNext_cons_new, mem_nexts, mem_nexts_of_made: the check of one mark at a new point reads only that
    mark's value there, so the next state the network makes is among the ones nexts lists.
 3. knock_run: a knock is a run of states, none twice, at most 2^n, ending at the next held state.
 4. dfsNext_knock, knockNext_search: the search walks every such run.
 5. searchNext_finds: as the C search's search_finds, with the sorting, the four ways and the counts unchanged.
note: The search is this seat's; nothing in it is trusted. What is trusted is the kernel's run of it (in the
 sibling theorem file) and these proofs that it misses nothing. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_search_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_counts_two_knocks_on
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksAsRunsEachStepToAnyNextStateThePointsAllow

set_option autoImplicit false

namespace APFSib.EightMarks

theorem code_lt : ∀ {n : ℕ} (z : Fin n → Bool), code z < 2 ^ n
  | 0, _ => by simp [code]
  | n + 1, z => by
    have ih := code_lt (fun i : Fin n => z i.succ)
    simp only [code, Nat.bit_val, pow_succ]
    cases z 0 <;> simp <;> omega

theorem reqNext_encode {n : ℕ} (z : Fin n → Bool) (a : Bool) (y : Fin n → Bool) (i : Fin n) :
    reqNext i (encodeNext z a y) = y i := testBit_code y i

theorem testBit_fullNext (pt : ℕ × Bool × ℕ) (s : ℕ) :
    (fullNext pt).testBit s = srcOn pt.1 pt.2.1 s := by
  cases s with
  | zero => simp [fullNext, srcOn]
  | succ k => simp only [fullNext, srcOn, Nat.testBit_bit_succ]

theorem testBit_blockedNext (i : ℕ) (pts : List (ℕ × Bool × ℕ)) (s : ℕ) :
    (blockedNext i pts).testBit s = pts.any fun pt => reqNext i pt && srcOn pt.1 pt.2.1 s := by
  induction pts with
  | nil => simp [blockedNext]
  | cons pt pts ih =>
    rw [blockedNext, List.any_cons]
    by_cases hr : reqNext i pt = true
    · rw [if_pos hr, Nat.testBit_or, testBit_fullNext, ih, hr, Bool.true_and]
    · rw [if_neg hr, ih]
      simp [hr]

/-- 1. Points a network makes pass the check of every mark. -/
theorem markOkNext_of_made {n : ℕ} (w : Net n) (pts : List (ℕ × Bool × ℕ))
    (hp : ∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) (i : ℕ) (hi : i < n) :
    markOkNext n i pts = true := by
  unfold markOkNext
  rw [List.all_eq_true]
  intro pt hpt
  obtain ⟨z, a, rfl⟩ := hp pt hpt
  have hreq : reqNext i (encodeNext z a (step w a z)) = cross w a z ⟨i, hi⟩ :=
    reqNext_encode z a (step w a z) ⟨i, hi⟩
  rw [Bool.or_eq_true, hreq]
  by_cases hc : cross w a z ⟨i, hi⟩ = true
  · exact Or.inl hc
  · right
    have hex : ∃ s ∈ w ⟨i, hi⟩, valueOf a z s = true := by
      unfold cross at hc
      simpa using hc
    obtain ⟨s, hs, hv⟩ := hex
    have hsl : srcIdx s < n + 1 := by
      cases s with
      | none => simp [srcIdx]
      | some k => simp only [srcIdx]; omega
    have hblocked : (blockedNext i pts).testBit (srcIdx s) = false := by
      rw [testBit_blockedNext, List.any_eq_false]
      intro pt' hpt'
      obtain ⟨z', a', rfl⟩ := hp pt' hpt'
      have hreq' : reqNext i (encodeNext z' a' (step w a' z')) = cross w a' z' ⟨i, hi⟩ :=
        reqNext_encode z' a' (step w a' z') ⟨i, hi⟩
      rw [hreq']
      intro hboth
      rw [Bool.and_eq_true] at hboth
      obtain ⟨hc', hs'⟩ := hboth
      unfold cross at hc'
      have hfalse := (of_decide_eq_true hc') s hs
      have h2 : srcOn (code z') a' (srcIdx s) = true := hs'
      rw [srcOn_code, hfalse] at h2
      exact Bool.false_ne_true h2
    have hbit : (fullNext (encodeNext z a (step w a z)) &&&
        ((2 ^ (n + 1) - 1) ^^^ blockedNext i pts)).testBit (srcIdx s) = true := by
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hblocked, testBit_fullNext]
      show (srcOn (code z) a (srcIdx s) && (decide (srcIdx s < n + 1) ^^ false)) = true
      rw [srcOn_code, hv]
      simp [hsl]
    rw [bne_iff_ne]
    intro h0
    rw [h0, Nat.zero_testBit] at hbit
    exact Bool.false_ne_true hbit

theorem feasibleNext_of_made {n : ℕ} (w : Net n) (pts : List (ℕ × Bool × ℕ))
    (hp : ∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) : feasibleNext n pts = true := by
  unfold feasibleNext
  rw [List.all_eq_true]
  intro i hi
  exact markOkNext_of_made w pts hp i (List.mem_range.1 hi)

/-- 2. What the check of mark `k` asks at a new point, by the mark's value there: marked, the points before keep
what they need once the new point's things are barred; unmarked, some thing the mark may hold is marked there. -/
theorem markOkNext_cons_new (n k : ℕ) (pt : ℕ × Bool × ℕ) (pts : List (ℕ × Bool × ℕ))
    (h : markOkNext n k (pt :: pts) = true) :
    (if reqNext k pt then allowOne n k pts (fullNext pt)
      else okZero n (blockedNext k pts) (fullNext pt)) = true := by
  unfold markOkNext at h
  rw [List.all_cons, Bool.and_eq_true] at h
  obtain ⟨hhead, htail⟩ := h
  by_cases hr : reqNext k pt = true
  · rw [if_pos hr]
    unfold allowOne
    rw [List.all_eq_true] at htail ⊢
    intro p hp
    have := htail p hp
    rw [blockedNext, if_pos hr] at this
    exact this
  · rw [if_neg hr]
    rw [blockedNext, if_neg hr] at hhead
    simp only [hr, Bool.false_or] at hhead
    exact hhead

/-- 2. Every number below `2 ^ m` whose bits each pass their mark's check is listed. -/
theorem mem_nexts (n : ℕ) (pts : List (ℕ × Bool × ℕ)) (z : ℕ) (a : Bool) :
    ∀ m y, y < 2 ^ m → (∀ k < m, (if y.testBit k then allowOne n k pts (Nat.bit a z)
        else okZero n (blockedNext k pts) (Nat.bit a z)) = true) →
      y ∈ nexts n pts z a m := by
  intro m
  induction m with
  | zero =>
    intro y hy _
    have : y = 0 := by simpa using hy
    subst this
    simp [nexts]
  | succ m ih =>
    intro y hy hk
    have hlow : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hbits : ∀ k < m, (y % 2 ^ m).testBit k = y.testBit k := by
      intro k hkm
      rw [Nat.testBit_mod_two_pow]
      simp [hkm]
    have hy' : y % 2 ^ m ∈ nexts n pts z a m := by
      apply ih _ hlow
      intro k hkm
      rw [hbits k hkm]
      exact hk k (by omega)
    have hdm := Nat.mod_add_div y (2 ^ m)
    have hdiv : y / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
      rw [pow_succ] at hy
      omega
    have htb : y.testBit m = decide (y / 2 ^ m % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hm := hk m (by omega)
    rw [nexts, List.mem_flatMap]
    refine ⟨y % 2 ^ m, hy', ?_⟩
    rw [List.mem_append]
    generalize y / 2 ^ m = d at hdiv hdm htb
    rcases d with _ | _ | d
    · left
      have hf : y.testBit m = false := by simp [htb]
      rw [hf, if_neg (by simp)] at hm
      rw [if_pos hm, List.mem_singleton]
      omega
    · right
      have ht : y.testBit m = true := by simp [htb]
      rw [ht, if_pos rfl] at hm
      rw [if_pos hm, List.mem_singleton]
      omega
    · omega

/-- 2. The next state a network makes is among the ones nexts lists. -/
theorem mem_nexts_of_made {n : ℕ} (w : Net n) (pts : List (ℕ × Bool × ℕ)) (z : Fin n → Bool) (a : Bool)
    (hp : ∀ pt ∈ encodeNext z a (step w a z) :: pts, ∃ z a, pt = encodeNext z a (step w a z)) :
    code (step w a z) ∈ nexts n pts (code z) a n := by
  apply mem_nexts n pts (code z) a n _ (code_lt _)
  intro k hk
  exact markOkNext_cons_new n k _ pts (markOkNext_of_made w _ hp k hk)

/-- 3. A knock is a run of states, none twice, at most `2 ^ n`, ending at the next held state. -/
theorem knock_run {n : ℕ} (w : Net n) (a : Bool) (z0 y : Fin n → Bool)
    (hreach : ∃ T, run w a z0 T = y) :
    ∃ T, run w a z0 T = y ∧ (∀ t < T, run w a z0 t ≠ y) ∧
      (∀ s s', s < s' → s' ≤ T → run w a z0 s ≠ run w a z0 s') ∧ T + 1 ≤ 2 ^ n := by
  classical
  have hT : run w a z0 (Nat.find hreach) = y := Nat.find_spec hreach
  have hmin : ∀ t < Nat.find hreach, run w a z0 t ≠ y := fun t ht => Nat.find_min hreach ht
  have hdist : ∀ s s', s < s' → s' ≤ Nat.find hreach → run w a z0 s ≠ run w a z0 s' := by
    intro s s' hss' hs'T heq
    have h1 : run w a z0 (s + (Nat.find hreach - s')) = run w a z0 (s' + (Nat.find hreach - s')) := by
      rw [← run_add, ← run_add, heq]
    rw [show s' + (Nat.find hreach - s') = Nat.find hreach by omega, hT] at h1
    exact hmin (s + (Nat.find hreach - s')) (by omega) h1
  refine ⟨Nat.find hreach, hT, hmin, hdist, ?_⟩
  have hinj : Function.Injective fun s : Fin (Nat.find hreach + 1) => run w a z0 s := by
    intro s s' hss
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hdist s s' hlt (by omega) hss
    · exact hdist s' s hlt (by omega) hss.symm
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_bool] using this

/-- 4. The search walks the run of a knock. -/
theorem dfsNext_knock {n : ℕ} (w : Net n) (hs : ℕ → ℕ) (c : ℕ) (r : ℕ → Fin n → Bool) (T F : ℕ)
    (h_end : code (r T) = hs (c + 1))
    (h_before : ∀ t < T, code (r t) ≠ hs (c + 1))
    (h_distinct : ∀ s s', s < s' → s' ≤ T → r s ≠ r s')
    (h_step : ∀ t < T, r (t + 1) = step w (inputOf (c + 1)) (r t))
    (h_next : ∀ fuel, F ≤ fuel → ∀ pts : List (ℕ × Bool × ℕ),
        (∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) →
        (if c = 3 then true else dfsNext n hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] pts) = true) :
    ∀ k t, T - t = k → t ≤ T → ∀ fuel, T - t + F < fuel → ∀ vis : List ℕ,
      (∀ v ∈ vis, ∃ s ≤ t, v = code (r s)) →
      ∀ pts : List (ℕ × Bool × ℕ),
        (∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) →
        dfsNext n hs fuel c (code (r t)) vis pts = true := by
  intro k
  induction k with
  | zero =>
    intro t hk ht fuel hfuel vis _ pts hpts
    have htT : t = T := by omega
    subst htT
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dfsNext, if_pos h_end]
    exact h_next fuel' (by omega) pts hpts
  | succ k ih =>
    intro t hk ht fuel hfuel vis hvis pts hpts
    have htT : t < T := by omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dfsNext, if_neg (h_before t htT)]
    have hpt : (code (r t), inputOf (c + 1), code (r (t + 1))) =
        encodeNext (r t) (inputOf (c + 1)) (step w (inputOf (c + 1)) (r t)) := by
      rw [h_step t htT]; rfl
    have hpts' : ∀ pt ∈ (code (r t), inputOf (c + 1), code (r (t + 1))) :: pts,
        ∃ z a, pt = encodeNext z a (step w a z) := by
      intro pt hpt'
      rcases List.mem_cons.1 hpt' with rfl | hpt'
      · exact ⟨r t, inputOf (c + 1), hpt⟩
      · exact hpts pt hpt'
    rw [List.any_eq_true]
    refine ⟨code (r (t + 1)), ?_, ?_⟩
    · have hm := mem_nexts_of_made w pts (r t) (inputOf (c + 1)) (by rw [← hpt]; exact hpts')
      rw [← h_step t htT] at hm
      exact hm
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_mem] at hc
        obtain ⟨s, hs, hv⟩ := hvis _ hc
        exact h_distinct s (t + 1) (by omega) (by omega) (code_injective hv).symm
      · refine ih (t + 1) (by omega) (by omega) fuel' (by omega) _ ?_ _ hpts'
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨t + 1, le_refl _, rfl⟩
        · obtain ⟨s, hs, hsv⟩ := hvis v hv
          exact ⟨s, by omega, hsv⟩

/-- 4. The search finds each knock, whatever comes after it. -/
theorem knockNext_search {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h)
    (hs : ℕ → ℕ) (hhs : ∀ c : Fin 4, hs c.val = code (h c))
    (hhs1 : ∀ c : Fin 4, hs (c.val + 1) = code (h (c + 1))) (c : Fin 4) (F : ℕ)
    (h_next : ∀ fuel, F ≤ fuel → ∀ pts : List (ℕ × Bool × ℕ),
        (∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) →
        (if c.val = 3 then true
          else dfsNext n hs fuel (c.val + 1) (hs (c.val + 1)) [hs (c.val + 1)] pts) = true) :
    ∃ T, T + 1 ≤ 2 ^ n ∧ ∀ fuel, T + F < fuel → ∀ pts : List (ℕ × Bool × ℕ),
        (∀ pt ∈ pts, ∃ z a, pt = encodeNext z a (step w a z)) →
        dfsNext n hs fuel c.val (hs c.val) [hs c.val] pts = true := by
  obtain ⟨T, hTend, hTbefore, hTdist, hTbound⟩ :=
    knock_run w (inputAt (c + 1)) (h c) (h (c + 1)) (hA.2.1 c)
  have hin : inputOf (c.val + 1) = inputAt (c + 1) := by fin_cases c <;> rfl
  refine ⟨T, hTbound, ?_⟩
  intro fuel hfuel pts hpts
  have key := dfsNext_knock w hs c.val (run w (inputAt (c + 1)) (h c)) T F
    (by rw [hTend, hhs1])
    (fun t ht heq => hTbefore t ht (code_injective (heq.trans (hhs1 c))))
    hTdist
    (fun t _ => by rw [hin, run_succ'])
    h_next (T - 0) 0 rfl (Nat.zero_le _) fuel (by omega) [hs c.val]
    (by
      intro v hv
      rw [List.mem_singleton] at hv
      exact ⟨0, le_refl _, hv.trans (hhs c)⟩)
    pts hpts
  have e : code (run w (inputAt (c + 1)) (h c) 0) = hs c.val := (hhs c).symm
  rw [e] at key
  exact key

/-- 5. The search without C finds every network that halves, is read by two marks in quarter turns and has
the counts two knocks on. -/
theorem searchNext_finds {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (hS : SameCountsTwoKnocksOn h) : searchNext n = true := by
  -- the four ways and their twins
  have pair : ∀ (x y : ℕ), rot2 x = y → rot2 y = x → ∀ i, (patOf h i = x ∨ patOf h i = y) →
      (∃ j, patOf h j = x) ∧ (∃ j, patOf h j = y) := by
    intro x y hxy hyx i hi
    obtain ⟨j, hj⟩ := twin_exists h hS i
    rcases hi with hi | hi
    · rw [hi, hxy] at hj
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rw [hi, hyx] at hj
      exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  have four : (∃ j, patOf h j = 3) ∧ (∃ j, patOf h j = 6) ∧ (∃ j, patOf h j = 9) ∧
      (∃ j, patOf h j = 12) := by
    rcases gray_ways h p q hB hQ with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl p hp
      obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
    · obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl p hp
      obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
  -- sort the marks by the ways they read
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (patOf h ∘ σ) :=
    ⟨_, Tuple.monotone_sort (patOf h)⟩
  have hA' := halves_relabel σ.symm w h hA
  simp only [Equiv.symm_symm] at hA'
  have hsorted : (List.ofFn (patOf fun c => h c ∘ σ)).SortedLE := by
    rw [List.sortedLE_ofFn_iff]
    exact hσ
  have hperm : List.Perm (List.ofFn (patOf fun c => h c ∘ σ)) (List.ofFn (patOf h)) :=
    Equiv.Perm.ofFn_comp_perm σ (patOf h)
  have hmem : ∀ x, (∃ j, patOf h j = x) → x ∈ List.ofFn (patOf fun c => h c ∘ σ) := by
    intro x hx
    rw [hperm.mem_iff, List.mem_ofFn]
    exact hx
  obtain ⟨a3, a6, a9, a12⟩ := four
  obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn (patOf fun c => h c ∘ σ) := ⟨_, rfl⟩
  rw [← hLdef] at hsorted hperm hmem
  have m3 := hmem 3 a3
  have m6 := hmem 6 a6
  have m9 := hmem 9 a9
  have m12 := hmem 12 a12
  have hL := eq_withTheFour L hsorted m3 m6 m9 m12
  have hrest : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists (n - 4) 0 := by
    have hlen := length_rest L m3 m6 m9 m12
    have hLlen : L.length = n := by rw [hLdef, List.length_ofFn]
    rw [hLlen] at hlen
    rw [← hlen]
    apply mem_sortedLists
    · exact (List.sortedLE_iff_pairwise.1 hsorted).sublist (rest_sublist L)
    · intro x hx
      have hxL := (rest_sublist L).subset hx
      rw [hLdef, List.mem_ofFn] at hxL
      obtain ⟨j, rfl⟩ := hxL
      exact ⟨Nat.zero_le _, patOf_lt _ _⟩
  have hcounts : countsOk L = true := by
    unfold countsOk
    rw [List.all_eq_true]
    intro P hP
    rw [List.mem_range] at hP
    rw [beq_iff_eq, hperm.count_eq, hperm.count_eq, ← count_ofFn, ← count_ofFn]
    exact counts_of_sameCounts h hS P hP
  -- held states as numbers
  have g : ∀ c : Fin 4, stateOf L (c.val % 4) = code (h c ∘ σ) := by
    intro c
    rw [Nat.mod_eq_of_lt c.2, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) c
  have g1 : ∀ c : Fin 4, stateOf L ((c.val + 1) % 4) = code (h (c + 1) ∘ σ) := by
    intro c
    have e : (c.val + 1) % 4 = (c + 1).val := by fin_cases c <;> rfl
    rw [e, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) (c + 1)
  have hheld : ∀ c : Fin 4, (stateOf L (c.val % 4), inputAt c, stateOf L (c.val % 4)) =
      encodeNext (h c ∘ σ) (inputAt c) (step (relabelNet σ.symm w) (inputAt c) (h c ∘ σ)) := by
    intro c
    have := hA'.1 c
    simp only at this
    rw [this, g c]
    rfl
  have hgood : ∀ pt ∈ heldPtsNext (fun c => stateOf L (c % 4)),
      ∃ z a, pt = encodeNext z a (step (relabelNet σ.symm w) a z) := by
    intro pt hpt
    simp only [heldPtsNext, List.mem_cons, List.mem_nil_iff, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl
    · exact ⟨_, _, hheld 0⟩
    · exact ⟨_, _, hheld 1⟩
    · exact ⟨_, _, hheld 2⟩
    · exact ⟨_, _, hheld 3⟩
  -- the four knocks
  obtain ⟨T3, b3, K3⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 3 0 (fun _ _ _ _ => rfl)
  obtain ⟨T2, b2, K2⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 2 (T3 + 1) (fun fuel hf pts hp => K3 fuel (by omega) pts hp)
  obtain ⟨T1, b1, K1⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 1 (T2 + T3 + 2)
    (fun fuel hf pts hp => K2 fuel (by omega) pts hp)
  obtain ⟨T0, b0, K0⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 0 (T1 + T2 + T3 + 3)
    (fun fuel hf pts hp => K1 fuel (by omega) pts hp)
  unfold searchNext searchFrom
  rw [List.any_eq_true]
  refine ⟨_, hrest, ?_⟩
  rw [← hL, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨hcounts, feasibleNext_of_made _ _ hgood, K0 (4 * 2 ^ n + 4) (by omega) _ hgood⟩

end APFSib.EightMarks
