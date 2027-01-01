/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import UnlessAllCancels

/-!
**A half-silvered mirror, passed there and back, is as if it hadn't been passed. Then nothing need be said of rounds, or of which two sides came together.**

The shares of the second route rest on five sentences. One of them, (T2), says that nothing keeps how many times it went round. Put in its place that one balanced beam splitter, passed and then passed backwards, leaves every share as it was.
With the order of whole moments, that it's found somewhere, and (T4), all said only where not everything cancels, then:
1. two that cancel leave nothing, at whatever strip (`a_pair_leaves_nothing`);
2. how often it's found goes by the sums, so a round isn't noticed, nor which two sides came together (`goes_by_the_sums`, `a_round_leaves_nothing`);
3. with four strips or more the shares are the squares (`the_squares_there_and_back`).
Three strips are enough for 1 and 2.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Back
open Simple (turn val)
variable {n : ℕ}

/-! ## 1. An arrangement of things, some at each strip, that shows no more than it must -/
section Arranged
variable {φ : List (Fin n × Bool) → Fin n → ℝ}

/-- how things lie: `φ L o` is the share of strip `o` when the things of the list `L` lie at their strips. The order of the list is nothing, moving one thing isn't noticed at a third strip, and the shares make one -/
structure Lies (φ : List (Fin n × Bool) → Fin n → ℝ) : Prop where
  perm : ∀ L M, L.Perm M → φ L = φ M
  third : ∀ a b c t L, c ≠ a → c ≠ b → φ ((a, t) :: L) c = φ ((b, t) :: L) c
  one : ∀ L, ∑ o, φ L o = 1

namespace Lies
variable (h : Lies φ)
include h

theorem two_strips {a b : Fin n} (ab : a ≠ b) (t : Bool) (L) : φ ((a, t) :: L) a + φ ((a, t) :: L) b = φ ((b, t) :: L) a + φ ((b, t) :: L) b := by
  have e := (h.one ((a, t) :: L)).trans (h.one ((b, t) :: L)).symm
  have s : ∀ f : Fin n → ℝ, ∑ o, f o = (f a + f b) + ∑ o ∈ (Finset.univ.erase a).erase b, f o := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a), ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨ab.symm, Finset.mem_univ b⟩), add_assoc]
  rw [s, s, Finset.sum_congr rfl fun o ho => h.third a b o t L (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ho)) (Finset.ne_of_mem_erase ho)] at e
  linarith

/-- what one thing more adds at `a` is the same as it adds at any other strip -/
theorem same_all_over (three : 3 ≤ n) {a b a' b' : Fin n} (ab : a ≠ b) (ab' : a' ≠ b') (t : Bool) (L) :
    φ ((a, t) :: L) a - φ ((b, t) :: L) a = φ ((a', t) :: L) a' - φ ((b', t) :: L) a' := by
  have flip : ∀ {a b : Fin n}, a ≠ b → φ ((a, t) :: L) a - φ ((b, t) :: L) a = φ ((b, t) :: L) b - φ ((a, t) :: L) b := fun ab => by linarith [h.two_strips ab t L]
  have other : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → φ ((a, t) :: L) a - φ ((b, t) :: L) a = φ ((a, t) :: L) a - φ ((c, t) :: L) a := fun ab ac => by rw [h.third _ _ _ t L ab ac]
  by_cases aa : a = a'
  · subst aa; exact other ab ab'
  · obtain ⟨c, _, _⟩ := one_more three a a'
    rw [other ab aa, flip aa, other (Ne.symm aa) ab']

theorem moved_elsewhere (three : 3 ≤ n) (a b : Fin n) (u t : Bool) (L) {c d : Fin n} (cd : c ≠ d) :
    φ ((c, t) :: (a, u) :: L) c - φ ((d, t) :: (a, u) :: L) c = φ ((c, t) :: (b, u) :: L) c - φ ((d, t) :: (b, u) :: L) c := by
  obtain ⟨p, ap, bp⟩ := one_more three a b
  obtain ⟨r, pr, _⟩ := one_more three p p
  have sw : ∀ (x y : Fin n × Bool) (L), φ (x :: y :: L) = φ (y :: x :: L) := fun x y L => h.perm _ _ (List.Perm.swap _ _ _)
  rw [h.same_all_over three cd pr t ((a, u) :: L), h.same_all_over three cd pr t ((b, u) :: L), sw, sw (r, t), sw _ (b, u), sw _ (b, u),
    h.third a b p u _ ap.symm bp.symm, h.third a b p u _ ap.symm bp.symm]

/-- what one thing more adds goes only by how many of each kind there are -/
theorem by_kinds_in_order (three : 3 ≤ n) (t : Bool) {c d : Fin n} (cd : c ≠ d) : ∀ (L L' : List (Fin n × Bool)), L.map Prod.snd = L'.map Prod.snd → ∀ M,
    φ ((c, t) :: (L ++ M)) c - φ ((d, t) :: (L ++ M)) c = φ ((c, t) :: (L' ++ M)) c - φ ((d, t) :: (L' ++ M)) c
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | (a, u) :: L, (b, u') :: L', e, M => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have mid : ∀ (x y : Fin n × Bool) (L M), φ (x :: (y :: L ++ M)) = φ (x :: (L ++ y :: M)) := fun x y L M => h.perm _ _ (List.Perm.cons _ List.perm_middle.symm)
    rw [mid, mid, by_kinds_in_order three t cd L L' e, ← mid, ← mid]
    exact h.moved_elsewhere three a b u t (L' ++ M) cd

omit h in
theorem in_kinds (L : List (Fin n × Bool)) : L.Perm (L.filter (fun x => x.2) ++ L.filter fun x => !x.2) := (List.filter_append_perm _ L).symm
omit h in
theorem kinds (L : List (Fin n × Bool)) : (L.filter (fun x => x.2) ++ L.filter fun x => !x.2).map Prod.snd = List.replicate ((L.map Prod.snd).count true) true ++ List.replicate ((L.map Prod.snd).count false) false := by
  rw [List.map_append]; congr 1
  · rw [List.eq_replicate_iff]; refine ⟨?_, fun b hb => ?_⟩
    · rw [List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]; congr 1; exact List.filter_congr fun x _ => by simp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; simpa using (List.mem_filter.1 hx).2
  · rw [List.eq_replicate_iff]; refine ⟨?_, fun b hb => ?_⟩
    · rw [List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]; congr 1; exact List.filter_congr fun x _ => by show (!x.2) = (x.2 == false); cases x.2 <;> rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; simpa using (List.mem_filter.1 hx).2

theorem by_kinds (three : 3 ≤ n) (t : Bool) {c d : Fin n} (cd : c ≠ d) {L L' : List (Fin n × Bool)} (e : ∀ u, (L.map Prod.snd).count u = (L'.map Prod.snd).count u) :
    φ ((c, t) :: L) c - φ ((d, t) :: L) c = φ ((c, t) :: L') c - φ ((d, t) :: L') c := by
  have k := h.by_kinds_in_order three t cd (L.filter (fun x => x.2) ++ L.filter fun x => !x.2) (L'.filter (fun x => x.2) ++ L'.filter fun x => !x.2)
    (by rw [kinds, kinds, e, e]) []
  simp only [List.append_nil] at k
  rwa [h.perm _ _ ((in_kinds L).symm.cons _), h.perm _ _ ((in_kinds L).symm.cons (d, t)), h.perm _ _ ((in_kinds L').symm.cons _), h.perm _ _ ((in_kinds L').symm.cons (d, t))] at k


/-- if one thing more adds nothing, of either kind, then all is one however the things lie -/
theorem flat {T : Bool → ℕ} (hz : ∀ (t : Bool) (L : List (Fin n × Bool)), (∀ u, (t :: L.map Prod.snd).count u = T u) → ∀ a b, a ≠ b → φ ((a, t) :: L) a = φ ((b, t) :: L) a) :
    ∀ (L L' : List (Fin n × Bool)), L.map Prod.snd = L'.map Prod.snd → ∀ M, (∀ u, ((L ++ M).map Prod.snd).count u = T u) → φ (L ++ M) = φ (L' ++ M)
  | [], [], _, _, _ => rfl
  | [], _ :: _, e, _, _ => by simp at e
  | _ :: _, [], e, _, _ => by simp at e
  | (a, u) :: L, (b, u') :: L', e, M, hT => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have mid : ∀ (y : Fin n × Bool) (L M), φ (y :: L ++ M) = φ (L ++ y :: M) := fun y L M => h.perm _ _ List.perm_middle.symm
    rw [mid, flat hz L L' e ((a, u) :: M) fun w => by rw [← hT w]; exact ((List.perm_middle (a := (a, u)) (l₁ := L) (l₂ := M)).map Prod.snd).count_eq w]
    rw [← mid]
    have hT' : ∀ w, (u :: (L' ++ M).map Prod.snd).count w = T w := fun w => by rw [← hT w]; simp [e]
    funext c
    show φ ((a, u) :: (L' ++ M)) c = φ ((b, u) :: (L' ++ M)) c
    by_cases ab : a = b
    · rw [ab]
    · by_cases ca : c = a
      · subst ca; exact hz u _ hT' c b ab
      · by_cases cb : c = b
        · subst cb; exact (hz u _ hT' c a (Ne.symm ab)).symm
        · exact h.third a b c u _ ca cb

theorem flat_by_kinds {T : Bool → ℕ} (hz : ∀ (t : Bool) (L : List (Fin n × Bool)), (∀ u, (t :: L.map Prod.snd).count u = T u) → ∀ a b, a ≠ b → φ ((a, t) :: L) a = φ ((b, t) :: L) a)
    {L L' : List (Fin n × Bool)} (e : ∀ u, (L.map Prod.snd).count u = T u) (e' : ∀ u, (L'.map Prod.snd).count u = T u) : φ L = φ L' := by
  have k := h.flat hz (L.filter (fun x => x.2) ++ L.filter fun x => !x.2) (L'.filter (fun x => x.2) ++ L'.filter fun x => !x.2) (by rw [kinds, kinds, e, e, e', e']) []
    fun u => by rw [List.append_nil, ← e u]; exact ((in_kinds L).symm.map _).count_eq u
  simp only [List.append_nil] at k
  rwa [h.perm _ _ (in_kinds L).symm, h.perm _ _ (in_kinds L').symm] at k

end Lies
end Arranged

/-! ## 2. Pairs that cancel, put at strips -/

/-- two that cancel, of the one kind or the other -/
def pr (t : Bool) : List (Bool × Bool) := if t then [(true, true), (false, false)] else [(false, true), (true, false)]
/-- the kind of the pair that a moment belongs to -/
def kind (m : Bool × Bool) : Bool := m.1 == m.2
theorem comesTo_pr (t : Bool) : comesTo (pr t) = 0 := by cases t <;> simp [pr, comesTo, val] <;> ring
/-- `y`, and at its strip each pair of the list -/
def put (y : Runs n) (L : List (Fin n × Bool)) : Runs n := fun s => y s ++ L.flatMap fun p => if p.1 = s then pr p.2 else []
theorem count_put (y : Runs n) (L : List (Fin n × Bool)) (s : Fin n) (m : Bool × Bool) : (put y L s).count m = (y s).count m + L.count (s, kind m) := by
  unfold put; rw [List.count_append]; congr 1
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨a, t⟩ := p
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons, add_comm]; congr 1
    by_cases e : a = s
    · subst e; obtain ⟨x, y⟩ := m; cases t <;> cases x <;> cases y <;> simp [pr, kind]
    · simp [e]
theorem comesTo_put (y : Runs n) (L : List (Fin n × Bool)) (s : Fin n) : comesTo (put y L s) = comesTo (y s) := by
  unfold put; rw [comesTo_two]
  have : comesTo (L.flatMap fun p => if p.1 = s then pr p.2 else []) = 0 := by
    induction L with
    | nil => simp [comesTo]
    | cons p L ih =>
      rw [List.flatMap_cons, comesTo_two, ih, add_zero]
      by_cases e : p.1 = s
      · rw [if_pos e]; exact comesTo_pr _
      · rw [if_neg e]; simp [comesTo]
  rw [this, add_zero]
theorem left_put {y : Runs n} (h : NotAll y) (L) : NotAll (put y L) := by obtain ⟨s, hs⟩ := h; exact ⟨s, by rwa [comesTo_put]⟩

/-- how many moments of a kind -/
def many (l : List (Bool × Bool)) (t : Bool) : ℕ := l.countP fun m => kind m == t
theorem many_is (l : List (Bool × Bool)) (m : Bool × Bool) : many l (kind m) = l.count m + l.count (away m) := by
  induction l with
  | nil => simp [many]
  | cons a l ih =>
    simp only [many, List.countP_cons, List.count_cons] at ih ⊢; rw [ih]
    obtain ⟨x, y⟩ := m; obtain ⟨u, v⟩ := a
    cases x <;> cases y <;> cases u <;> cases v <;> simp [kind, away, turn] <;> omega
theorem count_steps (k : ℕ) (l : List (Bool × Bool)) (m : Bool × Bool) : (l.map turn^[k]).count (turn^[k] m) = l.count m :=
  List.count_map_of_injective l _ (Function.Injective.iterate (fun a b e => by revert a b; decide) k) m

/-! ## 3. The rules -/

/-- what is asked of the shares, and only where not everything cancels: whole moments may change places; it's found somewhere; what is done among the other strips isn't noticed at this one -/
structure Found (s : Runs n → Fin n → ℝ) : Prop where
  order : ∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → s x = s y
  one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1
  elsewhere : ∀ F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → s (allOf F x) c = s x c

/-- **a balanced beam splitter** between `d` and `e`: each strip keeps what it has, and what the other has goes over, a step on -/
def splitter (d e : Fin n) : List (Doing n) := [⟨1, fun _ => 0⟩, ⟨Equiv.swap d e, fun _ => 1⟩]
/-- **passed there and back, it is as if it hadn't been passed** -/
def ThereAndBack (s : Runs n → Fin n → ℝ) (d e : Fin n) : Prop := ∀ x : Runs n, NotAll x → s (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x)) = s x

/-- the counts of a run that went through a list -/
theorem count_allOf (F : List (Doing n)) (x : Runs n) (s : Fin n) (m : Bool × Bool) : (allOf F x s).count m = (F.map fun P => ((x (P.src s)).map turn^[P.steps s]).count m).sum := by
  simp [allOf, List.count_flatMap, Function.comp_def]
theorem t0 (l : List (Bool × Bool)) (m) : (l.map turn^[0]).count m = l.count m := by simp
theorem t1 (l : List (Bool × Bool)) (m) : (l.map turn^[1]).count m = l.count (away (turn m)) := by
  rw [← count_steps 1 l (away (turn m))]; congr 1; revert m; decide
theorem t2 (l : List (Bool × Bool)) (m) : (l.map turn^[2]).count m = l.count (away m) := by
  rw [← count_steps 2 l (away m)]; congr 1; revert m; decide
theorem t3 (l : List (Bool × Bool)) (m) : (l.map turn^[3]).count m = l.count (turn m) := by
  rw [← count_steps 3 l (turn m)]; congr 1; revert m; decide

theorem count_back (d e : Fin n) (x : Runs n) (s : Fin n) (m : Bool × Bool) :
    (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x) s).count m = 2 * (x s).count m + many (x (Equiv.swap d e s)) (!kind m) := by
  have k : many (x (Equiv.swap d e s)) (!kind m) = (x (Equiv.swap d e s)).count (turn m) + (x (Equiv.swap d e s)).count (away (turn m)) := by
    rw [← many_is]; congr 1; revert m; decide
  rw [count_allOf]
  simp only [splitter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, mul_zero, mul_one, one_back, Equiv.symm_swap, t0, t3, count_allOf, Equiv.Perm.coe_one, id, t1, Equiv.swap_apply_self]
  have e : ∀ m : Bool × Bool, away (turn (turn m)) = m := by decide
  rw [k, e]; ring

namespace Found
variable {s : Runs n → Fin n → ℝ} (h : Found s)
include h

theorem by_counts' {x y : Runs n} (x0 : NotAll x) (e : ∀ i m, (x i).count m = (y i).count m) : s x = s y := h.order x y x0 fun i => List.perm_iff_count.2 (e i)

/-- what leaves every strip alone isn't noticed at all -/
theorem all_alone {F : List (Doing n)} (lost : NothingLost F) (alone : ∀ c, LeftAlone F c) {x : Runs n} (x0 : NotAll x) : s (allOf F x) = s x := funext fun c => h.elsewhere F c lost (alone c) x x0

/-- pairs put at strips lie as things do -/
theorem lies {y : Runs n} (y0 : NotAll y) : Lies fun L => s (put y L) := by
  refine ⟨fun L M p => h.by_counts' (left_put y0 L) fun i m => by rw [count_put, count_put, p.count_eq], fun a b c t L ca cb => ?_, fun L => h.one _ (left_put y0 L)⟩
  -- strips `a` and `b` twice as they are, once changed over, and once changed over and crossed
  let F : List (Doing n) := [⟨1, fun _ => 0⟩, ⟨1, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 2⟩]
  have lost : NothingLost F := nothing_lost (N := 4) (by norm_num) fun z => by
    funext i; simp [F, sums, Doing.back, one_back, I_six]; ring
  have alone : LeftAlone F c := by intro P hP; simp [F] at hP; rcases hP with rfl | rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne ca cb]
  show s (put y ((a, t) :: L)) c = s (put y ((b, t) :: L)) c
  rw [← h.elsewhere F c lost alone _ (left_put y0 _), ← h.elsewhere F c lost alone (put y ((b, t) :: L)) (left_put y0 _)]
  refine congrFun (h.by_counts' (still_there lost (left_put y0 _)) fun i m => ?_) c
  have ka : kind (away m) = kind m := by revert m; decide
  simp only [count_allOf, F, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t0, t2, count_put, List.count_cons, ka, Equiv.Perm.coe_one, id]
  by_cases ia : i = a
  · subst ia; rw [Equiv.swap_apply_left]
    by_cases ib : i = b
    · subst ib; rfl
    · by_cases tm : t = kind m
      · simp [ib, Ne.symm ib, tm]; ring
      · simp [ib, Ne.symm ib, tm]
  · by_cases ib : i = b
    · subst ib; rw [Equiv.swap_apply_right]; by_cases tm : t = kind m
      · simp [ia, Ne.symm ia, tm]; ring
      · simp [ia, Ne.symm ia, tm]
    · rw [Equiv.swap_apply_of_ne_of_ne ia ib]; simp [Ne.symm ia, Ne.symm ib]

end Found

/-! ## 4. Once there and back: where pairs lie, and of which kind they are, isn't noticed -/

/-- each strip twice as it is -/
def twice (y : Runs n) : Runs n := fun i => y i ++ y i
theorem left_twice {y : Runs n} (h : NotAll y) : NotAll (twice y) := by
  obtain ⟨i, hi⟩ := h; refine ⟨i, ?_⟩; rw [twice, comesTo_two, ← two_mul]; exact mul_ne_zero two_ne_zero hi
/-- the moments of a run, each as its strip and its kind -/
def listed (y : Runs n) : List (Fin n × Bool) := (List.finRange n).flatMap fun a => (y a).map fun m => (a, kind m)
theorem count_listed (y : Runs n) (i : Fin n) (t : Bool) : (listed y).count (i, t) = many (y i) t := by
  unfold listed; rw [List.count_flatMap]
  have : ∀ a, (List.count (i, t) ∘ fun a => (y a).map fun m => (a, kind m)) a = if a = i then many (y i) t else 0 := fun a => by
    show List.count (i, t) ((y a).map fun m => (a, kind m)) = _
    rw [List.count, List.countP_map]
    split_ifs with e
    · subst e; unfold many; refine List.countP_congr fun m _ => ?_; simp
    · rw [List.countP_eq_zero]; intro m _; simp [e]
  rw [funext this, ← Fin.sum_univ_def]; simp
/-- how many moments there are in all -/
def size (y : Runs n) : ℕ := (listed y).length
theorem size_pos {y : Runs n} (h : NotAll y) : 0 < size y := by
  obtain ⟨i, hi⟩ := h
  have : y i ≠ [] := fun e => hi (by rw [e]; simp [comesTo])
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ this
  exact List.length_pos_of_mem (a := (i, kind m)) (by unfold listed; exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨m, hm, rfl⟩⟩)
theorem size_put (y : Runs n) (b : Fin n) (t : Bool) : size (put y [(b, t)]) = size y + 2 := by
  have e : (listed (put y [(b, t)])).Perm ((b, t) :: (b, t) :: listed y) := List.perm_iff_count.2 fun p => by
    obtain ⟨i, u⟩ := p
    obtain ⟨m, rfl⟩ : ∃ m, kind m = u := by cases u; exacts [⟨(true, false), rfl⟩, ⟨(true, true), rfl⟩]
    have ka : kind (away m) = kind m := by revert m; decide
    rw [count_listed, many_is, count_put, count_put, ka]; simp only [List.count_cons, List.count_nil, count_listed, many_is]; ring
  unfold size; rw [e.length_eq]; rfl

/-- each pair twice, and beside it twice one of the other kind, at the same strip -/
def here (L : List (Fin n × Bool)) : List (Fin n × Bool) := L.flatMap fun p => [p, p, (p.1, !p.2), (p.1, !p.2)]
/-- the same, but the other kind at the other strip -/
def over (g : Equiv.Perm (Fin n)) (L : List (Fin n × Bool)) : List (Fin n × Bool) := L.flatMap fun p => [p, p, (g p.1, !p.2), (g p.1, !p.2)]
theorem count_here (L : List (Fin n × Bool)) (i : Fin n) (t : Bool) : (here L).count (i, t) = 2 * L.count (i, t) + 2 * L.count (i, !t) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, u⟩ := p
    simp only [here, List.flatMap_cons, List.count_append, List.count_cons, List.count_nil] at ih ⊢; rw [ih]
    by_cases e : a = i <;> cases u <;> cases t <;> simp [e] <;> ring
theorem count_over (g : Equiv.Perm (Fin n)) (gg : ∀ a, g (g a) = a) (L : List (Fin n × Bool)) (i : Fin n) (t : Bool) : (over g L).count (i, t) = 2 * L.count (i, t) + 2 * L.count (g i, !t) := by
  have sw : ∀ a, g a = i ↔ a = g i := fun a => ⟨fun e => by rw [← e, gg], fun e => by rw [e, gg]⟩
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, u⟩ := p
    simp only [over, List.flatMap_cons, List.count_append, List.count_cons, List.count_nil] at ih ⊢; rw [ih]
    by_cases e : a = i <;> by_cases e' : a = g i <;> cases u <;> cases t <;> simp [e, e', sw] <;> ring
theorem kinds_here (L : List (Fin n × Bool)) (t : Bool) : ((here L).map Prod.snd).count t = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, u⟩ := p
    simp only [here, List.flatMap_cons, List.map_append, List.count_append] at ih ⊢; rw [ih]
    cases u <;> cases t <;> simp <;> ring
theorem kinds_over (g : Equiv.Perm (Fin n)) (L : List (Fin n × Bool)) : (over g L).map Prod.snd = (here L).map Prod.snd := by simp [here, over, List.map_flatMap]

/-- what a run leaves at each strip as pairs, when it's done over with a step on: the moments of one kind make pairs of the other -/
def beside' (y : Runs n) : List (Fin n × Bool) := (listed y).map fun p => (p.1, !p.2)
def besideOver (g : Equiv.Perm (Fin n)) (y : Runs n) : List (Fin n × Bool) := (listed y).map fun p => (g p.1, !p.2)
theorem count_beside' (y : Runs n) (i : Fin n) (t : Bool) : (beside' y).count (i, t) = many (y i) (!t) := by
  rw [← count_listed, beside', ← List.count_map_of_injective (listed y) (fun p : Fin n × Bool => (p.1, !p.2)) (fun p q e => by simp only [Prod.mk.injEq, Bool.not_inj_iff] at e; exact Prod.ext e.1 e.2)]; simp
theorem count_besideOver (g : Equiv.Perm (Fin n)) (gg : ∀ a, g (g a) = a) (y : Runs n) (i : Fin n) (t : Bool) : (besideOver g y).count (i, t) = many (y (g i)) (!t) := by
  rw [← count_listed, besideOver, ← List.count_map_of_injective (listed y) (fun p : Fin n × Bool => (g p.1, !p.2)) (fun p q e => by simp only [Prod.mk.injEq, Bool.not_inj_iff] at e; exact Prod.ext (g.injective e.1) e.2)]; simp [gg]
theorem kinds_besideOver (g : Equiv.Perm (Fin n)) (y : Runs n) : (besideOver g y).map Prod.snd = (beside' y).map Prod.snd := by simp [besideOver, beside']
theorem many_put (y : Runs n) (L : List (Fin n × Bool)) (i : Fin n) (t : Bool) : many (put y L i) t = many (y i) t + 2 * L.count (i, t) := by
  obtain ⟨m, rfl⟩ : ∃ m, kind m = t := by cases t; exacts [⟨(true, false), rfl⟩, ⟨(true, true), rfl⟩]
  have ka : kind (away m) = kind m := by revert m; decide
  rw [many_is, many_is, count_put, count_put, ka]; ring

/-- every strip twice as it is, and `j` times as it is and crossed -/
def crossed (n j : ℕ) : List (Doing n) := (List.replicate j [⟨1, fun _ => 0⟩, ⟨1, fun _ => 2⟩]).flatten
def padding (n j : ℕ) : List (Doing n) := ⟨1, fun _ => 0⟩ :: ⟨1, fun _ => 0⟩ :: crossed n j
theorem crossed_succ (j : ℕ) : crossed n (j + 1) = ⟨1, fun _ => 0⟩ :: ⟨1, fun _ => 2⟩ :: crossed n j := by simp [crossed, List.replicate_succ]
theorem padding_stays {j : ℕ} : ∀ P ∈ padding n j, P.src = 1 := by
  have : ∀ j, ∀ P ∈ crossed n j, P.src = 1 := fun j => by
    induction j with
    | zero => simp [crossed]
    | succ j ih => rw [crossed_succ]; intro P hP; simp only [List.mem_cons] at hP; rcases hP with rfl | rfl | hP; exacts [rfl, rfl, ih P hP]
  intro P hP; simp only [padding, List.mem_cons] at hP; rcases hP with rfl | rfl | hP; exacts [rfl, rfl, this j P hP]
theorem padding_does (j : ℕ) (z : Fin n → ℂ) : sums (padding n j) z = fun i => 2 * z i := by
  have : ∀ i, ((crossed n j).map fun P => I ^ P.steps i * z (P.src i)).sum = 0 := fun i => by
    induction j with
    | zero => simp [crossed]
    | succ j ih => rw [crossed_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; simp
  funext i; simp only [padding, sums, List.map_cons, List.sum_cons, this]; simp; ring
theorem padding_back (j : ℕ) (z : Fin n → ℂ) : sums ((padding n j).map Doing.back) z = fun i => 2 * z i := by
  have : ∀ i, (((crossed n j).map Doing.back).map fun P => I ^ P.steps i * z (P.src i)).sum = 0 := fun i => by
    induction j with
    | zero => simp [crossed]
    | succ j ih => rw [crossed_succ, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]; simp [Doing.back, one_back, I_six]
  funext i; simp only [padding, sums, List.map_cons, List.sum_cons, this]; simp [Doing.back, one_back]; ring
theorem padding_counts (j : ℕ) (x : Runs n) (i : Fin n) (m : Bool × Bool) : ((crossed n j).map fun P => ((x (P.src i)).map turn^[P.steps i]).count m).sum = (List.replicate j (listed x)).flatten.count (i, kind m) := by
  induction j with
  | zero => simp [crossed]
  | succ j ih =>
    rw [crossed_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, List.replicate_succ, List.flatten_cons, List.count_append, count_listed, many_is]
    simp only [t0, t2, Equiv.Perm.coe_one, id]; ring

namespace Found
variable {s : Runs n → Fin n → ℝ} (h : Found s)
include h

/-- a run with pairs, passed twice and once a step on and once a step back, all at its own strips -/
theorem passed_here {y : Runs n} (y0 : NotAll y) (L : List (Fin n × Bool)) : s (put y L) = s (put (twice y) (beside' y ++ here L)) := by
  let F : List (Doing n) := [⟨1, fun _ => 0⟩, ⟨1, fun _ => 0⟩, ⟨1, fun _ => 1⟩, ⟨1, fun _ => 3⟩]
  have lost : NothingLost F := nothing_lost (N := 4) (by norm_num) fun z => by
    funext i
    have i9 : I ^ 9 = I := by rw [show 9 = 4 + 4 + 1 by rfl, pow_add, pow_add, I_pow_four]; ring
    simp [F, sums, Doing.back, one_back, I_pow_three, i9]; ring
  rw [← h.all_alone lost (fun c P hP => by simp [F] at hP; rcases hP with rfl | rfl | rfl <;> rfl) (left_put y0 L)]
  refine h.by_counts' (still_there lost (left_put y0 L)) fun i m => ?_
  have k : many (put y L i) (!kind m) = (put y L i).count (turn m) + (put y L i).count (away (turn m)) := by
    rw [← many_is]; congr 1; revert m; decide
  rw [many_put] at k
  rw [count_put, List.count_append, count_beside', count_here, twice, List.count_append]
  simp only [count_allOf, F, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t0, t1, t3, Equiv.Perm.coe_one, id]
  rw [count_put] at k ⊢; rw [count_put] at k
  rw [count_put, count_put]; omega

/-- the same run, there and back through the splitter -/
theorem passed_over {d e : Fin n} (tb : ThereAndBack s d e) {y : Runs n} (y0 : NotAll y) (L : List (Fin n × Bool)) :
    s (put y L) = s (put (twice y) (besideOver (Equiv.swap d e) y ++ over (Equiv.swap d e) L)) := by
  have gg : ∀ a, Equiv.swap d e (Equiv.swap d e a) = a := Equiv.swap_apply_self d e
  rw [← tb _ (left_put y0 L)]
  refine (h.by_counts' (left_put (left_twice y0) _) fun i m => ?_).symm
  rw [count_back, count_put, List.count_append, count_besideOver _ gg, count_over _ gg, twice, List.count_append, count_put, many_put]; ring

theorem adds_nothing (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {y : Runs n} (y0 : NotAll y) (L : List (Fin n × Bool)) (t : Bool) (X : List (Fin n × Bool))
    (hX : ∀ u, (X.map Prod.snd).count u = ((!t) :: (!t) :: t :: (beside' y ++ here L).map Prod.snd).count u) : s (put (twice y) ((d, t) :: X)) d = s (put (twice y) ((e, t) :: X)) d := by
  have li := h.lies (left_twice y0)
  obtain ⟨φ, hφ⟩ : ∃ φ : List (Fin n × Bool) → Fin n → ℝ, φ = fun L => s (put (twice y) L) := ⟨_, rfl⟩
  rw [← hφ] at li
  obtain ⟨R, hR⟩ : ∃ R, R = beside' y ++ here L := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = besideOver (Equiv.swap d e) y ++ over (Equiv.swap d e) L := ⟨_, rfl⟩
  have kR : R'.map Prod.snd = R.map Prod.snd := by rw [hR, hR', List.map_append, List.map_append, kinds_besideOver, kinds_over]
  have front : ∀ (A B : List (Fin n × Bool)) (a b c d : Fin n × Bool), (A ++ (a :: b :: c :: d :: B)).Perm (a :: b :: c :: d :: (A ++ B)) := fun A B a b c d => by
    simpa using (List.perm_append_comm (l₁ := A) (l₂ := [a, b, c, d])).append_right B
  have both : ∀ a, φ ((a, !t) :: (a, !t) :: (a, t) :: (a, t) :: R) = φ ((a, !t) :: (a, !t) :: (Equiv.swap d e a, t) :: (Equiv.swap d e a, t) :: R') := fun a => by
    have e1 := h.passed_here y0 ((a, !t) :: L)
    have e2 := h.passed_over tb y0 ((a, !t) :: L)
    simp only [here, over, List.flatMap_cons, Bool.not_not, List.cons_append, List.nil_append] at e1 e2
    have p1 := li.perm _ _ (front (beside' y) (here L) (a, !t) (a, !t) (a, t) (a, t))
    have p2 := li.perm _ _ (front (besideOver (Equiv.swap d e) y) (over (Equiv.swap d e) L) (a, !t) (a, !t) (Equiv.swap d e a, t) (Equiv.swap d e a, t))
    rw [← hR] at p1; rw [← hR'] at p2; rw [← p1, ← p2, hφ]; exact e1.symm.trans e2
  have b1 := congrFun (both d) d; have b2 := congrFun (both e) d
  rw [Equiv.swap_apply_left] at b1; rw [Equiv.swap_apply_right] at b2
  rw [show s (put (twice y) ((e, t) :: X)) d = φ ((e, t) :: X) d by rw [hφ], show s (put (twice y) ((d, t) :: X)) d = φ ((d, t) :: X) d by rw [hφ]]
  have sw : ∀ (x z : Fin n × Bool) (A), φ (x :: z :: A) = φ (z :: x :: A) := fun x z A => li.perm _ _ (List.Perm.swap _ _ _)
  have four : ∀ (x z : Fin n × Bool) (A), φ (x :: x :: z :: z :: A) = φ (z :: z :: x :: x :: A) := fun x z A => li.perm _ _ (List.perm_iff_count.2 fun w => by simp only [List.count_cons]; ring)
  have step : ∀ (u : Bool) (A B : List (Fin n × Bool)), (∀ w, (A.map Prod.snd).count w = (B.map Prod.snd).count w) → φ ((d, u) :: A) d - φ ((e, u) :: A) d = φ ((d, u) :: B) d - φ ((e, u) :: B) d :=
    fun u A B w => li.by_kinds three u de w
  have hX' : ∀ w, (X.map Prod.snd).count w = ((!t) :: (!t) :: t :: R.map Prod.snd).count w := by rw [hR]; exact hX
  -- the pairs of the one kind go over at one strip, and those of the other at the other
  have P1 := step (!t) ((e, !t) :: (d, t) :: (d, t) :: R) ((d, !t) :: (d, t) :: (d, t) :: R) fun w => by simp
  have P2 := step (!t) ((d, !t) :: (e, t) :: (e, t) :: R') ((d, !t) :: (d, t) :: (d, t) :: R) fun w => by simp [kR]
  have P3 := step (!t) ((e, !t) :: (e, t) :: (e, t) :: R') ((d, !t) :: (d, t) :: (d, t) :: R) fun w => by simp [kR]
  have Q1 := step t ((d, t) :: (e, !t) :: (e, !t) :: R) X fun w => by rw [hX']; simp only [List.map_cons, List.count_cons]; ring
  have Q2 := step t ((e, t) :: (e, !t) :: (e, !t) :: R) X fun w => by rw [hX']; simp only [List.map_cons, List.count_cons]; ring
  have Q3 := step t ((e, t) :: (e, !t) :: (e, !t) :: R') X fun w => by rw [hX']; simp only [List.map_cons, List.count_cons, kR]; ring
  have Q4 := step t ((d, t) :: (e, !t) :: (e, !t) :: R') X fun w => by rw [hX']; simp only [List.map_cons, List.count_cons, kR]; ring
  have s1 := congrFun (sw (d, !t) (e, !t) ((d, t) :: (d, t) :: R)) d
  have s2 := congrFun (sw (d, !t) (e, !t) ((e, t) :: (e, t) :: R')) d
  have s3 := congrFun (sw (d, t) (e, t) ((e, !t) :: (e, !t) :: R)) d
  have s4 := congrFun (sw (d, t) (e, t) ((e, !t) :: (e, !t) :: R')) d
  have f1 := congrFun (four (e, !t) (d, t) R) d
  have f2 := congrFun (four (e, !t) (e, t) R) d
  have f3 := congrFun (four (e, !t) (e, t) R') d
  have f4 := congrFun (four (e, !t) (d, t) R') d
  linarith

/-- **only how many pairs there are could matter,** and not where they lie, or of which kind they are -/
theorem only_how_many (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {y : Runs n} (y0 : NotAll y) {L L' : List (Fin n × Bool)} (l : L.length = L'.length) (l0 : L ≠ []) :
    s (put y L) = s (put y L') := by
  rw [h.passed_here y0, h.passed_here y0]
  have li := h.lies (left_twice y0)
  obtain ⟨p, A, rfl⟩ := List.exists_cons_of_ne_nil l0
  have k : ∀ (M : List (Fin n × Bool)) u, ((beside' y ++ here M).map Prod.snd).count u = ((beside' y).map Prod.snd).count u + 2 * M.length := fun M u => by rw [List.map_append, List.count_append, kinds_here]
  refine li.flat_by_kinds (T := fun u => ((beside' y).map Prod.snd).count u + 2 * (p :: A).length) (fun t X hX a b ab => ?_) (k _) fun u => by rw [k, l]
  have := h.adds_nothing three de tb y0 A t X fun u => by
    have := hX u
    simp only [List.count_cons, k, List.length_cons] at this ⊢
    cases u <;> cases t <;> simp at this ⊢ <;> omega
  have f := li.same_all_over three ab de t X
  linarith

/-- two of each strip, and besides as many pairs as one likes for every moment there is -/
theorem padded {x : Runs n} (x0 : NotAll x) (j : ℕ) : s x = s (put (twice x) (List.replicate j (listed x)).flatten) := by
  have lost : NothingLost (padding n j) := nothing_lost (N := 4) (by norm_num) fun z => by rw [padding_does, padding_back]; funext i; push_cast; ring
  rw [← h.all_alone lost (fun c P hP => by rw [padding_stays P hP]; rfl) x0]
  refine h.by_counts' (still_there lost x0) fun i m => ?_
  rw [count_put, twice, List.count_append, count_allOf, padding]
  simp only [List.map_cons, List.sum_cons, padding_counts, t0, Equiv.Perm.coe_one, id]; ring

/-- **1. Two that cancel leave nothing,** at whatever strip they are -/
theorem a_pair_leaves_nothing (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {x : Runs n} (x0 : NotAll x) (b : Fin n) (t : Bool) : s (put x [(b, t)]) = s x := by
  have x1 := left_put x0 [(b, t)]
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (size_pos x0).ne'
  have len : ∀ (y : Runs n) j, (List.replicate j (listed y)).flatten.length = j * size y := fun y j => by simp [size]
  rw [h.padded x0 (K + 2), h.padded x1 K]
  have e1 : s (put (twice (put x [(b, t)])) (List.replicate K (listed (put x [(b, t)]))).flatten) = s (put (twice x) ((b, t) :: (b, t) :: (List.replicate K (listed (put x [(b, t)]))).flatten)) := by
    refine h.by_counts' (left_put (left_twice x1) _) fun i m => ?_
    rw [count_put, count_put, twice, twice, List.count_append, List.count_append, count_put, List.count_cons, List.count_cons, List.count_cons, List.count_nil]; ring
  rw [e1]
  refine h.only_how_many three de tb (left_twice x0) ?_ (by simp)
  rw [List.length_cons, List.length_cons, len, len, size_put, hK]; simp only [Nat.succ_eq_add_one]; ring

theorem pairs_leave_nothing (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {x : Runs n} (x0 : NotAll x) (L : List (Fin n × Bool)) : s (put x L) = s x := by
  induction L with
  | nil => refine h.by_counts' (left_put x0 _) fun i m => ?_; rw [count_put]; simp
  | cons p L ih =>
    rw [← ih, ← h.a_pair_leaves_nothing three de tb (left_put x0 L) p.1 p.2]
    refine h.by_counts' (left_put x0 _) fun i m => ?_
    rw [count_put, count_put, count_put, List.count_cons, List.count_cons, List.count_nil]; ring

/-- **2. How often it's found goes by the sums.** Nothing need be said of rounds, or of which two sides came together -/
theorem goes_by_the_sums (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {x y : Runs n} (x0 : NotAll x) (e' : ∀ i, comesTo (x i) = comesTo (y i)) : s x = s y := by
  have y0 : NotAll y := by obtain ⟨i, hi⟩ := x0; exact ⟨i, by rwa [← e']⟩
  have li : ∀ f : Fin n → Bool → ℕ, ∃ L : List (Fin n × Bool), ∀ i t, L.count (i, t) = f i t := fun f => by
    refine ⟨(List.finRange n).flatMap fun a => List.replicate (f a true) (a, true) ++ List.replicate (f a false) (a, false), fun i t => ?_⟩
    rw [List.count_flatMap]
    have : ∀ a, (List.count (i, t) ∘ fun a => List.replicate (f a true) (a, true) ++ List.replicate (f a false) (a, false)) a = if a = i then f i t else 0 := fun a => by
      simp only [Function.comp, List.count_append, List.count_replicate]
      by_cases ai : a = i
      · subst ai; cases t <;> simp
      · simp [ai]
    rw [funext this, ← Fin.sum_univ_def]; simp
  obtain ⟨L, hL⟩ := li fun i t => (y i).count (if t then (true, true) else (false, true))
  obtain ⟨M, hM⟩ := li fun i t => (x i).count (if t then (true, true) else (false, true))
  rw [← h.pairs_leave_nothing three de tb x0 L, ← h.pairs_leave_nothing three de tb y0 M]
  refine h.by_counts' (left_put x0 L) fun i m => ?_
  rw [count_put, count_put, hL, hM]
  have q := e' i; rw [by_counts, by_counts (y i)] at q
  obtain ⟨q1, q2⟩ := one_way_only q
  obtain ⟨u, v⟩ := m; cases u <;> cases v <;> simp [kind] <;> omega

/-- a round more at any strip isn't noticed -/
theorem a_round_leaves_nothing (three : 3 ≤ n) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) {x : Runs n} (x0 : NotAll x) (i : Fin n) : s (Function.update x i (x i ++ cycle)) = s x := by
  refine (h.goes_by_the_sums three de tb x0 fun j => ?_).symm
  by_cases ji : j = i
  · subst ji; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
  · rw [Function.update_of_ne ji]
end Found
end Minimal.Stages.Own.Two.Back
#print axioms Minimal.Stages.Own.Two.Back.Found.a_pair_leaves_nothing
#print axioms Minimal.Stages.Own.Two.Back.Found.goes_by_the_sums
#print axioms Minimal.Stages.Own.Two.Back.Found.a_round_leaves_nothing
