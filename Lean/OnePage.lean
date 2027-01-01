/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalWatch
import MinimalMeter
import MinimalAgain
import MinimalStages

/-!
**One page, and one launch, with all of it.**

The page has a mover for every way of moving its rings about. Some rings are the ways, some are a meter and some are a watch. A launch does a run on the ways while the watch ticks, lets the answers try at the meter, looks at the watch, does another run on the ways, and tests them.
One book then has which answer came, how many ticks went by, and, by how full it is, the score that quantum theory's form is made of. The meter is in `MinimalMeter.lean`, the watch in `MinimalWatch.lean`.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Simple (Bits turn Step step steps score)

/-- **the page with a mover for every way of moving its rings about** -/
@[reducible] noncomputable def aMoverForEverything : Stages.Movers where
  many g := Fintype.card (Equiv.Perm (Fin g))
  mv g := (Fintype.equivFin (Equiv.Perm (Fin g))).symm
  all g := by rw [Equiv.range_eq_univ]; exact Subgroup.closure_univ

section
variable {n m k M : ℕ} {σ : Fin m → Equiv.Perm (Fin k)} {θ : Fin M → Equiv.Perm (Fin (n + 1))} {way : Fin k → Fin n} {J : Fin m → Fin M}

/-- the turns of the test against `e`, and then every output of the ways recorded -/
def theTest (way : Fin k → Fin n) (J : Fin m → Fin M) (e : Bits k) : List (Line n M) := (testRun m e).map (lineOf way J) ++ (wayOutputs way).map .record

/-- the bill of the test, on a page that has a book already -/
theorem the_test_bill (f : Fits σ θ way J) (P : Page n) (cl : ∀ a, Clear P (way a)) (e : Bits k) :
    ((run θ (theTest way J e) P).book.card : ℤ) = P.book.card + k + score e (atWays way P) ∧ P.book ⊆ (run θ (theTest way J e) P).book ∧ ∀ o ∈ (run θ (theTest way J e) P).book, o ∉ P.book → ∃ a, o.1 = way a := by
  rw [theTest, run_append]
  obtain ⟨t1, -, t3⟩ := a_run_of_the_ways f (testRun m e) P cl
  set Q' := run θ ((testRun m e).map (lineOf way J)) P with hQ'
  have rd : ∀ a, Q'.reads (way a) = turn^[toFull (e a)] (atWays way P a) := fun a => (congrFun t1 a).trans (congrFun (the_test_turns e _) a)
  rw [(record_all θ (wayOutputs way) Q').2, t3]
  have dis : Disjoint P.book ((wayOutputs way).toFinset.filter fun o => Q'.shows o = true) := by
    rw [Finset.disjoint_left]; intro o ho x
    obtain ⟨a, -, x⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (Finset.mem_filter.mp x).1)
    have : o.1 = way a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at x
      rcases x with rfl | rfl <;> rfl
    exact cl a o ho this
  refine ⟨?_, Finset.subset_union_left, fun o ho no => ?_⟩
  swap
  · obtain ⟨a, -, x⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ((Finset.mem_union.1 ho).resolve_left no)).1)
    refine ⟨a, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at x
    rcases x with rfl | rfl <;> rfl
  rw [Finset.card_union_of_disjoint dis]
  have both : ∀ p : Bool × Bool, (if side true p = true then 1 else 0) + (if side false p = true then 1 else 0) = p.1.toNat + p.2.toNat := by decide
  have cnt : ((wayOutputs way).toFinset.filter fun o => Q'.shows o = true).card = ∑ a, ((turn^[toFull (e a)] (atWays way P a)).1.toNat + (turn^[toFull (e a)] (atWays way P a)).2.toNat) := by
    have im : (wayOutputs way).toFinset = (Finset.univ : Finset (Fin k × Bool)).map ⟨fun x => (way x.1, x.2), fun x y e => by
        have := Prod.mk.inj e; exact Prod.ext (f.apart this.1) this.2⟩ := by
      ext o
      constructor
      · intro x
        obtain ⟨a, -, x⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp x)
        rcases List.mem_pair.mp x with x | x
        exacts [Finset.mem_map.mpr ⟨(a, false), Finset.mem_univ _, x.symm⟩, Finset.mem_map.mpr ⟨(a, true), Finset.mem_univ _, x.symm⟩]
      · intro x
        obtain ⟨⟨a, c⟩, -, x⟩ := Finset.mem_map.mp x
        refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩)
        rw [← x]; cases c
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
    rw [im, Finset.filter_map, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    show (if side true (Q'.reads (way a)) = true then 1 else 0) + (if side false (Q'.reads (way a)) = true then 1 else 0) = _
    rw [rd]; exact both _
  rw [cnt, Finset.sum_congr rfl fun a _ => marks_are_what_is_alike (e a) (atWays way P a), score]
  push_cast; ring

/-- a step on the ways, or a tick -/
def doIt (way : Fin k → Fin n) (J : Fin m → Fin M) {N : ℕ} [NeZero N] (W : Watch θ N) : Step k m ⊕ Unit → Line n M
  | .inl s => lineOf way J s
  | .inr _ => W.tick

/-- the steps on the ways among them, and how many ticks -/
def onWays (w : List (Step k m ⊕ Unit)) : List (Step k m) := w.filterMap fun | .inl s => some s | .inr _ => none
def ticks (w : List (Step k m ⊕ Unit)) : ℕ := w.countP fun | .inl _ => false | .inr _ => true

/-- **the run goes on while the watch ticks:** neither touches the other, nor any ring besides, and nothing is recorded -/
theorem while_it_ticks (f : Fits σ θ way J) {N : ℕ} [NeZero N] (W : Watch θ N) (d : ∀ a j, way a ≠ W.slot j) (w : List (Step k m ⊕ Unit)) : ∀ (P : Page n) (c : ℕ), P.book = ∅ → W.Says c P →
    atWays way (run θ (w.map (doIt way J W)) P) = steps σ (onWays w) (atWays way P) ∧ W.Says (c + ticks w) (run θ (w.map (doIt way J W)) P) ∧ (run θ (w.map (doIt way J W)) P).book = ∅ ∧
      ∀ r, (∀ a, r ≠ way a) → (∀ j, r ≠ W.slot j) → (run θ (w.map (doIt way J W)) P).reads r = P.reads r := by
  induction w with
  | nil => exact fun P c h s => ⟨rfl, s, h, fun _ _ _ => rfl⟩
  | cons s w ih =>
    intro P c h0 hs
    have cl : ∀ r, Clear P r := fun r o ho => by rw [h0] at ho; simp at ho
    rcases s with s | ⟨⟩
    · obtain ⟨a1, a2, a3⟩ := a_run_of_the_ways f [s] P fun a => cl _
      have e : run θ ([s].map (lineOf way J)) P = cross θ (lineOf way J s) P := rfl
      rw [e] at a1 a2 a3
      have s1 : W.Says c (cross θ (lineOf way J s) P) := fun j => by rw [Page.shows, a2 _ fun a => (d a j).symm]; exact hs j
      obtain ⟨b1, b2, b3, b4⟩ := ih _ c (a3.trans h0) s1
      refine ⟨b1.trans (by rw [a1]; rfl), b2, b3, fun r h1 h2 => (b4 r h1 h2).trans (a2 r h1)⟩
    · have un : W.Unread P := fun o ho => by rw [h0] at ho; simp at ho
      obtain ⟨s1, -⟩ := W.a_tick un hs
      have e : cross θ W.tick P = { P with ring := step θ (.inr W.hand) P.ring } := if_neg (W.free un)
      have rest : ∀ r, (∀ j, r ≠ W.slot j) → (cross θ W.tick P).reads r = P.reads r := fun r hr => by
        rw [e]; show told (P.ring (θ W.hand 0)) (P.ring (θ W.hand r.succ)) = _
        rw [W.hand_zero, W.rest _ fun j q => hr j (Fin.succ_injective _ q)]; rfl
      obtain ⟨b1, b2, b3, b4⟩ := ih (cross θ W.tick P) (c + 1) (by rw [e]; exact h0) s1
      refine ⟨b1.trans ?_, ?_, b3, fun r h1 h2 => (b4 r h1 h2).trans (rest r h2)⟩
      · rw [show atWays way (cross θ W.tick P) = atWays way P from funext fun a => rest _ (d a)]; rfl
      · rw [show c + ticks (Sum.inr () :: w) = c + 1 + ticks w by simp [ticks]; ring]; exact b2

/-- **the launch:** a run on the ways while the watch ticks; the answers try at the meter, `b` first; a look at the watch; a second run on the ways; and the test against `e` -/
def aLaunch {A N : ℕ} [NeZero N] (way : Fin k → Fin n) (J : Fin m → Fin M) (μ : Meter θ (Fin A)) (W : Watch θ N) (w : List (Step k m ⊕ Unit)) (b : Fin A) (others : List (Fin A)) (v : List (Step k m)) (e : Bits k) : List (Line n M) :=
  w.map (doIt way J W) ++ (μ.tries (b :: others) ++ (W.look ++ (v.map (lineOf way J) ++ theTest way J e)))

theorem the_launch {A N : ℕ} [NeZero N] (two : 2 ≤ N) (f : Fits σ θ way J) (μ : Meter θ (Fin A)) (W : Watch θ N) (d : ∀ a j, way a ≠ W.slot j) (dh : ∀ a, way a ≠ μ.home) (ds : ∀ a b, way a ≠ μ.slot b)
    (wh : ∀ j, W.slot j ≠ μ.home) (ws : ∀ j b, W.slot j ≠ μ.slot b) (P : Page n) (h0 : P.book = ∅) (hs : W.Says 0 P) (rd : μ.Ready P)
    (w : List (Step k m ⊕ Unit)) (b : Fin A) (others : List (Fin A)) (v : List (Step k m)) (e : Bits k) :
    let Q := run θ (aLaunch way J μ W w b others v e) P
    (∀ c, (μ.slot c, false) ∈ Q.book ↔ c = b) ∧ W.Told (ticks w) Q ∧ (Q.book.card : ℤ) = 2 + k + score e (steps σ (onWays w ++ v) (atWays way P)) := by
  intro Q
  obtain ⟨a1, a2, a3, a4⟩ := while_it_ticks f W d w P 0 h0 hs
  set P1 := run θ (w.map (doIt way J W)) P with hP1
  have rd1 : μ.Ready P1 := ⟨by rw [Page.shows, a4 _ (fun a => (dh a).symm) fun j => (wh j).symm]; exact rd.mark, fun c => by rw [Page.shows, a4 _ (fun a => (ds a c).symm) fun j => (ws j c).symm]; exact rd.empty c, fun o ho => by rw [a3] at ho; simp at ho⟩
  obtain ⟨b1, b2⟩ := μ.the_first_has_it b others P1 rd1
  have b3 := μ.the_rest_is_left_alone (b :: others) P1 rd1
  set P2 := run θ (μ.tries (b :: others)) P1 with hP2
  have bk2 : P2.book = {(μ.slot b, false)} := by rw [b1, a3]; rfl
  have s2 : W.Says (ticks w) P2 := fun j => by rw [Page.shows, b3 _ (wh j) (ws j)]; have := a2 j; rw [zero_add] at this; exact this
  have un2 : W.Unread P2 := fun o ho j q => by rw [bk2, Finset.mem_singleton] at ho; subst ho; exact ws j b q.symm
  have l1 := W.a_look s2
  obtain ⟨l2, l3⟩ := W.a_look_costs_one un2 s2
  set P3 := run θ W.look P2 with hP3
  have r3 : P3.reads = P2.reads := by rw [l1]; rfl
  have way3 : atWays way P3 = steps σ (onWays w) (atWays way P) := by
    rw [← a1]; funext a; show P3.reads (way a) = P1.reads (way a); rw [r3, b3 _ (dh a) (ds a)]
  have cl3 : ∀ a, Clear P3 (way a) := fun a o ho q => by
    rw [l1] at ho; rcases Finset.mem_insert.1 ho with rfl | ho
    · exact d a _ q.symm
    · rw [bk2, Finset.mem_singleton] at ho; subst ho; exact ds a b q.symm
  obtain ⟨c1, -, c3⟩ := a_run_of_the_ways f v P3 cl3
  set P4 := run θ (v.map (lineOf way J)) P3 with hP4
  obtain ⟨t1, t2, t3⟩ := the_test_bill f P4 (fun a o ho => cl3 a o (c3 ▸ ho)) e
  have q : Q = run θ (theTest way J e) P4 := by show run θ (aLaunch way J μ W w b others v e) P = _; rw [aLaunch, run_append, run_append, run_append, run_append]
  rw [← q] at t1 t2 t3
  rw [c3] at t2 t3
  have bk3 : P3.book = insert (W.slot (Fin.ofNat N (ticks w)), false) {(μ.slot b, false)} := by rw [l1, ← bk2]
  refine ⟨fun c => ⟨fun h => ?_, fun h => ?_⟩, fun j b' => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_cases i : (μ.slot c, false) ∈ P3.book
    · rw [bk3, Finset.mem_insert, Finset.mem_singleton] at i
      rcases i with i | i
      · exact absurd (Prod.mk.inj i).1.symm (ws _ c)
      · exact μ.apart (Prod.mk.inj i).1
    · obtain ⟨a, x⟩ := t3 _ h i; exact absurd x.symm (ds a c)
  · subst h; exact t2 (by rw [bk3]; simp)
  · by_cases i : (W.slot j, b') ∈ P3.book
    · exact (l3 j b').1 i
    · obtain ⟨a, x⟩ := t3 _ h i; exact absurd x.symm (d a j)
  · exact t2 ((l3 j b').2 h)
  · rw [t1, c3, l2, bk2, Finset.card_singleton, c1, way3, show steps σ (onWays w ++ v) (atWays way P) = steps σ v (steps σ (onWays w) (atWays way P)) from List.foldl_append]; push_cast; ring

end

/-- **There is such a page,** for any number of ways, answers and hours of the watch, and any list of movers of the ways. It has a mover for every way of moving its rings about -/
theorem one_page_for_all (k A N : ℕ) [NeZero N] (two : 2 ≤ N) {m : ℕ} (σ : Fin m → Equiv.Perm (Fin k)) : let θ := (aMoverForEverything).mv (k + (A + 1 + N) + 1)
    ∃ (way : Fin k → Fin (k + (A + 1 + N))) (J : Fin m → Fin (aMoverForEverything.many (k + (A + 1 + N) + 1))) (μ : Meter θ (Fin A)) (W : Watch θ N) (start : Bits k → Page (k + (A + 1 + N))), Fits σ θ way J ∧
      (∀ x, atWays way (start x) = x ∧ (start x).book = ∅) ∧ ∀ (x : Bits k) (w : List (Step k m ⊕ Unit)) (b : Fin A) (others : List (Fin A)) (v : List (Step k m)) (e : Bits k),
        let Q := run θ (aLaunch way J μ W w b others v e) (start x)
        (∀ c, (μ.slot c, false) ∈ Q.book ↔ c = b) ∧ W.Told (ticks w) Q ∧ (Q.book.card : ℤ) = 2 + k + score e (steps σ (onWays w ++ v) x) := by
  intro θ
  have has : ∀ τ : Equiv.Perm (Fin (k + (A + 1 + N) + 1)), ∃ j, θ j = τ := fun τ => (Fintype.equivFin (Equiv.Perm (Fin (k + (A + 1 + N) + 1)))).symm.surjective τ
  let way : Fin k → Fin (k + (A + 1 + N)) := Fin.castAdd _
  let home : Fin (k + (A + 1 + N)) := Fin.natAdd k (Fin.castAdd N 0)
  let slot : Fin A → Fin (k + (A + 1 + N)) := fun b => Fin.natAdd k (Fin.castAdd N b.succ)
  let hour : Fin N → Fin (k + (A + 1 + N)) := fun j => Fin.natAdd k (Fin.natAdd (A + 1) j)
  have hourI : Function.Injective hour := fun i j h => by have := congrArg Fin.val h; simp [hour] at this; exact Fin.ext this
  have slotI : Function.Injective slot := fun i j h => by have := congrArg Fin.val h; simp [slot] at this; exact Fin.ext this
  have wayI : Function.Injective way := Fin.castAdd_injective _ _
  have up : ∀ j, ∃ i, θ i = Equiv.Perm.viaFintypeEmbedding (σ j) ⟨fun a => (way a).succ, fun a b e => wayI (Fin.succ_injective _ e)⟩ := fun j => has _
  choose J hJ using up
  have sw : ∀ b, ∃ i, θ i = Equiv.swap home.succ (slot b).succ := fun b => has _
  choose S hS using sw
  obtain ⟨τ, g1, g2⟩ := a_hand_can_be_had hour hourI
  obtain ⟨h, hh⟩ := has τ
  let μ : Meter θ (Fin A) := ⟨home, slot, S, slotI, fun a q => by have := congrArg Fin.val q; simp [slot, home] at this, hS⟩
  let W : Watch θ N := ⟨hour, h, hourI, fun i => by rw [hh]; exact g1 i, fun a q => by rw [hh]; exact g2 a q⟩
  have F : Fits σ θ way J := by
    refine ⟨wayI, fun j a => ?_, fun j r hr => ?_⟩
    · rw [hJ]; exact Equiv.Perm.viaFintypeEmbedding_apply_image (σ j) _ a
    · rw [hJ]; exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range (σ j) _ fun ⟨a, q⟩ => hr a q.symm
  let start : Bits k → Page (k + (A + 1 + N)) := fun x => blank (Fin.addCases x (Fin.addCases (fun b => if b = 0 then (true, true) else (false, false)) fun j => if j = Fin.ofNat N 0 then (true, true) else (false, false)))
  have sw' : ∀ x, atWays way (start x) = x := fun x => funext fun a => by show (start x).reads (way a) = _; rw [blank_reads]; exact Fin.addCases_left _
  refine ⟨way, J, μ, W, start, F, fun x => ⟨sw' x, rfl⟩, fun x w b others v e => ?_⟩
  have := the_launch (e := e) two F μ W (fun a j q => ?_) (fun a q => ?_) (fun a b q => ?_) (fun j q => ?_) (fun j b q => ?_) (start x) rfl (fun j => ?_) ⟨?_, fun c => ?_, fun o ho => ?_⟩ w b others v
  · rw [sw'] at this; exact this
  · have := congrArg Fin.val q; simp [way, W, hour] at this; omega
  · have := congrArg Fin.val q; simp [way, μ, home] at this; omega
  · have := congrArg Fin.val q; simp [way, μ, slot] at this; omega
  · have := congrArg Fin.val q; simp [W, hour, μ, home] at this
  · have := congrArg Fin.val q; simp [W, hour, μ, slot] at this; omega
  · show side false ((start x).reads (hour j)) = _
    rw [blank_reads]; simp only [hour, Fin.addCases_right]; by_cases q : j = Fin.ofNat N 0
    · rw [if_pos q, decide_eq_true q]; rfl
    · rw [if_neg q, decide_eq_false q]; rfl
  · show side false ((start x).reads home) = _
    rw [blank_reads]; simp only [home, Fin.addCases_right, Fin.addCases_left]; rfl
  · show side false ((start x).reads (slot c)) = _
    rw [blank_reads]; simp only [slot, Fin.addCases_right, Fin.addCases_left, Fin.succ_ne_zero, if_false]; rfl
  · simp [start, blank] at ho

end Minimal
#print axioms Minimal.the_launch
#print axioms Minimal.one_page_for_all
