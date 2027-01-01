/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import ThreeComparisons

/-!
**One more cycle in place of the sums.** The first condition of `ThreeComparisons.lean`, that how often a system is found is fixed by the sums of its moments, is replaced by a weaker one: one more complete cycle at a strip that has a moment makes no difference (`Round`). That amplitudes add is then not assumed anywhere. The three conditions are still equivalent to Born's rule for the strip at which a system is found (`three`), and none can be omitted (`independent`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.OneMoreRound
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_at among_not among_left)
open Minimal.Stages.Own.Plain (twice_it_comes_back)
open Needed
variable {W : Often.World} {n : ℕ} {V : Ultrafilter ℕ}

/-- **One more cycle makes no difference.** A complete cycle is appended at a strip that already has a moment, in a system with at least four strips. Nothing is required of opposite moments, of the order of the moments, or of single repetitions. -/
def Round (W : Often.World) : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ (x : Runs n) (i : Fin n) (hx : NotAll x)
    (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] →
    ∀ c, AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)

theorem double_live {x : Runs n} (hx : NotAll x) :
    NotAll (fun i => x i ++ x i) := by
  obtain ⟨i,h⟩ := hx
  refine ⟨i,?_⟩
  rw [comesTo_two, ← two_mul]
  exact mul_ne_zero (by norm_num) h

/-- What is done without loss among the other strips makes no difference, with loss judged by the amplitude. `AmongTheOthers` is applied to the list of processes written twice, and compared with the identity taken twice. -/
theorem elsewhereWide (A : AmongTheOthers W) (le : (V : Filter ℕ) ≤ atTop)
    (hn : 4 ≤ n) (F : List (Doing n)) (c : Fin n) (l : NothingLost F)
    (hc : LeftAlone F c) (x : Runs n) (hx : NotAll x) :
    Often.table W V (allOf F x) c = Often.table W V x c := by
  have twice : ∀ (G : List (Doing n)), NothingLost G → LeftAlone G c →
      ∀ (y : Runs n), NotAll y →
      Often.table W V (fun i => allOf G y i ++ allOf G y i) c = Often.table W V y c := by
    intro G g h y hy
    have E : allOf (G ++ G) y = fun i => allOf G y i ++ allOf G y i := by
      funext i; simp [allOf]
    have H : NotAll (allOf (G ++ G) y) := E.symm ▸ double_live (still_there g hy)
    rw [← E,Often.table_is W V H,Often.table_is W V hy]
    exact Often.along_same le (A hn _ c (twice_it_comes_back g)
      (fun P hp => h P (by simpa using hp)) y hy H)
  have I := twice [⟨1, fun _ => 0⟩]
    (nothing_lost (N := 1) one_pos fun z => by funext j; simp [sums,Doing.back,one_back])
    (by intro P hp; simp at hp; rw [hp]; rfl) (allOf F x) (still_there l hx)
  have idE : allOf [⟨1, fun _ => 0⟩] (allOf F x) = allOf F x := by
    funext j; simp [allOf]
  rw [idE] at I
  exact I.symm.trans (twice F l hc x hx)

def front (n : ℕ) : Fin n ↪ Fin (4*n) := Fin.castLEEmb (by omega)

theorem atFront (i : Fin n) : front n i = two (0 : Fin 4) i := by
  apply Fin.ext
  simp [front,two,finProdFinEquiv]

/-- The same process acts on each of four rows of strips. Only the first row has moments. -/
theorem rows (F : List (Doing n)) (x : Runs n) :
    allOf (F.map (toSecond 4)) (among (front n) x) = among (front n) (allOf F x) := by
  funext i
  obtain ⟨j,t,rfl⟩ : ∃ j t, i = two j t := ⟨firstOf i,secondOf i,(two_of i).symm⟩
  rw [second_does]
  by_cases h : j = 0
  · subst j
    have hrow : row (among (front n) x) 0 = x := by
      funext j
      rw [row,← atFront,among_at]
    rw [hrow,← atFront,among_at]
  · have out : ∀ t : Fin n, ¬ ∃ a, front n a = two j t := by
      rintro t ⟨a,e⟩
      rw [atFront] at e
      exact h (by simpa using congrArg (firstOf (a := 4) (b := n)) e.symm)
    have hrow : row (among (front n) x) j = fun _ => [] := by
      funext r
      exact among_not _ _ (out r)
    rw [hrow,among_not _ _ (out t)]
    simp [allOf]

theorem keep (R : Needed.Room W) (le : (V : Filter ℕ) ≤ atTop) {m : ℕ} (h : n ≤ m)
    (x : Runs n) (hx : NotAll x) (c : Fin n) :
    Often.table W V (among (Fin.castLEEmb h) x) (Fin.castLEEmb h c) = Often.table W V x c := by
  rw [Often.table_is W V (among_left _ hx),Often.table_is W V hx]
  exact Often.along_same le (Needed.keeps_up R n (m-n) m h (by omega) x hx c)

/-- The hypotheses under which the order of the moments makes no difference. Neither invariance under renaming nor under cycles is assumed. -/
theorem plain (A : AmongTheOthers W) (R : Needed.Room W) (le : (V : Filter ℕ) ≤ atTop) :
    Order.Plain (fun n => Often.table W V (n := n)) := by
  constructor
  · intro n x hx
    rw [Often.table_is W V hx]; exact Often.along_one le _
  · intro n F c l hc x hx
    have hn : 0 < n := Fin.pos c
    have fixed : LeftAlone (F.map (toSecond 4)) (front n c) := by
      intro P hp
      obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hp
      rw [atFront]
      simp [toSecond,hc Q hQ]
    have h := elsewhereWide (V := V) A le (by omega : 4 ≤ 4*n) _ _ (second_loses_nothing l)
      fixed (among (front n) x) (among_left _ hx)
    rw [rows,front,keep (V := V) R le _ _ (still_there l hx),keep (V := V) R le _ _ hx] at h
    exact h
  · intro n m _
    exact ⟨n+m,Fin.castLEEmb (Nat.le_add_right n m),le_rfl,keep (V := V) R le _⟩

/-- **Every strip is found as often as its share of the squares.** Systems with fewer than four strips are embedded into larger ones. -/
theorem weights (D : Round W) (A : AmongTheOthers W) (R : Needed.Room W)
    (x : Runs n) (hx : NotAll x) (c : Fin n) :
    Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  have p := plain (V := V) A R le
  have big : ∀ {m : ℕ}, 4 ≤ m → ∀ (z : Runs m), NotAll z → ∀ j, Often.table W V z j = shares z j := by
    intro m hm z hz j
    refine the_squares_from_one (s := Often.table W V (n := m))
      (fun _ _ h perm => p.the_order_is_nothing h perm) ?_ ?_ (p.one m) (p.elsewhere m) hm hz j
    · intro y i hy hi
      have h : NotAll (Function.update y i (y i ++ cycle)) := by
        obtain ⟨k,hk⟩ := hy
        refine ⟨k,?_⟩
        by_cases e : k = i
        · subst e; rwa [Function.update_self,comesTo_two,comesTo_cycle,add_zero]
        · rwa [Function.update_of_ne e]
      rw [Often.table_is W V h,Often.table_is W V hy]
      exact funext fun j => Often.along_same le (D hm y i hy h hi j)
    · intro y i hy hi
      rw [Often.table_is W V hy]
      exact Often.along_eq ((Needed.vacant R y hy i hi).mono_left le)
  have h := big (by omega : 4 ≤ n+4) _ (among_left (Fin.castLEEmb (Nat.le_add_right n 4)) hx)
    (Fin.castLEEmb (Nat.le_add_right n 4) c)
  rw [keep (V := V) R le _ x hx,Needed.shares_among,Often.table_is W V hx] at h
  rw [← h]
  exact Often.along_is V _ c

/-- in the presence of the other two, one more cycle is as good as the first condition of `FromTheSums.lean` -/
theorem profile_iff (A : AmongTheOthers W) (R : Needed.Room W) : FixedByTheSums W ↔ Round W :=
  ⟨fun f _ _ => (order_and_rounds f _).2,
   fun d => (the_four_from_the_weights (weights d A R)).1⟩

/-- **The three conditions are equivalent to Born's rule for the strip at which a system is found.** -/
theorem three (W : Often.World) :
    (Round W ∧ AmongTheOthers W ∧ Needed.Room W) ↔
    ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n),
      Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  rw [← Needed.born_iff_three]
  exact ⟨fun ⟨d,a,r⟩ => ⟨(profile_iff a r).2 d,a,r⟩,
    fun ⟨p,a,r⟩ => ⟨(profile_iff a r).1 p,a,r⟩⟩

/-- **None of the three conditions can be omitted.** -/
theorem independent :
    (∃ U : Often.World, ¬ Round U ∧ AmongTheOthers U ∧ Needed.Room U) ∧
    (∃ U : Often.World, Round U ∧ ¬ AmongTheOthers U ∧ Needed.Room U) ∧
    (∃ U : Often.World, Round U ∧ AmongTheOthers U ∧ ¬ Needed.Room U) := by
  obtain ⟨⟨u,f,a,r⟩,⟨v,g,b,t⟩,⟨w,h,c,l⟩⟩ := Needed.none_can_be_left_out
  exact ⟨⟨u, fun d => f ((profile_iff a r).2 d), a, r⟩,
    ⟨v, fun {n} _ => (order_and_rounds g _).2, b, t⟩,
    ⟨w, fun {n} _ => (order_and_rounds h _).2, c, l⟩⟩

end Minimal.Stages.Own.Two.Traces.OneMoreRound
