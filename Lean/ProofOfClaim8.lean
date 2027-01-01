/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Paper50Statement
import TheOtherStrips
import HowStrongItIs

/-! Claim 8. The operations of the formal statement are translated into those of the library, case by case, and the theorem of `TheOtherStrips.lean` applies. -/

set_option autoImplicit false
open Matrix Complex Filter Topology
namespace Paper50.Eighth
open Minimal.Stages.Own Minimal.Stages.Own.Two Minimal.Stages.Own.Two.Traces
open Minimal.Stages.Own.Two.Order (among among_left among_at among_not)
open Minimal.Stages.Own.Plain (ComesBack by_the_sums twice_it_comes_back)
open Simple (turn val)
variable {n : ℕ}

/-- the process `u` and the doing `P` are the same thing -/
def Same (u : Process n) (P : Doing n) : Prop :=
  (∀ (M : Moments n) a, u.foldl (fun M s => s.onMoments M) M a = (M (P.src a)).map (turn^[P.steps a])) ∧
  ∀ a b, matrix u a b = if b = P.src a then I ^ P.steps a else 0

theorem same_nil : Same ([] : Process n) ⟨1, fun _ => 0⟩ :=
  ⟨fun M a => by simp, fun a b => by simp [matrix, Matrix.one_apply, eq_comm]⟩

theorem same_append {u v : Process n} {P Q : Doing n} (h : Same u P) (k : Same v Q) :
    Same (u ++ v) ⟨Q.src.trans P.src, fun a => Q.steps a + P.steps (Q.src a)⟩ := by
  refine ⟨fun M a => ?_, fun a b => ?_⟩
  · rw [List.foldl_append, k.1, h.1, List.map_map, ← Function.iterate_add]; rfl
  · have e : matrix (u ++ v) = matrix v * matrix u := by simp [matrix]
    rw [e, Matrix.mul_apply, Finset.sum_eq_single (Q.src a)]
    · rw [k.2, h.2, if_pos rfl]
      by_cases q : b = P.src (Q.src a)
      · rw [if_pos q, if_pos (by simpa using q), pow_add]
      · rw [if_neg q, if_neg (by simpa using q), mul_zero]
    · intro c _ hc; rw [k.2, if_neg hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem same_step (c : Fin n) : Same [Move.step c] ⟨1, fun a => if a = c then 1 else 0⟩ := by
  refine ⟨fun M a => ?_, fun a b => ?_⟩
  · by_cases h : a = c
    · subst h; rw [List.foldl_cons, List.foldl_nil, Move.onMoments, Function.update_self]
      show _ = (M a).map turn^[if a = a then 1 else 0]
      rw [if_pos rfl]; rfl
    · simp [Move.onMoments, h]
  · have e : matrix [Move.step c] = Matrix.diagonal fun b => if b = c then I else 1 := by simp [matrix, Move.matrix]
    rw [e]
    by_cases q : b = a
    · subst q; rw [Matrix.diagonal_apply_eq]; by_cases h : b = c <;> simp [h]
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm q)]; simp [q]

theorem same_swap (c d : Fin n) : Same [Move.swap c d] ⟨Equiv.swap c d, fun _ => 0⟩ :=
  ⟨fun M a => by simp [Move.onMoments], fun a b => by simp [matrix, Move.matrix]⟩

theorem doing_of (u : Process n) : ∃ P, Same u P := by
  induction u with
  | nil => exact ⟨_, same_nil⟩
  | cons s u ih =>
    obtain ⟨Q, k⟩ := ih
    cases s with
    | step c => exact ⟨_, same_append (same_step c) k⟩
    | swap c d => exact ⟨_, same_append (same_swap c d) k⟩

theorem steps_only (k : Fin n → ℕ) : ∃ u, Same u ⟨1, k⟩ := by
  have one : ∀ (c : Fin n) (j : ℕ), ∃ u, Same u ⟨1, fun a => if a = c then j else 0⟩ := fun c j => by
    induction j with
    | zero => exact ⟨[], by simpa using same_nil⟩
    | succ j ih =>
      obtain ⟨u, h⟩ := ih
      refine ⟨u ++ [Move.step c], ?_⟩
      convert same_append h (same_step c) using 2
      · rfl
      funext a; by_cases q : a = c <;> simp [q, add_comm]
  have all : ∀ A : Finset (Fin n), ∃ u, Same u ⟨1, fun a => if a ∈ A then k a else 0⟩ := fun A => by
    induction A using Finset.induction_on with
    | empty => exact ⟨[], by simpa using same_nil⟩
    | insert c A hc ih =>
      obtain ⟨u, h⟩ := ih; obtain ⟨v, g⟩ := one c (k c)
      refine ⟨u ++ v, ?_⟩
      convert same_append h g using 2
      · rfl
      funext a; by_cases q : a = c
      · subst q; simp [hc]
      · simp only [Finset.mem_insert, q, false_or, if_false, zero_add, Equiv.Perm.one_apply]; by_cases m : a ∈ A <;> simp [m]
  obtain ⟨u, h⟩ := all Finset.univ
  exact ⟨u, by simpa using h⟩

theorem process_of (P : Doing n) : ∃ u, Same u P := by
  have perms : ∀ σ : Equiv.Perm (Fin n), ∃ u, Same u ⟨σ, fun _ => 0⟩ := fun σ => by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨_, same_nil⟩
    | swap_mul σ c d _ ih =>
      obtain ⟨u, h⟩ := ih
      exact ⟨_, same_append (same_swap c d) h⟩
  obtain ⟨σ, k⟩ := P
  obtain ⟨u, h⟩ := perms σ; obtain ⟨v, g⟩ := steps_only k
  exact ⟨_, same_append h g⟩

/-- a coherent sum and a list of doings are the same -/
structure Agree (S : CoherentSum n) (F : List (Doing n)) : Prop where
  on : ∀ M, S.onMoments M = allOf F M
  mat : ∀ z, S.matrix *ᵥ z = sums F z
  back : ∀ z, S.matrixᴴ *ᵥ z = sums (F.map Doing.back) z
  left : ∀ c, S.Leaves c ↔ LeftAlone F c

theorem conj_I_pow (k : ℕ) : star (I ^ k) = I ^ (3 * k) := by
  rw [star_pow, pow_mul]; congr 1; simp [I_pow_three]

theorem agree_nil : Agree ([] : CoherentSum n) [] :=
  ⟨fun M => by funext a; simp [CoherentSum.onMoments, allOf], fun z => by funext a; simp [CoherentSum.matrix, sums],
   fun z => by funext a; simp [CoherentSum.matrix, sums], fun c => by simp [CoherentSum.Leaves, LeftAlone]⟩

theorem agree_cons {u : Process n} {P : Doing n} {S : CoherentSum n} {F : List (Doing n)} (h : Same u P) (k : Agree S F) :
    Agree (u :: S) (P :: F) := by
  have m : CoherentSum.matrix (u :: S) = matrix u + CoherentSum.matrix S := by simp [CoherentSum.matrix]
  refine ⟨fun M => ?_, fun z => ?_, fun z => ?_, fun c => ?_⟩
  · funext a
    have := congrFun (k.on M) a
    simp only [CoherentSum.onMoments, allOf, List.flatMap_cons] at this ⊢
    rw [this, h.1]
  · funext a
    rw [m, Matrix.add_mulVec, Pi.add_apply, k.mat]
    simp only [sums, List.map_cons, List.sum_cons]
    congr 1
    simp [Matrix.mulVec, dotProduct, h.2]
  · funext a
    rw [m, Matrix.conjTranspose_add, Matrix.add_mulVec, Pi.add_apply, k.back]
    simp only [sums, List.map_cons, List.sum_cons]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, h.2]
    rw [Finset.sum_eq_single (P.src.symm a)]
    · rw [if_pos (by simp), conj_I_pow]; rfl
    · intro b _ hb
      rw [if_neg (fun e => hb (by rw [e]; simp)), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have one : (∀ a, a ≠ c → matrix u c a = 0) ↔ P.src c = c := by
      constructor
      · intro q; by_contra ne
        have := q _ ne
        rw [h.2, if_pos rfl] at this
        exact pow_ne_zero _ I_ne_zero this
      · intro q a ne; rw [h.2, if_neg (by rwa [q])]
    have := k.left c
    simp only [CoherentSum.Leaves, LeftAlone, List.forall_mem_cons] at this ⊢
    rw [one, this]

theorem list_of (S : CoherentSum n) : ∃ F, Agree S F := by
  induction S with
  | nil => exact ⟨[], agree_nil⟩
  | cons u S ih => obtain ⟨F, k⟩ := ih; obtain ⟨P, h⟩ := doing_of u; exact ⟨_, agree_cons h k⟩
theorem sum_of (F : List (Doing n)) : ∃ S, Agree S F := by
  induction F with
  | nil => exact ⟨[], agree_nil⟩
  | cons P F ih => obtain ⟨S, k⟩ := ih; obtain ⟨u, h⟩ := process_of P; exact ⟨_, agree_cons h k⟩

/-- both say of the same operations that nothing is lost -/
theorem loss {S : CoherentSum n} {F : List (Doing n)} (k : Agree S F) : S.NoLoss ↔ NothingLost F := by
  have both : ∀ z, (S.matrixᴴ * S.matrix) *ᵥ z = sums (F.map Doing.back) (sums F z) := fun z => by
    rw [← Matrix.mulVec_mulVec, k.mat, k.back]
  constructor
  · rintro ⟨N, N0, h⟩
    refine nothing_lost N0 fun z => ?_
    rw [← both, h]; funext s; simp [Matrix.smul_mulVec]
  · rintro ⟨N, N0, h⟩
    refine ⟨N, N0, ?_⟩
    ext a b
    have t := h (fun s => if s = b then [(true, true)] else []) a
    rw [comesTo_allOf, (funext (comesTo_allOf F _) : (fun s => comesTo (allOf F _ s)) = _), ← both] at t
    have e : ∀ s, comesTo (if s = b then [(true, true)] else []) = (1 + I) * (Pi.single b (1 : ℂ) : Fin n → ℂ) s := fun s => by
      by_cases q : s = b
      · subst q; simp [comesTo, val]
      · simp [q, comesTo]
    have e' : (fun s => comesTo (if s = b then [(true, true)] else [])) = (1 + I) • (Pi.single b (1 : ℂ) : Fin n → ℂ) := funext e
    rw [e', e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at t
    have ne : (1 + I : ℂ) ≠ 0 := by intro q; simpa using congrArg Complex.re q
    have t' : (S.matrixᴴ * S.matrix) a b = N * (Pi.single b (1 : ℂ) : Fin n → ℂ) a :=
      mul_left_cancel₀ ne (by rw [t]; ring)
    rw [t']; by_cases q : a = b
    · subst q; simp
    · simp [q]

/-! ## The findings -/

theorem live (M : Moments n) : M.amplitude ≠ 0 ↔ NotAll M := Function.ne_iff

/-- the findings, as the library has them -/
def world (finds : Findings) : Often.World := ⟨fun x hx => finds x ((live x).2 hx)⟩
def back (W : Often.World) : Findings := fun M h => W.found M ((live M).1 h)

theorem as_often (finds : Findings) {n m : ℕ} (M : Moments n) (M' : Moments m) (h h' c c') :
    Tendsto (fun K => fraction (finds M' h') c' K - fraction (finds M h) c K) atTop (𝓝 0) ↔
    Often.AsOften (Often.part ((world finds).found M' ((live M').1 h')) c') (Often.part ((world finds).found M ((live M).1 h)) c) := by
  have e : ∀ {n : ℕ} (x : ℕ → Fin n) c, fraction x c = Often.part x c := fun x c => by
    funext K; simp only [fraction, Often.part, Often.far]; congr!
  simp only [e]; rfl

/-- the first case with loss judged by the amplitudes, from the same with loss judged by the bits -/
theorem wide {W : Often.World} (A : AmongTheOthers W) (four : 4 ≤ n) {F : List (Doing n)} {c : Fin n} (l : NothingLost F)
    (hc : LeftAlone F c) (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)) :
    Often.AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c) := by
  have two : ∀ (G : List (Doing n)) (y : Runs n), allOf (G ++ G) y = fun i => allOf G y i ++ allOf G y i := fun G y => by
    funext i; simp [allOf]
  have one : ∀ y : Runs n, allOf [⟨1, fun _ => 0⟩] y = y := fun y => by funext j; simp [allOf]
  have l1 : NothingLost ([⟨1, fun _ => 0⟩] : List (Doing n)) :=
    nothing_lost (N := 1) one_pos fun z => by funext j; simp [sums, Doing.back, one_back]
  have hz : NotAll (allOf (F ++ F) x) := (two F x).symm ▸ OneMoreRound.double_live hy
  have a := A four (F ++ F) c (twice_it_comes_back l) (fun P hp => hc P (by simpa using hp)) x hx hz
  have q : allOf ([⟨1, fun _ => 0⟩] ++ [⟨1, fun _ => 0⟩]) (allOf F x) = allOf (F ++ F) x := by rw [two, two, one]
  have b := A four ([⟨1, fun _ => 0⟩] ++ [⟨1, fun _ => 0⟩]) c (twice_it_comes_back l1)
    (fun P hp => by simp at hp; rw [hp]; rfl) (allOf F x) hy (q.symm ▸ hz)
  rw [Needed.found_same q _ hz] at b
  have := a.sub b; rw [sub_zero] at this
  exact this.congr fun K => by ring

theorem done_is (finds : Findings) : NoDifference .done finds ↔ AmongTheOthers (world finds) := by
  constructor
  · intro N n four F c lost hc x hx hy
    obtain ⟨S, k⟩ := sum_of F
    have e : S.onMoments x = allOf F x := k.on x
    have hy' : NotAll (S.onMoments x) := by rw [e]; exact hy
    have := (as_often finds x _ _ _ c c).1 (N (.done four S c ((loss k).2 (by_the_sums lost)) ((k.left c).2 hc) x) ((live _).2 hx) ((live _).2 hy'))
    rwa [Needed.found_same e _ hy] at this
  · intro A n m M c M' c' e h h'
    rw [as_often]
    cases e with
    | done four S c free leaves M =>
      obtain ⟨F, k⟩ := list_of S
      have e : S.onMoments M = allOf F M := k.on M
      have hy : NotAll (allOf F M) := by rw [← e]; exact (live _).1 h'
      rw [Needed.found_same e _ hy]
      exact wide A four ((loss k).1 free) ((k.left c).1 leaves) M _ hy

theorem round_is (finds : Findings) : NoDifference .round finds ↔ OneMoreRound.Round (world finds) := by
  constructor
  · intro N n four x i hx hy there c
    have others : ∀ c, c ≠ i → Often.AsOften (Often.part ((world finds).found _ hy) c) (Often.part ((world finds).found x hx) c) :=
      fun c hc => (as_often finds x _ _ _ c c).1 (N (.round four x i c (Ne.symm hc) there) ((live _).2 hx) ((live _).2 hy))
    by_cases h : c = i
    · subst h; exact OneForThree.here_too c others
    · exact others c h
  · intro R n m M c M' c' e h h'
    rw [as_often]
    cases e with
    | round four M a c other there => exact R four M a _ _ there c

theorem insert_is (i : Fin (n + 1)) (x : Runs n) : i.insertNth (α := fun _ => List State) [] x = among i.succAboveEmb x := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a, h⟩
  · rw [h, Fin.insertNth_apply_same]; exact (among_not _ _ fun ⟨a, ha⟩ => Fin.succAbove_ne i a ha).symm
  · rw [h, Fin.insertNth_apply_succAbove]; exact (among_at i.succAboveEmb x a).symm

theorem room_is (finds : Findings) : NoDifference .room finds ↔ Needed.Room (world finds) := by
  constructor
  · intro N n i x hx c
    have hy : NotAll (i.insertNth (α := fun _ => List State) [] x) := by rw [insert_is]; exact among_left _ hx
    have := (as_often finds x _ _ _ c _).1 (N (.room x i c) ((live _).2 hx) ((live _).2 hy))
    rwa [Needed.found_same (insert_is i x) _ (among_left _ hx)] at this
  · intro R n m M c M' c' e h h'
    rw [as_often]
    cases e with
    | room M b c =>
      rw [Needed.found_same (insert_is b M) _ (among_left _ ((live _).1 h))]
      exact R b M _ c

theorem all_is (finds : Findings) : (∀ k, NoDifference k finds) ↔ OneForThree.OneThing (world finds) := by
  rw [OneForThree.one_thing_iff_three, ← done_is, ← round_is, ← room_is]
  exact ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ k => by
    cases k with
    | done => exact b
    | round => exact a
    | room => exact c⟩

theorem born_is (finds : Findings) : BornForStrips finds ↔
    ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part ((world finds).found x hx) c) atTop (𝓝 (shares x c)) := by
  have e : ∀ {n : ℕ} (x : ℕ → Fin n) c, fraction x c = Often.part x c := fun x c => by
    funext K; simp only [fraction, Often.part, Often.far]; congr!
  have s : ∀ {n : ℕ} (M : Moments n) a, ‖M.amplitude a‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2 = shares M a := fun M a => by
    simp only [← Complex.normSq_eq_norm_sq]; rfl
  constructor
  · intro B n x hx c
    have := B x ((live x).2 hx) c
    rwa [e, s] at this
  · intro B n M h a
    rw [e, s]; exact B M ((live M).1 h) a

theorem world_back (W : Often.World) : world (back W) = W := rfl
theorem done_back (W : Often.World) : NoDifference .done (back W) ↔ AmongTheOthers W := by
  have := done_is (back W); rwa [world_back] at this
theorem round_back (W : Often.World) : NoDifference .round (back W) ↔ OneMoreRound.Round W := by
  have := round_is (back W); rwa [world_back] at this
theorem room_back (W : Often.World) : NoDifference .room (back W) ↔ Needed.Room W := by
  have := room_is (back W); rwa [world_back] at this
theorem all_back (W : Often.World) : (∀ k, NoDifference k (back W)) ↔ OneForThree.OneThing W := by
  have := all_is (back W); rwa [world_back] at this

/-- **Claim 8.** -/
theorem claim8 : Claim8_other_strips := by
  refine ⟨fun finds => ?_, ?_, fun k => ?_⟩
  · rw [all_is, born_is]; exact OneForThree.one_thing_iff_born
  · obtain ⟨W, h⟩ := OneForThree.it_can_hold
    exact ⟨back W, (all_back _).2 h⟩
  · obtain ⟨⟨u, d, a, r⟩, ⟨v, e, b, s⟩, ⟨w, f, c, t⟩⟩ := OneMoreRound.independent
    cases k with
    | done => exact ⟨back v, fun h => b ((done_back _).1 h), fun j hj => by
        cases j with
        | done => exact absurd rfl hj
        | round => exact (round_back _).2 e
        | room => exact (room_back _).2 s⟩
    | round => exact ⟨back u, fun h => d ((round_back _).1 h), fun j hj => by
        cases j with
        | done => exact (done_back _).2 a
        | round => exact absurd rfl hj
        | room => exact (room_back _).2 r⟩
    | room => exact ⟨back w, fun h => t ((room_back _).1 h), fun j hj => by
        cases j with
        | done => exact (done_back _).2 c
        | round => exact (round_back _).2 f
        | room => exact absurd rfl hj⟩

end Paper50.Eighth
