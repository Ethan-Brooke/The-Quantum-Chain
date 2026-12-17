/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_total_hop_profiles_are_the_grid_under_the_oriented_record_and_return_laws
title: The exact grid end on total hop profiles and its transfer to represented places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: The exact grid end on total hop profiles and its transfer to represented places. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_grid_end_from_local_availability_and_reached_continuation_profiles

set_option autoImplicit false

namespace Seeker.Grid220

open APFOriented APFOriented.Test APFOne.GridWithAnEdge
open APFSib.GridWithoutRulingA

/-- A place here IS the profile of all the stipulated future hop words
and terminal readings. The no-period test is at this same profile level. -/
theorem totalProfiles {P ι : Type*} {d : ℕ}
    (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (ret : ∀ w, (∀ (u : List (Fin d × Bool)) k,
      ρ k (reach (u ++ w)) = ρ k (reach u)) → cnt w = 0) :
    let profile := fun (w : List (Fin d × Bool)) (q : List (Fin d × Bool) × ι) =>
      ρ q.2 (reach (q.1 ++ w))
    let step := fun (h : Fin d × Bool) (f : List (Fin d × Bool) × ι → Bool)
      (q : List (Fin d × Bool) × ι) => f (q.1 ++ [h],q.2)
    ∃ e : {p // ∃ w, profile w = p} ≃ (Fin d → ℤ), e ⟨profile [], [], rfl⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p // ∃ w, profile w = p}),
        q.1 = step (i,true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p // ∃ w, profile w = p}),
        q.1 = step (i,false) p.1 → e q = e p - Pi.single i 1 := by
  intro profile step
  refine the_places_the_runs_reach_are_the_grid_without_ruling_A step (profile []) profile cnt
    rfl ?_ h0 hs (fun k p => p k) (fun _ _ h => funext h) ?_ ?_
  · intro h w
    funext q
    dsimp [profile, step]
    rw [List.append_assoc, List.singleton_append]
  · intro k w v e
    have eq : cnt w = cnt v := by
      funext i
      rw [a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w i,
        a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs v i, e]
    have future := (localIff reach cnt h0 hs (fun _ => True) (fun _ _ _ => trivial)
      ρ (fun i a b _ _ => hOM i a b)).mp (fun _ _ _ _ _ _ => Iff.rfl)
        w v trivial trivial eq
    exact future.2 k.1 trivial trivial k.2
  · intro w e
    apply ret w
    intro u k
    have h := congrFun e (u,k)
    simpa only [profile, List.append_nil] using h

/-- The same carrier and conclusion as row 877. The identification premise
tests all continuations on the specified space, including later readings. -/
theorem totalPlaces {P ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (identify : ∀ p q, (∀ (u : List (Fin d × Bool)) k,
      ρ k (u.foldr hop p) = ρ k (u.foldr hop q)) → p = q)
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 := by
  have run (u w : List (Fin d × Bool)) :
      reach (u ++ w) = u.foldr hop (reach w) := by
    induction u with
    | nil => rfl
    | cons h v ih => rw [List.cons_append, hrs, ih, List.foldr_cons]
  refine the_places_the_runs_reach_are_the_grid_without_ruling_A hop o reach cnt hr0 hrs h0 hs
    (fun (q : List (Fin d × Bool) × ι) p => ρ q.2 (q.1.foldr hop p))
    (fun p q e => identify p q (fun u k => e (u,k))) ?_ hnp
  intro k w v e
  have eq : cnt w = cnt v := by
    funext i
    rw [a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w i,
      a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs v i, e]
  have future := (localIff reach cnt h0 hs (fun _ => True) (fun _ _ _ => trivial)
    ρ (fun i a b _ _ => hOM i a b)).mp (fun _ _ _ _ _ _ => Iff.rfl)
      w v trivial trivial eq
  have z := future.2 k.1 trivial trivial k.2
  rw [run, run] at z
  exact z

end Seeker.Grid220
