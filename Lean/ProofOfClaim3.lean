/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofWords
import Paper

/-! Claim 3, from the published Theorem 21. -/

set_option autoImplicit false
open Matrix Complex
open scoped ComplexOrder
namespace Paper50.Bridge
open Minimal (everyExchange)

theorem claim3 : Claim3_approximation := by
  intro n δ hδ
  obtain ⟨h1, h2, h3⟩ := @Paper.theorem21 n movers δ hδ
  refine ⟨fun ρ p t => ?_, fun k B hB hs => ?_, fun r K hK => ?_⟩
  · obtain ⟨F, live, near⟩ := h1 ρ p t
    exact ⟨F, (live_is F).2 live, fun a b => by rw [density_is]; exact near a b⟩
  · rcases k with _ | k
    · refine ⟨1, fun x => x.elim0, le_refl _, fun F hF => absurd ?_ hF⟩
      have e : (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simpa using hs
      rcases n with _ | n
      · by_contra ne
        obtain ⟨P, -, q⟩ := (live_is F).1 ne
        exact q (funext fun r => r.elim0)
      · exact absurd (congrFun (congrFun e 0) 0) (by simp)
    · obtain ⟨N, E, hN, one, near⟩ := h2 k B hB hs
      refine ⟨N, fun x => dnss (E x), hN, fun F hF => ⟨?_, fun x => ?_⟩⟩
      · simp only [share_is, upss_dnss]; exact one F ((live_is F).1 hF)
      · rw [share_is, upss_dnss, density_is]; exact near F ((live_is F).1 hF) x
  · obtain ⟨N, E, hN, one, near⟩ := h3 r K hK
    refine ⟨N, dnss E, hN, fun F hF => ⟨?_, fun a b => ?_⟩⟩
    · rw [share_is, upss_dnss]; exact one F ((live_is F).1 hF)
    · rw [density_is, density_is, on_made, upss_dnss]; exact near F ((live_is F).1 hF) a b

end Paper50.Bridge
