/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofOfClaim1
import ProofOfClaim2
import ProofOfClaim3
import ProofOfClaim4
import ProofOfClaim5
import ProofOfClaims6and7
import ProofOfClaim8

/-- The eight claims of `Paper50Statement.lean`, proved. -/
theorem main_results :
    Paper50.Claim1_amplitudes ∧ Paper50.Claim2_records ∧ Paper50.Claim3_approximation ∧
      Paper50.Claim4_characterization ∧ Paper50.Claim5_two_systems ∧ Paper50.Claim6_born ∧
      Paper50.Claim7_left_open ∧ Paper50.Claim8_other_strips :=
  open Paper50.Bridge in ⟨claim1, claim2, claim3, Four.claim4, claim5, claim6, claim7,
    Paper50.Eighth.claim8⟩

#print axioms main_results
