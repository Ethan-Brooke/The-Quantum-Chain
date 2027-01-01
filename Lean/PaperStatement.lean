/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Proved
import ProofTwoComparisons
import WhereAndWhichWave

/-! Names for statements of the article, 392 to 407. Except for 400, they are stated in the definitions of `Paper50Statement.lean`. -/
namespace Paper50.Bridge
open Matrix Complex

/-- **Separate references.** The strips `i` and `j` of two systems pass through any lists of states, each relative to the reference of its own system and counted from `(0, 0)`, the second reference `g` steps ahead of the first, and every pair of moments is counted once. The amplitude of the pair is the product of the two, times `-I ^ g / (1 + I)` -/
theorem with_two_references {m n : ℕ} (X : Fin m → List State) (Y : Fin n → List State) (g : ℕ) (i : Fin m) (j : Fin n) :
    joint g X Y (i, j) = -I ^ g / (1 + I) * (((X i).map z).sum * ((Y j).map z).sum) := (claim5.2.2 m n X Y).1 g i j
end Paper50.Bridge

namespace Paper
-- the four conditions
alias theorem392 := Paper50.Bridge.Four.to_strips
alias theorem393 := Paper50.Bridge.Four.strips_satisfy
alias theorem394 := Paper50.Bridge.Four.none_can_be_spared
alias theorem395 := Paper50.Bridge.Relation.one_statement
alias theorem396 := Paper50.Bridge.Relation.two_comparisons
alias theorem397 := Paper50.Bridge.Two.two_moves
-- two systems with separate references
alias theorem398 := Paper50.Bridge.with_two_references
-- the eight claims of the formal statement
alias theorem399 := main_results
-- what is left with an answer: the list is taken twice, the second time with all strips outside the group two steps on
alias theorem400 := Minimal.group_num
-- position and motion
alias theorem401 := Paper50.Bridge.Waves.hop_wave
alias theorem402 := Paper50.Bridge.Waves.can_be_asked
alias theorem403 := Paper50.Bridge.Waves.one_or_the_other
alias theorem404 := Paper50.Bridge.Waves.numbers
alias theorem405 := Paper50.Bridge.Waves.shares
alias theorem406 := Paper50.Bridge.Waves.place_and_drift
alias theorem407 := Paper50.Bridge.Waves.no_drift_after
end Paper
#print axioms Paper.theorem392
#print axioms Paper.theorem393
#print axioms Paper.theorem394
#print axioms Paper.theorem395
#print axioms Paper.theorem396
#print axioms Paper.theorem397
#print axioms Paper.theorem398
#print axioms Paper.theorem399
#print axioms Paper.theorem400
#print axioms Paper.theorem401
#print axioms Paper.theorem402
#print axioms Paper.theorem403
#print axioms Paper.theorem404
#print axioms Paper.theorem405
#print axioms Paper.theorem406
#print axioms Paper.theorem407
