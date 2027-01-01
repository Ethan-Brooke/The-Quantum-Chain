/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import HowStrongItIs
import SameEnd
import AStripLeftAlone
import MixtureOfAmounts
import AfterARecord
import BornFromThreeOutcomes

/-!
Names for statements of the article, 408 to 427: what happens among the other strips (Theorem S47), what must be known of a run (Theorem S48), a quantity that is not lost (Theorem S49), three outcomes (Theorem S37(e)), and questions and answers in the limit (Theorems S52 and S53).
-/

namespace Paper
open Minimal.Stages.Own.Two.Traces
-- what happens among the other strips
alias theorem408 := OneForThree.one_thing_iff_born
alias theorem409 := OneForThree.one_thing_iff_three
alias theorem410 := OneForThree.each_case_is_needed
alias theorem411 := OneForThree.only_one_visibility
alias theorem412 := OneForThree.no_weaker_input
-- what is not lost
alias theorem413 := Amount.two_things
alias theorem414 := Amount.every_mixture
alias theorem415 := Amount.one_more_round
-- three outcomes
alias theorem416 := Minimal.ThreeOutcomes.just_when_up_to
alias theorem417 := Minimal.ThreeOutcomes.two_are_not_enough
alias theorem418 := Minimal.ThreeOutcomes.nothing_of_more
-- questions, and a question after a record, in the limit
alias theorem419 := Needed.comes_as_the_matrix_says
alias theorem420 := Needed.after_a_record
-- shares of a quantity that is not lost
alias theorem421 := Amount.same_amount_iff_born
alias theorem422 := Mixture.mixture
-- three runs with one ending
alias theorem423 := SameEnd.three_runs
alias theorem424 := SameEnd.no_look_at_the_end
-- what must be known of a run
alias theorem425 := Keep.needs_the_amplitude
alias theorem426 := Keep.one_third
alias theorem427 := Keep.same_for_every_power
end Paper
