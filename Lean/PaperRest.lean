/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Copies
import Fair

/-! Names for statements of the article, 66 to 76. -/
namespace Paper
alias theorem66 := Minimal.Stages.in_one_run
alias theorem67 := Minimal.Stages.no_pick_without_a_trace
alias theorem68 := Minimal.Stages.one_of_three
alias theorem69 := Minimal.Stages.told_by_groups
alias theorem70 := Minimal.Stages.leaves_what_was_found
alias theorem71 := Minimal.Fair.its_share
alias theorem72 := Minimal.there_is_a_fair_one
alias theorem73 := Minimal.the_only_count
alias theorem74 := Minimal.Fair.nearly_all
alias theorem75 := Minimal.any_string_can_come
alias theorem76 := Minimal.Fair.as_often_as_its_share
end Paper
#print axioms Paper.theorem66
#print axioms Paper.theorem67
#print axioms Paper.theorem68
#print axioms Paper.theorem69
#print axioms Paper.theorem70
#print axioms Paper.theorem71
#print axioms Paper.theorem72
#print axioms Paper.theorem73
#print axioms Paper.theorem74
#print axioms Paper.theorem75
#print axioms Paper.theorem76
