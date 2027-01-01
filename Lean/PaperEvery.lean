/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import ForEveryNumber
import TwoWaysOfCounting
import PaperHalves

/-! Names for statements of the article, 371 to 391. Those on runs that leave no trace start from the article's own conditions, (T1) to (T4), and hold for every number of strips. -/
namespace Paper
-- what is done to one of two systems
alias theorem371 := Minimal.Stages.Own.Two.Traces.NoTrace.either_first
alias theorem372 := Minimal.Stages.Own.Two.Traces.NoTrace.not_noticed_at_the_other
alias theorem373 := Minimal.Stages.Own.Two.Traces.NoTrace.as_if_nobody_had_asked
alias theorem374 := Minimal.Stages.Own.Two.Traces.NoTrace.the_two_of_the_test
alias theorem375 := Minimal.Stages.Own.Two.Traces.NoTrace.a_strip_for_each_pair
-- one pair of measurements again and again, from the symmetry of outcomes
alias theorem376 := Minimal.OneSymmetry.one_pair_again_and_again
-- one repetition after another, and the two ways of counting words
alias theorem377 := Minimal.Stages.Own.Two.Traces.every_word
alias theorem378 := Minimal.Stages.Own.Two.Traces.the_next
alias theorem379 := Minimal.Stages.Own.Counting.two_ways_of_counting
-- the overlap from positions
alias theorem380 := Minimal.Stages.Own.Two.Traces.NoTrace.the_overlap
-- questions reduced to positions
alias theorem381 := Minimal.Stages.Own.Two.Traces.NoTrace.an_answer_comes
alias theorem382 := Minimal.Stages.Own.Two.Traces.NoTrace.as_the_rates_say
alias theorem383 := Minimal.Stages.Own.Two.Traces.NoTrace.no_question_has_them
-- the state after an answer
alias theorem384 := Minimal.Stages.Own.Two.Traces.NoTrace.what_is_left_by_a_yes
alias theorem385 := Minimal.Stages.Own.Two.Traces.NoTrace.there_is_such_a_pair
alias theorem386 := Minimal.Stages.Own.Two.Traces.NoTrace.the_first_alone_is_not_enough
alias theorem387 := Minimal.Stages.Own.Two.Traces.NoTrace.no_question_has_the_products
alias theorem388 := Minimal.Stages.Own.Two.Traces.NoTrace.the_same_again
-- rates that are given beforehand, the rule for three strips, and a fair apparatus
alias theorem389 := Minimal.Stages.Own.Two.Traces.NoTrace.the_total_decides
alias theorem390 := Minimal.Stages.Own.Two.Traces.a_rule_for_three
alias theorem391 := Minimal.Stages.Own.Two.Traces.a_fair_apparatus_leaves_none
end Paper
#print axioms Paper.theorem371
#print axioms Paper.theorem372
#print axioms Paper.theorem373
#print axioms Paper.theorem374
#print axioms Paper.theorem375
#print axioms Paper.theorem376
#print axioms Paper.theorem377
#print axioms Paper.theorem378
#print axioms Paper.theorem379
#print axioms Paper.theorem380
#print axioms Paper.theorem381
#print axioms Paper.theorem382
#print axioms Paper.theorem383
#print axioms Paper.theorem384
#print axioms Paper.theorem385
#print axioms Paper.theorem386
#print axioms Paper.theorem387
#print axioms Paper.theorem388
#print axioms Paper.theorem389
#print axioms Paper.theorem390
#print axioms Paper.theorem391
