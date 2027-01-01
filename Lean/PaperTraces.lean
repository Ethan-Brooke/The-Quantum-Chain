/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoTraces
import EveryQuestion
import InTheLongRun
import OneDevice
/-! Names for statements of the article: runs that leave no trace and what follows for each strip, for two systems and for questions; one experiment for all runs; the long run, the pointer whose order is set by such a system, and one device used again and again -/
namespace Paper
-- the weights, and what is a result
alias theorem324 := Minimal.Stages.Own.Two.Traces.NoTrace.the_squares
alias theorem325 := Minimal.Stages.Own.Two.Traces.the_squares_leave_none
alias theorem326 := Minimal.Stages.Own.Two.Traces.NoTrace.the_order
alias theorem327 := Minimal.Stages.Own.Two.Traces.NoTrace.the_pairs
alias theorem328 := Minimal.Stages.Own.Two.Traces.NoTrace.only_the_sums
alias theorem329 := Minimal.Stages.Own.Two.Traces.NoTrace.the_mirror
alias theorem330 := Minimal.Stages.Own.Two.Traces.NoTrace.not_there
-- none of the four can be left out
alias theorem331 := Minimal.Stages.Own.Two.Traces.none_left_out
-- two systems
alias theorem332 := Minimal.Stages.Own.Two.Traces.noted_by_name
alias theorem333 := Minimal.Stages.Own.Two.Traces.the_other_way
-- one number, and one experiment
alias theorem334 := Minimal.Stages.Own.Two.Traces.one_number_and_one_experiment
alias theorem335 := Minimal.Stages.Own.Two.Traces.each_number
alias theorem336 := Minimal.Stages.Own.Two.Traces.if_every_time
alias theorem337 := Minimal.Stages.Own.Two.Nearly.Near.both_nearly
-- on another road one experiment does not hold the rest
alias theorem338 := Minimal.Stages.Own.Two.Drift.on_the_other_road
-- a half-silvered mirror in place of the round
alias theorem339 := Minimal.Stages.Own.Two.Order.Plain.the_squares
-- in the long run
alias theorem340 := Minimal.Stages.Own.Two.Traces.in_the_long_run
alias theorem341 := Minimal.Stages.Own.Two.Traces.if_the_squares
alias theorem342 := Minimal.Stages.Own.Two.Traces.each_case_equally_often
alias theorem343 := Minimal.Stages.Own.Two.Traces.the_pointer
alias theorem344 := Minimal.Stages.Own.Two.Traces.a_clock_keeps_it_too
alias theorem345 := Minimal.Stages.Own.Two.Traces.copies
-- one device again and again
alias theorem346 := Minimal.Stages.Own.OneDevice.each_by_itself
-- every question
alias theorem347 := Minimal.Stages.Own.Two.Traces.NoTrace.every_question
alias theorem348 := Minimal.Stages.Own.Two.Traces.NoTrace.whoever_asks
alias theorem349 := Minimal.Stages.Own.Two.Traces.NoTrace.no_question_does_better
-- two of any sizes
alias theorem350 := Minimal.Stages.Own.Two.Traces.NoTrace.apart_any
end Paper
#print axioms Paper.theorem324
#print axioms Paper.theorem325
#print axioms Paper.theorem326
#print axioms Paper.theorem327
#print axioms Paper.theorem328
#print axioms Paper.theorem329
#print axioms Paper.theorem330
#print axioms Paper.theorem331
#print axioms Paper.theorem332
#print axioms Paper.theorem333
#print axioms Paper.theorem334
#print axioms Paper.theorem335
#print axioms Paper.theorem336
#print axioms Paper.theorem337
#print axioms Paper.theorem338
#print axioms Paper.theorem339
#print axioms Paper.theorem340
#print axioms Paper.theorem341
#print axioms Paper.theorem342
#print axioms Paper.theorem343
#print axioms Paper.theorem344
#print axioms Paper.theorem345
#print axioms Paper.theorem346
#print axioms Paper.theorem347
#print axioms Paper.theorem348
#print axioms Paper.theorem349
#print axioms Paper.theorem350
