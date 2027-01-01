/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Minimal
import ACopyBesideIt
import ADirectionInWholeNumbers
import AFieldDoesNotHelp
import AFloorForEveryWay
import AQuarterTurnIsEnough
import ASureAnswer
import AllTogether
import AnswersAtFullStrength
import AsLongAsNothingDisturbs
import AsNearAsACodeCanCome
import BackToTheState
import Checked
import ClosedKinds
import EachIsNeeded
import EqualPieces
import HowManyAltogether
import HowManyKinds
import MarkForever
import NoMoreThanTheMemory
import OneSharedRecord
import QuestionsOnTheParts
import StayAndSwap
import TheAssumptions
import TheMarkCanBeRead
import TheModelCorrects
import ThePair
import TheStripsAreAnExample
import TheStripsMeetIt
import TheTraceRule
import ThingsApart
import ThreeAnswersAreEnough
import TimeReversalIsLocal
import ToGoOnItHasToForget
import TwoSystemsWithSectors
import WhatAChangeCosts
import WhatAGrainIsWorth
import WhatCannotBeUndone
import WhatFollows
import WhatNoComparisonShows
import WhereRecordsAreMade
import WhichRecordsAreHeld
import WhyNotReal
import WithItsNo
import TheFoundation
import OneDrawing
import TheCalculusOnRows
import AFiniteOccupant
import ExactShares
import WhereItIsFound
import AnOccupantForEveryList
import Everything
import ThePageAsWritten
import QuestionsAndStates
import OneOfTwo
import TwoInARow
import TheShareOfAPage
import WhatIsLeftTells
import WhatAStripShows
import TheSameRow
import TheRowsAddUp
import CombinationsOfRows
import APartOfAStrip
import WhateverIsDoneBetween
import AsNearAsYouLike
import WhatStands
import WhatCanBeAsked
import WhatIsWrittenStays
import WhatIsDoneIsAnAlgebra
import TheNineteen
import EqualStrips
import RepeatedTrials

/-!
# The Quantum Chain, version 2.0

This file imports every other file. When it is built, it goes through all theorems of these files. It stops with an error
if one of them depends on an axiom beyond the three that are standard in Lean (`propext`, `Classical.choice`,
`Quot.sound`).

What is put in is stated in `TheFoundation.lean`. The theorems about an occupant are stated together in
`WhatStands.lean`, and those about the nineteen assumptions of Paper 13 in `TheNineteen.lean`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : List Name := [`ACopyBesideIt, `ADirectionInWholeNumbers, `AFieldDoesNotHelp, `AFiniteOccupant, `AFixedLoss, `AFloorForEveryWay, `AKeeperOfTheSums, `ALinkOfItsOwn, `APartOfAStrip, `AQuarterTurnIsEnough, `AStripLeftAlone, `ASureAnswer, `Accuracy, `Adding, `AfterARecord, `AllTheOrders, `AllTogether, `AnOccupantForEveryList, `AnswersAtFullStrength, `AnyOtherQuestion, `Apart, `AsLongAsNothingDisturbs, `AsNearAsACodeCanCome, `AsNearAsYouLike, `Asked, `AtOnce, `BackToTheState, `BornFromOneSymmetry, `BornFromThreeOutcomes, `BothNearly, `Checked, `ClosedKinds, `CombinationsOfRows, `Common, `Comparisons, `Context, `Copies, `Counts, `DrawnFree, `DrawnWhole, `EachIsNeeded, `EarlyOrLate, `EitherWay, `ElsewhereFromTwo, `Ends, `EqualPieces, `EqualStrips, `EvenReturns, `EveryQuestion, `EveryQuestionInTheLimit, `EveryTrial, `Everything, `ExactShares, `Fair, `FairGivesTheRest, `ForEveryNumber, `Forced, `FourOrMore, `FromTheSums, `GridOfAnswers, `HalfExchange, `HowFarOff, `HowManyAltogether, `HowManyKinds, `HowOften, `HowStrongItIs, `HowTwoComeToShare, `InPairs, `InPairsToo, `InTheLongRun, `JointMore, `JustTogether, `LongRun, `Looks, `MainBell, `MainDirections, `MainForm, `MainMore, `MainPaper, `MainReference, `MainTime, `MarkForever, `MarkedPlainly, `Meetings, `MeterTrials, `Minimal, `MinimalAgain, `MinimalChain, `MinimalClauses1, `MinimalClauses2, `MinimalClauses3, `MinimalClauses4, `MinimalClauses5, `MinimalClock, `MinimalClosing, `MinimalFarEnd, `MinimalFine, `MinimalForms, `MinimalFourteen, `MinimalGoes, `MinimalMeter, `MinimalNine, `MinimalPage, `MinimalSpace, `MinimalSquare, `MinimalStages, `MinimalThree, `MinimalTime, `MinimalWatch, `MinimalWayRound, `MirrorOrRound, `MixtureOfAmounts, `Model, `NoLoss, `NoMoreThanTheMemory, `NoTraces, `NoWhen, `NotLost, `NothingKeepsTheOrder, `NothingLeftOut, `NothingLostPlainly, `NumberAndSeries, `OnPairs, `OneBook, `OneCase, `OneDemandIsEnough, `OneDevice, `OneDivision, `OneDrawing, `OneFact, `OneGrid, `OneInsideTheOther, `OneMoreRound, `OneNumber, `OneNumberLeft, `OneOfTwo, `OnePage, `OneRun, `OneSharedRecord, `OneStripPairs, `Outside, `OverlapFromPlaces, `OwnMoments, `PairNotReduced, `PairOfAnswers, `Paper, `Paper50Proved, `Paper50Statement, `PaperAfter, `PaperAsked, `PaperBorn, `PaperEvery, `PaperFree, `PaperHalves, `PaperJoint, `PaperLast, `PaperLoss, `PaperMore, `PaperOther, `PaperOwn, `PaperPairs, `PaperPoints, `PaperRaw, `PaperRecords, `PaperRest, `PaperReturn, `PaperRun, `PaperStatement, `PaperSuccession, `PaperTrace, `PaperTraces, `PaperTwo, `PaperWhere, `PassedThereAndBack, `Price, `ProofExperiments, `ProofOfClaim1, `ProofOfClaim2, `ProofOfClaim3, `ProofOfClaim4, `ProofOfClaim5, `ProofOfClaim8, `ProofOfClaims6and7, `ProofOneStatement, `ProofToStrips, `ProofTwoComparisons, `ProofTwoMoves, `ProofWords, `QuestionsAndStates, `QuestionsOnTheParts, `RatesByTheirTotal, `RatesRescaled, `RawOnTheGrid, `Realize, `RecordRivals, `RecordStays, `RepeatedTrials, `Rings, `Rivals, `Rounding, `SameEnd, `SameShare, `SeriesPlainly, `SeriesThereAndBack, `Settled, `SimpleDirect, `StayAndSwap, `Strips, `Systems, `Takes, `TakingNote, `TheAssumptions, `TheCalculusOnRows, `TheFoundation, `TheMark, `TheMarkCanBeRead, `TheModelCorrects, `TheNineteen, `TheOtherStrips, `ThePageAsWritten, `ThePair, `TheRowsAddUp, `TheSameRow, `TheShareOfAPage, `TheStripsAreAnExample, `TheStripsMeetIt, `TheTraceRule, `TheyCan, `ThingsApart, `ThreeAnswersAreEnough, `ThreeComparisons, `ThreeNotReduced, `ThreePoints, `ThreeStrips, `Tighter, `TimeReversalIsLocal, `ToGoOnItHasToForget, `Together, `Told, `Trace, `Triggers, `TryAfterTry, `TryAfterTryFour, `TwoInARow, `TwoLaws, `TwoSystemsWithSectors, `TwoToOne, `TwoWaysOfCounting, `Twos, `Undo, `UnlessAllCancels, `WayRound, `WhatAChangeCosts, `WhatAGrainIsWorth, `WhatARunMustKeep, `WhatAStripShows, `WhatAYesLeaves, `WhatCanBeAsked, `WhatCannotBeUndone, `WhatFollows, `WhatIsDoneElsewhere, `WhatIsDoneIsAnAlgebra, `WhatIsDoneToOne, `WhatIsLeftTells, `WhatIsNeeded, `WhatIsUndone, `WhatIsWrittenStays, `WhatNoComparisonShows, `WhatStands, `WhateverIsDoneBetween, `WhereAllCancels, `WhereAndWhichWave, `WhereItIsFound, `WhereItself, `WhereRecordsAreMade, `WhichRecordsAreHeld, `WhoAsks, `WhyNotReal, `WhyPairs, `WhyTwo, `WithItsNo, `WithoutPairs]
  let names := env.constants.fold (init := (#[] : Array Name)) fun a n c =>
    match env.getModuleIdxFor? n with
    | some i => if mods.contains (env.header.moduleNames[i.toNat]!) && (match c with | .thmInfo _ => true | _ => false) && !n.isInternal then a.push n else a
    | none => a
  let mut bad : Array Name := #[]
  for n in names do
    let ax ← liftCoreM (collectAxioms n)
    if ax.any fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x) then bad := bad.push n
  if bad.isEmpty then logInfo m!"{names.size} theorems in {mods.length} files, none outside the three standard axioms" else throwError m!"{names.size} theorems, outside the three standard axioms: {bad}"
