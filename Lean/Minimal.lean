/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Lean
import TheMark
import SimpleDirect
import MinimalPage
import MinimalChain
import MainPaper
import MinimalAgain
import MinimalStages
import MinimalFine
import MinimalClauses1
import MinimalClauses2
import MinimalClauses3
import MinimalClauses4
import MinimalClauses5
import MinimalFarEnd
import MinimalClosing
import MinimalForms
import MinimalThree
import MinimalSpace
import MinimalSquare
import GridOfAnswers
import MinimalFourteen
import MinimalNine
import NothingLeftOut
import HowOften
import OneFact
import EveryTrial
import MainForm
import MainBell
import WhyTwo
import OneNumber
import InPairs
import WhyPairs
import EitherWay
import OneBook
import MinimalMeter
import MeterTrials
import AllTheOrders
import MinimalTime
import MinimalWatch
import OnePage
import MainMore
import MinimalClock
import MainTime
import MinimalGoes
import RawOnTheGrid
import OneGrid
import MinimalWayRound
import MainDirections
import MainReference
import Systems
import Rings
import Forced
import Model
import Common
import Rivals
import WayRound
import Told
import Strips
import Ends
import Price
import Counts
import Adding
import Outside
import Together
import Undo
import Context
import JustTogether
import Realize
import Paper
import NoLoss
import Trace
import Twos
import LongRun
import Tighter
import PaperMore
import Copies
import Fair
import PaperRest
import Rounding
import Accuracy
import Takes
import Apart
import PaperLast
import OneRun
import PaperRun
import NoWhen
import Looks
import OneStripPairs
import PaperTrace
import OwnMoments
import Meetings
import HalfExchange
import Settled
import Asked
import PaperOwn
import PaperAsked
import PaperFree
import OneCase
import OnPairs
import WithoutPairs
import InPairsToo
import AtOnce
import Triggers
import PaperPairs
import ThreePoints
import PaperPoints
import OneDivision
import RecordStays
import RecordRivals
import Comparisons
import DrawnFree
import DrawnWhole
import OneNumberLeft
import EarlyOrLate
import PaperRecords
import WhatIsDoneElsewhere
import AKeeperOfTheSums
import TwoLaws
import AnyOtherQuestion
import NothingLostPlainly
import ThreeStrips
import PaperRaw
import RatesRescaled
import WhereAllCancels
import RatesByTheirTotal
import PaperWhere
import WhatAYesLeaves
import OneDemandIsEnough
import OneInsideTheOther
import PaperSuccession
import PaperAfter
import WhatIsDoneToOne
import ThreeNotReduced
import PairOfAnswers
import PairNotReduced
import WhereItself
import PaperTwo
import ElsewhereFromTwo
import UnlessAllCancels
import HowTwoComeToShare
import TheyCan
import ALinkOfItsOwn
import MarkedPlainly
import JointMore
import OverlapFromPlaces
import TryAfterTry
import TryAfterTryFour
import SeriesPlainly
import PaperJoint
import PassedThereAndBack
import WhatIsUndone
import SeriesThereAndBack
import EvenReturns
import FairGivesTheRest
import TakingNote
import WhoAsks
import MirrorOrRound
import PaperReturn
import NothingKeepsTheOrder
import HowFarOff
import BothNearly
import NoTraces
import EveryQuestion
import InTheLongRun
import OneDevice
import PaperTraces
import BornFromOneSymmetry
import NumberAndSeries
import PaperBorn
import AFixedLoss
import PaperLoss
import PaperHalves
import ForEveryNumber
import TwoWaysOfCounting
import PaperEvery
import Paper50Statement
import ProofWords
import ProofOfClaim1
import ProofOfClaim2
import ProofOfClaim3
import ProofToStrips
import ProofOneStatement
import ProofTwoMoves
import ProofTwoComparisons
import ProofOfClaim4
import ProofOfClaim5
import ProofExperiments
import ProofOfClaims6and7
import ProofOfClaim8
import Paper50Proved
import WhereAndWhichWave
import PaperStatement
import FourOrMore
import FromTheSums
import TwoToOne
import WhatIsNeeded
import ThreeComparisons
import OneMoreRound
import SameShare
import TheOtherStrips
import HowStrongItIs
import SameEnd
import WhatARunMustKeep
import AStripLeftAlone
import NotLost
import MixtureOfAmounts
import EveryQuestionInTheLimit
import AfterARecord
import BornFromThreeOutcomes
import PaperOther

/-!
**The minimal record model.** This file imports every other one. When it is built it goes through all theorems of these files and reports any that depends on an axiom beyond the three that are standard in Lean (`propext`, `Classical.choice`, `Quot.sound`).
The statements of the article are `Paper.theorem1` to `Paper.theorem427`. Appendix B of its Technical Supplement gives the correspondence.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : List Name := [`TheMark, `SimpleDirect, `MinimalPage, `MinimalChain, `MainPaper, `MinimalAgain, `MinimalStages, `MinimalFine, `MinimalClauses1, `MinimalClauses2, `MinimalClauses3, `MinimalClauses4, `MinimalClauses5, `MinimalFarEnd, `MinimalClosing, `MinimalForms, `MinimalThree, `MinimalSpace, `MinimalSquare, `GridOfAnswers, `MinimalFourteen, `MinimalNine, `NothingLeftOut, `HowOften, `OneFact, `EveryTrial, `MainForm, `MainBell, `WhyTwo, `OneNumber, `InPairs, `WhyPairs, `EitherWay, `OneBook, `MinimalMeter, `MeterTrials, `AllTheOrders, `MinimalTime, `MinimalWatch, `OnePage, `MainMore, `MinimalClock, `MainTime, `MinimalGoes, `RawOnTheGrid, `OneGrid, `MinimalWayRound, `MainDirections, `MainReference, `Systems, `Rings, `Forced, `Model, `Common, `Rivals, `WayRound, `Told, `Strips, `Ends, `Price, `Counts, `Adding, `Outside, `Together, `Undo, `Context, `JustTogether, `Realize, `Paper, `NoLoss, `Trace, `Twos, `LongRun, `Tighter, `PaperMore, `Copies, `Fair, `PaperRest, `Rounding, `Accuracy, `Takes, `Apart, `PaperLast, `OneRun, `PaperRun, `NoWhen, `Looks, `OneStripPairs, `PaperTrace, `OwnMoments, `Meetings, `HalfExchange, `Settled, `Asked, `PaperOwn, `PaperAsked, `PaperFree, `OneCase, `OnPairs, `WithoutPairs, `InPairsToo, `AtOnce, `Triggers, `PaperPairs, `ThreePoints, `PaperPoints, `OneDivision, `RecordStays, `RecordRivals, `Comparisons, `DrawnFree, `DrawnWhole, `OneNumberLeft, `EarlyOrLate, `PaperRecords, `WhatIsDoneElsewhere, `AKeeperOfTheSums, `TwoLaws, `AnyOtherQuestion, `NothingLostPlainly, `ThreeStrips, `PaperRaw, `RatesRescaled, `WhereAllCancels, `RatesByTheirTotal, `PaperWhere, `WhatAYesLeaves, `OneDemandIsEnough, `OneInsideTheOther, `PaperSuccession, `PaperAfter, `WhatIsDoneToOne, `ThreeNotReduced, `PairOfAnswers, `PairNotReduced, `WhereItself, `PaperTwo, `ElsewhereFromTwo, `UnlessAllCancels, `HowTwoComeToShare, `TheyCan, `ALinkOfItsOwn, `MarkedPlainly, `JointMore, `OverlapFromPlaces, `TryAfterTry, `TryAfterTryFour, `SeriesPlainly, `PaperJoint, `PassedThereAndBack, `WhatIsUndone, `SeriesThereAndBack, `EvenReturns, `FairGivesTheRest, `TakingNote, `WhoAsks, `MirrorOrRound, `PaperReturn, `NothingKeepsTheOrder, `HowFarOff, `BothNearly, `NoTraces, `EveryQuestion, `InTheLongRun, `OneDevice, `PaperTraces, `BornFromOneSymmetry, `NumberAndSeries, `PaperBorn, `AFixedLoss, `PaperLoss, `PaperHalves, `ForEveryNumber, `TwoWaysOfCounting, `PaperEvery, `Paper50Statement, `ProofWords, `ProofOfClaim1, `ProofOfClaim2, `ProofOfClaim3, `ProofToStrips, `ProofOneStatement, `ProofTwoMoves, `ProofTwoComparisons, `ProofOfClaim4, `ProofOfClaim5, `ProofExperiments, `ProofOfClaims6and7, `ProofOfClaim8, `Paper50Proved, `WhereAndWhichWave, `PaperStatement, `FourOrMore, `FromTheSums, `TwoToOne, `WhatIsNeeded, `ThreeComparisons, `OneMoreRound, `SameShare, `TheOtherStrips, `HowStrongItIs, `SameEnd, `WhatARunMustKeep, `AStripLeftAlone, `NotLost, `MixtureOfAmounts, `EveryQuestionInTheLimit, `AfterARecord, `BornFromThreeOutcomes, `PaperOther]
  let names := env.constants.fold (init := (#[] : Array Name)) fun a n c =>
    match env.getModuleIdxFor? n with
    | some i => if mods.contains (env.header.moduleNames[i.toNat]!) && (match c with | .thmInfo _ => true | _ => false) && !n.isInternal then a.push n else a
    | none => a
  let mut bad : Array Name := #[]
  for n in names do
    let ax ← liftCoreM (collectAxioms n)
    if ax.any fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x) then bad := bad.push n
  if bad.isEmpty then logInfo m!"{names.size} theorems, none outside the three standard axioms" else throwError m!"{names.size} theorems, outside the three standard axioms: {bad}"
