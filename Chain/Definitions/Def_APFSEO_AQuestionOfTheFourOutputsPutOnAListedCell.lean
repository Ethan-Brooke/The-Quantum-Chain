/-
name: APFSEO_AQuestionOfTheFourOutputsPutOnAListedCell
title: A question of the four outputs put on a listed cell
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: follows, tracks, raw, branch, see, four, test, screen, sampled, checkThen, prepend. Made by branching on four gates.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge
import Definitions.Def_APFSEO_WhenAHoldOfThePairIsAllowedAfterADraw
import Theorems.Thm_APFSEO_On_the_original_two_modulators_a_turn_of_one_ring_keeps_the_record_of_its_own_place_so_a_word_that_turns_both_pays_for_both_places
import Theorems.Thm_APFSEO_After_one_draw_of_a_relative_mark_the_exchange_of_the_two_rings_is_no_longer_allowed_while_the_common_turn_still_is_on_both_runs

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

abbrev follows (z : Mem) (w : W) := APFMark.Words.InClass G z ⟨G,w⟩

def tracks (z : Mem) (o : PairState) :=
  ∃ r : ofMarks.X 1, DrawnAs z r ∧ ofMarks.outs 1 r = o

def raw (z : Mem) : PairState := fun p =>
  if p.1 = 0 then (if p.2 then value (z.2 8) else value (z.2 4))
  else (if p.2 then value (z.2 17) else value (z.2 13))

/-- A binary case split in the original language. -/
def branch (e : Expr) (f : Bool → Expr) : Expr :=
  .beside (.cross (.beside e (.cross (f false))))
    (.cross (.beside (.cross e) (.cross (f true))))

def see (z : Mem) (e : Expr) := value (drawCell G.dims z e)

def four (a b c d : Bool) : PairState := fun p =>
  if p.1 = 0 then (if p.2 then b else a) else (if p.2 then d else c)

/-- A fixed test on the four output gates of the two modulators. -/
def test (P : PairState → Bool) : Expr :=
  branch (.var 6) fun a => branch (.var 10) fun b =>
  branch (.var 15) fun c => branch (.var 19) fun d =>
  if P (four a b c d) then .cross .blank else .blank

def screen (P : PairState → Bool) : Wire2 :=
  (fun i => if i = 0 then test P else .var i.val, fun i => .var (2+i.val))

def sampled (P : PairState → Bool) (z : Mem) : Mem := runWire G.dims (screen P) z

def checkThen (P : PairState → Bool) (w : W) : W :=
  .cons (.wire G (screen P)) (.cons (.read G 0) w)

def prepend : List Wire2 → W → W
  | [], w => w
  | v :: l, w => .cons (.wire G v) (prepend l w)

end WireCheck
