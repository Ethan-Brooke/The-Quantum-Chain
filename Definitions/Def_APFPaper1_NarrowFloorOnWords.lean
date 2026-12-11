/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_NarrowFloorOnWords
title: The narrow floor on the foundation's words, typed two ways: by the records a word makes, and by the held sides a word turns over; and the statement that a held side is pinned
inputs_revision: 2026-11-17.4
restated: 2026-11-17 20:13 HST, for bundle v52, at the author's word of 20:04 HST, "yes, thats perect", to this
 seat's question "Shall I push those two now and then build v52 with them aboard?"
 (RULING_push_the_two_then_build_v52_2026-11-17). HEADER ONLY. Every line after this comment is the file as
 in bundle v51 (sha256 4406821e4fbf6ae12cfcd57764c378bf0076e2006d2aa4169de5eeb8ef3da469), kept in Old/ as
 Def_APFPaper1_NarrowFloorOnWords_pre-restating_v52_2026-11-17.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED.
 Changed in this header: the revision named on the inputs_revision line, and this entry. Nothing else.
 WHAT HAPPENED: FOUNDATION_INPUTS revision 2026-11-17.4 was installed on 2026-11-17 at 19:11 HST (sha256
 641cb7725112dc24168d4b5342e8ab94feb8f7cb8803ded1fbb8ac1daf6316c8;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-17.4_2026-11-17). Two sentences were added to the end of B06's
 current wording: "A process that keeps no record changes nothing that is recorded. Every record a protocol
 keeps is the record of some tested distinction or family of tested distinctions, and is used for it." It
 changes no other wording and no declared Lean form. There is no installed revision 2026-11-17.3.
 HOW TO READ THE REST OF THIS HEADER: it was written before that install and is left as written. Where it
 says of either of those two sentences, or of what this seat's drafts call a record pinning its side, no
 free gain, the still recorded side (HeldFamilyPinned, NoFreeGain, RecordedSideStill), or of the sentence
 that every record a protocol keeps is some tested distinction's and used for it, that it is proposed, a
 ruling carried as a named hypothesis, NOT RULED, not installed or not an input: that is no longer so. The
 sentence is in the inputs at revision 2026-11-17.4. In the second sentence joint records count, by the
 author's ruling of 18:25 HST; the typing the inputs file names for it, as proposed and NOT RULED, is the
 family reading of pass 113 (EveryRecordIsNeededForATestedFamily), not the typings of passes 110, 111 or
 112. NOTHING ELSE that this header calls a candidate, a reading, a ruling or a hypothesis was installed:
 "every word of a context is a process", "a protocol maintains what its fragments keep" and the bill as a
 sum are the author's rulings and not inputs; SufficientSupportIsUsed, the clause "within capacity", and
 this seat's two conditions (the empty set of records is sufficient for no distinction; a positive lower
 bound on the costs of single distinctions) are this seat's and not ruled. The new text has no declared Lean
 form; definition nodes are the builder seat's. So everything here stands as before, each theorem on its
 named hypotheses or on its supplied world, and the Lean forms this seat typed for the new text are
 candidates: the inputs file marks their fidelity as proposed, not certified. A supplied world that breaks
 either new sentence is not a world of the inputs at revision 2026-11-17.4, whatever this header says of an
 earlier revision.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 10:16 HST: "Yes, narrow it is"
 (RULING_narrow_it_is_and_carrying_is_held_not_booked_2026-11-16: "The per-realignment floor is read
 narrowly. It is charged on a way that makes a record. It is not charged on every way between two
 different alignments."). The author, 2026-11-17 09:35 HST: "Find the papers you need on Google Drive.
 Proceed as indicated", to this seat's question "Shall I type the narrow floor on words next, to see
 which holds it leaves?".
 Consulted before writing (2026-11-17, 09:36 to 09:50 HST):
 - Paper 1 Supplement v9.28: 1896-1899 (P1 to P4; P4 "for every admissible protocol connecting distinct
   admissible alignments"), 1903-1913, 1915-1917 (connectivity not asserted), 1919 ("Holding a
   structural alignment costs nothing once it is instantiated; moving between two admissible alignments
   is what gets charged"), 1921-1929 (the four calibrations; (iv), at 1927: "an admissible operation either
   preserves the recorded sector at zero realignment cost or pays additional admissibility cost to erase
   or rewrite it").
 - Paper 5 Supplement v7.33, fetched whole through the Google Drive connector (file id
   17661-ouv4M3i8dpyhOFF0t5AWQCJoqoo). Lines 1 to 1973 were read in full; lines 1974 to 4212 were
   searched ("record-free", "record-null", "class transition", "hold", "K2", "realignment") and the
   passages found were read. Passages that bear on this file: 629-637 (physical reversal load bearing only for "the reversible
   record-free coherent loops used in Q4"), 1264-1272 ("A closed loop returns to the same completed
   boundary, so it moves no state. The positive cost floor bills it anyway." ... "We do not have that
   argument."), 1418-1431 (a held profile "contains no irreversible selected-branch record"; the record
   functor "retains every distinction booked by the class transition"), 1453, 1513, 1656 (record-free
   component, record-free closure), 1754-1763 (a detectable reversal is "represented and charged, so the
   loop does not remain in the original uncharged coherent identity class"), 1819-1823, 1919-1922
   ("Paper 37's class transition books a positive floor and creates a permanent record"), 3325-3333
   ("sign and phase moves are free for pricing. They are not record-free").
 - Codebank: apf/core.py:333-350 (check_L_epsilon_star: "Read at the transition level it is the
   per-realignment floor eps_min(Gamma)"; the identification is a named reading); apf/class_transition.py
   :27, 193-210 ("non-refund accounting does not exclude an inverse"); apf/gapless_serial_floor.py:141-149
   ("Bennett cycle books 2^K*eps despite returning (per-transition)"); apf/operational_completeness.py
   :404-424 ("a record-free class strips to the vacuum"); apf/anchor_support_algebra.py:74-84 (moves
   "PRICING-FREE and they are NOT RECORD-FREE").
 - Existing Lean: Thm_APFPaper1_the_narrow_floor (pass 77: NarrowFloor on supplied ways, with "what is
   held" supplied; Alignment, carried; WorldConnHeld); Def_APFB06_FreeOnWords (pass 105);
   Def_APFPaper1_KeptByFragments; Def_APFPaper5_K2_HoldWord; the builder seat's
   Def_APFPaper1_ContinuationWords and Def_APF_B06_DeclaredInput (OriginalAlignment).
standing: DEFINITIONS ONLY. The narrow floor is an ADOPTED READING of P4 of the Paper 1 Supplement, which
 is a named hypothesis of that Supplement. It is not one of the eight declared inputs. Neither typing
 below is an input, and neither is ruled as the typing the author means.
fidelity:
 (a) Pass 77 typed the narrow floor on supplied ways, with "what is held" a supplied map. Here the ways
     are the closed words of a context, and the cost of a way is the calibrated resource of the whole
     word. Closed words only: the per-realignment floor of the Supplement is said within one context.
 (b) BY RECORDS: what is held is the records held so far, and a word adds the records its fragments keep.
     A way changes what is held exactly when it makes a record. This is the ruling record's wording.
 (c) BY SIDES: what is held is a family of distinctions, each read on its side, as in the Supplement's
     alignment. Which distinction is held at which raw possibility is SUPPLIED DATA (`heldAt`). The words
     carry no datum of it. A way that turns a held side over ends where that side is not held as it was.
     This is the word form of pass 77's `turning_a_held_side_over_costs_the_floor`; it is not derived
     from that theorem.
 (d) `HeldSidesPinned` asks nothing of a bill. It is a statement about the words of a context alone.
 (e) A word that releases a record is not in the word data: the records a word keeps only accumulate.
     "Making or releasing a record" is typed here as "keeps a record".
not_claimed: that either typing holds of the physical data; that the author means one of them; that
 `heldAt` is determined by the declared inputs. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
restated: 2026-11-17, for bundle v51. Written before the author's rulings of 11:41 HST (a record pins its
 side), 13:09 HST (no free gain) and 16:03 HST (every record a protocol keeps is some tested distinction's
 and used for it). Under the first two, on the recorded side a process that keeps no record changes
 nothing that is recorded (passes 108 and 109). So what this header leaves open about holds on the
 recorded side is settled there under his rulings. It is not settled by the inputs. Under the third, the
 narrow floor typed by records is a theorem of B05 for protocols (pass 111). Nothing else in this header
 is changed. Every byte after this comment is the byte of the file as first written.
-/
import Definitions.Def_APFB06_FreeOnWords

set_option autoImplicit false
namespace APFPaper1.NarrowOnWords
open APFPaper1.Continuation

universe uC uF uX uR uK uD
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {R : Context → Type uR} {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]
  {Dn : Context → Type uD}

/-- The narrow floor on words, typed by records: the floor of each context is positive, and a closed word
that keeps a record, with keeping taken fragment by fragment, bills at least the floor of its context. -/
def MakingARecordCostsTheFloor (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g)) (eps : Context → NNReal) : Prop :=
  (∀ g, 0 < eps g) ∧
    ∀ (g : Context) (W : Word Frag g g), keptByFragments keptFrag g W ≠ ∅ →
      eps g ≤ calibration g (resource g ⟨g, W⟩)

/-- The narrow floor on words, typed by sides: the floor of each context is positive, and a closed word
that runs from a raw possibility where a distinction is held to one where that distinction reads on its
other side bills at least the floor of its context. `heldAt g x d` says that at the raw possibility `x`
of the context `g` the distinction `d` is held; it is supplied. -/
def TurningAHeldSideCostsTheFloor
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (reads : (g : Context) → Dn g → Raw g → Bool)
    (heldAt : (g : Context) → Raw g → Dn g → Prop) (eps : Context → NNReal) : Prop :=
  (∀ g, 0 < eps g) ∧
    ∀ (g : Context) (W : Word Frag g g) (x y : Raw g) (d : Dn g), Executes step W x y →
      heldAt g x d → reads g d y ≠ reads g d x → eps g ≤ calibration g (resource g ⟨g, W⟩)

/-- A held side is pinned: no closed word that keeps no record runs from a raw possibility where a
distinction is held to one where that distinction reads on its other side. Nothing is said of a bill. -/
def HeldSidesPinned (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (reads : (g : Context) → Dn g → Raw g → Bool)
    (heldAt : (g : Context) → Raw g → Dn g → Prop) : Prop :=
  ∀ (g : Context) (W : Word Frag g g) (x y : Raw g) (d : Dn g),
    keptByFragments keptFrag g W = ∅ → Executes step W x y → heldAt g x d →
      reads g d y = reads g d x

end APFPaper1.NarrowOnWords
