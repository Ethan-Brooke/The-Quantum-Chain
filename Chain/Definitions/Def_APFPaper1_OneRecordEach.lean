/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-18; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_OneRecordEach
title: A distinction is recorded one way, typed on protocols: each distinction has one record, and a protocol draws the distinction exactly when it maintains that record
inputs_revision: 2026-11-17.4
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 05:29 HST: "No", in answer to "May a distinction be recorded two different
 ways, yes or no?" (RULING_a_distinction_is_recorded_one_way_2026-11-18). With his word of 2026-11-17
 22:12 HST that the primitive he has in mind for occupancy is "to draw a distinction is to keep its
 record" (RULING_to_draw_a_distinction_is_to_keep_its_record_2026-11-17).
 Consulted before typing. Paper 1 Supplement v9.28: 2612-2618 (a shared record makes the interface term
 negative); 2625 (the support assignment of a protocol: support is protocol-relative); 2628-2640 (the three
 obstructions, minimizer nonuniqueness among them: the Supplement allows what the ruling excludes);
 2845-2866 and 2868 (chain rank and its floor, built to survive it); 2955-2997 (the worked overcharge: a
 record priced at zero, each distinction with one way); 3612 (two discriminators on one register); 1969-1975
 and 6043 (a case study that bills trials as well as records). Codebank: plec.py (regime exit Type II,
 minimizer nonuniqueness, a branching statement far from records); kappa_int_bounds.py (states the
 v9.24 marginal-floor results as needing support-novel, support-independent families); nothing found
 that states one record for each distinction. Existing Lean: Def_APFPaper5_K1_RecordModel (the builder
 seat's record model, in which each distinction has a finite set of records and a set is sufficient when
 it contains it); Thm_APFPaper5_K1_interface_bridge (hneed, "serving a distinction needs that
 distinction's own records", an adopted reading of 2026-11-14 16:45 HST); Thm_APFPaper5_K1_counted_from_
 the_occupant_statement (SufficiencyCarries, this seat's typing of B06's sentence 6);
 Def_APFPaper1_DrawingIsKeeping (KeepingDraws, pass 115).
standing: DEFINITIONS ONLY. The ruling is the author's; this typing of it is this seat's and is NOT RULED.
 Nothing here is an input, and nothing is proposed for the inputs by this file.
fidelity:
 (a) "Its record" is a set of records, one for each distinction, the same in every protocol. The typing
     asserts that such an assignment exists. It does not name it and does not say it is unique.
 (b) "Draws" is the serving clause of the declared family cost: the protocol maintains a set of records
     sufficient for the distinction and uses it.
 (c) The typing joins two things: the record is one (the ruling of 05:29 HST), and to keep it is to draw
     the distinction (the other direction of the primitive). The second is B06's sentence 6 as far as
     drawing goes.
 (d) Nothing is said of a family beyond its members: a protocol draws a family when it draws each member.
     A record that only a pair needs (a joint record) is not excluded; it shows in what the protocols that
     draw the pair maintain, as in the residue world.
not_claimed: that this holds of the physical data; that the author means this typing; that B06 reduces
 to it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived.
-/
import Definitions.Def_APFPaper1_DrawingIsKeeping

set_option autoImplicit false

namespace APFPaper1.Source

section
variable {D P Record : Type*}
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- A distinction is recorded one way: each distinction has one record, a set of records that is the
same in every protocol, and a protocol draws the distinction exactly when it maintains that record. -/
def OneRecordEach : Prop :=
  ∃ recordOf : D → Set Record, ∀ (p : P) (d : D),
    (∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ↔
      recordOf d ⊆ maintained p

/-- What a protocol draws is its records' own: a distinction drawn by a protocol is drawn by every
protocol that maintains at least the same records. -/
def DrawingCarries : Prop :=
  ∀ (p q : P) (d : D), maintained p ⊆ maintained q →
    (∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) →
    ∃ tau : Set Record, tau ⊆ maintained q ∧ sufficient q tau d ∧ usesToRealize q d tau

end

end APFPaper1.Source
