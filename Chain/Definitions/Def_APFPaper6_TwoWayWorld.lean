/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_TwoWayWorld
title: A supplied order of records with two ways: the grid of one context, its counts, the same grid made finer, its place in the family of all finenesses, and the stretch of the two ways of the family
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 ea2bb6c4c43eba0125ffad02e30b59f34c770088a491733509b21bd358acaba7), kept in Old/ as
 Def_APFPaper6_TwoWayWorld_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
 ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON: it imports Mathlib only. Its code uses no declared form of an input and
 none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 23:14 to 23:24 PST (quoted in Def_APFPaper6_OrderCone). The author's rulings
 of 2026-11-18 15:17 and 15:39 HST: a context has finitely many held states, and a continuum comes only
 through a family of finer resolutions, which is more contexts joined by ways between them.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. Every part is
 this seat's choice: that there are exactly two ways; that a context is a grid with one least step on each
 way; that a finer context divides each step into equal parts; that the family is the rational pairs.
statement: a record of the grid is a pair of whole numbers, how far along the first way and how far along
 the second, ordered when neither falls. gainA and gainB are the two gains from one record to another. cells
 is their product. routeSteps is their sum. finer k is the same record in the context whose steps are k
 times smaller. place n is where a record of the context of fineness n sits in the family. stretch a b
 multiplies the first way by a and the second by b. cellsQ is the product of the two gains in the family.
 stretchIso a b is the stretch as a symmetry of the order of the family, for positive a and b.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Hom.Basic

set_option autoImplicit false
namespace APFPaper6.TwoWayWorld

/-- The gain along the first way from `x` to `y`. -/
def gainA (x y : ℕ × ℕ) : ℤ := (y.1 : ℤ) - (x.1 : ℤ)

/-- The gain along the second way from `x` to `y`. -/
def gainB (x y : ℕ × ℕ) : ℤ := (y.2 : ℤ) - (x.2 : ℤ)

/-- The cells between `x` and `y`: one for each pair of a step on the first way and a step on the
second. -/
def cells (x y : ℕ × ℕ) : ℤ := gainA x y * gainB x y

/-- The single steps of any route from `x` to `y`. -/
def routeSteps (x y : ℕ × ℕ) : ℤ := gainA x y + gainB x y

/-- The same record in the context whose steps are `k` times smaller. -/
def finer (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (k * p.1, k * p.2)

/-- Where a record of the context of fineness `n` sits in the family. -/
def place (n : ℕ) (p : ℕ × ℕ) : ℚ × ℚ := ((p.1 : ℚ) / (n : ℚ), (p.2 : ℚ) / (n : ℚ))

/-- Stretching the first way by `a` and the second by `b`. -/
def stretch (a b : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (a * p.1, b * p.2)

/-- The cells between two records of the family. -/
def cellsQ (x y : ℚ × ℚ) : ℚ := (y.1 - x.1) * (y.2 - x.2)

/-- The stretch as a symmetry of the order of the family. -/
def stretchIso (a b : ℚ) (ha : 0 < a) (hb : 0 < b) : ℚ × ℚ ≃o ℚ × ℚ where
  toFun := stretch a b
  invFun := stretch a⁻¹ b⁻¹
  left_inv := by
    intro p
    show (a⁻¹ * (a * p.1), b⁻¹ * (b * p.2)) = p
    rw [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ hb.ne']
  right_inv := by
    intro p
    show (a * (a⁻¹ * p.1), b * (b⁻¹ * p.2)) = p
    rw [mul_inv_cancel_left₀ ha.ne', mul_inv_cancel_left₀ hb.ne']
  map_rel_iff' := by
    intro p q
    show (a * p.1 ≤ a * q.1 ∧ b * p.2 ≤ b * q.2) ↔ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_left h1 ha, le_of_mul_le_mul_left h2 hb⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le⟩

end APFPaper6.TwoWayWorld
