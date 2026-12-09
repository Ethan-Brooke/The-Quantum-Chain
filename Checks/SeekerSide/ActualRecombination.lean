import PaidRelativeTurn
import FullTaskReadout

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside
open APFOne.TurnWriter APFOne.ServiceMemory APFOne.RelativeRead APFOne.PaidRelativeTurn

namespace APFOne.ActualRecombination

def display : Word APFMark.Words.Fr twoModulators twoModulators :=
  .single (.wire twoModulators reportWire)

def observe (p : V3) : WordFrom Fr gTwo := ⟨gTwo,later p display⟩

/-- The literal full server runs first, then a single fixed wire exposes both cross
coordinates on its two already-paid original listed marks. This word always runs
on a paid preparation; its output is two declared readings, not a guard. -/
theorem later_relative_record (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    let cut := ServingMotion.finish s
    let out := report cut
    Executes step (pKeepTwo p).val.2 s cut ∧
    Executes step (observe p).2 s out ∧
    InClass C gTwo s (observe p) ∧
    reported out = code s ∧
    APFPaper5.K3.crossRe (RelativeRecombination.represented s) = sign (reported out).1 + sign (reported out).2 ∧
    APFPaper5.K3.crossIm (RelativeRecombination.represented s) = sign (reported out).1 - sign (reported out).2 ∧
    resource gTwo (observe p) = resource gTwo (pKeepTwo p).val := by
  dsimp only
  have service := (ServingMotion.executes_iff p s _).mpr ⟨paid,rfl⟩
  have run : Executes step (observe p).2 s (report (ServingMotion.finish s)) :=
    (executes_append step _ _ _ _).mpr ⟨_,service,_,⟨trivial,rfl⟩,rfl⟩
  have bits := (reads_relative (ServingMotion.finish s)).trans (finish_keeps_code s)
  have bill := later_bill p display
  obtain ⟨re,im⟩ := codes_cross s
  exact ⟨service,run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bits,
    bits.symm ▸ re,bits.symm ▸ im,bill⟩

/-- The exact three-record word exists. Its phase display prevents it from
being a full-family server in the original sense, even at the same price. -/
theorem display_outside_original_task (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3) :
    ¬ ∃ u : Pr gTwo, u ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧ u.val = observe p := by
  rintro ⟨⟨w,member⟩,full,eq⟩
  change w = observe p at eq
  subst w
  let s := moved (prepared p) 0 2
  have paid : s.1.1 (pairKey p) = true := decide_eq_true rfl
  obtain ⟨_,run,_,reportCode,_,_,_⟩ := later_relative_record C hc p s paid
  have sat := FullTaskReadout.endpoint_saturation C hr p ⟨observe p,member⟩ full s _ run 0
  have left := congrArg Prod.fst reportCode
  have zero : code (moved (prepared p) 0 0) = (true,true) := rfl
  have changeBoth : code s = (false,false) := (relative_four (prepared p) 0 0 2
    (prepared_rings p).1 (prepared_rings p).2).trans ((congrArg (quarter^[2]) zero).trans rfl)
  change (reported (report (ServingMotion.finish s))).1 = true at sat
  exact Bool.noConfusion (sat.symm.trans (left.trans (congrArg Prod.fst changeBoth)))

#print axioms later_relative_record
#print axioms display_outside_original_task
end APFOne.ActualRecombination
