/-
name: APFVoid_one_additive_whole_number_answer_that_tells_different_products_apart_on_every_two_sums_of_one_length_reads_the_two_turns_alike
title: One additive whole-number answer that tells different products apart on every two sums of one length reads the two turns alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The answer is one Gaussian whole number and adds up on arrays.
 1. exactLists: if it tells different products apart on every two lists of one length, it is alike on two such lists just when their products are.
 2. shared: then it reads the two members' turns alike on every array.
 No premise on exchange is used.
note: That the original joint has one such answer, for sums of any length, is not proved. The premise asks for the product, which record 243 reads into P10. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart
import Theorems.Thm_APFVoid_on_equal_sums_of_fewer_than_four_held_pairs_that_answer_still_gives_the_product_and_four_is_the_first_number_at_which_it_does_not
import Definitions.Def_APFVoid_TheSumOfAListOfHeldPairs

set_option autoImplicit false

namespace Astra.ExchangeMates316.Families

open APFSib.JointSheets Seeker.Keep233

theorem coordinates (a b c : GaussianInt) (j k n : ℤ) :
    j • a + k • b + n • c = 0 ↔
    j*a.re+k*b.re+n*c.re=0 ∧ j*a.im+k*b.im+n*c.im=0 := by
  have coord (f : GaussianInt →+ ℤ) :
      f (j • a + k • b + n • c) = j*f a+k*f b+n*f c := by
    simp only [map_add,map_zsmul]; rfl
  constructor
  · intro e
    exact ⟨(coord realPart).symm.trans ((congrArg realPart e).trans realPart.map_zero),
      (coord imagPart).symm.trans ((congrArg imagPart e).trans imagPart.map_zero)⟩
  · rintro ⟨h,l⟩
    exact Zsqrtd.ext ((coord realPart).trans h) ((coord imagPart).trans l)

theorem append (l r : Pairs) : rawSum (l++r) = rawSum l + rawSum r := by
  induction l with
  | nil => simp [rawSum]
  | cons h t ih => rcases h with ⟨a,b⟩; simp [rawSum,ih,add_assoc]

private theorem single (l r : Signs × Signs) :
    balanced (rawPair l.1 l.2 - rawPair r.1 r.2) := by
  refine ⟨[l],[r],rfl,?_⟩
  cases l; cases r; simp [rawSum]

private theorem plus {A B : JointM} (a : balanced A) (b : balanced B) : balanced (A+B) := by
  obtain ⟨l,r,n,rfl⟩ := a
  obtain ⟨s,t,m,rfl⟩ := b
  exact ⟨l++s,r++t,by simp [n,m],by rw [append,append]; abel⟩

private theorem minus {A : JointM} (a : balanced A) : balanced (-A) := by
  obtain ⟨l,r,n,rfl⟩ := a
  exact ⟨r,l,n.symm,by abel⟩

private theorem mult {A : JointM} (a : balanced A) (j : ℤ) : balanced (j • A) := by
  have nat (k : ℕ) : balanced (k • A) := by
    induction k with
    | zero => exact ⟨[],[],rfl,by simp [rawSum]⟩
    | succ k ih => rw [succ_nsmul]; exact plus ih a
  cases j with
  | ofNat k => simpa using nat k
  | negSucc k =>
    rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by omega,neg_zsmul]
    exact minus (by simpa only [natCast_zsmul] using nat (k+1))

theorem axes : product Un = ⟨4,0⟩ ∧ product V = ⟨0,4⟩ ∧ product W = 0 ∧
    W = knockFirst sample - knockFirst sample.transpose := by decide

theorem coefficients (R : JointM →+ GaussianInt) (h : recovers R) {B : JointM}
    (balB : balanced B) (zeroB : product B=0) (j k n : ℤ)
    (z : j • R Un + k • R V + n • R B = 0) : j=0 ∧ k=0 := by
  have bal := plus (plus (mult (single (leftSign,rightSign) (leftSign,(false,true))) j)
      (mult (single (leftSign,leftSign) (leftSign,oppositeSign)) k))
    (mult balB n)
  change balanced (j • Un + k • V + n • B) at bal
  obtain ⟨l,r,len,eq⟩ := bal
  have rz : R (rawSum l) = R (rawSum r) := by
    apply sub_eq_zero.mp; rw [← map_sub,eq]; simpa only [map_add,map_zsmul] using z
  have pz : product (j • Un + k • V + n • B) = 0 := by
    rw [← eq,map_sub,h l r len rz,sub_self]
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul] at pz
  have co := (coordinates _ _ _ _ _ _).mp pz
  rw [axes.1,axes.2.1,zeroB] at co
  change j*4+k*0+n*0=0 ∧ j*0+k*4+n*0=0 at co
  omega

/-- In a single integer plane an invisible relation between three vectors
    forces the invisible skew-to-diagonal difference to have zero image. -/
theorem cancel (R : JointM →+ GaussianInt) (h : recovers R) {B : JointM}
    (balB : balanced B) (zeroB : product B=0) : R B = 0 := by
  let a := R Un
  let b := R V
  let c := R B
  have rel : det b c • a + det c a • b + det a b • c = 0 := by
    apply (coordinates _ _ _ _ _ _).mpr
    constructor <;> unfold det <;> ring
  have vanish := coefficients R h balB zeroB _ _ _ rel
  change det b c = 0 ∧ det c a = 0 at vanish
  have ca : c.re*a.im - c.im*a.re = 0 := vanish.2
  have r : c.re • a + (0:ℤ) • b + (-a.re) • c = 0 := by
    apply (coordinates _ _ _ _ _ _).mpr
    constructor <;> nlinarith
  have i : c.im • a + (0:ℤ) • b + (-a.im) • c = 0 := by
    apply (coordinates _ _ _ _ _ _).mpr
    constructor <;> nlinarith
  exact Zsqrtd.ext (coefficients R h balB zeroB _ _ _ r).1 (coefficients R h balB zeroB _ _ _ i).1

theorem exactLists (R : JointM →+ GaussianInt) (h : recovers R) (l r : Pairs) (n : l.length=r.length) :
    R (rawSum l)=R (rawSum r) ↔ product (rawSum l)=product (rawSum r) := by
  refine ⟨h l r n,?_⟩
  intro e
  have z := cancel R h (show balanced (rawSum l-rawSum r) from ⟨l,r,n,rfl⟩)
    (by rw [map_sub,e,sub_self])
  rwa [map_sub,sub_eq_zero] at z

theorem shared (R : JointM →+ GaussianInt) (h : recovers R) :
    ∀ A, R (knockSecond A) = R (knockFirst A) := by
  have d (z : GaussianInt) (e : z+z=0) : z=0 := by
    have r := congrArg realPart e
    have i := congrArg imagPart e
    rw [map_add,map_zero] at r i
    change z.re+z.re=0 at r
    change z.im+z.im=0 at i
    apply Zsqrtd.ext <;> change _ = (0 : ℤ) <;> omega
  apply (Astra.Cancel316.twoChecks R d).mp
  have go (a b : Signs) : R (Astra.Cancel316.offerDiff a b)=0 := by
    have form : ∀ u v : Signs, Astra.Cancel316.offerDiff u v =
        rawPair u (spin v) - rawPair (spin u) v := by decide
    apply cancel R h
    · rw [form]; exact single (a,spin b) (spin a,b)
    · exact Astra.Cancel316.productZero true _
  exact ⟨go _ _,go _ _⟩

end Astra.ExchangeMates316.Families
