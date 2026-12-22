module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade

/-!
# Unitriangular Inversion and Grade Reflection in Graded Incidence Algebras

This module develops two-sided unitriangular inversion in incidence algebras over locally finite
partial orders and the polynomial grade-reflection involution on incidence algebras of
`ℤ`-graded locally finite partial orders:

- Unitriangular incidence algebra elements (`PaperLib.IncidenceAlgebra.IsUnitriangular`) and
  recursive two-sided inversion (`PaperLib.IncidenceAlgebra.unitriangularInv`), establishing left
  and right inverse identities (`PaperLib.IncidenceAlgebra.IsUnitriangular.unitriangularInv_mul`,
  `PaperLib.IncidenceAlgebra.IsUnitriangular.mul_unitriangularInv`), right-interval recursion
  (`PaperLib.IncidenceAlgebra.IsUnitriangular.unitriangularInv_eq_neg_sum_Ioc_of_ne`), inverse
  uniqueness, specialization to the Möbius function
  (`PaperLib.IncidenceAlgebra.unitriangularInv_zeta`), involutivity, and anti-multiplicativity.
- Nonnegative relative rank (`PaperLib.IncidenceAlgebra.relRank`) on `ℤ`-graded orders, chain
  additivity (`PaperLib.IncidenceAlgebra.relRank_add_relRank`), upper-cover existence in nonempty
  half-open intervals (`PaperLib.IncidenceAlgebra.exists_covBy_right_of_lt`), and intermediate rank
  attainment in closed and open intervals (`PaperLib.IncidenceAlgebra.exists_mem_Icc_relRank_eq`,
  `PaperLib.IncidenceAlgebra.exists_mem_Ioo_relRank_eq`).
- The rank-weighted zeta function (`PaperLib.IncidenceAlgebra.rankZeta`), grade-bounded polynomial
  incidence algebra elements (`PaperLib.IncidenceAlgebra.IsGradeBounded`) and their subring
  (`PaperLib.IncidenceAlgebra.gradedSubring`), interval-wise polynomial reflection
  (`PaperLib.IncidenceAlgebra.gradeReflect`) inducing an involutive ring automorphism
  (`PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv`), grade-palindromic elements
  (`PaperLib.IncidenceAlgebra.IsGradePalindromic`), and nontrivial separation witnesses on `ℕ`.

## Main declarations

- `PaperLib.IncidenceAlgebra.IsUnitriangular`, `PaperLib.IncidenceAlgebra.unitriangularInv`:
  unitriangular predicate and recursive two-sided inverse in `IncidenceAlgebra 𝕜 α`.
- `PaperLib.IncidenceAlgebra.IsUnitriangular.unitriangularInv_mul`,
  `PaperLib.IncidenceAlgebra.IsUnitriangular.mul_unitriangularInv`,
  `PaperLib.IncidenceAlgebra.IsUnitriangular.isUnit`: two-sided invertibility of unitriangular
  elements.
- `PaperLib.IncidenceAlgebra.relRank`, `PaperLib.IncidenceAlgebra.exists_covBy_right_of_lt`,
  `PaperLib.IncidenceAlgebra.exists_mem_Icc_relRank_eq`,
  `PaperLib.IncidenceAlgebra.exists_mem_Ioo_relRank_eq`: relative rank and intermediate rank
  attainment in locally finite `ℤ`-graded partial orders.
- `PaperLib.IncidenceAlgebra.rankZeta`, `PaperLib.IncidenceAlgebra.IsGradeBounded`,
  `PaperLib.IncidenceAlgebra.gradedSubring`: rank-weighted zeta function and grade-bounded subring
  of `IncidenceAlgebra R[X] α`.
- `PaperLib.IncidenceAlgebra.gradeReflect`,
  `PaperLib.IncidenceAlgebra.IsGradeBounded.gradeReflect_mul`,
  `PaperLib.IncidenceAlgebra.IsGradeBounded.gradeReflect_unitriangularInv`,
  `PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv`: polynomial grade reflection and its
  involutive ring automorphism on `PaperLib.IncidenceAlgebra.gradedSubring`.
- `PaperLib.IncidenceAlgebra.IsGradePalindromic`,
  `PaperLib.IncidenceAlgebra.isGradePalindromic_zeta_add_rankZeta`: grade-palindromic elements and
  their algebraic closure properties.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

namespace PaperLib.IncidenceAlgebra

open _root_.IncidenceAlgebra (zeta mu zeta_of_le mu_self mu_mul_zeta apply_eq_zero_of_not_le
  coe_mk constSMul_apply)

/-! ### Part 1: Unitriangular Elements and Two-Sided Inversion -/

section UnitriangularDefs
variable {𝕜 α : Type*} [Zero 𝕜] [One 𝕜] [LE α]

/-- An element of the incidence algebra is unitriangular if all of its diagonal entries equal
$1$. -/
def IsUnitriangular (f : IncidenceAlgebra 𝕜 α) : Prop := ∀ a : α, f a a = 1

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsUnitriangular`. -/
lemma isUnitriangular_def (f : IncidenceAlgebra 𝕜 α) :
    IsUnitriangular f = (∀ a : α, f a a = 1) := by rw [IsUnitriangular]

/-- Characterization of `PaperLib.IncidenceAlgebra.IsUnitriangular` by diagonal entries equal to
$1$. -/
@[grind =]
lemma isUnitriangular_iff {f : IncidenceAlgebra 𝕜 α} :
    IsUnitriangular f ↔ ∀ a : α, f a a = 1 := by rw [IsUnitriangular]

/-- Every diagonal entry of a unitriangular incidence algebra element equals $1$. -/
lemma IsUnitriangular.apply_self {f : IncidenceAlgebra 𝕜 α} (hf : IsUnitriangular f) (a : α) :
    f a a = 1 := hf a

end UnitriangularDefs

section UnitriangularBasic
variable {𝕜 α : Type*}

/-- The multiplicative identity of an incidence algebra over a preorder is unitriangular. -/
lemma IsUnitriangular.one [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableEq α] :
    IsUnitriangular (1 : IncidenceAlgebra 𝕜 α) := fun a ↦ by simp

/-- The zeta function of an incidence algebra over a preorder is unitriangular. -/
lemma IsUnitriangular.zeta [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLE α] :
    IsUnitriangular (zeta 𝕜 : IncidenceAlgebra 𝕜 α) := fun _ ↦ zeta_of_le le_rfl

/-- The Möbius function of an incidence algebra over a locally finite preorder is unitriangular. -/
lemma IsUnitriangular.mu [AddCommGroup 𝕜] [One 𝕜] [Preorder α] [LocallyFiniteOrder α]
    [DecidableEq α] : IsUnitriangular (mu 𝕜 : IncidenceAlgebra 𝕜 α) := mu_self

/-- Unitriangular elements of an incidence algebra over a locally finite partial order are closed
under convolution multiplication. -/
lemma IsUnitriangular.mul [NonAssocSemiring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    {f g : IncidenceAlgebra 𝕜 α} (hf : IsUnitriangular f) (hg : IsUnitriangular g) :
    IsUnitriangular (f * g) :=
  fun a ↦ by rw [_root_.IncidenceAlgebra.mul_apply, Icc_self, sum_singleton, hf a, hg a, one_mul]

/-- Over a nontrivial codomain with $0 \ne 1$ and a nonempty relation, the zero element of the
incidence algebra is not unitriangular. -/
theorem not_isUnitriangular_zero [MulZeroOneClass 𝕜] [Nontrivial 𝕜] [LE α] [Nonempty α] :
    ¬ IsUnitriangular (0 : IncidenceAlgebra 𝕜 α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact fun h ↦ zero_ne_one (h a)

/-- Over a nontrivial codomain with $0 \ne 1$ and a nonempty preorder, the incidence algebra
contains both unitriangular and non-unitriangular elements. -/
theorem exists_isUnitriangular_and_not_isUnitriangular [MulZeroOneClass 𝕜] [Nontrivial 𝕜]
    [Preorder α] [Nonempty α] :
    ∃ f g : IncidenceAlgebra 𝕜 α, IsUnitriangular f ∧ ¬ IsUnitriangular g := by
  classical
  exact ⟨1, 0, IsUnitriangular.one, not_isUnitriangular_zero⟩

end UnitriangularBasic

section UnitriangularInv
variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

private def unitriangularInvFun (f : IncidenceAlgebra 𝕜 α) (a : α) : α → 𝕜
  | b =>
    if a = b then 1
    else
      -∑ x ∈ (Ico a b).attach,
          let h := mem_Ico.1 x.property
          have : #(Icc a x.val) < #(Icc a b) :=
            card_lt_card (Icc_ssubset_Icc_right (h.1.trans h.2.le) le_rfl h.2)
          unitriangularInvFun f a x.val * f x.val b
termination_by b => #(Icc a b)

private lemma unitriangularInvFun_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    unitriangularInvFun f a b =
      if a = b then 1 else -∑ x ∈ (Ico a b).attach, unitriangularInvFun f a x.val * f x.val b := by
  rw [unitriangularInvFun]

/-- Recursive unitriangular inverse of an element $f$ in the incidence algebra over a locally
finite partial order, defined by $g(a, a) = 1$ and left interval recursion
$g(a, b) = -\sum_{a \le x < b} g(a, x) f(x, b)$ for $a \ne b$. -/
def unitriangularInv (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α where
  toFun := unitriangularInvFun f
  eq_zero_of_not_le' a b hab := by
    rw [unitriangularInvFun_apply, ite_eq_right (by rintro rfl; exact hab le_rfl),
      Ico_eq_empty fun hlt ↦ hab hlt.le, attach_empty, sum_empty, neg_zero]

/-- Recursive evaluation formula for `PaperLib.IncidenceAlgebra.unitriangularInv`. -/
lemma unitriangularInv_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    unitriangularInv f a b =
      if a = b then 1 else -∑ x ∈ Ico a b, unitriangularInv f a x * f x b := by
  change unitriangularInvFun f a b =
    if a = b then 1 else -∑ x ∈ Ico a b, unitriangularInvFun f a x * f x b
  rw [unitriangularInvFun_apply, sum_attach _ (fun x ↦ unitriangularInvFun f a x * f x b)]

/-- Function-level unfolding equation for `PaperLib.IncidenceAlgebra.unitriangularInv`. -/
lemma unitriangularInv_def (f : IncidenceAlgebra 𝕜 α) :
    ⇑(unitriangularInv f) =
      fun a b ↦ if a = b then 1 else -∑ x ∈ Ico a b, unitriangularInv f a x * f x b :=
  funext₂ (unitriangularInv_apply f)

/-- Diagonal entries of `PaperLib.IncidenceAlgebra.unitriangularInv` equal $1$. -/
@[simp, grind =]
lemma unitriangularInv_self (f : IncidenceAlgebra 𝕜 α) (a : α) : unitriangularInv f a a = 1 := by
  simp [unitriangularInv_apply]

/-- Off-diagonal left-recursion formula for `PaperLib.IncidenceAlgebra.unitriangularInv`. -/
lemma unitriangularInv_eq_neg_sum_Ico_of_ne (f : IncidenceAlgebra 𝕜 α) {a b : α} (hab : a ≠ b) :
    unitriangularInv f a b = -∑ x ∈ Ico a b, unitriangularInv f a x * f x b := by
  rw [unitriangularInv_apply, ite_eq_right hab]

/-- The recursive inverse `unitriangularInv f` is unitriangular. -/
lemma IsUnitriangular.unitriangularInv {f : IncidenceAlgebra 𝕜 α} :
    IsUnitriangular (IncidenceAlgebra.unitriangularInv f) := unitriangularInv_self f

/-- Left inverse identity $f^{\mathrm{inv}} * f = 1$ for any unitriangular incidence algebra
element $f$. -/
theorem IsUnitriangular.unitriangularInv_mul {f : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) : IncidenceAlgebra.unitriangularInv f * f = 1 := by
  ext a b hab
  rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.one_apply]
  obtain rfl | hne := eq_or_ne a b
  · rw [ite_eq_left rfl, Icc_self, sum_singleton, unitriangularInv_self, hf a, one_mul]
  · rw [ite_eq_right hne, Icc_eq_cons_Ico hab, sum_cons,
      unitriangularInv_eq_neg_sum_Ico_of_ne f hne, hf b, mul_one, neg_add_cancel]

private def unitriangularInvRightFun (f : IncidenceAlgebra 𝕜 α) (b : α) : α → 𝕜
  | a =>
    if a = b then 1
    else
      -∑ x ∈ (Ioc a b).attach,
          let h := mem_Ioc.1 x.property
          have : #(Icc x.val b) < #(Icc a b) :=
            card_lt_card (Icc_ssubset_Icc_left (h.1.le.trans h.2) h.1 le_rfl)
          f a x.val * unitriangularInvRightFun f b x.val
termination_by a => #(Icc a b)

private lemma unitriangularInvRightFun_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    unitriangularInvRightFun f b a =
      if a = b then 1 else -∑ x ∈ (Ioc a b).attach,
        f a x.val * unitriangularInvRightFun f b x.val := by
  rw [unitriangularInvRightFun]

private def unitriangularInvRight (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α where
  toFun a b := unitriangularInvRightFun f b a
  eq_zero_of_not_le' a b hab := by
    rw [unitriangularInvRightFun_apply, ite_eq_right (by rintro rfl; exact hab le_rfl),
      Ioc_eq_empty fun hlt ↦ hab hlt.le, attach_empty, sum_empty, neg_zero]

private lemma unitriangularInvRight_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    unitriangularInvRight f a b =
      if a = b then 1 else -∑ x ∈ Ioc a b, f a x * unitriangularInvRight f x b := by
  change unitriangularInvRightFun f b a =
    if a = b then 1 else -∑ x ∈ Ioc a b, f a x * unitriangularInvRightFun f b x
  rw [unitriangularInvRightFun_apply,
    sum_attach _ (fun x ↦ f a x * unitriangularInvRightFun f b x)]

private lemma unitriangularInvRight_self (f : IncidenceAlgebra 𝕜 α) (a : α) :
    unitriangularInvRight f a a = 1 := by simp [unitriangularInvRight_apply]

private lemma unitriangularInvRight_eq_neg_sum_Ioc_of_ne (f : IncidenceAlgebra 𝕜 α) {a b : α}
    (hab : a ≠ b) :
    unitriangularInvRight f a b = -∑ x ∈ Ioc a b, f a x * unitriangularInvRight f x b := by
  rw [unitriangularInvRight_apply, ite_eq_right hab]

private lemma mul_unitriangularInvRight {f : IncidenceAlgebra 𝕜 α} (hf : IsUnitriangular f) :
    f * unitriangularInvRight f = 1 := by
  ext a b hab
  rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.one_apply]
  obtain rfl | hne := eq_or_ne a b
  · rw [ite_eq_left rfl, Icc_self, sum_singleton, hf a, unitriangularInvRight_self, one_mul]
  · rw [ite_eq_right hne, Icc_eq_cons_Ioc hab, sum_cons, hf a, one_mul,
      unitriangularInvRight_eq_neg_sum_Ioc_of_ne f hne, neg_add_cancel]

private lemma unitriangularInv_eq_unitriangularInvRight {f : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) : unitriangularInv f = unitriangularInvRight f :=
  left_inv_eq_right_inv hf.unitriangularInv_mul (mul_unitriangularInvRight hf)

/-- Right inverse identity $f * f^{\mathrm{inv}} = 1$ for any unitriangular incidence algebra
element $f$. -/
theorem IsUnitriangular.mul_unitriangularInv {f : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) : f * IncidenceAlgebra.unitriangularInv f = 1 := by
  rw [unitriangularInv_eq_unitriangularInvRight hf, mul_unitriangularInvRight hf]

/-- Off-diagonal right-recursion formula
$f^{\mathrm{inv}}(a, b) = -\sum_{a < x \le b} f(a, x) f^{\mathrm{inv}}(x, b)$ for $a \ne b$ when
$f$ is unitriangular. -/
theorem IsUnitriangular.unitriangularInv_eq_neg_sum_Ioc_of_ne {f : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) {a b : α} (hab : a ≠ b) :
    IncidenceAlgebra.unitriangularInv f a b =
      -∑ x ∈ Ioc a b, f a x * IncidenceAlgebra.unitriangularInv f x b := by
  simp_rw [unitriangularInv_eq_unitriangularInvRight hf]
  exact unitriangularInvRight_eq_neg_sum_Ioc_of_ne f hab

/-- Every unitriangular element of an incidence algebra over a ring is a two-sided unit. -/
theorem IsUnitriangular.isUnit {f : IncidenceAlgebra 𝕜 α} (hf : IsUnitriangular f) : IsUnit f :=
  ⟨⟨f, IncidenceAlgebra.unitriangularInv f, hf.mul_unitriangularInv, hf.unitriangularInv_mul⟩, rfl⟩

/-- Uniqueness of left inverses for unitriangular elements: if $g * f = 1$, then
$g = f^{\mathrm{inv}}$. -/
theorem IsUnitriangular.eq_unitriangularInv_of_mul_eq_one_left {f g : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) (hgf : g * f = 1) : g = IncidenceAlgebra.unitriangularInv f :=
  left_inv_eq_right_inv hgf hf.mul_unitriangularInv

/-- Uniqueness of right inverses for unitriangular elements: if $f * g = 1$, then
$g = f^{\mathrm{inv}}$. -/
theorem IsUnitriangular.eq_unitriangularInv_of_mul_eq_one_right {f g : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) (hfg : f * g = 1) : g = IncidenceAlgebra.unitriangularInv f :=
  (left_inv_eq_right_inv hf.unitriangularInv_mul hfg).symm

/-- The unitriangular inverse of $1$ is $1$. -/
@[simp]
theorem unitriangularInv_one : unitriangularInv (1 : IncidenceAlgebra 𝕜 α) = 1 :=
  (IsUnitriangular.one.eq_unitriangularInv_of_mul_eq_one_left (one_mul 1)).symm

/-- The unitriangular inverse of the zeta function $\zeta$ is the Möbius function $\mu$. -/
theorem unitriangularInv_zeta [DecidableLE α] :
    unitriangularInv (zeta 𝕜 : IncidenceAlgebra 𝕜 α) = mu 𝕜 :=
  (IsUnitriangular.zeta.eq_unitriangularInv_of_mul_eq_one_left (mu_mul_zeta 𝕜 α)).symm

/-- Unitriangular inversion is involutive on unitriangular elements:
$(f^{\mathrm{inv}})^{\mathrm{inv}} = f$. -/
theorem IsUnitriangular.unitriangularInv_involutive {f : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) :
    IncidenceAlgebra.unitriangularInv (IncidenceAlgebra.unitriangularInv f) = f :=
  (IsUnitriangular.unitriangularInv.eq_unitriangularInv_of_mul_eq_one_left
    hf.mul_unitriangularInv).symm

/-- Unitriangular inversion reverses products of unitriangular elements:
$(f * g)^{\mathrm{inv}} = g^{\mathrm{inv}} * f^{\mathrm{inv}}$. -/
theorem IsUnitriangular.unitriangularInv_mul_rev {f g : IncidenceAlgebra 𝕜 α}
    (hf : IsUnitriangular f) (hg : IsUnitriangular g) :
    IncidenceAlgebra.unitriangularInv (f * g) =
      IncidenceAlgebra.unitriangularInv g * IncidenceAlgebra.unitriangularInv f := by
  refine ((hf.mul hg).eq_unitriangularInv_of_mul_eq_one_left ?_).symm
  rw [mul_assoc, ← mul_assoc (IncidenceAlgebra.unitriangularInv f), hf.unitriangularInv_mul,
    one_mul, hg.unitriangularInv_mul]

end UnitriangularInv

/-! ### Part 2: Relative Rank and Intermediate Rank Attainment -/

section RelRankPreorder
variable {α : Type*} [Preorder α] [GradeOrder ℤ α]

/-- Nonnegative relative rank $\mathrm{relRank}(a, b) = \max(\mathrm{grade}_{\mathbb{Z}}(b) -
\mathrm{grade}_{\mathbb{Z}}(a), 0)$ between elements of a $\mathbb{Z}$-graded preorder. -/
def relRank (a b : α) : ℕ := (grade ℤ b - grade ℤ a).toNat

/-- Definitional equality for `PaperLib.IncidenceAlgebra.relRank`. -/
lemma relRank_def (a b : α) : relRank a b = (grade ℤ b - grade ℤ a).toNat := by rw [relRank]

/-- Every element has relative rank $0$ over itself. -/
@[simp, grind =]
lemma relRank_self (a : α) : relRank a a = 0 := by simp [relRank]

end RelRankPreorder

section RelRankPartialOrder
variable {α : Type*} [PartialOrder α] [GradeOrder ℤ α]

/-- For $a \le b$ in a $\mathbb{Z}$-graded partial order, the integer cast of
$\mathrm{relRank}(a, b)$ equals
$\mathrm{grade}_{\mathbb{Z}}(b) - \mathrm{grade}_{\mathbb{Z}}(a)$. -/
theorem intCast_relRank_of_le {a b : α} (hab : a ≤ b) :
    (relRank a b : ℤ) = grade ℤ b - grade ℤ a :=
  Int.toNat_of_nonneg (sub_nonneg.2 (grade_mono hab))

/-- For $b < a$ in a $\mathbb{Z}$-graded partial order, $\mathrm{relRank}(a, b) = 0$. -/
theorem relRank_eq_zero_of_lt {a b : α} (hba : b < a) : relRank a b = 0 :=
  Int.toNat_of_nonpos (sub_nonpos.2 (grade_strictMono hba).le)

/-- For $a \le b$ in a $\mathbb{Z}$-graded partial order, $\mathrm{relRank}(a, b) = 0$ if and only
if $a = b$. -/
theorem relRank_eq_zero_iff_of_le {a b : α} (hab : a ≤ b) : relRank a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain rfl | hlt := hab.eq_or_lt
    · rfl
    · have hlt_g := grade_strictMono (𝕆 := ℤ) hlt
      have hsub := intCast_relRank_of_le hab
      omega
  · rintro rfl
    exact relRank_self a

/-- For $a < b$ in a $\mathbb{Z}$-graded partial order, $0 < \mathrm{relRank}(a, b)$. -/
theorem relRank_pos_of_lt {a b : α} (hab : a < b) : 0 < relRank a b :=
  Nat.pos_of_ne_zero fun h ↦ hab.ne ((relRank_eq_zero_iff_of_le hab.le).1 h)

/-- Covering pairs $a \lessdot b$ in a $\mathbb{Z}$-graded partial order have relative rank $1$. -/
theorem relRank_eq_one_of_covBy {a b : α} (hab : a ⋖ b) : relRank a b = 1 := by
  have hcov : grade ℤ a + 1 = grade ℤ b := Order.covBy_iff_add_one_eq.1 (hab.grade ℤ)
  rw [relRank]
  omega

/-- Relative rank is additive along chains $a \le x \le b$ in a $\mathbb{Z}$-graded partial
order. -/
theorem relRank_add_relRank {a x b : α} (hax : a ≤ x) (hxb : x ≤ b) :
    relRank a x + relRank x b = relRank a b := by
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, intCast_relRank_of_le hax,
    intCast_relRank_of_le hxb, intCast_relRank_of_le (hax.trans hxb)]
  omega

end RelRankPartialOrder

section IntermediateRankCovBy
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- Every nonempty half-open interval $(a, b]$ in a locally finite partial order contains an upper
cover $a \lessdot c$ of $a$. -/
theorem exists_covBy_right_of_lt {a b : α} (hab : a < b) : ∃ c ∈ Ioc a b, a ⋖ c := by
  obtain ⟨c, hc_mem, hc_min⟩ := (Ioc a b).exists_minimal ⟨b, mem_Ioc.2 ⟨hab, le_rfl⟩⟩
  refine ⟨c, hc_mem, (mem_Ioc.1 hc_mem).1, fun x hax hxc ↦ ?_⟩
  exact hxc.not_ge (hc_min (mem_Ioc.2 ⟨hax, hxc.le.trans (mem_Ioc.1 hc_mem).2⟩) hxc.le)

end IntermediateRankCovBy

section IntermediateRank
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- *Intermediate rank attainment (closed interval)*: for $a \le b$ in a locally finite
$\mathbb{Z}$-graded partial order and any $0 \le k \le \mathrm{relRank}(a, b)$, there exists
$z \in [a, b]$ with $\mathrm{relRank}(a, z) = k$ and
$\mathrm{relRank}(z, b) = \mathrm{relRank}(a, b) - k$. -/
theorem exists_mem_Icc_relRank_eq {a b : α} (hab : a ≤ b) {k : ℕ} (hk : k ≤ relRank a b) :
    ∃ z ∈ Icc a b, relRank a z = k ∧ relRank z b = relRank a b - k := by
  induction k generalizing a with
  | zero =>
    exact ⟨a, mem_Icc.2 ⟨le_rfl, hab⟩, relRank_self a, (Nat.sub_zero _).symm⟩
  | succ k ih =>
    have hab_ne : a ≠ b := by rintro rfl; simp at hk
    obtain ⟨c, hc_mem, hac⟩ := exists_covBy_right_of_lt (hab.lt_of_ne hab_ne)
    have hac_le : a ≤ c := hac.le
    have hcb : c ≤ b := (mem_Ioc.1 hc_mem).2
    have hadd := relRank_add_relRank hac_le hcb
    have hrc : relRank a c = 1 := relRank_eq_one_of_covBy hac
    obtain ⟨z, hz_mem, hcz_rk, hzb_rk⟩ := ih hcb (by omega)
    have hcz : c ≤ z := (mem_Icc.1 hz_mem).1
    have hzb : z ≤ b := (mem_Icc.1 hz_mem).2
    refine ⟨z, mem_Icc.2 ⟨hac_le.trans hcz, hzb⟩, ?_, ?_⟩
    · rw [← relRank_add_relRank hac_le hcz, hrc, hcz_rk, add_comm]
    · omega

/-- *Intermediate rank attainment (open interval)*: for $a \le b$ in a locally finite
$\mathbb{Z}$-graded partial order and any $0 < k < \mathrm{relRank}(a, b)$, there exists
$z \in (a, b)$ with $\mathrm{relRank}(a, z) = k$ and
$\mathrm{relRank}(z, b) = \mathrm{relRank}(a, b) - k$. -/
theorem exists_mem_Ioo_relRank_eq {a b : α} (hab : a ≤ b) {k : ℕ} (hk0 : 0 < k)
    (hkl : k < relRank a b) :
    ∃ z ∈ Ioo a b, relRank a z = k ∧ relRank z b = relRank a b - k := by
  obtain ⟨z, hz_mem, haz_rk, hzb_rk⟩ := exists_mem_Icc_relRank_eq hab hkl.le
  have haz : a ≤ z := (mem_Icc.1 hz_mem).1
  have hzb : z ≤ b := (mem_Icc.1 hz_mem).2
  have haz_lt : a < z := haz.lt_of_ne fun h ↦ by simp [h] at haz_rk; omega
  have hzb_lt : z < b := hzb.lt_of_ne fun h ↦ by simp [h] at hzb_rk; omega
  exact ⟨z, mem_Ioo.2 ⟨haz_lt, hzb_lt⟩, haz_rk, hzb_rk⟩

end IntermediateRank

/-! ### Part 3: Grade-Bounded Subring, Grade Reflection, and Grade Palindromicity -/

section RankZeta
variable (R α : Type*) [Semiring R] [PartialOrder α] [GradeOrder ℤ α] [DecidableLE α]

/-- The rank-weighted zeta function $\zeta_X(a, b) = X^{\mathrm{relRank}(a, b)}$ for $a \le b$ in
the polynomial incidence algebra $I(\alpha, R[X])$. -/
noncomputable def rankZeta : IncidenceAlgebra R[X] α :=
  ⟨fun a b ↦ if a ≤ b then Polynomial.X ^ relRank a b else 0, fun _ _ h ↦ ite_eq_right h⟩

/-- Function-level unfolding equation for `PaperLib.IncidenceAlgebra.rankZeta`. -/
lemma rankZeta_def :
    ⇑(rankZeta R α) = fun a b ↦ if a ≤ b then (Polynomial.X : R[X]) ^ relRank a b else 0 := by
  ext a b
  rw [rankZeta, coe_mk]

variable {R α}

/-- Evaluation formula for `PaperLib.IncidenceAlgebra.rankZeta`. -/
@[simp, grind =]
lemma rankZeta_apply (a b : α) :
    rankZeta R α a b = if a ≤ b then (Polynomial.X : R[X]) ^ relRank a b else 0 := by
  rw [rankZeta, coe_mk]

/-- On comparable elements $a \le b$, `rankZeta R α a b` equals $X^{\mathrm{relRank}(a, b)}$. -/
lemma rankZeta_of_le {a b : α} (hab : a ≤ b) :
    rankZeta R α a b = (Polynomial.X : R[X]) ^ relRank a b := by
  rw [rankZeta_apply, ite_eq_left hab]

/-- Diagonal entries of `PaperLib.IncidenceAlgebra.rankZeta` equal $1$. -/
lemma rankZeta_self (a : α) : rankZeta R α a a = 1 := by simp

/-- The rank-weighted zeta function $\zeta_X$ is unitriangular. -/
lemma IsUnitriangular.rankZeta : IsUnitriangular (rankZeta R α) := rankZeta_self

end RankZeta

section GradedPolynomialSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [GradeOrder ℤ α]

private lemma natDegree_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (p : ι → R[X]) (N : ℕ)
    (hp : ∀ x ∈ s, (p x).natDegree ≤ N) : (∑ x ∈ s, p x).natDegree ≤ N := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hp a (mem_cons_self a s)) (ih fun x hx ↦ hp x (mem_cons.2 (.inr hx))))

/-- An element $f \in I(\alpha, R[X])$ is grade-bounded if
$\deg f(a, b) \le \mathrm{relRank}(a, b)$ for all $a \le b$. -/
def IsGradeBounded (f : IncidenceAlgebra R[X] α) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b → (f a b).natDegree ≤ relRank a b

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsGradeBounded`. -/
lemma isGradeBounded_def (f : IncidenceAlgebra R[X] α) :
    IsGradeBounded f = (∀ ⦃a b : α⦄, a ≤ b → (f a b).natDegree ≤ relRank a b) := by
  rw [IsGradeBounded]

/-- Characterization of `PaperLib.IncidenceAlgebra.IsGradeBounded` by interval-wise degree
bounds. -/
@[grind =]
lemma isGradeBounded_iff {f : IncidenceAlgebra R[X] α} :
    IsGradeBounded f ↔ ∀ ⦃a b : α⦄, a ≤ b → (f a b).natDegree ≤ relRank a b := by
  rw [IsGradeBounded]

/-- Every entry $f(a, b)$ with $a \le b$ of a grade-bounded element has `natDegree` at most
`relRank a b`. -/
lemma IsGradeBounded.natDegree_le {f : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f)
    {a b : α} (hab : a ≤ b) : (f a b).natDegree ≤ relRank a b := hf hab

/-- The zero incidence algebra element is grade-bounded. -/
lemma IsGradeBounded.zero : IsGradeBounded (0 : IncidenceAlgebra R[X] α) :=
  fun _ _ _ ↦ by simp [_root_.IncidenceAlgebra.zero_apply]

/-- The multiplicative identity of $I(\alpha, R[X])$ is grade-bounded. -/
lemma IsGradeBounded.one [DecidableEq α] : IsGradeBounded (1 : IncidenceAlgebra R[X] α) := by
  intro a b _
  rw [_root_.IncidenceAlgebra.one_apply]
  split_ifs <;> simp

/-- Grade-bounded elements are closed under addition. -/
lemma IsGradeBounded.add {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradeBounded f) (hg : IsGradeBounded g) : IsGradeBounded (f + g) :=
  fun _ _ hab ↦ (Polynomial.natDegree_add_le _ _).trans (max_le (hf hab) (hg hab))

/-- Grade-bounded elements are closed under convolution multiplication. -/
lemma IsGradeBounded.mul [LocallyFiniteOrder α] {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradeBounded f) (hg : IsGradeBounded g) : IsGradeBounded (f * g) := by
  intro a b _
  rw [_root_.IncidenceAlgebra.mul_apply]
  refine natDegree_sum_le_of_forall_le (Icc a b) (fun x ↦ f a x * g x b) (relRank a b)
    fun x hx ↦ ?_
  obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
  calc
    (f a x * g x b).natDegree ≤ (f a x).natDegree + (g x b).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ relRank a x + relRank x b := Nat.add_le_add (hf hax) (hg hxb)
    _ = relRank a b := relRank_add_relRank hax hxb

/-- The zeta function $\zeta \in I(\alpha, R[X])$ is grade-bounded. -/
lemma IsGradeBounded.zeta [DecidableLE α] :
    IsGradeBounded (zeta R[X] : IncidenceAlgebra R[X] α) := by
  intro a b hab
  rw [zeta_of_le hab, Polynomial.natDegree_one]
  exact Nat.zero_le _

/-- The rank-weighted zeta function $\zeta_X \in I(\alpha, R[X])$ is grade-bounded. -/
lemma IsGradeBounded.rankZeta [DecidableLE α] : IsGradeBounded (rankZeta R α) := by
  intro a b hab
  rw [rankZeta_of_le hab]
  exact Polynomial.natDegree_X_pow_le (relRank a b)

end GradedPolynomialSemiring

section GradedPolynomialRing
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

/-- Grade-bounded elements are closed under negation. -/
lemma IsGradeBounded.neg {f : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) :
    IsGradeBounded (-f) := by
  intro a b hab
  rw [_root_.IncidenceAlgebra.neg_apply, Polynomial.natDegree_neg]
  exact hf hab

/-- Grade-bounded elements are closed under subtraction. -/
lemma IsGradeBounded.sub {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradeBounded f) (hg : IsGradeBounded g) : IsGradeBounded (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Unitriangular inversion preserves grade-boundedness. -/
theorem IsGradeBounded.unitriangularInv [LocallyFiniteOrder α] [DecidableEq α]
    {f : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) :
    IsGradeBounded (IncidenceAlgebra.unitriangularInv f) := by
  intro a b hab
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · simp
    · rw [unitriangularInv_eq_neg_sum_Ico_of_ne f hne, Polynomial.natDegree_neg]
      refine natDegree_sum_le_of_forall_le (Ico a b)
        (fun x ↦ IncidenceAlgebra.unitriangularInv f a x * f x b) (relRank a b) fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := mem_Ico.1 hx
      have hcard : #(Icc a x) < n := by
        rw [← hn]
        exact card_lt_card (Icc_ssubset_Icc_right hab le_rfl hxb)
      calc
        (IncidenceAlgebra.unitriangularInv f a x * f x b).natDegree ≤
            (IncidenceAlgebra.unitriangularInv f a x).natDegree + (f x b).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ relRank a x + relRank x b :=
          Nat.add_le_add (ih #(Icc a x) hcard hax rfl) (hf hxb.le)
        _ = relRank a b := relRank_add_relRank hax hxb.le

/-- The Möbius function $\mu \in I(\alpha, R[X])$ is grade-bounded. -/
lemma IsGradeBounded.mu [LocallyFiniteOrder α] [DecidableEq α] :
    IsGradeBounded (mu R[X] : IncidenceAlgebra R[X] α) := by
  classical
  rw [← unitriangularInv_zeta]
  exact IsGradeBounded.zeta.unitriangularInv

end GradedPolynomialRing

section GradedSubring
variable (R α : Type*) [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- The subring of grade-bounded elements in $I(\alpha, R[X])$. -/
noncomputable def gradedSubring : Subring (IncidenceAlgebra R[X] α) where
  carrier := {f | IsGradeBounded f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := IsGradeBounded.one
  add_mem' hf hg := hf.add hg
  zero_mem' := IsGradeBounded.zero
  neg_mem' hf := hf.neg

variable {R α}

/-- Membership in `PaperLib.IncidenceAlgebra.gradedSubring` is equivalent to
`PaperLib.IncidenceAlgebra.IsGradeBounded`. -/
@[simp, grind =]
lemma mem_gradedSubring_iff {f : IncidenceAlgebra R[X] α} :
    f ∈ gradedSubring R α ↔ IsGradeBounded f := by
  rw [gradedSubring]
  rfl

end GradedSubring

section GradeReflectSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [GradeOrder ℤ α]

private lemma reflect_sum {ι : Type*} (s : Finset ι) (p : ι → R[X]) (N : ℕ) :
    (∑ x ∈ s, p x).reflect N = ∑ x ∈ s, (p x).reflect N := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [sum_cons, Polynomial.reflect_add, ih, sum_cons]

/-- Interval-by-interval polynomial reflection
$(f^{\mathrm{ref}})(a, b) = \mathrm{reflect}_{\mathrm{relRank}(a, b)}(f(a, b))$ on
$I(\alpha, R[X])$. -/
noncomputable def gradeReflect (f : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α where
  toFun a b := (f a b).reflect (relRank a b)
  eq_zero_of_not_le' a b hab := by rw [apply_eq_zero_of_not_le hab, Polynomial.reflect_zero]

/-- Function-level unfolding equation for `PaperLib.IncidenceAlgebra.gradeReflect`. -/
lemma gradeReflect_def (f : IncidenceAlgebra R[X] α) :
    ⇑(gradeReflect f) = fun a b ↦ (f a b).reflect (relRank a b) := by
  ext a b
  rw [gradeReflect, coe_mk]

/-- Evaluation formula for `PaperLib.IncidenceAlgebra.gradeReflect`. -/
@[simp, grind =]
lemma gradeReflect_apply (f : IncidenceAlgebra R[X] α) (a b : α) :
    gradeReflect f a b = (f a b).reflect (relRank a b) := by rw [gradeReflect, coe_mk]

/-- Grade reflection is an involution on $I(\alpha, R[X])$. -/
@[simp]
lemma gradeReflect_gradeReflect (f : IncidenceAlgebra R[X] α) :
    gradeReflect (gradeReflect f) = f := by
  ext a b; simp

/-- Grade reflection maps $0$ to $0$. -/
@[simp]
lemma gradeReflect_zero : gradeReflect (0 : IncidenceAlgebra R[X] α) = 0 := by
  ext a b; simp [_root_.IncidenceAlgebra.zero_apply]

/-- Grade reflection maps $1$ to $1$. -/
@[simp]
lemma gradeReflect_one [DecidableEq α] : gradeReflect (1 : IncidenceAlgebra R[X] α) = 1 := by
  ext a b
  rw [gradeReflect_apply, _root_.IncidenceAlgebra.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Grade reflection commutes with addition. -/
@[simp]
lemma gradeReflect_add (f g : IncidenceAlgebra R[X] α) :
    gradeReflect (f + g) = gradeReflect f + gradeReflect g := by
  ext a b; simp [_root_.IncidenceAlgebra.add_apply]

/-- Grade reflection maps $\zeta$ to $\zeta_X$. -/
@[simp]
lemma gradeReflect_zeta [DecidableLE α] :
    gradeReflect (zeta R[X] : IncidenceAlgebra R[X] α) = rankZeta R α := by
  ext a b hab; simp [hab]

/-- Grade reflection maps $\zeta_X$ to $\zeta$. -/
@[simp]
lemma gradeReflect_rankZeta [DecidableLE α] : gradeReflect (rankZeta R α) = zeta R[X] := by
  rw [← gradeReflect_zeta, gradeReflect_gradeReflect]

/-- Grade reflection preserves grade-boundedness. -/
lemma IsGradeBounded.gradeReflect {f : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) :
    IsGradeBounded (IncidenceAlgebra.gradeReflect f) := by
  intro a b hab
  rw [gradeReflect_apply]
  exact Polynomial.natDegree_reflect_le.trans (max_le le_rfl (hf hab))

/-- Grade reflection preserves unitriangularity. -/
lemma IsUnitriangular.gradeReflect {f : IncidenceAlgebra R[X] α} (hf : IsUnitriangular f) :
    IsUnitriangular (IncidenceAlgebra.gradeReflect f) := by
  intro a
  rw [gradeReflect_apply, hf a, relRank_self, Polynomial.reflect_one, pow_zero]

/-- Grade reflection is multiplicative on grade-bounded elements of $I(\alpha, R[X])$. -/
theorem IsGradeBounded.gradeReflect_mul [LocallyFiniteOrder α]
    {f g : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) (hg : IsGradeBounded g) :
    IncidenceAlgebra.gradeReflect (f * g) =
      IncidenceAlgebra.gradeReflect f * IncidenceAlgebra.gradeReflect g := by
  refine _root_.IncidenceAlgebra.ext fun a b _ ↦ ?_
  rw [gradeReflect_apply, _root_.IncidenceAlgebra.mul_apply,
    reflect_sum (Icc a b) (fun x ↦ f a x * g x b), _root_.IncidenceAlgebra.mul_apply]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
  rw [← relRank_add_relRank hax hxb, Polynomial.reflect_mul (f a x) (g x b) (hf hax) (hg hxb),
    gradeReflect_apply, gradeReflect_apply]

end GradeReflectSemiring

section GradeReflectRing
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

/-- Grade reflection commutes with negation. -/
@[simp]
lemma gradeReflect_neg (f : IncidenceAlgebra R[X] α) : gradeReflect (-f) = -gradeReflect f := by
  ext a b; simp [_root_.IncidenceAlgebra.neg_apply]

/-- Grade reflection commutes with subtraction. -/
@[simp]
lemma gradeReflect_sub (f g : IncidenceAlgebra R[X] α) :
    gradeReflect (f - g) = gradeReflect f - gradeReflect g := by
  ext a b; simp [_root_.IncidenceAlgebra.sub_apply]

/-- Grade reflection commutes with unitriangular inversion on grade-bounded elements. -/
theorem IsGradeBounded.gradeReflect_unitriangularInv [LocallyFiniteOrder α] [DecidableEq α]
    {f : IncidenceAlgebra R[X] α} (hf : IsGradeBounded f) :
    IncidenceAlgebra.gradeReflect (IncidenceAlgebra.unitriangularInv f) =
      IncidenceAlgebra.unitriangularInv (IncidenceAlgebra.gradeReflect f) := by
  refine _root_.IncidenceAlgebra.ext fun a b hab ↦ ?_
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain rfl | hne := eq_or_ne a b
    · simp
    · rw [gradeReflect_apply, unitriangularInv_eq_neg_sum_Ico_of_ne f hne,
        unitriangularInv_eq_neg_sum_Ico_of_ne (IncidenceAlgebra.gradeReflect f) hne,
        Polynomial.reflect_neg,
        reflect_sum (Ico a b) (fun x ↦ IncidenceAlgebra.unitriangularInv f a x * f x b)]
      congr 1
      apply sum_congr rfl
      intro x hx
      obtain ⟨hax, hxb⟩ := mem_Ico.1 hx
      have hcard : #(Icc a x) < n := by
        rw [← hn]
        exact card_lt_card (Icc_ssubset_Icc_right hab le_rfl hxb)
      rw [← relRank_add_relRank hax hxb.le,
        Polynomial.reflect_mul (IncidenceAlgebra.unitriangularInv f a x) (f x b)
          (hf.unitriangularInv hax) (hf hxb.le),
        ← gradeReflect_apply (IncidenceAlgebra.unitriangularInv f) a x,
        ih #(Icc a x) hcard x hax rfl, gradeReflect_apply]

end GradeReflectRing

section GradedSubringReflectEquiv
variable (R α : Type*) [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- Grade reflection as an involutive ring automorphism of
`PaperLib.IncidenceAlgebra.gradedSubring`. -/
noncomputable def gradedSubringReflectEquiv : gradedSubring R α ≃+* gradedSubring R α where
  toFun x := ⟨gradeReflect x.val, x.property.gradeReflect⟩
  invFun x := ⟨gradeReflect x.val, x.property.gradeReflect⟩
  left_inv x := Subtype.ext (gradeReflect_gradeReflect x.val)
  right_inv x := Subtype.ext (gradeReflect_gradeReflect x.val)
  map_mul' x y := Subtype.ext (x.property.gradeReflect_mul y.property)
  map_add' x y := Subtype.ext (gradeReflect_add x.val y.val)

variable {R α}

/-- Coercion of `PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv` agrees with
`PaperLib.IncidenceAlgebra.gradeReflect`. -/
@[simp]
lemma gradedSubringReflectEquiv_apply_coe (x : gradedSubring R α) :
    (gradedSubringReflectEquiv R α x : IncidenceAlgebra R[X] α) =
      gradeReflect (x : IncidenceAlgebra R[X] α) := by
  rw [gradedSubringReflectEquiv]
  rfl

/-- `PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv` equals its own inverse ring
equivalence. -/
@[simp]
lemma gradedSubringReflectEquiv_symm_eq :
    (gradedSubringReflectEquiv R α).symm = gradedSubringReflectEquiv R α := by
  ext x : 2
  simp [gradedSubringReflectEquiv]

/-- `PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv` is involutive on elements of
`gradedSubring R α`. -/
@[simp]
lemma gradedSubringReflectEquiv_apply_apply (x : gradedSubring R α) :
    gradedSubringReflectEquiv R α (gradedSubringReflectEquiv R α x) = x :=
  Subtype.ext (gradeReflect_gradeReflect x.val)

/-- Self-composition of `PaperLib.IncidenceAlgebra.gradedSubringReflectEquiv` is the identity ring
equivalence. -/
@[simp]
lemma gradedSubringReflectEquiv_trans_self :
    (gradedSubringReflectEquiv R α).trans (gradedSubringReflectEquiv R α) =
      RingEquiv.refl (gradedSubring R α) := by
  ext x : 1
  exact gradedSubringReflectEquiv_apply_apply x

end GradedSubringReflectEquiv

section GradePalindromicSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [GradeOrder ℤ α]

/-- An element $f \in I(\alpha, R[X])$ is grade-palindromic if it is grade-bounded and invariant
under grade reflection. -/
def IsGradePalindromic (f : IncidenceAlgebra R[X] α) : Prop :=
  IsGradeBounded f ∧ gradeReflect f = f

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsGradePalindromic`. -/
lemma isGradePalindromic_def (f : IncidenceAlgebra R[X] α) :
    IsGradePalindromic f = (IsGradeBounded f ∧ gradeReflect f = f) := by rw [IsGradePalindromic]

/-- Characterization of `PaperLib.IncidenceAlgebra.IsGradePalindromic` by grade-boundedness and
reflection invariance. -/
@[simp, grind =]
lemma isGradePalindromic_iff {f : IncidenceAlgebra R[X] α} :
    IsGradePalindromic f ↔ IsGradeBounded f ∧ gradeReflect f = f := by rw [IsGradePalindromic]

/-- Every grade-palindromic element is grade-bounded. -/
lemma IsGradePalindromic.isGradeBounded {f : IncidenceAlgebra R[X] α}
    (hf : IsGradePalindromic f) : IsGradeBounded f := hf.1

/-- Every grade-palindromic element is fixed by `PaperLib.IncidenceAlgebra.gradeReflect`. -/
lemma IsGradePalindromic.gradeReflect_eq {f : IncidenceAlgebra R[X] α}
    (hf : IsGradePalindromic f) : gradeReflect f = f := hf.2

/-- The zero incidence algebra element is grade-palindromic. -/
lemma IsGradePalindromic.zero : IsGradePalindromic (0 : IncidenceAlgebra R[X] α) :=
  ⟨.zero, gradeReflect_zero⟩

/-- The multiplicative identity of $I(\alpha, R[X])$ is grade-palindromic. -/
lemma IsGradePalindromic.one [DecidableEq α] : IsGradePalindromic (1 : IncidenceAlgebra R[X] α) :=
  ⟨.one, gradeReflect_one⟩

/-- Grade-palindromic elements are closed under addition. -/
lemma IsGradePalindromic.add {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradePalindromic f) (hg : IsGradePalindromic g) : IsGradePalindromic (f + g) :=
  ⟨hf.1.add hg.1, by rw [gradeReflect_add, hf.2, hg.2]⟩

/-- Grade-palindromic elements are closed under convolution multiplication. -/
lemma IsGradePalindromic.mul [LocallyFiniteOrder α] {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradePalindromic f) (hg : IsGradePalindromic g) : IsGradePalindromic (f * g) :=
  ⟨hf.1.mul hg.1, by rw [hf.1.gradeReflect_mul hg.1, hf.2, hg.2]⟩

/-- The symmetrized zeta function $\zeta + \zeta_X$ is grade-palindromic. -/
lemma isGradePalindromic_zeta_add_rankZeta [DecidableLE α] :
    IsGradePalindromic (zeta R[X] + rankZeta R α) :=
  ⟨IsGradeBounded.zeta.add IsGradeBounded.rankZeta, by
    rw [gradeReflect_add, gradeReflect_zeta, gradeReflect_rankZeta, add_comm]⟩

end GradePalindromicSemiring

section GradePalindromicRing
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

/-- Grade-palindromic elements are closed under negation. -/
lemma IsGradePalindromic.neg {f : IncidenceAlgebra R[X] α} (hf : IsGradePalindromic f) :
    IsGradePalindromic (-f) := ⟨hf.1.neg, by rw [gradeReflect_neg, hf.2]⟩

/-- Grade-palindromic elements are closed under subtraction. -/
lemma IsGradePalindromic.sub {f g : IncidenceAlgebra R[X] α}
    (hf : IsGradePalindromic f) (hg : IsGradePalindromic g) : IsGradePalindromic (f - g) :=
  ⟨hf.1.sub hg.1, by rw [gradeReflect_sub, hf.2, hg.2]⟩

/-- Unitriangular inversion preserves grade-palindromicity. -/
theorem IsGradePalindromic.unitriangularInv [LocallyFiniteOrder α] [DecidableEq α]
    {f : IncidenceAlgebra R[X] α} (hf : IsGradePalindromic f) :
    IsGradePalindromic (IncidenceAlgebra.unitriangularInv f) :=
  ⟨hf.1.unitriangularInv, by rw [hf.1.gradeReflect_unitriangularInv, hf.2]⟩

end GradePalindromicRing

section GradeSeparationWitnesses
variable {R : Type*} [Semiring R] [Nontrivial R]

/-- Over a nontrivial semiring $R$, $(X : R[X]) \cdot \zeta \in I(\mathbb{N}, R[X])$ is not
grade-bounded. -/
theorem not_isGradeBounded_X_smul_zeta_nat :
    ¬ IsGradeBounded ((Polynomial.X : R[X]) • (zeta R[X] : IncidenceAlgebra R[X] ℕ)) := by
  intro h
  have h0 := h (le_rfl : (0 : ℕ) ≤ 0)
  rw [constSMul_apply, zeta_of_le le_rfl, smul_eq_mul, mul_one, Polynomial.natDegree_X,
    relRank_self] at h0
  omega

/-- Over a nontrivial semiring $R$, $\zeta \in I(\mathbb{N}, R[X])$ is grade-bounded and
unitriangular, yet not grade-palindromic. -/
theorem not_isGradePalindromic_zeta_nat :
    ¬ IsGradePalindromic (zeta R[X] : IncidenceAlgebra R[X] ℕ) := by
  intro h
  have h01 := congrFun (DFunLike.congr_fun h.gradeReflect_eq 0) 1
  have hrk : relRank (0 : ℕ) 1 = 1 := relRank_eq_one_of_covBy (Order.covBy_iff_add_one_eq.2 rfl)
  rw [gradeReflect_zeta, rankZeta_of_le (Nat.zero_le 1), hrk, pow_one,
    zeta_of_le (Nat.zero_le 1)] at h01
  have hdeg := congrArg Polynomial.natDegree h01
  rw [Polynomial.natDegree_X, Polynomial.natDegree_one] at hdeg
  omega

/-- Over a nontrivial semiring $R$, $I(\mathbb{N}, R[X])$ contains both grade-bounded and
non-grade-bounded elements. -/
theorem exists_isGradeBounded_and_not_isGradeBounded_nat :
    ∃ f g : IncidenceAlgebra R[X] ℕ, IsGradeBounded f ∧ ¬ IsGradeBounded g :=
  ⟨zeta R[X], (Polynomial.X : R[X]) • zeta R[X],
    IsGradeBounded.zeta, not_isGradeBounded_X_smul_zeta_nat⟩

/-- Over a nontrivial semiring $R$, $I(\mathbb{N}, R[X])$ contains both grade-palindromic and
non-grade-palindromic grade-bounded elements. -/
theorem exists_isGradePalindromic_and_not_isGradePalindromic_nat :
    ∃ f g : IncidenceAlgebra R[X] ℕ, IsGradePalindromic f ∧ ¬ IsGradePalindromic g :=
  ⟨zeta R[X] + rankZeta R ℕ, zeta R[X],
    isGradePalindromic_zeta_add_rankZeta, not_isGradePalindromic_zeta_nat⟩

/-- Over a nontrivial semiring $R$, $I(\mathbb{N}, R[X])$ admits elements strictly separating
grade-palindromic, grade-bounded, and general polynomial incidence algebra elements. -/
theorem exists_gradePalindromic_and_not_gradePalindromic_and_not_gradeBounded_nat :
    ∃ f g h : IncidenceAlgebra R[X] ℕ,
      IsGradePalindromic f ∧
      (IsGradeBounded g ∧ ¬ IsGradePalindromic g) ∧
      ¬ IsGradeBounded h :=
  ⟨zeta R[X] + rankZeta R ℕ, zeta R[X], (Polynomial.X : R[X]) • zeta R[X],
    isGradePalindromic_zeta_add_rankZeta,
    ⟨IsGradeBounded.zeta, not_isGradePalindromic_zeta_nat⟩,
    not_isGradeBounded_X_smul_zeta_nat⟩

end GradeSeparationWitnesses

end PaperLib.IncidenceAlgebra
end
