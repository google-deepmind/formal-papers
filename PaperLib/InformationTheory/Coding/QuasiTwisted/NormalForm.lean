module

public import PaperLib.InformationTheory.Coding.QuasiTwisted.CRT
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree

/-!
# Monic Polynomial GCD/LCM and Lally–Fitzpatrick Normal Form for Index-2 Quasi-Twisted Codes

Canonical monic polynomial normalization, GCD, and LCM over a field `F`, together with the
Lally–Fitzpatrick upper-triangular two-generator normal form, exact dimension formula, and
squarefree divisibility criterion for index-2 quasi-twisted codes, proved under standard Lean
axioms and extending `PaperLib.InformationTheory.Coding.QuasiTwisted.CRT`:

1. Monic normalization (`InformationTheory.polyNormalize`, `InformationTheory.polyGcd`,
   `InformationTheory.polyLcm`) over any field `F` without `[DecidableEq F]` binders, plus
   squarefree product divisibility lemmas.
2. Upper-triangular two-generator submodules (`InformationTheory.qtIndexTwoSubmodule`), normal-form
   predicate (`InformationTheory.IsIndexTwoQTNormalForm`), existence of monic normal-form
   generators (`InformationTheory.exists_isIndexTwoQTNormalForm_of_isQuasiTwistedCode`), exact
   dimension `2 * m - g₁₁.natDegree - g₂₂.natDegree`, and squarefree divisibility equivalence
   `g₁₁ * g₂₂ ∣ P * g₁₂ ↔ polyGcd g₁₁ g₂₂ ∣ g₁₂`.
3. Concrete ternary index-2 quasi-cyclic examples verifying normal-form inhabitation and exact
   dimension.

## Main declarations

* `InformationTheory.polyNormalize`, `InformationTheory.polyGcd`, `InformationTheory.polyLcm`,
  `InformationTheory.polyGcd_mul_polyLcm`.
* `InformationTheory.squarefree_of_irreducible_prod`,
  `InformationTheory.irreducible_dvd_polyLcm_iff`,
  `InformationTheory.irreducible_dvd_div_iff_not_dvd`,
  `InformationTheory.irreducible_dvd_div_polyGcd_iff`,
  `InformationTheory.eq_of_monic_of_dvd_prod_of_forall_iff`,
  `InformationTheory.polyGcd_eq_one_iff_forall_of_dvd_prod`.
* `InformationTheory.qtIndexTwoSubmodule`, `InformationTheory.IsIndexTwoQTNormalForm`,
  `InformationTheory.finrank_submodule_indexTwo_pair`,
  `InformationTheory.finrank_qtCodeOfSubmodule_indexTwo_pair`,
  `InformationTheory.exists_isIndexTwoQTNormalForm_of_submodule_of_ne_zero`,
  `InformationTheory.exists_isIndexTwoQTNormalForm_of_isQuasiTwistedCode`,
  `InformationTheory.mul_dvd_mul_of_polyGcd_dvd`,
  `InformationTheory.polyGcd_dvd_of_mul_dvd_mul_of_squarefree`,
  `InformationTheory.mul_dvd_mul_iff_polyGcd_dvd_of_squarefree`.
* `InformationTheory.ternaryIndexTwoQCCode`, `InformationTheory.finrank_ternaryIndexTwoQCCode`,
  `InformationTheory.isQuasiCyclicCode_ternaryIndexTwoQCCode`.

## References

* Kanat Abdukhalikov, Duy Ho, San Ling, Gyanendra K. Verma, *Linear Complementary Pairs of
  Quasi-Cyclic and Quasi-Twisted Codes*, arXiv:2504.15231 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial TauCeti

namespace InformationTheory

/-! ### Canonical monic polynomial normalization, GCD, and LCM -/

section PolyGcdLcm

/-- Canonical monic normalization of `p : F[X]`: `0` if `p = 0`, else `p * C p.leadingCoeff⁻¹`. -/
noncomputable def polyNormalize {F : Type*} [Field F] (p : F[X]) : F[X] := by
  classical exact if p = 0 then 0 else p * C p.leadingCoeff⁻¹

/-- Defining equation for `polyNormalize`. -/
theorem polyNormalize_def {F : Type*} [Field F] (p : F[X]) :
    polyNormalize p = by classical exact if p = 0 then 0 else p * C p.leadingCoeff⁻¹ := (rfl)

@[simp]
theorem polyNormalize_zero {F : Type*} [Field F] : polyNormalize (0 : F[X]) = 0 := by
  classical rw [polyNormalize_def]; simp

/-- Normalization of a nonzero polynomial scales by `C p.leadingCoeff⁻¹`. -/
theorem polyNormalize_of_ne_zero {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    polyNormalize p = p * C p.leadingCoeff⁻¹ := by
  classical rw [polyNormalize_def]; simp [hp]

@[simp]
theorem polyNormalize_eq_zero_iff {F : Type*} [Field F] {p : F[X]} :
    polyNormalize p = 0 ↔ p = 0 := by
  by_cases hp : p = 0; · rw [hp, polyNormalize_zero]
  rw [polyNormalize_of_ne_zero hp]
  exact ⟨(absurd · (mul_ne_zero hp (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))))),
    (absurd · hp)⟩

/-- Normalization of a nonzero polynomial is monic. -/
theorem monic_polyNormalize {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    (polyNormalize p).Monic := by
  rw [polyNormalize_of_ne_zero hp]; exact monic_mul_leadingCoeff_inv hp

/-- `polyNormalize p` is associated to `p`. -/
theorem associated_polyNormalize {F : Type*} [Field F] (p : F[X]) :
    Associated (polyNormalize p) p := by
  by_cases hp : p = 0; · rw [hp, polyNormalize_zero]
  rw [polyNormalize_of_ne_zero hp]
  exact associated_of_dvd_dvd ⟨C p.leadingCoeff, by
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp), C_1, mul_one]⟩
    (dvd_mul_right p _)

@[simp]
theorem polyNormalize_dvd_iff {F : Type*} [Field F] {p q : F[X]} :
    polyNormalize p ∣ q ↔ p ∣ q := (associated_polyNormalize p).dvd_iff_dvd_left

@[simp]
theorem dvd_polyNormalize_iff {F : Type*} [Field F] {p q : F[X]} :
    p ∣ polyNormalize q ↔ p ∣ q := (associated_polyNormalize q).dvd_iff_dvd_right

/-- A monic polynomial is fixed by `polyNormalize`. -/
theorem polyNormalize_eq_self_of_monic {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    polyNormalize p = p := by
  rw [polyNormalize_of_ne_zero hp.ne_zero, hp.leadingCoeff, inv_one, C_1, mul_one]

@[simp]
theorem polyNormalize_one {F : Type*} [Field F] : polyNormalize (1 : F[X]) = 1 :=
  polyNormalize_eq_self_of_monic monic_one

@[simp]
theorem polyNormalize_polyNormalize {F : Type*} [Field F] (p : F[X]) :
    polyNormalize (polyNormalize p) = polyNormalize p := by
  by_cases hp : p = 0; · simp [hp]
  exact polyNormalize_eq_self_of_monic (monic_polyNormalize hp)

/-- Canonical monic greatest common divisor of two polynomials over a field `F`. -/
noncomputable def polyGcd {F : Type*} [Field F] (p q : F[X]) : F[X] := by
  classical exact polyNormalize (EuclideanDomain.gcd p q)

/-- Defining equation for `polyGcd`. -/
theorem polyGcd_def {F : Type*} [Field F] (p q : F[X]) :
    polyGcd p q = by classical exact polyNormalize (EuclideanDomain.gcd p q) := (rfl)

/-- `polyGcd p q` is monic whenever at least one of `p` or `q` is nonzero. -/
theorem monic_polyGcd {F : Type*} [Field F] {p q : F[X]} (h : p ≠ 0 ∨ q ≠ 0) :
    (polyGcd p q).Monic := by
  classical
  rw [polyGcd_def]
  exact monic_polyNormalize fun h0 ↦ by
    rw [EuclideanDomain.gcd_eq_zero_iff] at h0; exact h.elim (· h0.1) (· h0.2)

@[simp]
theorem polyGcd_eq_zero_iff {F : Type*} [Field F] {p q : F[X]} :
    polyGcd p q = 0 ↔ p = 0 ∧ q = 0 := by
  classical rw [polyGcd_def, polyNormalize_eq_zero_iff, EuclideanDomain.gcd_eq_zero_iff]

/-- `polyGcd p q` divides `p`. -/
theorem polyGcd_dvd_left {F : Type*} [Field F] (p q : F[X]) : polyGcd p q ∣ p := by
  classical rw [polyGcd_def, polyNormalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_left p q

/-- `polyGcd p q` divides `q`. -/
theorem polyGcd_dvd_right {F : Type*} [Field F] (p q : F[X]) : polyGcd p q ∣ q := by
  classical rw [polyGcd_def, polyNormalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_right p q

/-- Any common divisor of `p` and `q` divides `polyGcd p q`. -/
theorem dvd_polyGcd {F : Type*} [Field F] {p q r : F[X]} (hrp : r ∣ p) (hrq : r ∣ q) :
    r ∣ polyGcd p q := by
  classical rw [polyGcd_def, dvd_polyNormalize_iff]; exact EuclideanDomain.dvd_gcd hrp hrq

@[simp]
theorem dvd_polyGcd_iff {F : Type*} [Field F] {p q r : F[X]} :
    r ∣ polyGcd p q ↔ r ∣ p ∧ r ∣ q :=
  ⟨fun h ↦ ⟨h.trans (polyGcd_dvd_left p q), h.trans (polyGcd_dvd_right p q)⟩,
   fun h ↦ dvd_polyGcd h.1 h.2⟩

@[simp]
theorem polyGcd_zero_left {F : Type*} [Field F] (p : F[X]) :
    polyGcd 0 p = polyNormalize p := by classical rw [polyGcd_def, EuclideanDomain.gcd_zero_left]

@[simp]
theorem polyGcd_zero_right {F : Type*} [Field F] (p : F[X]) :
    polyGcd p 0 = polyNormalize p := by classical rw [polyGcd_def, EuclideanDomain.gcd_zero_right]

/-- Uniqueness characterization of `polyGcd`. -/
theorem polyGcd_eq_of_monic {F : Type*} [Field F] {p q g : F[X]} (hg : g.Monic)
    (hgp : g ∣ p) (hgq : g ∣ q) (hdvd : ∀ d, d ∣ p → d ∣ q → d ∣ g) : polyGcd p q = g := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0
    have h := Polynomial.natDegree_le_of_dvd
      (hdvd (X * g) (h0.1 ▸ dvd_zero _) (h0.2 ▸ dvd_zero _)) hg.ne_zero
    rw [monic_X.natDegree_mul' hg.ne_zero, natDegree_X] at h; omega
  exact eq_of_monic_of_associated (monic_polyGcd hne) hg (associated_of_dvd_dvd
    (hdvd _ (polyGcd_dvd_left p q) (polyGcd_dvd_right p q)) (dvd_polyGcd hgp hgq))

@[simp]
theorem polyGcd_one_left {F : Type*} [Field F] (p : F[X]) : polyGcd 1 p = 1 :=
  polyGcd_eq_of_monic monic_one (one_dvd 1) (one_dvd p) fun _ h _ ↦ h

@[simp]
theorem polyGcd_one_right {F : Type*} [Field F] (p : F[X]) : polyGcd p 1 = 1 :=
  polyGcd_eq_of_monic monic_one (one_dvd p) (one_dvd 1) fun _ _ h ↦ h

/-- `polyGcd p p = polyNormalize p`. -/
theorem polyGcd_self {F : Type*} [Field F] (p : F[X]) : polyGcd p p = polyNormalize p := by
  by_cases hp : p = 0; · rw [hp, polyGcd_zero_left]
  exact polyGcd_eq_of_monic (monic_polyNormalize hp) (polyNormalize_dvd_iff.mpr dvd_rfl)
    (polyNormalize_dvd_iff.mpr dvd_rfl) fun _ h _ ↦ dvd_polyNormalize_iff.mpr h

/-- Commutativity of `polyGcd`. -/
theorem polyGcd_comm {F : Type*} [Field F] (p q : F[X]) : polyGcd p q = polyGcd q p := by
  by_cases h : p = 0 ∧ q = 0; · rw [h.1, h.2]
  exact polyGcd_eq_of_monic (monic_polyGcd (not_and_or.mp h).symm)
    (polyGcd_dvd_right q p) (polyGcd_dvd_left q p) fun _ hp hq ↦ dvd_polyGcd hq hp

/-- For a monic polynomial `p`, `polyGcd p q = p` if and only if `p ∣ q`. -/
theorem polyGcd_eq_left_iff {F : Type*} [Field F] {p q : F[X]} (hp : p.Monic) :
    polyGcd p q = p ↔ p ∣ q :=
  ⟨fun h ↦ h ▸ polyGcd_dvd_right p q, fun h ↦ polyGcd_eq_of_monic hp dvd_rfl h fun _ hd _ ↦ hd⟩

/-- `polyGcd p q = 1` if and only if `p` and `q` are coprime. -/
theorem polyGcd_eq_one_iff_isCoprime {F : Type*} [Field F] {p q : F[X]} :
    polyGcd p q = 1 ↔ IsCoprime p q := by
  classical rw [polyGcd_def, ← EuclideanDomain.gcd_isUnit_iff]
  exact ⟨fun h ↦ (associated_polyNormalize _).isUnit_iff.mp (h ▸ isUnit_one), fun h ↦
    eq_of_monic_of_associated (monic_polyNormalize h.ne_zero) monic_one
      ((associated_polyNormalize _).trans (associated_one_iff_isUnit.mpr h))⟩

/-- Dividing two polynomials (not both zero) by `polyGcd p q` yields coprime quotients. -/
theorem polyGcd_div_coprime {F : Type*} [Field F] {p q : F[X]} (h : p ≠ 0 ∨ q ≠ 0) :
    IsCoprime (p / polyGcd p q) (q / polyGcd p q) := by
  set g := polyGcd p q; have hg_ne := (monic_polyGcd h).ne_zero
  have hp_eq := EuclideanDomain.mul_div_cancel' hg_ne (polyGcd_dvd_left p q)
  have hq_eq := EuclideanDomain.mul_div_cancel' hg_ne (polyGcd_dvd_right p q)
  have hne' : p / g ≠ 0 ∨ q / g ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0; rw [h0.1, mul_zero] at hp_eq; rw [h0.2, mul_zero] at hq_eq
    exact h.elim (· hp_eq.symm) (· hq_eq.symm)
  have hdvd : polyGcd (p / g) (q / g) ∣ 1 := (mul_dvd_mul_iff_left hg_ne).mp (by
    rw [mul_one]; exact dvd_polyGcd ((mul_dvd_mul_left g (polyGcd_dvd_left _ _)).trans
      (dvd_of_eq hp_eq)) ((mul_dvd_mul_left g (polyGcd_dvd_right _ _)).trans (dvd_of_eq hq_eq)))
  exact polyGcd_eq_one_iff_isCoprime.mp
    ((monic_polyGcd hne').eq_one_of_isUnit (isUnit_of_dvd_one hdvd))

/-- Factoring a common multiplier out of `polyGcd`. -/
theorem polyGcd_mul_left {F : Type*} [Field F] (r p q : F[X]) :
    polyGcd (r * p) (r * q) = polyNormalize r * polyGcd p q := by
  by_cases hr : r = 0; · simp [hr]
  by_cases hpq : p = 0 ∧ q = 0; · simp [hpq.1, hpq.2]
  refine polyGcd_eq_of_monic ((monic_polyNormalize hr).mul (monic_polyGcd (not_and_or.mp hpq)))
    (mul_dvd_mul (polyNormalize_dvd_iff.mpr dvd_rfl) (polyGcd_dvd_left p q))
    (mul_dvd_mul (polyNormalize_dvd_iff.mpr dvd_rfl) (polyGcd_dvd_right p q)) fun d h1 h2 ↦ by
    classical
    have hbez : r * EuclideanDomain.gcd p q =
        (r * p) * EuclideanDomain.gcdA p q + (r * q) * EuclideanDomain.gcdB p q := by
      rw [EuclideanDomain.gcd_eq_gcd_ab p q]; ring
    exact (hbez ▸ dvd_add (h1.mul_right _) (h2.mul_right _)).trans (mul_dvd_mul
      (dvd_polyNormalize_iff.mpr dvd_rfl) (by rw [polyGcd_def, dvd_polyNormalize_iff]))

/-- Canonical monic least common multiple of two polynomials over a field `F`. -/
noncomputable def polyLcm {F : Type*} [Field F] (p q : F[X]) : F[X] :=
  polyNormalize ((p * q) / polyGcd p q)

/-- Defining equation for `polyLcm`. -/
theorem polyLcm_def {F : Type*} [Field F] (p q : F[X]) :
    polyLcm p q = polyNormalize ((p * q) / polyGcd p q) := (rfl)

@[simp]
theorem polyLcm_zero_left {F : Type*} [Field F] (p : F[X]) : polyLcm 0 p = 0 := by
  simp [polyLcm_def]

@[simp]
theorem polyLcm_zero_right {F : Type*} [Field F] (p : F[X]) : polyLcm p 0 = 0 := by
  simp [polyLcm_def]

/-- `polyLcm p q` is monic whenever `p ≠ 0` and `q ≠ 0`. -/
theorem monic_polyLcm {F : Type*} [Field F] {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (polyLcm p q).Monic :=
  monic_polyNormalize fun h0 ↦ by
    have hmul := EuclideanDomain.mul_div_cancel' (monic_polyGcd (.inl hp)).ne_zero
      ((polyGcd_dvd_left p q).mul_right q)
    rw [h0, mul_zero] at hmul; exact mul_ne_zero hp hq hmul.symm

@[simp]
theorem polyLcm_eq_zero_iff {F : Type*} [Field F] {p q : F[X]} :
    polyLcm p q = 0 ↔ p = 0 ∨ q = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ by push Not at hne; exact (monic_polyLcm hne.1 hne.2).ne_zero h,
   fun h ↦ by rcases h with rfl | rfl <;> simp⟩

/-- `polyGcd p q * polyLcm p q = polyNormalize (p * q)`. -/
theorem polyGcd_mul_polyLcm {F : Type*} [Field F] (p q : F[X]) :
    polyGcd p q * polyLcm p q = polyNormalize (p * q) := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  have hmul := EuclideanDomain.mul_div_cancel' (monic_polyGcd (.inl hp)).ne_zero
    ((polyGcd_dvd_left p q).mul_right q)
  exact eq_of_monic_of_associated ((monic_polyGcd (.inl hp)).mul (monic_polyLcm hp hq))
    (monic_polyNormalize (mul_ne_zero hp hq)) (((hmul ▸ (associated_polyNormalize _).mul_left
      (polyGcd p q))).trans (associated_polyNormalize (p * q)).symm)

/-- Commutativity of `polyLcm`. -/
theorem polyLcm_comm {F : Type*} [Field F] (p q : F[X]) : polyLcm p q = polyLcm q p := by
  rw [polyLcm_def, polyLcm_def, mul_comm p q, polyGcd_comm p q]

/-- `p` divides `polyLcm p q`. -/
theorem dvd_polyLcm_left {F : Type*} [Field F] (p q : F[X]) : p ∣ polyLcm p q := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  have hg_ne : polyGcd p q ≠ 0 := (monic_polyGcd (.inl hp)).ne_zero
  have hmul : p * q = polyGcd p q * (p * (q / polyGcd p q)) := by
    rw [← mul_left_comm, EuclideanDomain.mul_div_cancel' hg_ne (polyGcd_dvd_right p q)]
  rw [polyLcm_def, dvd_polyNormalize_iff,
    (EuclideanDomain.eq_div_of_mul_eq_right hg_ne hmul.symm).symm]; exact dvd_mul_right p _

/-- `q` divides `polyLcm p q`. -/
theorem dvd_polyLcm_right {F : Type*} [Field F] (p q : F[X]) : q ∣ polyLcm p q := by
  rw [polyLcm_comm]; exact dvd_polyLcm_left q p

/-- Any common multiple of `p` and `q` is divisible by `polyLcm p q`. -/
theorem polyLcm_dvd {F : Type*} [Field F] {p q r : F[X]} (hpr : p ∣ r) (hqr : q ∣ r) :
    polyLcm p q ∣ r := by
  by_cases hp : p = 0; · simpa [hp] using hpr
  by_cases hq : q = 0; · simpa [hq] using hqr
  refine (mul_dvd_mul_iff_left (monic_polyGcd (q := q) (.inl hp)).ne_zero).mp ?_
  rw [polyGcd_mul_polyLcm, polyNormalize_dvd_iff, mul_comm (polyGcd p q) r]; classical
  exact ((show r * EuclideanDomain.gcd p q = (r * p) * EuclideanDomain.gcdA p q +
      (r * q) * EuclideanDomain.gcdB p q by rw [EuclideanDomain.gcd_eq_gcd_ab p q]; ring) ▸
    dvd_add (mul_comm r p ▸ (mul_dvd_mul_left p hqr).mul_right _)
      ((mul_dvd_mul_right hpr q).mul_right _)).trans
    (mul_dvd_mul_left r (by rw [polyGcd_def]; exact dvd_polyNormalize_iff.mpr dvd_rfl))

@[simp]
theorem polyLcm_dvd_iff {F : Type*} [Field F] {p q r : F[X]} :
    polyLcm p q ∣ r ↔ p ∣ r ∧ q ∣ r :=
  ⟨fun h ↦ ⟨(dvd_polyLcm_left p q).trans h, (dvd_polyLcm_right p q).trans h⟩,
   fun h ↦ polyLcm_dvd h.1 h.2⟩

@[simp]
theorem polyLcm_one_left {F : Type*} [Field F] (p : F[X]) :
    polyLcm 1 p = polyNormalize p := by simp [polyLcm_def]

@[simp]
theorem polyLcm_one_right {F : Type*} [Field F] (p : F[X]) :
    polyLcm p 1 = polyNormalize p := by simp [polyLcm_def]

/-- Uniqueness characterization of `polyLcm`. -/
theorem polyLcm_eq_of_monic {F : Type*} [Field F] {p q l : F[X]} (hl : l.Monic) (hpl : p ∣ l)
    (hql : q ∣ l) (hdvd : ∀ m, p ∣ m → q ∣ m → l ∣ m) : polyLcm p q = l :=
  eq_of_monic_of_associated (monic_polyLcm (fun hp ↦ hl.ne_zero (zero_dvd_iff.mp (hp ▸ hpl)))
      (fun hq ↦ hl.ne_zero (zero_dvd_iff.mp (hq ▸ hql)))) hl
    (associated_of_dvd_dvd (polyLcm_dvd hpl hql)
      (hdvd _ (dvd_polyLcm_left p q) (dvd_polyLcm_right p q)))

end PolyGcdLcm

/-! ### Squarefree factorization divisibility lemmas -/

section SquarefreeDivisibility

/-- A finite product of pairwise coprime irreducible polynomials over `F` is squarefree. -/
theorem squarefree_of_irreducible_prod {F ι : Type*} [Field F] [Fintype ι] {f : ι → F[X]}
    (hirr : ∀ i, Irreducible (f i)) (hcop : Pairwise (Function.onFun IsCoprime f)) :
    Squarefree (∏ i, f i) := by
  classical
  suffices ∀ s : Finset ι, Squarefree (∏ i ∈ s, f i) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]; intro z hz; by_contra hzu
    obtain ⟨q, -, hqirr, hqdvdz⟩ := exists_monic_irreducible_factor z hzu
    have hqq : q * q ∣ f a * ∏ i ∈ s, f i := (mul_dvd_mul hqdvdz hqdvdz).trans hz
    by_cases hqa : q ∣ f a
    · have hnd : ¬ q ∣ ∏ i ∈ s, f i := fun hqs ↦ by
        obtain ⟨b, hbs, hqb⟩ := hqirr.prime.exists_mem_finset_dvd hqs
        exact hqirr.not_isUnit ((hcop (fun hab : a = b ↦ has (hab ▸ hbs))).isUnit_of_dvd' hqa hqb)
      exact hqirr.not_isUnit ((hirr a).squarefree q (((EuclideanDomain.dvd_or_coprime q _
        hqirr).resolve_left hnd).mul_left ((EuclideanDomain.dvd_or_coprime q _ hqirr).resolve_left
          hnd) |>.dvd_of_dvd_mul_right hqq))
    · exact hqirr.not_isUnit (ih q (((EuclideanDomain.dvd_or_coprime q _ hqirr).resolve_left
        hqa).mul_left ((EuclideanDomain.dvd_or_coprime q _ hqirr).resolve_left hqa)
          |>.dvd_of_dvd_mul_left hqq))

/-- An irreducible polynomial `p` divides `polyLcm g h` if and only if `p ∣ g` or `p ∣ h`. -/
theorem irreducible_dvd_polyLcm_iff {F : Type*} [Field F] {p g h : F[X]} (hp : Irreducible p) :
    p ∣ polyLcm g h ↔ p ∣ g ∨ p ∣ h :=
  ⟨fun hdvd ↦ hp.prime.dvd_mul.mp (by
    rw [← dvd_polyNormalize_iff, ← polyGcd_mul_polyLcm g h]; exact dvd_mul_of_dvd_right hdvd _),
   fun hgh ↦ hgh.elim (·.trans (dvd_polyLcm_left g h)) (·.trans (dvd_polyLcm_right g h))⟩

/-- If `P` is squarefree, `p` is irreducible with `p ∣ P`, and `g ∣ P`, then
`p ∣ P / g ↔ ¬ p ∣ g`. -/
theorem irreducible_dvd_div_iff_not_dvd {F : Type*} [Field F] {P g p : F[X]} (hP : Squarefree P)
    (hp : Irreducible p) (hpP : p ∣ P) (hgP : g ∣ P) : p ∣ P / g ↔ ¬ p ∣ g := by
  have hg0 : g ≠ 0 := fun h0 ↦ hP.ne_zero (zero_dvd_iff.mp (h0 ▸ hgP))
  have hmul := EuclideanDomain.mul_div_cancel' hg0 hgP
  exact ⟨fun hdiv hdg ↦ hp.not_isUnit (hP p (hmul ▸ mul_dvd_mul hdg hdiv)),
    fun hnd ↦ (hp.prime.dvd_mul.mp (hmul.symm ▸ hpP)).resolve_left hnd⟩

/-- If `P` is squarefree, `p` is irreducible, and `g₂₂ ∣ P`, then
`p ∣ g₂₂ / polyGcd g₁₁ g₂₂ ↔ p ∣ g₂₂ ∧ ¬ p ∣ g₁₁`. -/
theorem irreducible_dvd_div_polyGcd_iff {F : Type*} [Field F] {P g₁₁ g₂₂ p : F[X]}
    (hP : Squarefree P) (hp : Irreducible p) (hg₂₂ : g₂₂ ∣ P) :
    p ∣ g₂₂ / polyGcd g₁₁ g₂₂ ↔ p ∣ g₂₂ ∧ ¬ p ∣ g₁₁ := by
  have hg₂₂_sq := hP.squarefree_of_dvd hg₂₂
  refine ⟨fun hd ↦ ?_, fun ⟨hpg₂₂, hnot⟩ ↦ ?_⟩
  · have hpg₂₂ := hd.trans (EuclideanDomain.div_dvd_of_dvd (polyGcd_dvd_right g₁₁ g₂₂))
    exact ⟨hpg₂₂, fun hpg₁₁ ↦ (irreducible_dvd_div_iff_not_dvd hg₂₂_sq hp hpg₂₂
      (polyGcd_dvd_right g₁₁ g₂₂)).mp hd (dvd_polyGcd hpg₁₁ hpg₂₂)⟩
  · exact (irreducible_dvd_div_iff_not_dvd hg₂₂_sq hp hpg₂₂ (polyGcd_dvd_right g₁₁ g₂₂)).mpr
      fun h ↦ hnot (h.trans (polyGcd_dvd_left g₁₁ g₂₂))

private lemma isUnit_of_dvd_prod_of_forall_not_dvd {F ι : Type*} [Field F] [Fintype ι] {P A : F[X]}
    {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i)) (hf_prod : ∏ i, f i = P) (hAP : A ∣ P)
    (hndvd : ∀ i, ¬ f i ∣ A) : IsUnit A := by
  by_contra hnu; obtain ⟨q, -, hqirr, hqA⟩ := exists_monic_irreducible_factor A hnu
  obtain ⟨i, -, hqi⟩ := hqirr.prime.exists_mem_finset_dvd (hf_prod ▸ hqA.trans hAP)
  exact hndvd i ((hqirr.associated_of_dvd (hirr i) hqi).symm.dvd.trans hqA)

/-- Two monic divisors `A, B` of a squarefree product `P = ∏ i, f i` of irreducibles are equal if
they are divisible by the same factors `f i`. -/
theorem eq_of_monic_of_dvd_prod_of_forall_iff {F ι : Type*} [Field F] [Fintype ι] {P A B : F[X]}
    {f : ι → F[X]} (hA : A.Monic) (hB : B.Monic) (hirr : ∀ i, Irreducible (f i))
    (hP_sq : Squarefree P) (hf_prod : ∏ i, f i = P) (hAP : A ∣ P) (hBP : B ∣ P)
    (hiff : ∀ i, f i ∣ A ↔ f i ∣ B) : A = B := by
  have hdvd : ∀ X Y : F[X], X ∣ P → Y ∣ P → (∀ i, f i ∣ X → f i ∣ Y) → X ∣ Y :=
    fun X Y hXP _ hXY ↦ by
      have hC := isUnit_of_dvd_prod_of_forall_not_dvd hirr hf_prod
        ((EuclideanDomain.div_dvd_of_dvd (polyGcd_dvd_left X Y)).trans hXP) fun i hi ↦ by
          rw [polyGcd_comm X Y] at hi
          have h := (irreducible_dvd_div_polyGcd_iff hP_sq (hirr i) hXP).mp hi
          exact h.2 (hXY i h.1)
      have hX_ne : polyGcd X Y ≠ 0 :=
        (monic_polyGcd (.inl fun h0 ↦ hP_sq.ne_zero (zero_dvd_iff.mp (h0 ▸ hXP)))).ne_zero
      have h1 := mul_dvd_mul_left (polyGcd X Y) (hC.dvd : X / polyGcd X Y ∣ 1)
      rw [EuclideanDomain.mul_div_cancel' hX_ne (polyGcd_dvd_left X Y)] at h1
      exact h1.trans (by rw [mul_one]; exact polyGcd_dvd_right X Y)
  exact eq_of_monic_of_associated hA hB (associated_of_dvd_dvd
    (hdvd A B hAP hBP fun i ↦ (hiff i).mp) (hdvd B A hBP hAP fun i ↦ (hiff i).mpr))

/-- For `A ∣ P = ∏ i, f i` (irreducibles) and any `B : F[X]`, `polyGcd A B = 1` if and only if no
`f i` divides both `A` and `B`. -/
theorem polyGcd_eq_one_iff_forall_of_dvd_prod {F ι : Type*} [Field F] [Fintype ι] {P A B : F[X]}
    {f : ι → F[X]} (hirr : ∀ i, Irreducible (f i)) (hf_prod : ∏ i, f i = P) (hAP : A ∣ P) :
    polyGcd A B = 1 ↔ ∀ i, ¬ (f i ∣ A ∧ f i ∣ B) := by
  have hP0 : P ≠ 0 := hf_prod ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hirr i).ne_zero
  refine ⟨fun h1 i ⟨hiA, hiB⟩ ↦ (hirr i).not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_polyGcd hiA hiB)),
    fun hnot ↦ (monic_polyGcd (.inl fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hAP)))).eq_one_of_isUnit
      (isUnit_of_dvd_prod_of_forall_not_dvd hirr hf_prod ((polyGcd_dvd_left A B).trans hAP)
        fun i hi ↦ hnot i (dvd_polyGcd_iff.mp hi))⟩

end SquarefreeDivisibility

/-! ### Lally–Fitzpatrick upper-triangular normal form, dimension, and squarefree divisibility -/

section IndexTwoNormalForm

/-- Upper-triangular `R_P`-submodule of `Fin 2 → R_P` generated by `(mk g₁₁, mk g₁₂)` and
`(0, mk g₂₂)`. -/
noncomputable def qtIndexTwoSubmodule {R : Type*} [CommRing R] (P g₁₁ g₁₂ g₂₂ : R[X]) :
    Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin 2 → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) :=
  Submodule.span (R[X] ⧸ Ideal.span ({P} : Set R[X]))
    {![Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₁,
       Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₂],
     ![0, Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₂₂]}

/-- Defining equation for `qtIndexTwoSubmodule`. -/
theorem qtIndexTwoSubmodule_def {R : Type*} [CommRing R] (P g₁₁ g₁₂ g₂₂ : R[X]) :
    qtIndexTwoSubmodule P g₁₁ g₁₂ g₂₂ =
      Submodule.span (R[X] ⧸ Ideal.span ({P} : Set R[X]))
        {![Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₁,
           Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₁₂],
         ![0, Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g₂₂]} := (rfl)

/-- Constituent of `qtIndexTwoSubmodule P a b d` at any divisor `q ∣ P`. -/
@[simp]
theorem qtConstituent_qtIndexTwoSubmodule {R : Type*} [CommRing R] {P q : R[X]} (hq : q ∣ P)
    (a b d : R[X]) :
    qtConstituent hq (qtIndexTwoSubmodule P a b d) = qtIndexTwoSubmodule q a b d := by
  rw [qtIndexTwoSubmodule_def, qtIndexTwoSubmodule_def, qtConstituent_span, Set.image_pair]
  congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hf := Ideal.Quotient.factor_mk (Ideal.span_singleton_le_span_singleton.mpr hq)
  rw [show (fun j : Fin 2 ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)
      (![Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b] j)) =
      ![Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b] by ext j; fin_cases j <;> exact hf _,
    show (fun j : Fin 2 ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)
      (![0, Ideal.Quotient.mk _ d] j)) = ![0, Ideal.Quotient.mk _ d] by
      ext j; fin_cases j <;> simp [hf]]

/-- Upper-triangular normal-form predicate for `(g₁₁, g₁₂, g₂₂)` relative to `P : F[X]`. -/
def IsIndexTwoQTNormalForm {F : Type*} [Field F] (P g₁₁ g₁₂ g₂₂ : F[X]) : Prop :=
  g₁₁ ∣ P ∧ g₂₂ ∣ P ∧ g₁₂.degree < g₂₂.degree ∧ g₁₁ * g₂₂ ∣ P * g₁₂

/-- Defining equation for `IsIndexTwoQTNormalForm`. -/
theorem isIndexTwoQTNormalForm_def {F : Type*} [Field F] (P g₁₁ g₁₂ g₂₂ : F[X]) :
    IsIndexTwoQTNormalForm P g₁₁ g₁₂ g₂₂ =
      (g₁₁ ∣ P ∧ g₂₂ ∣ P ∧ g₁₂.degree < g₂₂.degree ∧ g₁₁ * g₂₂ ∣ P * g₁₂) := (rfl)

@[simp, grind =]
theorem isIndexTwoQTNormalForm_iff {F : Type*} [Field F] {P g₁₁ g₁₂ g₂₂ : F[X]} :
    IsIndexTwoQTNormalForm P g₁₁ g₁₂ g₂₂ ↔
      g₁₁ ∣ P ∧ g₂₂ ∣ P ∧ g₁₂.degree < g₂₂.degree ∧ g₁₁ * g₂₂ ∣ P * g₁₂ := Iff.rfl

private lemma finrank_submodule_indexTwo_pair_of_ne_zero {F : Type*} [Field F] {P : F[X]}
    (hP0 : P ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ P) (hg₂₂ : g₂₂ ∣ P)
    (hmul : g₁₁ * g₂₂ ∣ P * g₁₂) :
    Module.finrank F ((qtIndexTwoSubmodule P g₁₁ g₁₂ g₂₂).restrictScalars F) =
      2 * P.natDegree - g₁₁.natDegree - g₂₂.natDegree := by
  let R_P := F[X] ⧸ Ideal.span ({P} : Set F[X])
  let mk : F[X] →+* R_P := Ideal.Quotient.mk (Ideal.span ({P} : Set F[X]))
  let M : Submodule R_P (Fin 2 → R_P) := qtIndexTwoSubmodule P g₁₁ g₁₂ g₂₂
  have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
  have hg₂₂0 : g₂₂ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₂₂))
  have hdeg₁₁ := Polynomial.natDegree_le_of_dvd hg₁₁ hP0
  have hdeg₂₂ := Polynomial.natDegree_le_of_dvd hg₂₂ hP0
  let k₁ := P.natDegree - g₁₁.natDegree; let k₂ := P.natDegree - g₂₂.natDegree
  let Q₁ := P / g₁₁; let Q₂ := P / g₂₂
  have hQ₁_mul : g₁₁ * Q₁ = P := EuclideanDomain.mul_div_cancel' hg₁₁0 hg₁₁
  have hQ₂_mul : g₂₂ * Q₂ = P := EuclideanDomain.mul_div_cancel' hg₂₂0 hg₂₂
  have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hP0 (by rw [← hQ₁_mul, h0, mul_zero])
  have hQ₂0 : Q₂ ≠ 0 := fun h0 ↦ hP0 (by rw [← hQ₂_mul, h0, mul_zero])
  have hQ₁_deg : Q₁.natDegree = k₁ := by
    have := Polynomial.natDegree_mul hg₁₁0 hQ₁0; rw [hQ₁_mul] at this; omega
  have hQ₂_deg : Q₂.natDegree = k₂ := by
    have := Polynomial.natDegree_mul hg₂₂0 hQ₂0; rw [hQ₂_mul] at this; omega
  have hΘ_mem : ∀ q₁ q₂ : F[X], ![mk (q₁ * g₁₁), mk (q₁ * g₁₂ + q₂ * g₂₂)] ∈ M := fun q₁ q₂ ↦ by
    dsimp only [M]; rw [qtIndexTwoSubmodule_def,
      show ![mk (q₁ * g₁₁), mk (q₁ * g₁₂ + q₂ * g₂₂)] =
        mk q₁ • ![mk g₁₁, mk g₁₂] + mk q₂ • ![0, mk g₂₂] by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let Θ : (Polynomial.degreeLT F k₁ × Polynomial.degreeLT F k₂) →ₗ[F] M.restrictScalars F :=
    { toFun := fun q ↦
        ⟨![mk (q.1.val * g₁₁), mk (q.1.val * g₁₂ + q.2.val * g₂₂)], hΘ_mem q.1.val q.2.val⟩
      map_add' := fun a b ↦ Subtype.ext (by
        ext i; fin_cases i <;> [simp [add_mul, map_add];
          exact (by change mk _ = mk _ + mk _; rw [← map_add]; congr 1; simp [add_mul]; ring)])
      map_smul' := fun c a ↦ Subtype.ext (by
        ext i; fin_cases i
        · change mk ((c • a.1.val) * g₁₁) = c • mk (a.1.val * g₁₁)
          rw [Polynomial.smul_eq_C_mul, mul_assoc, map_mul, Algebra.smul_def]; rfl
        · change mk ((c • a.1.val) * g₁₂ + (c • a.2.val) * g₂₂) =
            c • mk (a.1.val * g₁₂ + a.2.val * g₂₂)
          simp only [Polynomial.smul_eq_C_mul]
          rw [show C c * a.1.val * g₁₂ + C c * a.2.val * g₂₂ =
              C c * (a.1.val * g₁₂ + a.2.val * g₂₂) by
            ring, map_mul, Algebra.smul_def]; rfl) }
  have hvan : ∀ {q g : F[X]}, g ≠ 0 → g.natDegree ≤ P.natDegree →
      q ∈ Polynomial.degreeLT F (P.natDegree - g.natDegree) → mk (q * g) = 0 → q = 0 :=
    fun {q g} hg0 hdg hq hm0 ↦ by_contra fun hne ↦ by
      have hle := Polynomial.natDegree_le_of_dvd ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp hm0)
        (mul_ne_zero hne hg0)
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp hq)
      rw [Polynomial.natDegree_mul hne hg0] at hle; omega
  have hΘ_inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).mpr
    fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ h ↦ by
      have hq₁0 := hvan hg₁₁0 hdeg₁₁ hq₁ (congr_fun (congrArg Subtype.val h) 0); subst hq₁0
      have hr1 : mk (0 * g₁₂ + q₂ * g₂₂) = 0 := congr_fun (congrArg Subtype.val h) 1
      rw [zero_mul, zero_add] at hr1; have hq₂0 := hvan hg₂₂0 hdeg₂₂ hq₂ hr1; subst hq₂0; rfl
  have hΘ_surj : Function.Surjective Θ := by
    rintro ⟨w, hw⟩; dsimp only [M] at hw; rw [qtIndexTwoSubmodule_def] at hw
    obtain ⟨r₁, r₂, hrw⟩ := Submodule.mem_span_pair.mp hw
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
    let u₁ := a₁ / Q₁; let rem₁ := a₁ % Q₁
    obtain ⟨h, hh⟩ : g₂₂ ∣ Q₁ * g₁₂ :=
      (mul_dvd_mul_iff_left hg₁₁0).mp (hmul.trans (by rw [← hQ₁_mul, mul_assoc]))
    let u₂ := (a₂ + u₁ * h) / Q₂; let rem₂ := (a₂ + u₁ * h) % Q₂
    have hdeg : ∀ (a : F[X]) {Q : F[X]} {k : ℕ}, Q ≠ 0 → Q.natDegree = k →
        a % Q ∈ Polynomial.degreeLT F k := fun a {Q k} hQ0 hQd ↦
      (Polynomial.mem_degreeLT.trans (by rw [← hQd, ← Polynomial.degree_eq_natDegree hQ0])).mpr
        (Polynomial.degree_mod_lt a hQ0)
    have hr1 := eq_sub_of_add_eq' (EuclideanDomain.div_add_mod a₁ Q₁)
    have hr2 := eq_sub_of_add_eq' (EuclideanDomain.div_add_mod (a₂ + u₁ * h) Q₂)
    refine ⟨(⟨rem₁, hdeg a₁ hQ₁0 hQ₁_deg⟩, ⟨rem₂, hdeg _ hQ₂0 hQ₂_deg⟩), Subtype.ext ?_⟩
    dsimp only [Θ]; rw [← hrw]; ext i; fin_cases i
    · change mk (rem₁ * g₁₁) = mk a₁ * mk g₁₁ + mk a₂ * 0
      rw [mul_zero, add_zero, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-u₁, by rw [show rem₁ = a₁ - Q₁ * u₁ from hr1, ← hQ₁_mul]; ring⟩
    · change mk (rem₁ * g₁₂ + rem₂ * g₂₂) = mk a₁ * mk g₁₂ + mk a₂ * mk g₂₂
      rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-u₂, by rw [show rem₁ = a₁ - Q₁ * u₁ from hr1,
        show rem₂ = a₂ + u₁ * h - Q₂ * u₂ from hr2]; linear_combination -u₁ * hh - u₂ * hQ₂_mul⟩
  have _ := Module.Finite.equiv (Polynomial.degreeLTEquiv F k₁).symm
  have _ := Module.Finite.equiv (Polynomial.degreeLTEquiv F k₂).symm
  rw [← (LinearEquiv.ofBijective Θ ⟨hΘ_inj, hΘ_surj⟩).finrank_eq, Module.finrank_prod,
    (Polynomial.degreeLTEquiv F k₁).finrank_eq, (Polynomial.degreeLTEquiv F k₂).finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun]; omega

/-- Over a field `F` (`m ≠ 0`), the `F`-dimension of `qtIndexTwoSubmodule (X ^ m - C a) g₁₁ g₁₂ g₂₂`
equals `2 * m - g₁₁.natDegree - g₂₂.natDegree`. -/
theorem finrank_submodule_indexTwo_pair {F : Type*} [Field F] {m : ℕ} [NeZero m] {a : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C a) (hg₂₂ : g₂₂ ∣ X ^ m - C a)
    (hmul : g₁₁ * g₂₂ ∣ (X ^ m - C a) * g₁₂) :
    Module.finrank F
        ((qtIndexTwoSubmodule (X ^ m - C a) g₁₁ g₁₂ g₂₂).restrictScalars F) =
      2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  have hP0 : X ^ m - C a ≠ 0 := (monic_X_pow_sub_C a (NeZero.ne m)).ne_zero
  rw [finrank_submodule_indexTwo_pair_of_ne_zero hP0 hg₁₁ hg₂₂ hmul, natDegree_X_pow_sub_C]

/-- Over a field `F` (`m ≠ 0`), the `F`-dimension of the code of
`qtIndexTwoSubmodule (X ^ m - C a) g₁₁ g₁₂ g₂₂` equals `2 * m - g₁₁.natDegree - g₂₂.natDegree`. -/
theorem finrank_qtCodeOfSubmodule_indexTwo_pair {F : Type*} [Field F] {m : ℕ} [NeZero m] {a : F}
    {g₁₁ g₁₂ g₂₂ : F[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C a) (hg₂₂ : g₂₂ ∣ X ^ m - C a)
    (hmul : g₁₁ * g₂₂ ∣ (X ^ m - C a) * g₁₂) :
    Module.finrank F
        (qtCodeOfSubmodule F m 2 a (qtIndexTwoSubmodule (X ^ m - C a) g₁₁ g₁₂ g₂₂)) =
      2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  rw [finrank_qtCodeOfSubmodule]; exact finrank_submodule_indexTwo_pair hg₁₁ hg₂₂ hmul

/-- Every `R_P`-submodule `M ≤ Fin 2 → R_P` (`P ≠ 0`) admits an upper-triangular generating pair
`![mk g₁₁, mk g₁₂]` and `![0, mk g₂₂]` with `g₁₁, g₂₂` monic and
`IsIndexTwoQTNormalForm P g₁₁ g₁₂ g₂₂`. -/
theorem exists_isIndexTwoQTNormalForm_of_submodule_of_ne_zero {F : Type*} [Field F] {P : F[X]}
    (hP0 : P ≠ 0)
    (M : Submodule (F[X] ⧸ Ideal.span ({P} : Set F[X]))
      (Fin 2 → (F[X] ⧸ Ideal.span ({P} : Set F[X])))) :
    ∃ g₁₁ g₁₂ g₂₂ : F[X],
      g₁₁.Monic ∧ g₂₂.Monic ∧ IsIndexTwoQTNormalForm P g₁₁ g₁₂ g₂₂ ∧
        M = qtIndexTwoSubmodule P g₁₁ g₁₂ g₂₂ ∧
        Module.finrank F (M.restrictScalars F) =
          2 * P.natDegree - g₁₁.natDegree - g₂₂.natDegree := by
  let R_P := F[X] ⧸ Ideal.span ({P} : Set F[X])
  let mk : F[X] →+* R_P := Ideal.Quotient.mk (Ideal.span ({P} : Set F[X]))
  have hmem0 : ∀ {a b : F[X]}, P ∣ a → P ∣ b → (![mk a, mk b] : Fin 2 → R_P) ∈ M :=
    fun {a b} ha hb ↦ (show (![mk a, mk b] : Fin 2 → R_P) = 0 by
      ext i; fin_cases i <;> [exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr ha;
        exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hb]) ▸ M.zero_mem
  let Mtilde : Submodule F[X] (F[X] × F[X]) :=
    { carrier := {p : F[X] × F[X] | ![mk p.1, mk p.2] ∈ M}
      zero_mem' := hmem0 (dvd_zero _) (dvd_zero _)
      add_mem' := fun {p q} hp hq ↦ by
        change ![mk (p.1 + q.1), mk (p.2 + q.2)] ∈ M
        rw [show ![mk (p.1 + q.1), mk (p.2 + q.2)] = ![mk p.1, mk p.2] + ![mk q.1, mk q.2] by
          ext i; fin_cases i <;> simp]; exact M.add_mem hp hq
      smul_mem' := fun r {p} hp ↦ by
        change ![mk (r * p.1), mk (r * p.2)] ∈ M
        rw [show ![mk (r * p.1), mk (r * p.2)] = mk r • ![mk p.1, mk p.2] by
          ext i; fin_cases i <;> simp]; exact M.smul_mem _ hp }
  have hP0_mem : (P, (0 : F[X])) ∈ Mtilde := hmem0 dvd_rfl (dvd_zero _)
  have h0P_mem : ((0 : F[X]), P) ∈ Mtilde := hmem0 (dvd_zero _) dvd_rfl
  have hspan : ∀ I : Ideal F[X],
      Ideal.span ({polyNormalize (Submodule.IsPrincipal.generator I)} : Set F[X]) = I := fun I ↦ by
    rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_polyNormalize _),
      Ideal.span_singleton_generator I]
  let I₁ := Mtilde.map (LinearMap.fst F[X] F[X] F[X])
  let g₁₁ := polyNormalize (Submodule.IsPrincipal.generator I₁)
  have hd₁P : Submodule.IsPrincipal.generator I₁ ∣ P :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I₁).mp ⟨(P, 0), hP0_mem, rfl⟩
  have hg₁₁_mon : g₁₁.Monic := monic_polyNormalize fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hd₁P))
  have hg₁₁P : g₁₁ ∣ P := polyNormalize_dvd_iff.mpr hd₁P
  obtain ⟨⟨u₀, gtilde₁₂⟩, hmem₀, hu₀⟩ :=
    Submodule.mem_map.mp (hspan I₁ ▸ Ideal.subset_span (rfl : g₁₁ ∈ ({g₁₁} : Set F[X])))
  change u₀ = g₁₁ at hu₀; subst hu₀
  let I₂ := Mtilde.comap (LinearMap.inr F[X] F[X] F[X])
  let g₂₂ := polyNormalize (Submodule.IsPrincipal.generator I₂)
  have hd₂P : Submodule.IsPrincipal.generator I₂ ∣ P :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I₂).mp h0P_mem
  have hg₂₂_mon : g₂₂.Monic := monic_polyNormalize fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hd₂P))
  have hg₂₂P : g₂₂ ∣ P := polyNormalize_dvd_iff.mpr hd₂P
  have hg₂₂_I₂ : ((0 : F[X]), g₂₂) ∈ Mtilde := by
    change g₂₂ ∈ I₂; rw [← hspan I₂]; exact Ideal.subset_span rfl
  let g₁₂ := gtilde₁₂ % g₂₂
  have hg₁₂_mem : (g₁₁, g₁₂) ∈ Mtilde := (Prod.ext (by simp) (by
    change g₁₂ = gtilde₁₂ - (gtilde₁₂ / g₂₂) * g₂₂
    dsimp only [g₁₂]; rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm]) :
    (g₁₁, g₁₂) = (g₁₁, gtilde₁₂) - (gtilde₁₂ / g₂₂) • (0, g₂₂)) ▸
    Mtilde.sub_mem hmem₀ (Mtilde.smul_mem _ hg₂₂_I₂)
  have hmul : g₁₁ * g₂₂ ∣ P * g₁₂ := by
    have hmul_eq := EuclideanDomain.mul_div_cancel' hg₁₁_mon.ne_zero hg₁₁P
    have hmem_P : (P / g₁₁) * g₁₂ ∈ I₂ := by
      change ((0 : F[X]), (P / g₁₁) * g₁₂) ∈ Mtilde
      exact (Prod.ext (by change 0 = P / g₁₁ * g₁₁ - P; rw [mul_comm _ g₁₁, hmul_eq, sub_self])
          (by change (P / g₁₁) * g₁₂ = (P / g₁₁) * g₁₂ - 0; rw [sub_zero]) :
          ((0 : F[X]), (P / g₁₁) * g₁₂) = (P / g₁₁) • (g₁₁, g₁₂) - (P, 0)) ▸
        Mtilde.sub_mem (Mtilde.smul_mem _ hg₁₂_mem) hP0_mem
    rw [← hspan I₂, Ideal.mem_span_singleton] at hmem_P
    exact (mul_dvd_mul_left g₁₁ hmem_P).trans (dvd_of_eq (by rw [← mul_assoc, hmul_eq]))
  have hM_eq : M = qtIndexTwoSubmodule P g₁₁ g₁₂ g₂₂ := by
    rw [qtIndexTwoSubmodule_def]
    refine le_antisymm ?_
      (Submodule.span_le.mpr fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
    intro w hw; obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (w 0)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (w 1)
    have hw_eq : w = ![mk u, mk v] := by ext i; fin_cases i <;> [exact hu.symm; exact hv.symm]
    have huv_mem : (u, v) ∈ Mtilde := by change ![mk u, mk v] ∈ M; rwa [← hw_eq]
    obtain ⟨q₁, hq₁⟩ : g₁₁ ∣ u := by
      have hm : u ∈ I₁ := ⟨(u, v), huv_mem, rfl⟩; rwa [← hspan I₁, Ideal.mem_span_singleton] at hm
    obtain ⟨q₂, hq₂⟩ : g₂₂ ∣ v - q₁ * g₁₂ := by
      have hm : ((0 : F[X]), v - q₁ * g₁₂) ∈ Mtilde :=
        (Prod.ext (by change 0 = u - q₁ * g₁₁; rw [hq₁, mul_comm, sub_self]) rfl :
          ((0 : F[X]), v - q₁ * g₁₂) = (u, v) - q₁ • (g₁₁, g₁₂)) ▸
          Mtilde.sub_mem huv_mem (Mtilde.smul_mem q₁ hg₁₂_mem)
      change v - q₁ * g₁₂ ∈ I₂ at hm; rwa [← hspan I₂, Ideal.mem_span_singleton] at hm
    rw [hw_eq, show ![mk u, mk v] = mk q₁ • ![mk g₁₁, mk g₁₂] + mk q₂ • ![0, mk g₂₂] by
      ext i; fin_cases i <;> [simp [hq₁, mul_comm, map_mul]; exact (by
        change mk v = mk q₁ * mk g₁₂ + mk q₂ * mk g₂₂
        rw [show v = q₁ * g₁₂ + q₂ * g₂₂ by
          rw [show v = q₁ * g₁₂ + (v - q₁ * g₁₂) by ring, hq₂]; ring, map_add, map_mul, map_mul])]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine ⟨g₁₁, g₁₂, g₂₂, hg₁₁_mon, hg₂₂_mon,
    ⟨hg₁₁P, hg₂₂P, Polynomial.degree_mod_lt gtilde₁₂ hg₂₂_mon.ne_zero, hmul⟩, hM_eq, ?_⟩
  rw [hM_eq]; exact finrank_submodule_indexTwo_pair_of_ne_zero hP0 hg₁₁P hg₂₂P hmul

/-- Over a field `F` (`m ≠ 0`), every index-2 `(c, 2)`-quasi-twisted code `C` admits an
upper-triangular normal-form presentation with monic `g₁₁, g₂₂` and exact dimension
`2 * m - g₁₁.natDegree - g₂₂.natDegree`. -/
theorem exists_isIndexTwoQTNormalForm_of_isQuasiTwistedCode {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {c : Fˣ} {C : LinearCode F (Fin (m * 2))} (hC : IsQuasiTwistedCode c 2 C) :
    ∃ g₁₁ g₁₂ g₂₂ : F[X],
      g₁₁.Monic ∧ g₂₂.Monic ∧ IsIndexTwoQTNormalForm (X ^ m - Polynomial.C (c : F)) g₁₁ g₁₂ g₂₂ ∧
        C = qtCodeOfSubmodule F m 2 (c : F)
          (qtIndexTwoSubmodule (X ^ m - Polynomial.C (c : F)) g₁₁ g₁₂ g₂₂) ∧
        Module.finrank F C = 2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  have hP0 : X ^ m - Polynomial.C (c : F) ≠ 0 :=
    (monic_X_pow_sub_C (c : F) (NeZero.ne m)).ne_zero
  obtain ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hnf, hM, hdim⟩ :=
    exists_isIndexTwoQTNormalForm_of_submodule_of_ne_zero hP0 (qtSubmoduleOfCode m 2 hC)
  refine ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hnf, ?_, ?_⟩
  · conv_lhs => rw [← qtCodeOfSubmodule_qtSubmoduleOfCode hC, hM]
  · rw [← qtCodeOfSubmodule_qtSubmoduleOfCode hC, finrank_qtCodeOfSubmodule, hdim,
      natDegree_X_pow_sub_C]

/-- Factorization helper decomposing `P` as `g * (g₁₁ / g) * (g₂₂ / g) * l` for
`g = polyGcd g₁₁ g₂₂` when `g₁₁ ∣ P` and `g₂₂ ∣ P`. -/
theorem exists_polyGcd_mul_coprime_dvd {F : Type*} [Field F] {P g₁₁ g₂₂ : F[X]} (hP0 : P ≠ 0)
    (hg₁₁ : g₁₁ ∣ P) (hg₂₂ : g₂₂ ∣ P) :
    ∃ l : F[X],
      P = polyGcd g₁₁ g₂₂ * (g₁₁ / polyGcd g₁₁ g₂₂) * (g₂₂ / polyGcd g₁₁ g₂₂) * l ∧
        polyGcd g₁₁ g₂₂ * (g₁₁ / polyGcd g₁₁ g₂₂) = g₁₁ ∧
        polyGcd g₁₁ g₂₂ * (g₂₂ / polyGcd g₁₁ g₂₂) = g₂₂ := by
  have hg₁₁0 : g₁₁ ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hg₁₁))
  let g := polyGcd g₁₁ g₂₂; have hg0 : g ≠ 0 := (monic_polyGcd (.inl hg₁₁0)).ne_zero
  have hg₁₁_eq : g * (g₁₁ / g) = g₁₁ :=
    EuclideanDomain.mul_div_cancel' hg0 (polyGcd_dvd_left g₁₁ g₂₂)
  have hg₂₂_eq : g * (g₂₂ / g) = g₂₂ :=
    EuclideanDomain.mul_div_cancel' hg0 (polyGcd_dvd_right g₁₁ g₂₂)
  obtain ⟨P', hP'⟩ := (polyGcd_dvd_left g₁₁ g₂₂).trans hg₁₁; change P = g * P' at hP'
  obtain ⟨l, hl⟩ : (g₁₁ / g) * (g₂₂ / g) ∣ P' := (polyGcd_div_coprime (.inl hg₁₁0)).mul_dvd
    ((mul_dvd_mul_iff_left hg0).mp (by rw [hg₁₁_eq, ← hP']; exact hg₁₁))
    ((mul_dvd_mul_iff_left hg0).mp (by rw [hg₂₂_eq, ← hP']; exact hg₂₂))
  exact ⟨l, by rw [hP', hl]; ring, hg₁₁_eq, hg₂₂_eq⟩

/-- Sufficient divisibility condition: if `g₁₁ ∣ P`, `g₂₂ ∣ P`, and `polyGcd g₁₁ g₂₂ ∣ g₁₂`, then
`g₁₁ * g₂₂ ∣ P * g₁₂`. -/
theorem mul_dvd_mul_of_polyGcd_dvd {F : Type*} [Field F] {P g₁₁ g₁₂ g₂₂ : F[X]}
    (hg₁₁ : g₁₁ ∣ P) (hg₂₂ : g₂₂ ∣ P) (hdvd : polyGcd g₁₁ g₂₂ ∣ g₁₂) :
    g₁₁ * g₂₂ ∣ P * g₁₂ := by
  by_cases hP0 : P = 0; · simp [hP0]
  obtain ⟨l, hP_eq, hg₁₁_eq, hg₂₂_eq⟩ := exists_polyGcd_mul_coprime_dvd hP0 hg₁₁ hg₂₂
  obtain ⟨q, hq⟩ := hdvd
  have h1 : g₁₁ * g₂₂ = polyGcd g₁₁ g₂₂ * (g₁₁ / polyGcd g₁₁ g₂₂) *
      (polyGcd g₁₁ g₂₂ * (g₂₂ / polyGcd g₁₁ g₂₂)) := by rw [hg₁₁_eq, hg₂₂_eq]
  exact ⟨l * q, by rw [hP_eq, hq, h1]; ring⟩

/-- Necessary divisibility condition for squarefree `P`: if `g₁₁ ∣ P`, `g₂₂ ∣ P`, `Squarefree P`,
and `g₁₁ * g₂₂ ∣ P * g₁₂`, then `polyGcd g₁₁ g₂₂ ∣ g₁₂`. -/
theorem polyGcd_dvd_of_mul_dvd_mul_of_squarefree {F : Type*} [Field F] {P g₁₁ g₁₂ g₂₂ : F[X]}
    (hP_sq : Squarefree P) (hg₁₁ : g₁₁ ∣ P) (hg₂₂ : g₂₂ ∣ P) (hmul : g₁₁ * g₂₂ ∣ P * g₁₂) :
    polyGcd g₁₁ g₂₂ ∣ g₁₂ := by
  obtain ⟨l, hP_eq, hg₁₁_eq, hg₂₂_eq⟩ := exists_polyGcd_mul_coprime_dvd hP_sq.ne_zero hg₁₁ hg₂₂
  set g := polyGcd g₁₁ g₂₂; set g₁₁' := g₁₁ / g; set g₂₂' := g₂₂ / g
  have hne : g * g₁₁' * g₂₂' ≠ 0 := fun h0 ↦ hP_sq.ne_zero (by rw [hP_eq, h0, zero_mul])
  have hdiv_lg : g ∣ l * g₁₂ := (mul_dvd_mul_iff_left hne).mp
    ((by rw [← hg₁₁_eq, ← hg₂₂_eq]; ring : (g * g₁₁' * g₂₂') * g = g₁₁ * g₂₂) ▸
      hmul.trans (dvd_of_eq (by rw [hP_eq]; ring)))
  have hcop_gl : IsCoprime g l := polyGcd_eq_one_iff_isCoprime.mp
    ((monic_polyGcd (.inl (left_ne_zero_of_mul (left_ne_zero_of_mul hne)))).eq_one_of_isUnit
      (hP_sq (polyGcd g l) ((mul_dvd_mul (polyGcd_dvd_left g l) (polyGcd_dvd_right g l)).trans
        ((dvd_mul_right (g * l) (g₁₁' * g₂₂')).trans (dvd_of_eq (by rw [hP_eq]; ring))))))
  exact hcop_gl.dvd_of_dvd_mul_left hdiv_lg

/-- For squarefree `P` and `g₁₁ ∣ P`, `g₂₂ ∣ P`, `g₁₁ * g₂₂ ∣ P * g₁₂ ↔ polyGcd g₁₁ g₂₂ ∣ g₁₂`. -/
theorem mul_dvd_mul_iff_polyGcd_dvd_of_squarefree {F : Type*} [Field F] {P g₁₁ g₁₂ g₂₂ : F[X]}
    (hP_sq : Squarefree P) (hg₁₁ : g₁₁ ∣ P) (hg₂₂ : g₂₂ ∣ P) :
    g₁₁ * g₂₂ ∣ P * g₁₂ ↔ polyGcd g₁₁ g₂₂ ∣ g₁₂ :=
  ⟨polyGcd_dvd_of_mul_dvd_mul_of_squarefree hP_sq hg₁₁ hg₂₂, mul_dvd_mul_of_polyGcd_dvd hg₁₁ hg₂₂⟩

end IndexTwoNormalForm

/-! ### Concrete ternary example -/

section ConcreteExample

/-- Local primality fact equipping `ZMod 3` with its field structure. -/
local instance instFactPrimeThreeNF : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Length-`4` index-`2` quasi-cyclic code over `ZMod 3` with normal-form triple
`(X - 1, 1, X ^ 2 - 1)`. -/
noncomputable def ternaryIndexTwoQCCode : LinearCode (ZMod 3) (Fin 4) :=
  qtCodeOfSubmodule (ZMod 3) 2 2 (1 : ZMod 3)
    (qtIndexTwoSubmodule (X ^ 2 - C (1 : ZMod 3)) (X - 1) 1 (X ^ 2 - 1))

/-- Defining equation for `ternaryIndexTwoQCCode`. -/
theorem ternaryIndexTwoQCCode_def :
    ternaryIndexTwoQCCode = qtCodeOfSubmodule (ZMod 3) 2 2 (1 : ZMod 3)
      (qtIndexTwoSubmodule (X ^ 2 - C (1 : ZMod 3)) (X - 1) 1 (X ^ 2 - 1)) := (rfl)

private lemma ternary_X_sq_sub_one_monic : (X ^ 2 - 1 : (ZMod 3)[X]).Monic := by monicity!

private lemma ternary_X_sq_sub_one_deg : (X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 := by
  compute_degree!

private lemma ternary_X_sub_one_deg : (X - 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!

/-- `(X - 1, 1, X ^ 2 - 1)` fails `g₁₁ * g₂₂ ∣ P * g₁₂`, whereas `(X - 1, X - 1, X ^ 2 - 1)`
satisfies `IsIndexTwoQTNormalForm`. -/
theorem isIndexTwoQTNormalForm_ternary :
    IsIndexTwoQTNormalForm (X ^ 2 - C (1 : ZMod 3)) (X - 1) (X - 1) (X ^ 2 - 1) ∧
      ¬ IsIndexTwoQTNormalForm (X ^ 2 - C (1 : ZMod 3)) (X - 1) 1 (X ^ 2 - 1) := by
  have hdvd : (X - 1 : (ZMod 3)[X]) ∣ X ^ 2 - C (1 : ZMod 3) := ⟨X + 1, by rw [C_1]; ring⟩
  refine ⟨⟨hdvd, by rw [C_1], ?_, ⟨1, by rw [C_1]; ring⟩⟩, fun h ↦ ?_⟩
  · have hm : (X - 1 : (ZMod 3)[X]).Monic := by simpa [C_1] using monic_X_sub_C (1 : ZMod 3)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.degree_eq_natDegree ternary_X_sq_sub_one_monic.ne_zero,
      ternary_X_sub_one_deg, ternary_X_sq_sub_one_deg]; decide
  · have hdeg := Polynomial.natDegree_le_of_dvd h.2.2.2
      (by rw [C_1, mul_one]; exact ternary_X_sq_sub_one_monic.ne_zero)
    have hm : (X - 1 : (ZMod 3)[X]).Monic := by simpa [C_1] using monic_X_sub_C (1 : ZMod 3)
    rw [hm.natDegree_mul' ternary_X_sq_sub_one_monic.ne_zero, C_1, mul_one,
      ternary_X_sub_one_deg, ternary_X_sq_sub_one_deg] at hdeg; omega

/-- The valid normal-form code from `(1, 1, X ^ 2 - 1)` over `ZMod 3` has dimension `2`. -/
theorem finrank_ternaryIndexTwoQCCode :
    Module.finrank (ZMod 3)
      (qtCodeOfSubmodule (ZMod 3) 2 2 (1 : ZMod 3)
        (qtIndexTwoSubmodule (X ^ 2 - C (1 : ZMod 3)) 1 1 (X ^ 2 - 1))) = 2 := by
  rw [finrank_qtCodeOfSubmodule_indexTwo_pair (by rw [C_1]; exact one_dvd _) (by rw [C_1])
    (by simp), natDegree_one, ternary_X_sq_sub_one_deg]

/-- `ternaryIndexTwoQCCode` is index-`2` quasi-cyclic. -/
theorem isQuasiCyclicCode_ternaryIndexTwoQCCode : IsQuasiCyclicCode 2 ternaryIndexTwoQCCode := by
  rw [ternaryIndexTwoQCCode_def, ← isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode]
  exact isQuasiTwistedCode_qtCodeOfSubmodule (1 : (ZMod 3)ˣ) _

end ConcreteExample

end InformationTheory
