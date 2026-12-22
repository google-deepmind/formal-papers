module

public import PaperLib.RingTheory.Polynomial.BinaryDiscriminant
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Fundamental Regions, Classical Discriminants, and Bean's Invariant for Binary Forms

This module bridges homogeneous bivariate polynomials `F : MvPolynomial (Fin 2) R` to
`PaperLib.RingTheory.Polynomial.BinaryDiscriminant` and develops fundamental regions, planar
Lebesgue area, Mahler's finiteness theorem, Bean's integral formula, and Bean's
$(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-invariant $Q(F)$:

1. **Bivariate polynomial ↔ binary-form bridge**: `Polynomial.mvPolyToBinaryForm` and
   `MvPolynomial.linearSubst` bridge homogeneous bivariate polynomials to `Polynomial.homogenize`,
   `AlgebraicGeometry.evalBinaryForm`, and `Polynomial.binaryFormSubst`.
2. **Classical normalized binary-form discriminant (`Polynomial.binaryFormClassicDiscr`)**:
   normalizes `Polynomial.binaryFormDiscr` over a field `K` to agree with `Polynomial.discr` on
   `homogenize p d` and `(Matrix.projVandermonde a b).det ^ 2 = ∏_{i < j} (a_i b_j - a_j b_i)^2`
   on linear-form products, with $(\mathrm{GL}_1 \times \mathrm{GL}_2)$-semi-invariance and a
   simple-root characterization over algebraically closed characteristic-zero fields.
3. **Fundamental regions, Bean's formula, Mahler finiteness, and Bean's invariant**: defines
   `Polynomial.fundamentalRegion`, `Polynomial.fundamentalRegionArea`, and
   `Polynomial.beanInvariant`, proves the Tonelli lintegral identity, Bean's integral formula,
   Mahler's finiteness theorem for `3 ≤ n` with `binaryFormClassicDiscr n F ≠ 0`, exact scaling
   and $\mathrm{GL}_2(\mathbb{R})$ transformation laws, and degree-$3$ witnesses
   ($X_0^3 + X_1^3$ vs $X_0^3$).

## Main declarations

- `Polynomial.mvPolyToBinaryForm`, `Polynomial.binaryFormClassicDiscr`.
- `Polynomial.binaryFormClassicDiscr_homogenize`, `Polynomial.binaryFormClassicDiscr_prod_linear`,
  `Polynomial.binaryFormClassicDiscr_prod_linear_eq_prod`,
  `Polynomial.binaryFormClassicDiscr_smul`, `Polynomial.binaryFormClassicDiscr_linearSubst`,
  `Polynomial.binaryFormClassicDiscr_ne_zero_iff_roots_simple`.
- `Polynomial.fundamentalRegion`, `Polynomial.fundamentalRegionArea`, `Polynomial.beanInvariant`,
  `Polynomial.measurableSet_fundamentalRegion`, `Polynomial.fundamentalRegion_map_ofReal`,
  `Polynomial.volume_fundamentalRegion_eq_lintegral`,
  `Polynomial.volume_fundamentalRegion_lt_top_of_integrable`,
  `Polynomial.fundamentalRegionArea_eq_integral_of_integrable`,
  `Polynomial.integrable_rpow_fundamentalRegion_of_discr_ne_zero`,
  `Polynomial.volume_fundamentalRegion_lt_top_of_discr_ne_zero`,
  `Polynomial.fundamentalRegionArea_eq_integral`, `Polynomial.volume_fundamentalRegion_smul`,
  `Polynomial.fundamentalRegionArea_smul`, `Polynomial.volume_fundamentalRegion_linearSubst`,
  `Polynomial.fundamentalRegionArea_linearSubst`, `Polynomial.beanInvariant_smul`,
  `Polynomial.beanInvariant_linearSubst`.
- `Polynomial.binaryFormClassicDiscr_fermat_cubic`,
  `Polynomial.volume_fundamentalRegion_fermat_cubic_lt_top`,
  `Polynomial.fundamentalRegionArea_fermat_cubic_pos`, `Polynomial.beanInvariant_fermat_cubic_pos`,
  `Polynomial.binaryFormClassicDiscr_X_zero_cube`,
  `Polynomial.volume_fundamentalRegion_X_zero_cube`.

## References

* Anton Mosunov, *On the Area of the Fundamental Region of a Binary Form Associated with
  Algebraic Trigonometric Quantities*, arXiv:2012.13274 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise Polynomial ENNReal

namespace Polynomial

/-! ### Section 1: Homogeneous Bivariate Polynomial ↔ Binary-Form Coefficient Vector Bridge -/

section BridgeSemiring

variable {R : Type*} [CommSemiring R]

/-- Extract the degree-`d` binary-form coefficient vector `Fin (d + 1) → R` from a bivariate
polynomial `F : MvPolynomial (Fin 2) R`, taking the coefficient of $X_0^k X_1^{d - k}$ at `k`. -/
noncomputable def mvPolyToBinaryForm (d : ℕ) (F : MvPolynomial (Fin 2) R) : Fin (d + 1) → R :=
  fun k ↦ F.coeff (fun₀ | 0 => k.val | 1 => d - k.val)

lemma mvPolyToBinaryForm_def (d : ℕ) (F : MvPolynomial (Fin 2) R) :
    mvPolyToBinaryForm d F = fun k ↦ F.coeff (fun₀ | 0 => k.val | 1 => d - k.val) := rfl

@[simp, grind =]
lemma mvPolyToBinaryForm_apply (d : ℕ) (F : MvPolynomial (Fin 2) R) (k : Fin (d + 1)) :
    mvPolyToBinaryForm d F k = F.coeff (fun₀ | 0 => k.val | 1 => d - k.val) := rfl

@[grind =]
lemma mvPolyToBinaryForm_homogenize (d : ℕ) (p : R[X]) (k : Fin (d + 1)) :
    mvPolyToBinaryForm d (homogenize p d) k = p.coeff k.val := by
  rw [mvPolyToBinaryForm_apply, coeff_homogenize]
  simp [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]

@[simp, grind =]
lemma mvPolyToBinaryForm_smul (d : ℕ) (c : R) (F : MvPolynomial (Fin 2) R) :
    mvPolyToBinaryForm d (c • F) = c • mvPolyToBinaryForm d F := by ext k; simp

@[simp, grind =]
lemma mvPolyToBinaryForm_zero (d : ℕ) : mvPolyToBinaryForm (R := R) d 0 = 0 := by ext k; simp

lemma mvPolyToBinaryForm_map {S : Type*} [CommSemiring S] (φ : R →+* S) (d : ℕ)
    (F : MvPolynomial (Fin 2) R) :
    mvPolyToBinaryForm d (MvPolynomial.map φ F) = fun k ↦ φ (mvPolyToBinaryForm d F k) := by
  ext k; simp [MvPolynomial.coeff_map]

/-- Dehomogenizing `mvPolyToBinaryForm d (homogenize p d)` recovers `p` when `p.natDegree ≤ d`. -/
@[grind =]
theorem binaryFormToPoly_mvPolyToBinaryForm_of_homogenize {d : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ d) : binaryFormToPoly d (mvPolyToBinaryForm d (homogenize p d)) = p := by
  ext k; rw [coeff_binaryFormToPoly]
  by_cases hk : k < d + 1
  · simp only [hk, ↓reduceDIte, mvPolyToBinaryForm_homogenize]
  · simp only [hk, ↓reduceDIte]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))).symm

/-- For degree-`d` homogeneous `F`, `binaryFormToPoly d (mvPolyToBinaryForm d F) = F(X, 1)`. -/
theorem binaryFormToPoly_mvPolyToBinaryForm {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) :
    binaryFormToPoly d (mvPolyToBinaryForm d F) = MvPolynomial.aeval ![X, 1] F := by
  set p : R[X] := MvPolynomial.aeval ![X, 1] F
  have hdeg : p.natDegree ≤ d := hF.natDegree_aeval_le fun i ↦ by
    fin_cases i
    · simpa using natDegree_X_le (R := R)
    · simp
  rw [← homogenize_eq_of_isHomogeneous hF (p := p) rfl,
    binaryFormToPoly_mvPolyToBinaryForm_of_homogenize hdeg]

/-- Homogenizing `binaryFormToPoly d (mvPolyToBinaryForm d F)` in degree `d` recovers `F`. -/
theorem homogenize_binaryFormToPoly_mvPolyToBinaryForm {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) : (binaryFormToPoly d (mvPolyToBinaryForm d F)).homogenize d = F := by
  rw [binaryFormToPoly_mvPolyToBinaryForm hF]; exact homogenize_eq_of_isHomogeneous hF rfl

/-- Evaluating `mvPolyToBinaryForm d F` at `(y, x)` matches `F.eval ![x, y]` for homogeneous `F`. -/
theorem evalBinaryForm_mvPolyToBinaryForm {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (x y : R) :
    AlgebraicGeometry.evalBinaryForm d (mvPolyToBinaryForm d F) y x = F.eval ![x, y] := by
  set p : R[X] := binaryFormToPoly d (mvPolyToBinaryForm d F)
  rw [← homogenize_binaryFormToPoly_mvPolyToBinaryForm hF]
  change (mvPolyToBinaryForm d (p.homogenize d)) ⬝ᵥ AlgebraicGeometry.veroneseHom d y x = _
  rw [dotProduct]
  conv_rhs => rw [homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ MvPolynomial.eval ![x, y]
      (MvPolynomial.monomial (fun₀ | 0 => k | 1 => d - k) (p.coeff k))) (d + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mvPolyToBinaryForm_homogenize, AlgebraicGeometry.veroneseHom_apply,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Finsupp.update_apply, Finsupp.single_apply, Fin.isValue, ite_true, ite_false,
    zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Evaluating `binaryFormToPoly d (mvPolyToBinaryForm d F)` at `x` equals `F.eval ![x, 1]`. -/
theorem eval_binaryFormToPoly_mvPolyToBinaryForm {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (x : R) :
    (binaryFormToPoly d (mvPolyToBinaryForm d F)).eval x = F.eval ![x, 1] := by
  rw [eval_binaryFormToPoly, evalBinaryForm_mvPolyToBinaryForm hF]

private lemma isHomogeneous_linearForm (a b : R) :
    (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) +
      MvPolynomial.C b * MvPolynomial.X 1).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_C (Fin 2) a).mul (MvPolynomial.isHomogeneous_X R 0)).add
    ((MvPolynomial.isHomogeneous_C (Fin 2) b).mul (MvPolynomial.isHomogeneous_X R 1))

end BridgeSemiring

section BridgeRing

variable {R : Type*} [CommRing R]

private def swapConjMatrix (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => M 1 1 | 0, 1 => M 1 0 | 1, 0 => M 0 1 | 1, 1 => M 0 0

private lemma det_swapConjMatrix (M : Matrix (Fin 2) (Fin 2) R) :
    (swapConjMatrix M).det = M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [swapConjMatrix, Matrix.of_apply]; ring

private lemma mvPolyToBinaryForm_linearSubst {d : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous d) :
    mvPolyToBinaryForm d (MvPolynomial.linearSubst M F) =
      binaryFormSubst d (swapConjMatrix M) (mvPolyToBinaryForm d F) := by
  apply binaryFormToPoly_injective d
  have hbin : ∀ g : Fin (d + 1) → R,
      binaryFormToPoly d g = AlgebraicGeometry.evalBinaryForm d (fun k ↦ C (g k)) 1 X := fun g ↦ by
    rw [binaryFormToPoly_def]; change _ = (fun k ↦ C (g k)) ⬝ᵥ AlgebraicGeometry.veroneseHom d 1 X
    exact Finset.sum_congr rfl fun k _ ↦ by simp [AlgebraicGeometry.veroneseHom_apply]
  rw [binaryFormToPoly_mvPolyToBinaryForm (hF.linearSubst M), hbin,
    binaryFormSubst_map (C : R →+* R[X]), evalBinaryForm_subst,
    ← mvPolyToBinaryForm_map (C : R →+* R[X]),
    evalBinaryForm_mvPolyToBinaryForm (hF.map (C : R →+* R[X])),
    MvPolynomial.aeval_linearSubst, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  congr 1; ext i; fin_cases i <;>
    simp [swapConjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply,
      add_comm]

end BridgeRing

/-! ### Section 2: Classical Normalized Binary-Form Discriminant -/

section ClassicDiscr

variable {K : Type*} [Field K]

/-- Classical normalized discriminant of a degree-`d` binary form `F : MvPolynomial (Fin 2) K`:
`(-1) ^ (d * (d - 1) / 2) * ((d : K) ^ (d - 2))⁻¹ * binaryFormDiscr d (mvPolyToBinaryForm d F)`
for `2 ≤ d`, and `1` for `d < 2`. -/
noncomputable def binaryFormClassicDiscr (d : ℕ) (F : MvPolynomial (Fin 2) K) : K :=
  if 2 ≤ d then
    (-1 : K) ^ (d * (d - 1) / 2) * ((d : K) ^ (d - 2))⁻¹ *
      binaryFormDiscr d (mvPolyToBinaryForm d F)
  else 1

lemma binaryFormClassicDiscr_def (d : ℕ) (F : MvPolynomial (Fin 2) K) :
    binaryFormClassicDiscr d F = if 2 ≤ d then
      (-1 : K) ^ (d * (d - 1) / 2) * ((d : K) ^ (d - 2))⁻¹ *
        binaryFormDiscr d (mvPolyToBinaryForm d F) else 1 := rfl

private lemma binaryFormClassicDiscr_of_two_le {d : ℕ} (hd : 2 ≤ d) (F : MvPolynomial (Fin 2) K) :
    binaryFormClassicDiscr d F = (-1 : K) ^ (d * (d - 1) / 2) * ((d : K) ^ (d - 2))⁻¹ *
      binaryFormDiscr d (mvPolyToBinaryForm d F) := by rw [binaryFormClassicDiscr_def]; simp [hd]

/-- Functoriality of `binaryFormClassicDiscr` along any field homomorphism `φ : K →+* L`. -/
theorem binaryFormClassicDiscr_map {L : Type*} [Field L] (φ : K →+* L) (d : ℕ)
    (F : MvPolynomial (Fin 2) K) :
    φ (binaryFormClassicDiscr d F) = binaryFormClassicDiscr d (MvPolynomial.map φ F) := by
  rw [binaryFormClassicDiscr_def, binaryFormClassicDiscr_def]; split_ifs
  · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_inv₀, map_pow, map_natCast,
      binaryFormDiscr_map, mvPolyToBinaryForm_map]
  · simp

/-- Scaling semi-invariance: for `2 ≤ d`, scaling `F` by `c : K` multiplies its classical
discriminant by `c ^ (2 * (d - 1))`. -/
theorem binaryFormClassicDiscr_smul {d : ℕ} (hd : 2 ≤ d) (c : K) (F : MvPolynomial (Fin 2) K) :
    binaryFormClassicDiscr d (c • F) = c ^ (2 * (d - 1)) * binaryFormClassicDiscr d F := by
  rw [binaryFormClassicDiscr_of_two_le hd, binaryFormClassicDiscr_of_two_le hd,
    mvPolyToBinaryForm_smul, binaryFormDiscr_smul (by omega)]; ring

@[simp, grind =]
lemma binaryFormClassicDiscr_zero_form {d : ℕ} (hd : 2 ≤ d) :
    binaryFormClassicDiscr d (0 : MvPolynomial (Fin 2) K) = 0 := by
  rw [binaryFormClassicDiscr_of_two_le hd, mvPolyToBinaryForm_zero,
    binaryFormDiscr_zero_form hd, mul_zero]

/-- $\mathrm{GL}_2$-semi-invariance: `binaryFormClassicDiscr d (MvPolynomial.linearSubst M F) =
M.det ^ (d * (d - 1)) * binaryFormClassicDiscr d F` (`2 ≤ d`, homogeneous `F`). -/
theorem binaryFormClassicDiscr_linearSubst {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin 2) (Fin 2) K)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous d) :
    binaryFormClassicDiscr d (MvPolynomial.linearSubst M F) =
      M.det ^ (d * (d - 1)) * binaryFormClassicDiscr d F := by
  rw [binaryFormClassicDiscr_of_two_le hd, binaryFormClassicDiscr_of_two_le hd,
    mvPolyToBinaryForm_linearSubst M hF, binaryFormDiscr_subst (by omega), det_swapConjMatrix]
  ring

private lemma discr_norm_cancel [CharZero K] {d : ℕ} (hd : 2 ≤ d) (x : K) :
    (-1 : K) ^ (d * (d - 1) / 2) * ((d : K) ^ (d - 2))⁻¹ *
      ((-1 : K) ^ (d * (d - 1) / 2) * (d : K) ^ (d - 2) * x) = x := by
  have hsign : (-1 : K) ^ (d * (d - 1) / 2) * (-1 : K) ^ (d * (d - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow := inv_mul_cancel₀ (pow_ne_zero (d - 2) (Nat.cast_ne_zero.mpr (by omega) : (d : K) ≠ 0))
  calc _ = ((-1 : K) ^ (d * (d - 1) / 2) * (-1 : K) ^ (d * (d - 1) / 2)) *
        (((d : K) ^ (d - 2))⁻¹ * (d : K) ^ (d - 2)) * x := by ring
    _ = x := by rw [hsign, hpow, one_mul, one_mul]

/-- Over a characteristic-zero field, `binaryFormClassicDiscr d (homogenize p d) = p.discr`
whenever `2 ≤ d` and `p.natDegree = d`. -/
theorem binaryFormClassicDiscr_homogenize [CharZero K] {d : ℕ} (hd : 2 ≤ d) {p : K[X]}
    (hp : p.natDegree = d) : binaryFormClassicDiscr d (homogenize p d) = p.discr := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  have hchar : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have htop : mvPolyToBinaryForm (m + 1) (homogenize p (m + 1)) (Fin.last (m + 1)) ≠ 0 := by
    rw [mvPolyToBinaryForm_homogenize, Fin.val_last, ← hp]
    exact leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hp
  rw [binaryFormClassicDiscr_of_two_le hd, binaryFormDiscr_eq_discr (by omega) hchar _ htop,
    binaryFormToPoly_mvPolyToBinaryForm_of_homogenize hp.le]
  simpa only [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] using
    discr_norm_cancel (K := K) hd p.discr

/-- Over a characteristic-zero field, the classical discriminant of a product of `d ≥ 2` linear
forms $\prod_{i} (a_i X_0 + b_i X_1)$ equals `(Matrix.projVandermonde a b).det ^ 2`. -/
theorem binaryFormClassicDiscr_prod_linear [CharZero K] {d : ℕ} (hd : 2 ≤ d) (a b : Fin d → K) :
    binaryFormClassicDiscr d
        (∏ i : Fin d, (MvPolynomial.C (a i) * MvPolynomial.X 0 +
          MvPolynomial.C (b i) * MvPolynomial.X 1)) = (Matrix.projVandermonde a b).det ^ 2 := by
  have hF_hom : (∏ i : Fin d, (MvPolynomial.C (a i) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
      MvPolynomial.C (b i) * MvPolynomial.X 1)).IsHomogeneous d := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin d ↦ MvPolynomial.C (a i) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
        MvPolynomial.C (b i) * MvPolynomial.X 1) (fun _ ↦ 1) fun i _ ↦
      isHomogeneous_linearForm (a i) (b i)
  have hvec : mvPolyToBinaryForm d (∏ i : Fin d, (MvPolynomial.C (a i) * MvPolynomial.X 0 +
      MvPolynomial.C (b i) * MvPolynomial.X 1)) = prodLinearForm a b := by
    apply binaryFormToPoly_injective d
    rw [binaryFormToPoly_mvPolyToBinaryForm hF_hom, binaryFormToPoly_prodLinearForm]
    simp only [map_prod, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, algebraMap_eq]
  rw [binaryFormClassicDiscr_of_two_le hd, hvec, binaryFormDiscr_prodLinearForm (by omega)]
  exact discr_norm_cancel hd _

/-- Double-product form: $\mathrm{Disc}(\prod_i (a_i X_0 + b_i X_1)) =
\prod_{i < j} (a_i b_j - a_j b_i)^2$. -/
theorem binaryFormClassicDiscr_prod_linear_eq_prod [CharZero K] {d : ℕ} (hd : 2 ≤ d)
    (a b : Fin d → K) :
    binaryFormClassicDiscr d (∏ i : Fin d, (MvPolynomial.C (a i) * MvPolynomial.X 0 +
        MvPolynomial.C (b i) * MvPolynomial.X 1)) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (a i * b j - a j * b i) ^ 2 := by
  rw [binaryFormClassicDiscr_prod_linear hd a b, Matrix.det_projVandermonde, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ ↦ by ring

private lemma evalBinaryForm_smul_args {d : ℕ} (f : Fin (d + 1) → K) (c u v : K) :
    AlgebraicGeometry.evalBinaryForm d f (c * u) (c * v) =
      c ^ d * AlgebraicGeometry.evalBinaryForm d f u v := by
  change f ⬝ᵥ AlgebraicGeometry.veroneseHom d (c * u) (c * v) =
    c ^ d * (f ⬝ᵥ AlgebraicGeometry.veroneseHom d u v)
  rw [dotProduct, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AlgebraicGeometry.veroneseHom_apply, AlgebraicGeometry.veroneseHom_apply, mul_pow, mul_pow]
  calc _ = c ^ (d - k.val + k.val) * (f k * (u ^ (d - k.val) * v ^ k.val)) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]

private lemma evalBinaryForm_zero_one {d : ℕ} (f : Fin (d + 1) → K) :
    AlgebraicGeometry.evalBinaryForm d f 0 1 = f (Fin.last d) := by
  change f ⬝ᵥ AlgebraicGeometry.veroneseHom d 0 1 = f (Fin.last d)
  rw [dotProduct, Finset.sum_eq_single (Fin.last d)]
  · simp [AlgebraicGeometry.veroneseHom_apply]
  · intro k _ hk; simp [AlgebraicGeometry.veroneseHom_apply,
      zero_pow (show d - k.val ≠ 0 by have : k.val ≠ d := fun h ↦ hk (Fin.ext h); omega)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma exists_common_root_deriv_of_not_separable [IsAlgClosed K] {p : K[X]}
    (hp : ¬ p.Separable) : ∃ t : K, p.eval t = 0 ∧ p.derivative.eval t = 0 := by
  classical
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0], by simp [hp0]⟩
  · set g := EuclideanDomain.gcd p p.derivative
    have hg_p : g ∣ p := EuclideanDomain.gcd_dvd_left p p.derivative
    have hg_p' : g ∣ p.derivative := EuclideanDomain.gcd_dvd_right p p.derivative
    have hg_ne : g ≠ 0 := fun h0 ↦ hp0 (zero_dvd_iff.mp (h0 ▸ hg_p))
    have hg_nu : ¬ IsUnit g := fun ⟨u, hu⟩ ↦
      hp ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA p p.derivative,
        (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB p p.derivative, by
        have hb := EuclideanDomain.gcd_eq_gcd_ab p p.derivative
        calc _ = ↑u⁻¹ * (p * EuclideanDomain.gcdA p p.derivative +
                p.derivative * EuclideanDomain.gcdB p p.derivative) := by ring
          _ = ↑u⁻¹ * (u : K[X]) := by rw [← hb, hu]
          _ = 1 := Units.inv_mul u⟩
    have hg_deg : g.degree ≠ 0 := fun h0 ↦ by
      have hC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some h0)
      exact hg_nu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        fun h ↦ hg_ne (by rw [hC, h, map_zero])))
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hg_deg
    obtain ⟨q₁, hq₁⟩ := hg_p; obtain ⟨q₂, hq₂⟩ := hg_p'
    exact ⟨t, by rw [hq₁, eval_mul, ht, zero_mul], by rw [hq₂, eval_mul, ht, zero_mul]⟩

/-- Over an algebraically closed field of characteristic zero, a degree-`d` (`2 ≤ d`) homogeneous
binary form `F` has nonzero classical discriminant iff its dehomogenization
`f = MvPolynomial.aeval ![X, 1] F` has `d - 1 ≤ f.natDegree` and is `Separable`. -/
theorem binaryFormClassicDiscr_ne_zero_iff_roots_simple [IsAlgClosed K] [CharZero K]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous d) :
    binaryFormClassicDiscr d F ≠ 0 ↔
      d - 1 ≤ (MvPolynomial.aeval ![(X : K[X]), 1] F).natDegree ∧
        (MvPolynomial.aeval ![(X : K[X]), 1] F).Separable := by
  rw [← binaryFormToPoly_mvPolyToBinaryForm hF]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  set f := mvPolyToBinaryForm (m + 1) F; set p := binaryFormToPoly (m + 1) f
  have hchar : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hnorm_ne : (-1 : K) ^ ((m + 1) * (m + 1 - 1) / 2) *
      (((m + 1 : ℕ) : K) ^ (m + 1 - 2))⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero (pow_ne_zero _ hchar))
  rw [binaryFormClassicDiscr_of_two_le hd, ne_eq, mul_eq_zero, not_or, and_iff_right hnorm_ne,
    ← not_iff_not, not_not, binaryFormDiscr_eq_zero_iff_singular (by omega) hchar f]
  have hdeg_le : p.natDegree ≤ m + 1 := natDegree_binaryFormToPoly_le (m + 1) f
  constructor
  · rintro ⟨u, v, huv, h0, hx, hy⟩ ⟨hdeg, hsep⟩
    by_cases hu : u = 0
    · subst hu; have hv : v ≠ 0 := huv.resolve_left (by simp)
      have h0' : f (Fin.last (m + 1)) = 0 := by
        rw [← evalBinaryForm_zero_one f]
        have h := evalBinaryForm_smul_args f v 0 1; simp only [mul_zero, mul_one] at h
        rw [h0] at h; exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hv)
      have hx' : f ⟨m, by omega⟩ = 0 := by
        have h := evalBinaryForm_smul_args (binaryFormDerivX (m + 1) f) v 0 1
        simp only [mul_zero, mul_one, evalBinaryForm_zero_one, binaryFormDerivX_apply,
          Fin.val_last, Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at h
        rw [hx] at h; exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hv)
      rcases (by omega : p.natDegree = m ∨ p.natDegree = m + 1) with h | h
      · exact leadingCoeff_ne_zero.mpr hsep.ne_zero
          (by rw [leadingCoeff, h, coeff_binaryFormToPoly, dite_eq_left (by omega)]; exact hx')
      · exact leadingCoeff_ne_zero.mpr hsep.ne_zero
          (by rw [leadingCoeff, h, coeff_binaryFormToPoly, dite_eq_left (Nat.lt_succ_self _)]
              exact h0')
    · set t : K := v / u
      have hp0 : p.eval t = 0 := by
        rw [eval_binaryFormToPoly]
        have h := evalBinaryForm_smul_args f u 1 t
        rw [mul_one, show u * t = v by dsimp [t]; field_simp [hu], h0] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hu)
      have hp'0 : p.derivative.eval t = 0 := by
        rw [← binaryFormToPoly_derivY, eval_binaryFormToPoly]
        have h := evalBinaryForm_smul_args (binaryFormDerivY (m + 1) f) u 1 t
        rw [mul_one, show u * t = v by dsimp [t]; field_simp [hu], hy] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hu)
      obtain ⟨a, b, hab⟩ := hsep; have hev := congrArg (eval t) hab; simp [hp0, hp'0] at hev
  · intro hnot
    by_cases hp_sep : p.Separable
    · have hdeg_lt : p.natDegree < m := by
        have : ¬ m ≤ p.natDegree := fun h ↦ hnot ⟨by simpa using h, hp_sep⟩; omega
      have hc_top : f (Fin.last (m + 1)) = 0 := by
        have h := coeff_eq_zero_of_natDegree_lt (lt_trans hdeg_lt (Nat.lt_succ_self m))
        rwa [coeff_binaryFormToPoly, dite_eq_left (Nat.lt_succ_self _)] at h
      have hc_sub : f ⟨m, by omega⟩ = 0 := by
        have h := coeff_eq_zero_of_natDegree_lt hdeg_lt
        rwa [coeff_binaryFormToPoly, dite_eq_left (by omega)] at h
      refine ⟨0, 1, Or.inr one_ne_zero, by rwa [evalBinaryForm_zero_one],
        by simp [evalBinaryForm_zero_one, hc_sub], ?_⟩
      simp only [evalBinaryForm_zero_one, binaryFormDerivY_apply, Fin.val_last]
      change ((m + 1 : ℕ) : K) * f (Fin.last (m + 1)) = 0; rw [hc_top, mul_zero]
    · obtain ⟨t, ht0, ht'0⟩ := exists_common_root_deriv_of_not_separable hp_sep
      refine ⟨1, t, Or.inl one_ne_zero, by rwa [← eval_binaryFormToPoly], ?_,
        by rwa [← eval_binaryFormToPoly, binaryFormToPoly_derivY]⟩
      rw [← eval_binaryFormToPoly, binaryFormToPoly_derivX, eval_sub, eval_mul, eval_C, eval_mul,
        eval_X]
      change ((m + 1 : ℕ) : K) * p.eval t - t * p.derivative.eval t = 0
      rw [ht0, ht'0]; ring

end ClassicDiscr

/-! ### Section 3: Fundamental Region, Area, Mahler Finiteness, Bean's Formula & Invariant -/

section FundamentalRegion

/-- The fundamental region $\mathcal{R}_F = \{(x, y) \in \mathbb{R}^2 : |F(x, y)| \le 1\}$. -/
def fundamentalRegion (F : MvPolynomial (Fin 2) ℂ) : Set (ℝ × ℝ) :=
  {p | ‖F.eval ![↑p.1, ↑p.2]‖ ≤ 1}

lemma fundamentalRegion_def (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalRegion F = {p | ‖F.eval ![↑p.1, ↑p.2]‖ ≤ 1} := rfl

@[simp, grind =]
lemma mem_fundamentalRegion_iff (F : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    p ∈ fundamentalRegion F ↔ ‖F.eval ![↑p.1, ↑p.2]‖ ≤ 1 := Iff.rfl

/-- Planar Lebesgue area $A_F = \mathrm{vol}(\mathcal{R}_F)$ via `MeasureTheory.Measure.real`. -/
noncomputable def fundamentalRegionArea (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume (fundamentalRegion F)

lemma fundamentalRegionArea_def (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalRegionArea F =
      MeasureTheory.Measure.real MeasureTheory.volume (fundamentalRegion F) := rfl

lemma fundamentalRegionArea_nonneg (F : MvPolynomial (Fin 2) ℂ) : 0 ≤ fundamentalRegionArea F :=
  MeasureTheory.measureReal_nonneg

/-- Bean's invariant $Q(F) = |D(F)|^{1/(n(n-1))} A_F$ for a degree-$n$ complex binary form $F$. -/
noncomputable def beanInvariant (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  ‖binaryFormClassicDiscr n F‖ ^ ((1 : ℝ) / (n * (n - 1))) * fundamentalRegionArea F

lemma beanInvariant_def (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    beanInvariant n F =
      ‖binaryFormClassicDiscr n F‖ ^ ((1 : ℝ) / (n * (n - 1))) * fundamentalRegionArea F := rfl

lemma beanInvariant_nonneg (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) : 0 ≤ beanInvariant n F :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (fundamentalRegionArea_nonneg F)

private lemma continuous_eval_real_pair (F : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ F.eval ![↑p.1, ↑p.2]) := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    rw [show (fun x : ℝ × ℝ ↦ (p + q).eval ![↑x.1, ↑x.2]) =
        fun x : ℝ × ℝ ↦ p.eval ![↑x.1, ↑x.2] + q.eval ![↑x.1, ↑x.2] by ext x; simp]
    exact hp.add hq
  | mul_X p i hp =>
    have h : (fun x : ℝ × ℝ ↦ (p * MvPolynomial.X i).eval (![(x.1 : ℂ), (x.2 : ℂ)] : Fin 2 → ℂ)) =
        fun x : ℝ × ℝ ↦ p.eval ![↑x.1, ↑x.2] * (![(x.1 : ℂ), (x.2 : ℂ)] : Fin 2 → ℂ) i := by
      ext x; simp
    rw [h]; refine hp.mul ?_; fin_cases i
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact Complex.continuous_ofReal.comp continuous_snd

private lemma continuous_eval_real_one (F : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℝ ↦ F.eval ![↑x, 1]) := by
  rw [show (fun x : ℝ ↦ F.eval ![↑x, 1]) =
      (fun p : ℝ × ℝ ↦ F.eval ![↑p.1, ↑p.2]) ∘ (fun x : ℝ ↦ (x, (1 : ℝ))) by ext x; simp]
  exact (continuous_eval_real_pair F).comp (continuous_id.prodMk continuous_const)

/-- The fundamental region of any complex bivariate polynomial is closed in $\mathbb{R}^2$. -/
theorem isClosed_fundamentalRegion (F : MvPolynomial (Fin 2) ℂ) : IsClosed (fundamentalRegion F) :=
  isClosed_le (continuous_eval_real_pair F).norm continuous_const

/-- The fundamental region of any complex bivariate polynomial is Lebesgue measurable. -/
theorem measurableSet_fundamentalRegion (F : MvPolynomial (Fin 2) ℂ) :
    MeasurableSet (fundamentalRegion F) := (isClosed_fundamentalRegion F).measurableSet

/-- For real $F \in \mathbb{R}[X_0, X_1]$, `fundamentalRegion (F.map ofRealHom)` is
`{p | |F(p.1, p.2)| ≤ 1}`. -/
theorem fundamentalRegion_map_ofReal (F : MvPolynomial (Fin 2) ℝ) :
    fundamentalRegion (MvPolynomial.map Complex.ofRealHom F) =
      {p : ℝ × ℝ | |F.eval ![p.1, p.2]| ≤ 1} := by
  ext p; simp only [mem_fundamentalRegion_iff, Set.mem_ofPred_eq]
  have hev : (MvPolynomial.map Complex.ofRealHom F).eval ![↑p.1, ↑p.2] =
      ((F.eval ![p.1, p.2] : ℝ) : ℂ) := by
    symm; change Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id ℝ) ![p.1, p.2] F) = _
    rw [MvPolynomial.hom_eval₂, MvPolynomial.eval_map]; congr 1; ext i; fin_cases i <;> rfl
  rw [hev, Complex.norm_real, Real.norm_eq_abs]

private lemma lintegral_abs_Icc (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ y : ℝ in Set.Icc (-R) R, ENNReal.ofReal |y| = ENNReal.ofReal (R ^ 2) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    continuous_abs.continuousOn.integrableOn_Icc (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  congr 1; rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-R) 0) (continuous_abs.intervalIntegrable 0 R)]
  have hpos : ∫ y in (0 : ℝ)..R, |y| = R ^ 2 / 2 :=
    (intervalIntegral.integral_congr fun y hy ↦ abs_of_nonneg ((Set.uIcc_of_le hR ▸ hy).1)).trans
      (by rw [integral_id]; ring)
  have hneg : ∫ y in (-R)..(0 : ℝ), |y| = R ^ 2 / 2 :=
    calc ∫ y in (-R)..(0 : ℝ), |y| = ∫ y in (-R)..(0 : ℝ), -y :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hy; exact abs_of_nonpos hy.2
      _ = R ^ 2 / 2 := by rw [intervalIntegral.integral_neg, integral_id]; ring
  linarith

/-- **Tonelli / Bean lintegral identity**: for nonzero degree-$n$ ($n \ge 1$) homogeneous $F$,
`volume (fundamentalRegion F) = ∫⁻ x, ENNReal.ofReal (‖F(x, 1)‖ ^ (-2 / n))`. -/
theorem volume_fundamentalRegion_eq_lintegral {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) (hF₀ : F ≠ 0) :
    MeasureTheory.volume (fundamentalRegion F) =
      ∫⁻ x : ℝ, ENNReal.ofReal (‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ^ n * ‖F.eval ![↑p.1, 1]‖ ≤ 1}
  have hE_meas : MeasurableSet E :=
    (isClosed_le ((continuous_abs.comp continuous_snd).pow n |>.mul
      ((continuous_eval_real_one F).norm.comp continuous_fst)) continuous_const).measurableSet
  have hslice : ∀ y : ℝ, y ≠ 0 →
      MeasureTheory.volume ((fun x : ℝ ↦ (x, y)) ⁻¹' fundamentalRegion F) =
        ∫⁻ t : ℝ, E.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (t, y) := fun y hy ↦ by
    have hpre : (· * y) ⁻¹' ((fun x : ℝ ↦ (x, y)) ⁻¹' fundamentalRegion F) =
        (fun t : ℝ ↦ (t, y)) ⁻¹' E := by
      ext t; simp only [Set.mem_preimage, mem_fundamentalRegion_iff, Set.mem_ofPred_eq, E]
      have hvec : (![(↑(t * y) : ℂ), (↑y : ℂ)] : Fin 2 → ℂ) =
          (y : ℂ) • (![(↑t : ℂ), (1 : ℂ)] : Fin 2 → ℂ) := by ext i; fin_cases i <;> simp [mul_comm]
      rw [hvec, hF.eval_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hmul := Real.volume_preimage_mul_right hy ((fun x : ℝ ↦ (x, y)) ⁻¹' fundamentalRegion F)
    rw [hpre] at hmul
    have hy_cancel : ENNReal.ofReal |y| * ENNReal.ofReal |y⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hy),
        ENNReal.ofReal_one]
    rw [show MeasureTheory.volume ((fun x : ℝ ↦ (x, y)) ⁻¹' fundamentalRegion F) =
        ENNReal.ofReal |y| * MeasureTheory.volume ((fun t : ℝ ↦ (t, y)) ⁻¹' E) by
      rw [hmul, ← mul_assoc, hy_cancel, one_mul],
      ← MeasureTheory.lintegral_indicator_one (measurable_prodMk_right hE_meas)]
    change ENNReal.ofReal |y| *
      ∫⁻ t : ℝ, ((fun x : ℝ ↦ (x, y)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) t = _
    rw [← MeasureTheory.lintegral_const_mul _
      (measurable_const.indicator (measurable_prodMk_right hE_meas))]
    exact MeasureTheory.lintegral_congr fun t ↦ by by_cases ht : (t, y) ∈ E <;> simp [ht]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply_symm (measurableSet_fundamentalRegion F)]
  have h1 : (∫⁻ y : ℝ, MeasureTheory.volume ((fun x : ℝ ↦ (x, y)) ⁻¹' fundamentalRegion F)) =
      ∫⁻ y : ℝ, ∫⁻ t : ℝ, E.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (t, y) := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {y : ℝ | ¬ y ≠ 0} = 0)]
      with y hy; exact hslice y hy
  rw [h1, MeasureTheory.lintegral_lintegral_swap]
  · have hne_ae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, F.eval ![↑t, 1] ≠ 0 := by
      set p : ℂ[X] := binaryFormToPoly n (mvPolyToBinaryForm n F)
      have hp_ne : p ≠ 0 := fun hp0 ↦ hF₀ <| by
        rw [← homogenize_binaryFormToPoly_mvPolyToBinaryForm hF]
        change p.homogenize n = 0; rw [hp0, homogenize_zero]
      have hfin : Set.Finite {t : ℝ | F.eval ![↑t, 1] = 0} :=
        ((p.roots.toFinset.finite_toSet).preimage Complex.ofReal_injective.injOn).subset fun t ht ↦
          Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr
            (by rwa [Set.mem_ofPred_eq, ← eval_binaryFormToPoly_mvPolyToBinaryForm hF] at ht))
      rw [MeasureTheory.ae_iff]
      simpa only [not_not] using hfin.countable.measure_zero MeasureTheory.volume
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hne_ae] with t ht
    set c : ℝ := ‖F.eval ![↑t, 1]‖; have hc_pos : 0 < c := norm_pos_iff.mpr ht
    set R : ℝ := c ^ (-(1 : ℝ) / n); have hR_pos : 0 < R := Real.rpow_pos_of_pos hc_pos _
    have hR_pow : R ^ n = c⁻¹ := by
      dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
        show -(1 : ℝ) / (n : ℝ) * (n : ℝ) = -1 by field_simp [hn_pos.ne'], Real.rpow_neg_one]
    have hset : ∀ y : ℝ, (t, y) ∈ E ↔ y ∈ Set.Icc (-R) R := fun y ↦ by
      simp only [E, Set.mem_ofPred_eq, Set.mem_Icc, ← abs_le]
      rw [show |y| ^ n * c ≤ 1 ↔ |y| ^ n ≤ R ^ n by rw [hR_pow, ← le_div_iff₀ hc_pos, one_div],
        pow_le_pow_iff_left₀ (abs_nonneg y) hR_pos.le (by omega)]
    rw [show (fun y : ℝ ↦ E.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (t, y)) =
        (Set.Icc (-R) R).indicator (fun y : ℝ ↦ ENNReal.ofReal |y|) by
          ext y; by_cases hy : y ∈ Set.Icc (-R) R <;> simp [hy, hset y],
      MeasureTheory.lintegral_indicator measurableSet_Icc, lintegral_abs_Icc R hR_pos.le]
    congr 1; dsimp [R, c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  · exact (((ENNReal.continuous_ofReal.comp (continuous_abs.comp continuous_snd)).measurable
      |>.indicator hE_meas).comp measurable_swap).aemeasurable

/-- If `x ↦ ‖F(x, 1)‖ ^ (-2 / n)` is integrable on `ℝ`, then `volume (fundamentalRegion F) < ⊤`. -/
theorem volume_fundamentalRegion_lt_top_of_integrable {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) (hF₀ : F ≠ 0)
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ ‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n))) :
    MeasureTheory.volume (fundamentalRegion F) < ⊤ := by
  rw [volume_fundamentalRegion_eq_lintegral hn hF hF₀,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

/-- **Bean's integral formula**: if `x ↦ ‖F(x, 1)‖ ^ (-2 / n)` is integrable on `ℝ` (`1 ≤ n`,
nonzero homogeneous `F`), then $A_F = \int_{-\infty}^{\infty} |F(x, 1)|^{-2/n}\,dx$. -/
theorem fundamentalRegionArea_eq_integral_of_integrable {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) (hF₀ : F ≠ 0)
    (hint : MeasureTheory.Integrable (fun x : ℝ ↦ ‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n))) :
    fundamentalRegionArea F = ∫ x : ℝ, ‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n) := by
  rw [fundamentalRegionArea_def, MeasureTheory.measureReal_def,
    volume_fundamentalRegion_eq_lintegral hn hF hF₀,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.toReal_ofReal
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma integrableOn_abs_sub_rpow_Icc {α : ℝ} (hα : -1 < α) (c A B : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ |x - c| ^ α) (Set.Icc A B) := by
  rcases le_total A B with hAB | hBA
  · have hpos : ∀ R : ℝ, 0 ≤ R →
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ |t| ^ α) (Set.Ioo 0 R) := fun R hR ↦ by
      rcases eq_or_lt_of_le hR with rfl | hR'
      · simp
      · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hR').mpr hα).congr_fun
          (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioo
    have h0 : ∀ x : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ α) MeasureTheory.volume 0 x :=
      fun x ↦ by
        rcases le_total 0 x with hx | hx
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mpr (hpos x hx)
        · have h := (hpos (-x) (by linarith)).comp_neg; simp only [abs_neg] at h
          rw [show -Set.Ioo (0 : ℝ) (-x) = Set.Ioo x 0 by ext t; simp] at h
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mpr h).symm
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mp
      (by simpa using ((h0 (A - c)).symm.trans (h0 (B - c))).comp_sub_right c)
  · rcases eq_or_lt_of_le hBA with rfl | hlt
    · simp
    · simp [Set.Icc_eq_empty_of_lt hlt]

private lemma integrableOn_rpow_tail {S : Finset ℂ} {a : ℂ} (ha_pos : 0 < ‖a‖)
    {g : ℝ → ℝ} (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    {α : ℝ} (hα_neg : α < 0) (hdα_lt : (S.card : ℝ) * α < -1)
    (hg_eq : ∀ x : ℝ, g x = (‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖) ^ α) :
    let M : ℝ := 1 + ∑ r ∈ S, ‖r‖
    MeasureTheory.IntegrableOn g (Set.Iio (-2 * M)) ∧
      MeasureTheory.IntegrableOn g (Set.Ioi (2 * M)) := by
  intro M
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r ∈ S, ‖r‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; linarith
  have htail : ∀ x : ℝ, 2 * M < |x| →
      g x ≤ (‖a‖ / 2 ^ S.card) ^ α * |x| ^ ((S.card : ℝ) * α) := fun x hx ↦ by
    have hx_pos : 0 < |x| := lt_trans (by linarith) hx
    have hfac : ∀ r ∈ S, |x| / 2 ≤ ‖(x : ℂ) - r‖ := fun r hr ↦ by
      have hle := Finset.single_le_sum (f := fun s : ℂ ↦ ‖s‖) (fun _ _ ↦ norm_nonneg _) hr
      have htri := norm_sub_norm_le (x : ℂ) r; rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hprod : (|x| / 2) ^ S.card ≤ ∏ r ∈ S, ‖(x : ℂ) - r‖ := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    have hval : (‖a‖ / 2 ^ S.card) * |x| ^ S.card ≤ ‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖ := by
      rw [div_pow] at hprod
      calc (‖a‖ / 2 ^ S.card) * |x| ^ S.card = ‖a‖ * (|x| ^ S.card / 2 ^ S.card) := by ring
        _ ≤ ‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖ := mul_le_mul_of_nonneg_left hprod ha_pos.le
    rw [hg_eq]
    calc _ ≤ ((‖a‖ / 2 ^ S.card) * |x| ^ S.card) ^ α :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hval hα_neg.le
      _ = (‖a‖ / 2 ^ S.card) ^ α * (|x| ^ S.card) ^ α :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (‖a‖ / 2 ^ S.card) ^ α * |x| ^ ((S.card : ℝ) * α) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
  have hdom_pos : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (‖a‖ / 2 ^ S.card) ^ α * x ^ ((S.card : ℝ) * α)) (Set.Ioi (2 * M)) :=
    (integrableOn_Ioi_rpow_of_lt hdα_lt (by linarith)).const_mul _
  refine ⟨?_, ?_⟩
  · have hdom_neg : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (‖a‖ / 2 ^ S.card) ^ α * (-x) ^ ((S.card : ℝ) * α)) (Set.Iio (-2 * M)) := by
      have h := hdom_pos.comp_neg
      rwa [show -Set.Ioi (2 * M) = Set.Iio (-2 * M) by ext t; simp] at h
    refine hdom_neg.mono' hg_meas.restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iio] with x hx
    have hx' : x < -2 * M := hx; have hxneg : x < 0 := lt_trans hx' (by linarith)
    rw [Real.norm_of_nonneg (by rw [hg_eq]; exact Real.rpow_nonneg (by positivity) _)]
    simpa [abs_of_neg hxneg] using htail x (by rw [abs_of_neg hxneg]; linarith)
  · refine hdom_pos.mono' hg_meas.restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 2 * M < x := hx; have hxpos : 0 < x := lt_trans (by linarith) hx'
    rw [Real.norm_of_nonneg (by rw [hg_eq]; exact Real.rpow_nonneg (by positivity) _)]
    simpa [abs_of_pos hxpos] using htail x (by rwa [abs_of_pos hxpos])

private lemma integrableOn_rpow_core {S : Finset ℂ} {a : ℂ} (ha_pos : 0 < ‖a‖)
    (hS_card : 2 ≤ S.card) {g : ℝ → ℝ} (hg_meas : MeasureTheory.AEStronglyMeasurable g
      MeasureTheory.volume) {α : ℝ} (hα_neg : α < 0) (hα_gt : -1 < α)
    (hg_eq : ∀ x : ℝ, g x = (‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖) ^ α) (A B : ℝ) :
    MeasureTheory.IntegrableOn g (Set.Icc A B) := by
  classical
  have hoff_ne : S.offDiag.Nonempty := by
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨(r₁, r₂), Finset.mem_offDiag.mpr ⟨hr₁, hr₂, hne⟩⟩
  set δ : ℝ := (1 / 2) * S.offDiag.inf' hoff_ne (fun q ↦ ‖q.1 - q.2‖)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) <| (Finset.lt_inf'_iff hoff_ne).mpr fun q hq ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2)
  set C₁ : ℝ := ‖a‖ ^ α * δ ^ ((S.card : ℝ) * α)
  set C₂ : ℝ := ‖a‖ ^ α * δ ^ (((S.card - 1 : ℕ) : ℝ) * α)
  have hsum_int : ∀ T : Finset ℂ,
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ ∑ r ∈ T, |x - r.re| ^ α) (Set.Icc A B) := fun T ↦ by
    induction T using Finset.induction with
    | empty => simp
    | insert r s hr ih =>
      simp only [Finset.sum_insert hr]; exact (integrableOn_abs_sub_rpow_Icc hα_gt r.re A B).add ih
  have hcore_dom : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ C₁ + C₂ * ∑ r ∈ S, |x - r.re| ^ α) (Set.Icc A B) :=
    (MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).add
      ((hsum_int S).const_mul C₂)
  have hre_ae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ r ∈ S, x ≠ r.re := by
    have hfin := S.finite_toSet.biUnion fun (r : ℂ) _ ↦ Set.finite_singleton r.re
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) (hfin.countable.measure_zero _)
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨r, hr, rfl⟩ := hx; exact Set.mem_biUnion hr rfl
  refine hcore_dom.mono' hg_meas.restrict ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae hre_ae] with x hx
  rw [Real.norm_of_nonneg (by rw [hg_eq]; exact Real.rpow_nonneg (by positivity) _)]
  by_cases hclose : ∃ r₀ ∈ S, ‖(x : ℂ) - r₀‖ < δ
  · obtain ⟨r₀, hr₀, hlt⟩ := hclose
    have hother : ∀ r ∈ S.erase r₀, δ ≤ ‖(x : ℂ) - r‖ := fun r hr ↦ by
      obtain ⟨hne, hrS⟩ := Finset.mem_erase.mp hr
      have hmem : (r₀, r) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hr₀, hrS, hne.symm⟩
      have hinf := Finset.inf'_le (fun q : ℂ × ℂ ↦ ‖q.1 - q.2‖) hmem
      have htri : ‖r₀ - r‖ ≤ ‖(x : ℂ) - r₀‖ + ‖(x : ℂ) - r‖ := by
        calc ‖r₀ - r‖ = ‖((x : ℂ) - r) - ((x : ℂ) - r₀)‖ := by ring_nf
          _ ≤ ‖(x : ℂ) - r‖ + ‖(x : ℂ) - r₀‖ := norm_sub_le _ _
          _ = ‖(x : ℂ) - r₀‖ + ‖(x : ℂ) - r‖ := add_comm _ _
      dsimp [δ] at hlt ⊢; linarith
    have hprod_other : δ ^ (S.card - 1) ≤ ∏ r ∈ S.erase r₀, ‖(x : ℂ) - r‖ := by
      rw [← Finset.card_erase_of_mem hr₀, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) hother
    have hre_le : |x - r₀.re| ≤ ‖(x : ℂ) - r₀‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((x : ℂ) - r₀)
    have hre_pos : 0 < |x - r₀.re| := abs_pos.mpr (sub_ne_zero.mpr (hx r₀ hr₀))
    have hval_ge : ‖a‖ * δ ^ (S.card - 1) * |x - r₀.re| ≤ ‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖ := by
      rw [← Finset.mul_prod_erase S _ hr₀]
      calc _ = ‖a‖ * (|x - r₀.re| * δ ^ (S.card - 1)) := by ring
        _ ≤ ‖a‖ * (‖(x : ℂ) - r₀‖ * ∏ r ∈ S.erase r₀, ‖(x : ℂ) - r‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hre_le hprod_other (pow_nonneg hδ_pos.le _) (norm_nonneg _)) ha_pos.le
    have hpow_le : g x ≤ C₂ * |x - r₀.re| ^ α := by
      rw [hg_eq]
      calc _ ≤ (‖a‖ * δ ^ (S.card - 1) * |x - r₀.re|) ^ α :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hval_ge hα_neg.le
        _ = (‖a‖ * δ ^ (S.card - 1)) ^ α * |x - r₀.re| ^ α :=
            Real.mul_rpow (by positivity) hre_pos.le
        _ = (‖a‖ ^ α * (δ ^ (S.card - 1)) ^ α) * |x - r₀.re| ^ α := by
            rw [Real.mul_rpow ha_pos.le (pow_nonneg hδ_pos.le _)]
        _ = C₂ * |x - r₀.re| ^ α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
    have hsum_ge := Finset.single_le_sum (f := fun r : ℂ ↦ |x - r.re| ^ α)
      (fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hr₀
    calc g x ≤ C₂ * |x - r₀.re| ^ α := hpow_le
      _ ≤ C₂ * ∑ r ∈ S, |x - r.re| ^ α := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ ≤ C₁ + C₂ * ∑ r ∈ S, |x - r.re| ^ α := le_add_of_nonneg_left (by positivity)
  · push Not at hclose
    have hprod_ge : δ ^ S.card ≤ ∏ r ∈ S, ‖(x : ℂ) - r‖ := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) hclose
    have hpow_le : g x ≤ C₁ := by
      rw [hg_eq]
      calc _ ≤ (‖a‖ * δ ^ S.card) ^ α := Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_left hprod_ge ha_pos.le) hα_neg.le
        _ = ‖a‖ ^ α * (δ ^ S.card) ^ α := Real.mul_rpow ha_pos.le (pow_nonneg hδ_pos.le _)
        _ = C₁ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
    have hnn : 0 ≤ C₂ * ∑ r ∈ S, |x - r.re| ^ α :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    linarith

/-- **Mahler's integrability theorem**: for a degree-$n$ ($n \ge 3$) homogeneous complex binary
form $F$ with nonzero classical discriminant, $x \mapsto |F(x, 1)|^{-2/n}$ is Lebesgue integrable
on $\mathbb{R}$. -/
theorem integrable_rpow_fundamentalRegion_of_discr_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hD : binaryFormClassicDiscr n F ≠ 0) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n)) := by
  classical
  set p : ℂ[X] := binaryFormToPoly n (mvPolyToBinaryForm n F)
  obtain ⟨hdeg_ge, hsep⟩ := (binaryFormClassicDiscr_ne_zero_iff_roots_simple (by omega) hF).mp hD
  rw [← binaryFormToPoly_mvPolyToBinaryForm hF] at hdeg_ge hsep
  set a : ℂ := p.leadingCoeff
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hsep.ne_zero)
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hnodup : p.roots.Nodup := nodup_roots hsep
  set S : Finset ℂ := p.roots.toFinset
  have hS_card : S.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← splits_iff_card_roots.mp hsplits]
  have hp_fac : ∀ x : ℝ, ‖F.eval ![↑x, 1]‖ = ‖a‖ * ∏ r ∈ S, ‖(x : ℂ) - r‖ := fun x ↦ by
    have hp_eq := C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hsplits)
    have hprod_eq : (p.roots.map fun r ↦ X - C r).prod = ∏ r ∈ S, (X - C r) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    rw [← eval_binaryFormToPoly_mvPolyToBinaryForm hF]; change ‖p.eval (x : ℂ)‖ = _
    rw [← hp_eq, hprod_eq, eval_mul, eval_C, eval_prod, norm_mul, norm_prod]
    simp [a, eval_sub, eval_X, eval_C]
  set α : ℝ := -(2 : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_neg : α < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
  have hα_gt : -1 < α := by dsimp [α]; rw [lt_div_iff₀ hn_pos]; linarith
  have hdeg_ge' : n - 1 ≤ p.natDegree := hdeg_ge
  have hd_ge : 2 ≤ S.card := by omega
  have hdα_lt : (S.card : ℝ) * α < -1 := by
    dsimp [α]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by rw [hS_card]; exact_mod_cast hdeg_ge'
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; linarith
  have hg_meas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ ‖F.eval ![↑x, 1]‖ ^ α) MeasureTheory.volume :=
    ((continuous_eval_real_one F).norm.measurable.pow_const α).aestronglyMeasurable
  set M : ℝ := 1 + ∑ r ∈ S, ‖r‖
  obtain ⟨hint_left, hint_right⟩ :=
    integrableOn_rpow_tail ha_pos hg_meas hα_neg hdα_lt (fun x ↦ by rw [hp_fac])
  have hint_core := integrableOn_rpow_core ha_pos hd_ge hg_meas hα_neg hα_gt
    (fun x ↦ by rw [hp_fac]) (-2 * M) (2 * M)
  have huniv : Set.Iio (-2 * M) ∪ Set.Icc (-2 * M) (2 * M) ∪ Set.Ioi (2 * M) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : x < -2 * M
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 2 * M
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← MeasureTheory.integrableOn_univ, ← huniv]
  exact (hint_left.union hint_core).union hint_right

/-- **Mahler's finiteness theorem**: for a degree-$n$ ($n \ge 3$) homogeneous complex binary form
$F$ with nonzero classical discriminant, $\mathcal{R}_F$ has finite planar Lebesgue measure. -/
theorem volume_fundamentalRegion_lt_top_of_discr_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hD : binaryFormClassicDiscr n F ≠ 0) : MeasureTheory.volume (fundamentalRegion F) < ⊤ :=
  volume_fundamentalRegion_lt_top_of_integrable (by omega) hF
    (fun h0 ↦ hD (by rw [h0, binaryFormClassicDiscr_zero_form (by omega)]))
    (integrable_rpow_fundamentalRegion_of_discr_ne_zero hn hF hD)

/-- **Bean's integral formula for nondegenerate forms**: for a degree-$n$ ($n \ge 3$) homogeneous
complex binary form $F$ with nonzero classical discriminant,
$A_F = \int_{-\infty}^{\infty} |F(x, 1)|^{-2/n}\,dx$. -/
theorem fundamentalRegionArea_eq_integral {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hD : binaryFormClassicDiscr n F ≠ 0) :
    fundamentalRegionArea F = ∫ x : ℝ, ‖F.eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n) :=
  fundamentalRegionArea_eq_integral_of_integrable (by omega) hF
    (fun h0 ↦ hD (by rw [h0, binaryFormClassicDiscr_zero_form (by omega)]))
    (integrable_rpow_fundamentalRegion_of_discr_ne_zero hn hF hD)

/-! #### Scaling and $\mathrm{GL}_2(\mathbb{R})$ Transformation Laws -/

private def finTwoEquivProd : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma volume_prod_preimage_linearMap {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hL : LinearMap.det L ≠ 0) (s : Set (ℝ × ℝ)) :
    MeasureTheory.volume (L ⁻¹' s) =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| * MeasureTheory.volume s := by
  have : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
    rw [MeasureTheory.Measure.volume_eq_prod]; infer_instance
  exact MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hL s

/-- Scaling law for `volume (fundamentalRegion (c • F))` (`1 ≤ n`, `c ≠ 0`). -/
theorem volume_fundamentalRegion_smul {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    MeasureTheory.volume (fundamentalRegion (c • F)) =
      ENNReal.ofReal (‖c‖ ^ (-(2 : ℝ) / n)) * MeasureTheory.volume (fundamentalRegion F) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set r : ℝ := ‖c‖ ^ ((1 : ℝ) / n); have hr_pos : 0 < r := Real.rpow_pos_of_pos hc_pos _
  have hr_pow : r ^ n = ‖c‖ := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := r • LinearMap.id
  have hdet : LinearMap.det L = r ^ 2 := by
    dsimp [L]; rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod,
      Module.finrank_self]
  have hpre : fundamentalRegion (c • F) = L ⁻¹' fundamentalRegion F := by
    ext p
    simp only [Set.mem_preimage, mem_fundamentalRegion_iff, L, LinearMap.smul_apply,
      LinearMap.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, norm_mul]
    have hvec : (![(↑(r * p.1) : ℂ), (↑(r * p.2) : ℂ)] : Fin 2 → ℂ) =
        (r : ℂ) • (![(↑p.1 : ℂ), (↑p.2 : ℂ)] : Fin 2 → ℂ) := by ext i; fin_cases i <;> simp
    rw [hvec, hF.eval_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr_pos, hr_pow]
  rw [hpre, volume_prod_preimage_linearMap (by rw [hdet]; positivity)]
  congr 2
  rw [hdet, abs_inv, abs_of_pos (pow_pos hr_pos 2), ← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hc_pos.le]; congr 1; push_cast; ring

/-- Scaling law for `fundamentalRegionArea`: $A_{c F} = |c|^{-2/n} A_F$ (`1 ≤ n`, `c ≠ 0`). -/
theorem fundamentalRegionArea_smul {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    fundamentalRegionArea (c • F) = ‖c‖ ^ (-(2 : ℝ) / n) * fundamentalRegionArea F := by
  rw [fundamentalRegionArea_def, fundamentalRegionArea_def, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, volume_fundamentalRegion_smul hn hF hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- $\mathrm{GL}_2(\mathbb{R})$ transformation law for `volume (fundamentalRegion F)`. -/
theorem volume_fundamentalRegion_linearSubst (F : MvPolynomial (Fin 2) ℂ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    MeasureTheory.volume (fundamentalRegion (MvPolynomial.linearSubst (M.map Complex.ofReal) F)) =
      ENNReal.ofReal |M.det|⁻¹ * MeasureTheory.volume (fundamentalRegion F) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (finTwoEquivProd : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ).comp
      (M.mulVecLin.comp (finTwoEquivProd.symm : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ))
  have hL_apply : ∀ p : ℝ × ℝ,
      L p = (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) := fun p ↦ by
    change ((M *ᵥ ![p.1, p.2]) 0, (M *ᵥ ![p.1, p.2]) 1) = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : LinearMap.det L = M.det := by dsimp [L]; rw [LinearMap.det_conj, Matrix.det_mulVecLin]
  have hpre : fundamentalRegion (MvPolynomial.linearSubst (M.map Complex.ofReal) F) =
      L ⁻¹' fundamentalRegion F := by
    ext p
    simp only [Set.mem_preimage, mem_fundamentalRegion_iff, MvPolynomial.eval_linearSubst,
      hL_apply]
    have hvec : (M.map Complex.ofReal) *ᵥ ![(p.1 : ℂ), (p.2 : ℂ)] =
        ![((M 0 0 * p.1 + M 0 1 * p.2 : ℝ) : ℂ), ((M 1 0 * p.1 + M 1 1 * p.2 : ℝ) : ℂ)] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec]
  rw [hpre, volume_prod_preimage_linearMap (by rwa [hdet]), hdet, abs_inv]

/-- $\mathrm{GL}_2(\mathbb{R})$ transformation law: $A_{F \circ M} = |\det M|^{-1} A_F$. -/
theorem fundamentalRegionArea_linearSubst (F : MvPolynomial (Fin 2) ℂ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    fundamentalRegionArea (MvPolynomial.linearSubst (M.map Complex.ofReal) F) =
      |M.det|⁻¹ * fundamentalRegionArea F := by
  rw [fundamentalRegionArea_def, fundamentalRegionArea_def, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, volume_fundamentalRegion_linearSubst F hM, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

/-- Scaling invariance of Bean's invariant: $Q(c F) = Q(F)$ (`2 ≤ n`, homogeneous `F`, `c ≠ 0`). -/
theorem beanInvariant_smul {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    beanInvariant n (c • F) = beanInvariant n F := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [beanInvariant_def, beanInvariant_def, binaryFormClassicDiscr_smul hn c F, norm_mul,
    norm_pow, Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (norm_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c),
    fundamentalRegionArea_smul (by omega) hF hc]
  rw [show ((2 * (n - 1) : ℕ) : ℝ) * ((1 : ℝ) / (n * (n - 1))) = (2 : ℝ) / n by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hn_pos.ne', hn1_pos.ne']]
  calc _ = (‖c‖ ^ ((2 : ℝ) / n) * ‖c‖ ^ (-(2 : ℝ) / n)) *
        (‖binaryFormClassicDiscr n F‖ ^ ((1 : ℝ) / (n * (n - 1))) * fundamentalRegionArea F) := by
          ring
    _ = _ := by
      rw [← Real.rpow_add hc_pos, show (2 : ℝ) / n + -(2 : ℝ) / n = 0 by ring,
        Real.rpow_zero, one_mul]

/-- $\mathrm{GL}_2(\mathbb{R})$ invariance of Bean's invariant: $Q(F \circ M) = Q(F)$. -/
theorem beanInvariant_linearSubst {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    beanInvariant n (MvPolynomial.linearSubst (M.map Complex.ofReal) F) = beanInvariant n F := by
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdet_map : (M.map Complex.ofReal).det = (M.det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix M).det = Complex.ofRealHom M.det
    exact (RingHom.map_det Complex.ofRealHom M).symm
  rw [beanInvariant_def, beanInvariant_def, binaryFormClassicDiscr_linearSubst hn _ hF,
    hdet_map, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (norm_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    fundamentalRegionArea_linearSubst F hM]
  rw [show ((n * (n - 1) : ℕ) : ℝ) * ((1 : ℝ) / (n * (n - 1))) = 1 by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hn_pos.ne', hn1_pos.ne'], Real.rpow_one]
  calc _ = (|M.det| * |M.det|⁻¹) *
        (‖binaryFormClassicDiscr n F‖ ^ ((1 : ℝ) / (n * (n - 1))) * fundamentalRegionArea F) := by
          ring
    _ = _ := by rw [mul_inv_cancel₀ hdet_pos.ne', one_mul]

/-! #### Concrete Non-Degenerate and Degenerate Witnesses -/

/-- The Fermat cubic $X_0^3 + X_1^3$ has classical discriminant $-27 \neq 0$. -/
theorem binaryFormClassicDiscr_fermat_cubic {K : Type*} [Field K] [CharZero K] :
    binaryFormClassicDiscr 3
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3 + MvPolynomial.X 1 ^ 3) = -27 := by
  have hvec : mvPolyToBinaryForm 3
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3 + MvPolynomial.X 1 ^ 3) =
      sumPowBinaryForm 3 := by
    apply binaryFormToPoly_injective 3
    have hhom : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3 +
        MvPolynomial.X 1 ^ 3).IsHomogeneous 3 :=
      ((MvPolynomial.isHomogeneous_X K 0).pow 3).add ((MvPolynomial.isHomogeneous_X K 1).pow 3)
    rw [binaryFormToPoly_mvPolyToBinaryForm hhom]; ext k; rw [coeff_binaryFormToPoly]
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, sumPowBinaryForm_apply, coeff_add, coeff_X_pow, coeff_one]
    by_cases hk : k < 4
    · interval_cases k <;> simp
    · simp [hk, show k ≠ 0 by omega, show k ≠ 3 by omega]
  rw [binaryFormClassicDiscr_of_two_le (by omega), hvec,
    binaryFormDiscr_sumPowBinaryForm (by omega)]
  norm_num

private lemma isHomogeneous_fermat_cubic :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 + MvPolynomial.X 1 ^ 3).IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X ℂ 0).pow 3).add ((MvPolynomial.isHomogeneous_X ℂ 1).pow 3)

/-- The fundamental region of $X_0^3 + X_1^3$ has finite planar Lebesgue measure. -/
theorem volume_fundamentalRegion_fermat_cubic_lt_top :
    MeasureTheory.volume
      (fundamentalRegion ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 +
        MvPolynomial.X 1 ^ 3)) < ⊤ :=
  volume_fundamentalRegion_lt_top_of_discr_ne_zero le_rfl isHomogeneous_fermat_cubic
    (by rw [binaryFormClassicDiscr_fermat_cubic]; norm_num)

/-- The fundamental region of $X_0^3 + X_1^3$ has strictly positive area. -/
theorem fundamentalRegionArea_fermat_cubic_pos :
    0 < fundamentalRegionArea
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 + MvPolynomial.X 1 ^ 3) := by
  set F : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2) ⊆ fundamentalRegion F := by
    intro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩; rw [mem_fundamentalRegion_iff]
    simp only [F, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ‖(p.1 : ℂ) ^ 3 + (p.2 : ℂ) ^ 3‖ ≤ ‖(p.1 : ℂ) ^ 3‖ + ‖(p.2 : ℂ) ^ 3‖ := norm_add_le _ _
      _ = p.1 ^ 3 + p.2 ^ 3 := by
        simp [norm_pow, Complex.norm_real, abs_of_nonneg hx0, abs_of_nonneg hy0]
      _ ≤ (1 / 2) ^ 3 + (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hbox_pos : 0 < MeasureTheory.volume
      (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    norm_num
  rw [fundamentalRegionArea_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hbox_pos (MeasureTheory.measure_mono hsub)).ne'
    volume_fundamentalRegion_fermat_cubic_lt_top.ne

/-- Bean's invariant of $X_0^3 + X_1^3$ is strictly positive. -/
theorem beanInvariant_fermat_cubic_pos :
    0 < beanInvariant 3
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3 + MvPolynomial.X 1 ^ 3) := by
  rw [beanInvariant_def, binaryFormClassicDiscr_fermat_cubic]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) fundamentalRegionArea_fermat_cubic_pos

/-- The degenerate binary cubic $X_0^3$ has classical discriminant $0$. -/
theorem binaryFormClassicDiscr_X_zero_cube {K : Type*} [Field K] [CharZero K] :
    binaryFormClassicDiscr 3 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3) = 0 := by
  have hprod : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 3 =
      ∏ _i : Fin 3, (MvPolynomial.C (1 : K) * MvPolynomial.X 0 +
        MvPolynomial.C (0 : K) * MvPolynomial.X 1) := by simp
  rw [hprod, binaryFormClassicDiscr_prod_linear_eq_prod (by omega), Fin.prod_univ_three]; simp

/-- The degenerate binary cubic $X_0^3$ has infinite-area fundamental region. -/
theorem volume_fundamentalRegion_X_zero_cube :
    MeasureTheory.volume
      (fundamentalRegion ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3)) = ⊤ := by
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) ⊆
      fundamentalRegion ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 3) := by
    intro p ⟨⟨hx0, hx1⟩, _⟩; rw [mem_fundamentalRegion_iff]
    simp only [map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx0]
    exact pow_le_one₀ hx0 hx1
  have hstrip : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) = ⊤ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
      Real.volume_univ]; simp
  exact eq_top_iff.mpr (hstrip ▸ MeasureTheory.measure_mono hsub)

end FundamentalRegion

end Polynomial
