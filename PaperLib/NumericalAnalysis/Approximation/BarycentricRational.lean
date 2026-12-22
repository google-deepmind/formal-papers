module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.FieldTheory.RatFunc.Mobius

import PaperLib.FieldTheory.RatFunc.FractionDegree
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.FieldTheory.RatFunc.Basic

/-!
# Barycentric Rational Functions and the Arrowhead Eigenvalue Pencil

This module develops the algebraic, analytic, and spectral theory of barycentric rational
representations over arbitrary fields and normed fields:

1. **Bounded-degree rational functions (`RatFunc.IsOfDegreeLE`)**: unreduced fraction
   characterization, elementary closure properties, and exact invariance under post-composition
   $(a r + b) / (c r + d)$ and pre-composition by $\mathrm{GL}_2(K)$ Möbius automorphisms
   (`Matrix.GeneralLinearGroup.mobiusAut`).
2. **Barycentric polynomials, quotients, and rational functions (`RatFunc.barycentricClearPoly`,
   `RatFunc.barycentricQuotient`, `RatFunc.barycentricRatFunc`)**: weight linearity, degree bounds,
   nodal evaluation and nonvanishing, off-node clearing identities, compatibility with
   `RatFunc.eval`, exact surjectivity onto `RatFunc.IsOfDegreeLE n` on $n + 1$ distinct support
   points via Lagrange interpolation, removable-singularity nodal limits over normed fields, and
   Möbius weight transformations.
3. **Nakatsukasa–Sète–Trefethen arrowhead generalized eigenvalue pencil
   (`RatFunc.barycentricPencilB`, `RatFunc.barycentricPencilE`)**: exact polynomial and scalar
   determinant formulas $\det(z B - E_{t,\beta}) = -P_{t,\beta}(z)$ via Schur complements in
   $K(X)$, characterizing zeros, poles, and level sets as generalized eigenvalues.
4. **Concrete rational witnesses**: two-node positive, negative, and sharpness witnesses over
   $\mathbb{Q}$.

## Main declarations

- `RatFunc.IsOfDegreeLE`, `RatFunc.isOfDegreeLE_iff_exists_div`,
  `RatFunc.isOfDegreeLE_mobiusPost_iff`, `RatFunc.isOfDegreeLE_mobiusAut_iff`
- `RatFunc.barycentricClearPoly`, `RatFunc.barycentricQuotient`, `RatFunc.barycentricRatFunc`,
  `RatFunc.lagrangeBarycentricWeight`, `RatFunc.exists_barycentricRatFunc_eq_of_isOfDegreeLE`,
  `RatFunc.barycentricRatFunc_mobiusWeights`, `RatFunc.tendsto_barycentricQuotient_nhdsWithin_ne`
- `RatFunc.barycentricPencilB`, `RatFunc.barycentricPencilE`,
  `RatFunc.det_X_smul_barycentricPencilB_sub_E`, `RatFunc.det_zsmul_barycentricPencilB_sub_E`,
  `RatFunc.exists_barycentricPencil_eigenvector_iff`,
  `RatFunc.eval_barycentricRatFunc_eq_iff_exists_eigenvector`

## References

* Lloyd N. Trefethen, Heather D. Wilber, *Computation of Zolotarev rational functions*,
  arXiv:2408.14092 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Topology Matrix MatrixGroups

namespace RatFunc

/-! ### Rational functions of degree at most `n` and Möbius invariance -/

section IsOfDegreeLE

variable {K : Type*} [Field K]

/-- A rational function `r ∈ K(X)` has degree at most `n` (`r ∈ R_n(K)`) if both its normalized
numerator `r.num` and its monic denominator `r.denom` have natural degree at most `n`. -/
def IsOfDegreeLE (n : ℕ) (r : RatFunc K) : Prop :=
  r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n

/-- Definitional equation for `RatFunc.IsOfDegreeLE`. -/
theorem isOfDegreeLE_def (n : ℕ) (r : RatFunc K) :
    IsOfDegreeLE n r = (r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n) := rfl

/-- Characterization of `RatFunc.IsOfDegreeLE` via reduced numerator and denominator degrees. -/
@[grind =]
theorem isOfDegreeLE_iff {n : ℕ} {r : RatFunc K} :
    r.IsOfDegreeLE n ↔ r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n := Iff.rfl

/-- Monotonicity of `RatFunc.IsOfDegreeLE` in the degree bound. -/
theorem IsOfDegreeLE.mono {m n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE m) (hmn : m ≤ n) :
    r.IsOfDegreeLE n :=
  ⟨hr.1.trans hmn, hr.2.trans hmn⟩

@[simp] theorem isOfDegreeLE_zero (n : ℕ) : (0 : RatFunc K).IsOfDegreeLE n := by
  simp [isOfDegreeLE_iff]

@[simp] theorem isOfDegreeLE_one (n : ℕ) : (1 : RatFunc K).IsOfDegreeLE n := by
  simp [isOfDegreeLE_iff]

@[simp] theorem isOfDegreeLE_C (n : ℕ) (c : K) : (C c : RatFunc K).IsOfDegreeLE n := by
  simp [isOfDegreeLE_iff]

/-- Rational functions of degree at most `0` are precisely the constant rational functions. -/
theorem isOfDegreeLE_zero_iff {r : RatFunc K} : r.IsOfDegreeLE 0 ↔ ∃ c : K, r = C c := by
  rw [isOfDegreeLE_iff, Nat.le_zero, Nat.le_zero, eq_C_iff]

/-- A polynomial embedded into `RatFunc K` has degree at most `n` iff its `natDegree` is `≤ n`. -/
@[simp, grind =]
theorem isOfDegreeLE_algebraMap_iff {n : ℕ} {p : K[X]} :
    (algebraMap K[X] (RatFunc K) p).IsOfDegreeLE n ↔ p.natDegree ≤ n := by simp [isOfDegreeLE_iff]

/-- The indeterminate `X` has degree at most `n` whenever `1 ≤ n`. -/
theorem isOfDegreeLE_X {n : ℕ} (hn : 1 ≤ n) : (X : RatFunc K).IsOfDegreeLE n := by
  simpa [isOfDegreeLE_iff] using hn

/-- Any quotient `p / q` of polynomials of natural degree at most `n` has rational degree `≤ n`
(including when `q = 0`, where `p / 0 = 0`). -/
theorem isOfDegreeLE_div_of_natDegree_le {n : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).IsOfDegreeLE n :=
  ⟨(natDegree_num_div_le p q).trans hp, (natDegree_denom_div_le p q).trans hq⟩

/-- Unreduced fraction characterization: `r` has degree at most `n` iff `r = p / q` for some
polynomials `p, q ∈ K[X]` with `q ≠ 0`, `p.natDegree ≤ n`, and `q.natDegree ≤ n`. -/
theorem isOfDegreeLE_iff_exists_div {n : ℕ} {r : RatFunc K} :
    r.IsOfDegreeLE n ↔
      ∃ p q : K[X], q ≠ 0 ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
        r = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
  refine ⟨fun hr ↦ ⟨r.num, r.denom, r.denom_ne_zero, hr.1, hr.2, (num_div_denom r).symm⟩, ?_⟩
  rintro ⟨p, q, -, hp, hq, rfl⟩
  exact isOfDegreeLE_div_of_natDegree_le hp hq

/-- Closure of `RatFunc.IsOfDegreeLE` under negation. -/
theorem IsOfDegreeLE.neg {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) :
    (-r).IsOfDegreeLE n := by
  have h : -r = algebraMap K[X] (RatFunc K) (-r.num) / algebraMap K[X] (RatFunc K) r.denom := by
    rw [map_neg, neg_div, num_div_denom]
  rw [h]
  exact isOfDegreeLE_div_of_natDegree_le (by simpa using hr.1) hr.2

@[simp, grind =]
theorem isOfDegreeLE_neg_iff {n : ℕ} {r : RatFunc K} :
    (-r).IsOfDegreeLE n ↔ r.IsOfDegreeLE n :=
  ⟨fun h ↦ neg_neg r ▸ h.neg, IsOfDegreeLE.neg⟩

/-- Closure of `RatFunc.IsOfDegreeLE` under multiplicative inversion. -/
theorem IsOfDegreeLE.inv {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) :
    r⁻¹.IsOfDegreeLE n := by
  have h : r⁻¹ = algebraMap K[X] (RatFunc K) r.denom / algebraMap K[X] (RatFunc K) r.num := by
    conv_lhs => rw [← num_div_denom r, inv_div]
  rw [h]
  exact isOfDegreeLE_div_of_natDegree_le hr.2 hr.1

@[simp, grind =]
theorem isOfDegreeLE_inv_iff {n : ℕ} {r : RatFunc K} :
    r⁻¹.IsOfDegreeLE n ↔ r.IsOfDegreeLE n :=
  ⟨fun h ↦ inv_inv r ▸ h.inv, IsOfDegreeLE.inv⟩

/-- Post-composition of a degree-`≤ n` rational function by any linear fractional expression
`(a r + b) / (c r + d)` has degree at most `n`. -/
theorem IsOfDegreeLE.mobiusPost {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n)
    (a b c d : K) :
    ((C a * r + C b) / (C c * r + C d)).IsOfDegreeLE n := by
  have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := algebraMap_ne_zero r.denom_ne_zero
  have hlin (u v : K) : (Polynomial.C u * r.num + Polynomial.C v * r.denom).natDegree ≤ n :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hr.1)
        ((Polynomial.natDegree_C_mul_le _ _).trans hr.2))
  have hrew : (C a * r + C b) / (C c * r + C d) =
      algebraMap K[X] (RatFunc K) (Polynomial.C a * r.num + Polynomial.C b * r.denom) /
        algebraMap K[X] (RatFunc K) (Polynomial.C c * r.num + Polynomial.C d * r.denom) := by
    conv_lhs => rw [← num_div_denom r]
    rw [← algebraMap_C a, ← algebraMap_C b, ← algebraMap_C c, ← algebraMap_C d,
      mul_div_assoc', div_add' _ _ _ hden, mul_div_assoc', div_add' _ _ _ hden,
      div_div_div_cancel_right₀ hden]
    simp [map_add, map_mul]
  rw [hrew]
  exact isOfDegreeLE_div_of_natDegree_le (hlin a b) (hlin c d)

/-- Closure of `RatFunc.IsOfDegreeLE` under left multiplication by a constant. -/
theorem IsOfDegreeLE.const_mul {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) (c : K) :
    (C c * r).IsOfDegreeLE n := by simpa using hr.mobiusPost c 0 0 1

/-- Closure of `RatFunc.IsOfDegreeLE` under right multiplication by a constant. -/
theorem IsOfDegreeLE.mul_const {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) (c : K) :
    (r * C c).IsOfDegreeLE n := mul_comm r (C c) ▸ hr.const_mul c

/-- Closure of `RatFunc.IsOfDegreeLE` under scalar multiplication by `c : K`. -/
theorem IsOfDegreeLE.smul {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) (c : K) :
    (c • r).IsOfDegreeLE n := smul_eq_C_mul c r ▸ hr.const_mul c

/-- Closure of `RatFunc.IsOfDegreeLE` under adding a constant. -/
theorem IsOfDegreeLE.add_C {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) (c : K) :
    (r + C c).IsOfDegreeLE n := by simpa using hr.mobiusPost 1 c 0 1

/-- Closure of `RatFunc.IsOfDegreeLE` under subtracting a constant. -/
theorem IsOfDegreeLE.sub_C {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n) (c : K) :
    (r - C c).IsOfDegreeLE n := by simpa [sub_eq_add_neg] using hr.add_C (-c)

private lemma eq_of_mul_mobius_den {a b c d : K} (hdet : a * d - b * c ≠ 0) {r s : RatFunc K}
    (hden : C c * r + C d ≠ 0) (hs : s * (C c * r + C d) = C a * r + C b) :
    (C d * s + C (-b)) / (C (-c) * s + C a) = r := by
  have hinv_mul : (C (-c) * s + C a) * (C c * r + C d) = C (a * d - b * c) := by
    rw [map_neg, map_sub, map_mul, map_mul]
    linear_combination -(C c) * hs
  have hinv_ne : C (-c) * s + C a ≠ 0 := fun h0 ↦
    ((map_eq_zero_iff C C_injective).not.mpr hdet) (by rw [← hinv_mul, h0, zero_mul])
  rw [div_eq_iff hinv_ne, map_neg, map_neg]
  refine mul_right_cancel₀ hden ?_
  linear_combination (C c * r + C d) * hs

/-- Exact algebraic inversion of a post-composed Möbius transform `s = (a r + b) / (c r + d)`
when `a d - b c ≠ 0` and `c r + d ≠ 0`. -/
theorem eq_mobiusPost_inv {a b c d : K} (hdet : a * d - b * c ≠ 0) {r : RatFunc K}
    (hden : C c * r + C d ≠ 0) :
    (C d * ((C a * r + C b) / (C c * r + C d)) + C (-b)) /
      (C (-c) * ((C a * r + C b) / (C c * r + C d)) + C a) = r :=
  eq_of_mul_mobius_den hdet hden (div_mul_cancel₀ _ hden)

/-- Post-composition by an invertible Möbius transformation `(a r + b) / (c r + d)`
(`a d - b c ≠ 0`) preserves `RatFunc.IsOfDegreeLE n` unconditionally in `r`. -/
theorem isOfDegreeLE_mobiusPost_iff {n : ℕ} {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (r : RatFunc K) :
    ((C a * r + C b) / (C c * r + C d)).IsOfDegreeLE n ↔ r.IsOfDegreeLE n := by
  refine ⟨fun hs ↦ ?_, fun hr ↦ hr.mobiusPost a b c d⟩
  by_cases hden : C c * r + C d = 0
  · have hc : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hden
      have hd : d = 0 := C_injective (hden.trans (map_zero C).symm)
      exact hdet (by simp [hd])
    have hr_eq : r = C (-d / c) := by
      rw [map_div₀, map_neg, eq_div_iff ((map_eq_zero_iff C C_injective).not.mpr hc), mul_comm]
      linear_combination hden
    exact hr_eq ▸ isOfDegreeLE_C n _
  · exact eq_mobiusPost_inv hdet hden ▸ hs.mobiusPost d (-b) (-c) a

private noncomputable def homogenizeLinear (a b c d : K) (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (p.coeff i) *
      (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ i *
      (Polynomial.C c * Polynomial.X + Polynomial.C d) ^ (n - i)

private lemma natDegree_homogenizeLinear_le (a b c d : K) (n : ℕ) (p : K[X]) :
    (homogenizeLinear a b c d n p).natDegree ≤ n := by
  have hlin (u v : K) : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le u Polynomial.X).trans (by simp))
        ((Polynomial.natDegree_C v).le.trans (Nat.zero_le 1)))
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun i hi ↦ ?_⟩
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow1 : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ i).natDegree ≤ i :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left i (hlin a b))
  have hpow2 : ((Polynomial.C c * Polynomial.X + Polynomial.C d) ^ (n - i)).natDegree ≤ n - i :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - i) (hlin c d))
  refine Polynomial.natDegree_mul_le.trans ?_
  refine (add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hpow1) hpow2).trans ?_
  omega

private lemma aeval_mobiusOf_mul_den_pow {a b c d : K} (hdet : a * d - b * c ≠ 0)
    {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    Polynomial.aeval (TauCeti.RatFunc.mobiusOf a b c d) p * (C c * X + C d) ^ n =
      algebraMap K[X] (RatFunc K) (homogenizeLinear a b c d n p) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [map_sum, Finset.sum_mul, homogenizeLinear, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hden : C c * X + C d ≠ 0 := TauCeti.RatFunc.mobiusOf_den_ne_zero hdet
  have hpow_split : (C c * X + C d) ^ n = (C c * X + C d) ^ i * (C c * X + C d) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq_C,
    algebraMap_C, algebraMap_X, TauCeti.RatFunc.mobiusOf_def]
  rw [div_pow, hpow_split, mul_assoc (C (p.coeff i)), ← mul_assoc ((C a * X + C b) ^ i / _),
    div_mul_cancel₀ _ (pow_ne_zero i hden), mul_assoc]

private lemma isOfDegreeLE_of_algEquiv_apply_X {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n)
    (σ : RatFunc K ≃ₐ[K] RatFunc K) {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (hσ : σ X = TauCeti.RatFunc.mobiusOf a b c d) :
    (σ r).IsOfDegreeLE n := by
  have hpoly (p : K[X]) : σ (algebraMap K[X] (RatFunc K) p) =
      Polynomial.aeval (TauCeti.RatFunc.mobiusOf a b c d) p := by
    rw [← aeval_X_left_eq_algebraMap, ← hσ, Polynomial.aeval_algHom_apply]
  have hpow_ne : (C c * X + C d) ^ n ≠ 0 :=
    pow_ne_zero n (TauCeti.RatFunc.mobiusOf_den_ne_zero hdet)
  have hrew : σ r =
      algebraMap K[X] (RatFunc K) (homogenizeLinear a b c d n r.num) /
        algebraMap K[X] (RatFunc K) (homogenizeLinear a b c d n r.denom) := by
    conv_lhs => rw [← num_div_denom r, map_div₀, hpoly, hpoly]
    rw [← mul_div_mul_right _ _ hpow_ne,
      aeval_mobiusOf_mul_den_pow hdet hr.1, aeval_mobiusOf_mul_den_pow hdet hr.2]
  rw [hrew]
  exact isOfDegreeLE_div_of_natDegree_le
    (natDegree_homogenizeLinear_le a b c d n r.num)
    (natDegree_homogenizeLinear_le a b c d n r.denom)

/-- Pre-composition by `TauCeti.RatFunc.mobiusAutOf hdet` preserves `RatFunc.IsOfDegreeLE n`. -/
theorem IsOfDegreeLE.mobiusAutOf {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n)
    {a b c d : K} (hdet : a * d - b * c ≠ 0) :
    (TauCeti.RatFunc.mobiusAutOf hdet r).IsOfDegreeLE n :=
  isOfDegreeLE_of_algEquiv_apply_X hr (TauCeti.RatFunc.mobiusAutOf hdet) hdet
    (TauCeti.RatFunc.mobiusAutOf_X hdet)

/-- Pre-composition by `Matrix.GeneralLinearGroup.mobiusAut g` preserves
`RatFunc.IsOfDegreeLE n`. -/
theorem IsOfDegreeLE.mobiusAut {n : ℕ} {r : RatFunc K} (hr : r.IsOfDegreeLE n)
    (g : GL (Fin 2) K) :
    (Matrix.GeneralLinearGroup.mobiusAut g r).IsOfDegreeLE n := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using g.det_ne_zero
  refine isOfDegreeLE_of_algEquiv_apply_X hr (Matrix.GeneralLinearGroup.mobiusAut g) hdet ?_
  rw [Matrix.GeneralLinearGroup.mobiusAut_X, Matrix.GeneralLinearGroup.mobius_def]

/-- Exact invariance of `RatFunc.IsOfDegreeLE n` under pre-composition by any Möbius automorphism
`Matrix.GeneralLinearGroup.mobiusAut g` (`g ∈ GL₂(K)`). -/
@[simp, grind =]
theorem isOfDegreeLE_mobiusAut_iff (g : GL (Fin 2) K) {n : ℕ} {r : RatFunc K} :
    (Matrix.GeneralLinearGroup.mobiusAut g r).IsOfDegreeLE n ↔ r.IsOfDegreeLE n := by
  refine ⟨fun h ↦ ?_, fun hr ↦ hr.mobiusAut g⟩
  have hcomp : (Matrix.GeneralLinearGroup.mobiusAut g).trans
      (Matrix.GeneralLinearGroup.mobiusAut g⁻¹) = AlgEquiv.refl := by
    refine TauCeti.RatFunc.algEquiv_ext ?_
    rw [AlgEquiv.trans_apply, Matrix.GeneralLinearGroup.mobiusAut_X,
      Matrix.GeneralLinearGroup.mobiusAut_mobius, _root_.mul_inv_cancel g,
      Matrix.GeneralLinearGroup.mobius_one]
    rfl
  have hinv : Matrix.GeneralLinearGroup.mobiusAut g⁻¹
      (Matrix.GeneralLinearGroup.mobiusAut g r) = r :=
    DFunLike.congr_fun hcomp r
  exact hinv ▸ h.mobiusAut g⁻¹

end IsOfDegreeLE

/-! ### Barycentric clearing polynomials, quotients, and rational functions -/

section BarycentricQuotient

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The pointwise barycentric quotient `(∑ k, α k / (z - t k)) / (∑ k, β k / (z - t k))`
at `z : K` associated to support points `t : ι → K` and weights `α β : ι → K`. -/
noncomputable def barycentricQuotient (t α β : ι → K) (z : K) : K :=
  (∑ k, α k / (z - t k)) / (∑ k, β k / (z - t k))

/-- Definitional equation for `RatFunc.barycentricQuotient`. -/
theorem barycentricQuotient_def (t α β : ι → K) (z : K) :
    barycentricQuotient t α β z = (∑ k, α k / (z - t k)) / (∑ k, β k / (z - t k)) := rfl

/-- Pointwise Möbius weight transformation of `RatFunc.barycentricQuotient` away from zeros of
`∑ k, β k / (z - t k)`. -/
theorem barycentricQuotient_mobiusWeights (t α β : ι → K) (a b c d : K) {z : K}
    (hβ : ∑ k, β k / (z - t k) ≠ 0) :
    barycentricQuotient t (a • α + b • β) (c • α + d • β) z =
      (a * barycentricQuotient t α β z + b) / (c * barycentricQuotient t α β z + d) := by
  have hlin (u v : K) :
      ∑ k, (u • α + v • β) k / (z - t k) =
        u * (∑ k, α k / (z - t k)) + v * (∑ k, β k / (z - t k)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [barycentricQuotient_def, barycentricQuotient_def, hlin a b, hlin c d,
    mul_div_assoc', div_add' _ _ _ hβ, mul_div_assoc', div_add' _ _ _ hβ,
    div_div_div_cancel_right₀ hβ]

end BarycentricQuotient

section BarycentricClearPoly

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cleared barycentric polynomial
`∑ k, C (γ k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j))` in `K[X]`. -/
noncomputable def barycentricClearPoly (t γ : ι → K) : K[X] :=
  ∑ k, Polynomial.C (γ k) * ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (t j))

/-- Definitional equation for `RatFunc.barycentricClearPoly`. -/
theorem barycentricClearPoly_def (t γ : ι → K) :
    barycentricClearPoly t γ =
      ∑ k, Polynomial.C (γ k) * ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (t j)) :=
  rfl

/-- The barycentric rational function `P_{t,α} / P_{t,β} ∈ K(X)` associated to support points
`t : ι → K` and weights `α β : ι → K`. -/
noncomputable def barycentricRatFunc (t α β : ι → K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (barycentricClearPoly t α) /
    algebraMap K[X] (RatFunc K) (barycentricClearPoly t β)

/-- Definitional equation for `RatFunc.barycentricRatFunc`. -/
theorem barycentricRatFunc_def (t α β : ι → K) :
    barycentricRatFunc t α β =
      algebraMap K[X] (RatFunc K) (barycentricClearPoly t α) /
        algebraMap K[X] (RatFunc K) (barycentricClearPoly t β) := rfl

/-- The first-kind nodal Lagrange barycentric weight `(∏ j ∈ Finset.univ.erase k, (t k - t j))⁻¹`
at support index `k : ι`. -/
noncomputable def lagrangeBarycentricWeight (t : ι → K) (k : ι) : K :=
  (∏ j ∈ Finset.univ.erase k, (t k - t j))⁻¹

/-- Definitional equation for `RatFunc.lagrangeBarycentricWeight`. -/
theorem lagrangeBarycentricWeight_def (t : ι → K) (k : ι) :
    lagrangeBarycentricWeight t k = (∏ j ∈ Finset.univ.erase k, (t k - t j))⁻¹ := rfl

@[simp, grind =]
theorem barycentricClearPoly_zero (t : ι → K) : barycentricClearPoly t 0 = 0 := by
  simp [barycentricClearPoly_def]

@[simp, grind =]
theorem barycentricClearPoly_neg (t γ : ι → K) :
    barycentricClearPoly t (-γ) = -barycentricClearPoly t γ := by
  simp [barycentricClearPoly_def, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem barycentricClearPoly_add (t α β : ι → K) :
    barycentricClearPoly t (α + β) = barycentricClearPoly t α + barycentricClearPoly t β := by
  simp only [barycentricClearPoly_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem barycentricClearPoly_sub (t α β : ι → K) :
    barycentricClearPoly t (α - β) = barycentricClearPoly t α - barycentricClearPoly t β := by
  simp only [barycentricClearPoly_def, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem barycentricClearPoly_smul (t : ι → K) (c : K) (γ : ι → K) :
    barycentricClearPoly t (c • γ) = Polynomial.C c * barycentricClearPoly t γ := by
  simp only [barycentricClearPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    Finset.mul_sum]

/-- Positive affine weight shift identity for `RatFunc.barycentricClearPoly`. -/
theorem barycentricClearPoly_add_smul (t α β : ι → K) (c : K) :
    barycentricClearPoly t (α + c • β) =
      barycentricClearPoly t α + Polynomial.C c * barycentricClearPoly t β := by
  rw [barycentricClearPoly_add, barycentricClearPoly_smul]

/-- Negative affine weight shift identity for `RatFunc.barycentricClearPoly`. -/
theorem barycentricClearPoly_sub_smul (t α β : ι → K) (c : K) :
    barycentricClearPoly t (α - c • β) =
      barycentricClearPoly t α - Polynomial.C c * barycentricClearPoly t β := by
  rw [barycentricClearPoly_sub, barycentricClearPoly_smul]

/-- The cleared barycentric polynomial on `ι` has natural degree at most `Fintype.card ι - 1`
(including when `ι` is empty, where `0 - 1 = 0`). -/
theorem natDegree_barycentricClearPoly_le (t γ : ι → K) :
    (barycentricClearPoly t γ).natDegree ≤ Fintype.card ι - 1 := by
  rw [barycentricClearPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
  have hdeg : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (t j))).natDegree =
      (Finset.univ.erase k).card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (t j)]
    simp
  rw [hdeg, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]

/-- On `Fin (n + 1)`, the cleared barycentric polynomial has natural degree at most `n`. -/
theorem natDegree_barycentricClearPoly_fin_le {n : ℕ} (t γ : Fin (n + 1) → K) :
    (barycentricClearPoly t γ).natDegree ≤ n := by
  simpa using natDegree_barycentricClearPoly_le t γ

/-- Evaluating `RatFunc.barycentricClearPoly t γ` at support point `t k` isolates the `k`-th
weight multiplied by the nodal product `∏ j ∈ Finset.univ.erase k, (t k - t j)`. -/
theorem eval_barycentricClearPoly_node (t γ : ι → K) (k : ι) :
    (barycentricClearPoly t γ).eval (t k) =
      γ k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [barycentricClearPoly_def, Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hzero : ∑ i ∈ Finset.univ.erase k,
      (Polynomial.C (γ i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))).eval (t k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ k⟩
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero hik (by simp), mul_zero]
  rw [hzero, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  exact congrArg (γ k * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp)

private lemma prod_node_sub_ne_zero {t : ι → K} (ht : Function.Injective t) (k : ι) :
    ∏ j ∈ Finset.univ.erase k, (t k - t j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj ↦ sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hj).symm)

/-- For pairwise distinct support points `t`, `barycentricClearPoly t β = 0` iff all weights
`β k` vanish. -/
theorem barycentricClearPoly_eq_zero_iff {t : ι → K} (ht : Function.Injective t) (β : ι → K) :
    barycentricClearPoly t β = 0 ↔ ∀ k, β k = 0 := by
  refine ⟨fun h0 k ↦ ?_, fun h ↦ by simp [barycentricClearPoly_def, h]⟩
  have hev : (barycentricClearPoly t β).eval (t k) = 0 := by simp [h0]
  rw [eval_barycentricClearPoly_node] at hev
  exact (mul_eq_zero.mp hev).resolve_right (prod_node_sub_ne_zero ht k)

/-- For pairwise distinct support points `t`, `barycentricClearPoly t β ≠ 0` iff at least one
weight `β k` is nonzero. -/
theorem barycentricClearPoly_ne_zero_iff {t : ι → K} (ht : Function.Injective t) (β : ι → K) :
    barycentricClearPoly t β ≠ 0 ↔ ∃ k, β k ≠ 0 := by
  rw [Ne, barycentricClearPoly_eq_zero_iff ht, not_forall]

/-- Off-node clearing identity: for any `z` distinct from all support points `t k`,
`(barycentricClearPoly t γ).eval z = (∏ j, (z - t j)) * ∑ k, γ k / (z - t k)`. -/
theorem eval_barycentricClearPoly_of_ne (t γ : ι → K) {z : K} (hz : ∀ k, z ≠ t k) :
    (barycentricClearPoly t γ).eval z =
      (∏ j, (z - t j)) * ∑ k, γ k / (z - t k) := by
  rw [barycentricClearPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : z - t k ≠ 0 := sub_ne_zero.mpr (hz k)
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - t j) (Finset.mem_univ k),
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (t j)).eval z) =
      ∏ j ∈ Finset.univ.erase k, (z - t j) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hprod, mul_comm (z - t k), mul_assoc, mul_div_cancel₀ _ hzk, mul_comm]

/-- Off the support points, the quotient of cleared barycentric polynomials equals the pointwise
barycentric quotient `RatFunc.barycentricQuotient`. -/
theorem eval_barycentricClearPoly_div_eq_barycentricQuotient (t α β : ι → K) {z : K}
    (hz : ∀ k, z ≠ t k) :
    (barycentricClearPoly t α).eval z / (barycentricClearPoly t β).eval z =
      barycentricQuotient t α β z := by
  have hprod : (∏ j, (z - t j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz j)
  rw [eval_barycentricClearPoly_of_ne t α hz, eval_barycentricClearPoly_of_ne t β hz,
    mul_div_mul_left _ _ hprod, barycentricQuotient_def]

/-- Evaluating a polynomial quotient `p / q ∈ K(X)` via `RatFunc.eval (RingHom.id K) z` agrees
with `p.eval z / q.eval z` at every `z : K` where `q.eval z ≠ 0`. -/
theorem eval_id_div_of_eval_ne_zero (p : K[X]) {q : K[X]} {z : K} (hqz : q.eval z ≠ 0) :
    eval (RingHom.id K) z (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval z / q.eval z := by
  have hq : q ≠ 0 := fun h0 ↦ hqz (h0 ▸ Polynomial.eval_zero)
  set r := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hden_z : r.denom.eval z ≠ 0 := fun h0 ↦
    hqz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (denom_div_dvd p q) h0)
  have hcross : (r.num * q).eval z = (p * r.denom).eval z :=
    congrArg (Polynomial.eval z) ((num_mul_eq_mul_denom_iff hq).mpr rfl)
  simp only [Polynomial.eval_mul] at hcross
  change r.num.eval₂ (RingHom.id K) z / r.denom.eval₂ (RingHom.id K) z = p.eval z / q.eval z
  rw [Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_div_iff hden_z hqz]
  exact hcross

/-- At every `z : K` where `(barycentricClearPoly t β).eval z ≠ 0`, `RatFunc.eval` of
`barycentricRatFunc t α β` equals `(barycentricClearPoly t α).eval z /
(barycentricClearPoly t β).eval z`. -/
theorem eval_barycentricRatFunc_of_eval_ne_zero (t α β : ι → K) {z : K}
    (hβz : (barycentricClearPoly t β).eval z ≠ 0) :
    eval (RingHom.id K) z (barycentricRatFunc t α β) =
      (barycentricClearPoly t α).eval z / (barycentricClearPoly t β).eval z :=
  eval_id_div_of_eval_ne_zero (barycentricClearPoly t α) hβz

/-- Off the support nodes and away from roots of `barycentricClearPoly t β`, `RatFunc.eval` of
`barycentricRatFunc t α β` equals `barycentricQuotient t α β z`. -/
theorem eval_barycentricRatFunc_eq_barycentricQuotient (t α β : ι → K) {z : K}
    (hβz : (barycentricClearPoly t β).eval z ≠ 0) (hz : ∀ k, z ≠ t k) :
    eval (RingHom.id K) z (barycentricRatFunc t α β) = barycentricQuotient t α β z := by
  rw [eval_barycentricRatFunc_of_eval_ne_zero t α β hβz,
    eval_barycentricClearPoly_div_eq_barycentricQuotient t α β hz]

/-- Scaling nodal values `v` by the first-kind barycentric weights `lagrangeBarycentricWeight t`
identifies `barycentricClearPoly` with `Lagrange.interpolate Finset.univ t v`. -/
theorem barycentricClearPoly_mul_lagrangeBarycentricWeight (t v : ι → K) :
    barycentricClearPoly t (fun k ↦ v k * lagrangeBarycentricWeight t k) =
      Lagrange.interpolate Finset.univ t v := by
  rw [barycentricClearPoly_def, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Lagrange.basis, lagrangeBarycentricWeight_def, map_mul, mul_assoc]
  congr 1
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]

/-- Every barycentric rational function on `n + 1` support points has degree at most `n`. -/
theorem isOfDegreeLE_barycentricRatFunc {n : ℕ} (t α β : Fin (n + 1) → K) :
    (barycentricRatFunc t α β).IsOfDegreeLE n :=
  isOfDegreeLE_div_of_natDegree_le (natDegree_barycentricClearPoly_fin_le t α)
    (natDegree_barycentricClearPoly_fin_le t β)

/-- Exact surjectivity onto `RatFunc.IsOfDegreeLE n`: for any `n + 1` pairwise distinct support
points `t : Fin (n + 1) → K` and any `r : RatFunc K` of degree at most `n`, there exist weights
`α β : Fin (n + 1) → K` with `β ≠ 0` such that `barycentricRatFunc t α β = r`. -/
theorem exists_barycentricRatFunc_eq_of_isOfDegreeLE {n : ℕ} {t : Fin (n + 1) → K}
    (ht : Function.Injective t) {r : RatFunc K} (hr : r.IsOfDegreeLE n) :
    ∃ α β : Fin (n + 1) → K, (∃ k, β k ≠ 0) ∧ barycentricRatFunc t α β = r := by
  have hinterp (p : K[X]) (hp : p.natDegree ≤ n) :
      barycentricClearPoly t (fun k ↦ p.eval (t k) * lagrangeBarycentricWeight t k) = p := by
    rw [barycentricClearPoly_mul_lagrangeBarycentricWeight]
    refine (Lagrange.eq_interpolate ht.injOn
      (lt_of_le_of_lt Polynomial.degree_le_natDegree ?_)).symm
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  refine ⟨fun k ↦ r.num.eval (t k) * lagrangeBarycentricWeight t k,
    fun k ↦ r.denom.eval (t k) * lagrangeBarycentricWeight t k, ?_, ?_⟩
  · exact (barycentricClearPoly_ne_zero_iff ht _).mp ((hinterp r.denom hr.2).symm ▸ r.denom_ne_zero)
  · rw [barycentricRatFunc_def, hinterp r.num hr.1, hinterp r.denom hr.2, num_div_denom]

/-- Möbius transformation of barycentric weight pairs: whenever `barycentricClearPoly t β ≠ 0`,
replacing `(α, β)` by `(a • α + b • β, c • α + d • β)` post-composes `barycentricRatFunc t α β`
by `r ↦ (a r + b) / (c r + d)`. -/
theorem barycentricRatFunc_mobiusWeights (t α β : ι → K) (a b c d : K)
    (hβ : barycentricClearPoly t β ≠ 0) :
    barycentricRatFunc t (a • α + b • β) (c • α + d • β) =
      (C a * barycentricRatFunc t α β + C b) / (C c * barycentricRatFunc t α β + C d) := by
  have hQ : algebraMap K[X] (RatFunc K) (barycentricClearPoly t β) ≠ 0 := algebraMap_ne_zero hβ
  rw [barycentricRatFunc_def, barycentricRatFunc_def, barycentricClearPoly_add,
    barycentricClearPoly_add, barycentricClearPoly_smul, barycentricClearPoly_smul,
    barycentricClearPoly_smul, barycentricClearPoly_smul]
  simp only [map_add, map_mul, algebraMap_C]
  rw [mul_div_assoc', div_add' _ _ _ hQ, mul_div_assoc', div_add' _ _ _ hQ,
    div_div_div_cancel_right₀ hQ]

/-- Adding `c • β` to the numerator weights `α` shifts `barycentricRatFunc t α β` by `C c`
whenever `barycentricClearPoly t β ≠ 0`. -/
theorem barycentricRatFunc_add_smul (t α β : ι → K) (c : K) (hβ : barycentricClearPoly t β ≠ 0) :
    barycentricRatFunc t (α + c • β) β = barycentricRatFunc t α β + C c := by
  simpa using barycentricRatFunc_mobiusWeights t α β 1 c 0 1 hβ

/-- Subtracting `c • β` from the numerator weights `α` shifts `barycentricRatFunc t α β` by `-C c`
whenever `barycentricClearPoly t β ≠ 0`. -/
theorem barycentricRatFunc_sub_smul (t α β : ι → K) (c : K) (hβ : barycentricClearPoly t β ≠ 0) :
    barycentricRatFunc t (α - c • β) β = barycentricRatFunc t α β - C c := by
  simpa [sub_eq_add_neg] using barycentricRatFunc_add_smul t α β (-c) hβ

/-- Nodal quotient identity: for injective support points `t`, the ratio of cleared barycentric
polynomials at node `t k` equals `α k / β k`. -/
theorem eval_barycentricClearPoly_div_node {t : ι → K} (ht : Function.Injective t)
    (α β : ι → K) (k : ι) :
    (barycentricClearPoly t α).eval (t k) / (barycentricClearPoly t β).eval (t k) =
      α k / β k := by
  rw [eval_barycentricClearPoly_node, eval_barycentricClearPoly_node,
    mul_div_mul_right _ _ (prod_node_sub_ne_zero ht k)]

/-- Nodal interpolation of `RatFunc.barycentricRatFunc`: if `t` is injective and `β k ≠ 0`, then
`barycentricRatFunc t α β` evaluates via `RatFunc.eval (RingHom.id K) (t k)` to `α k / β k`. -/
theorem eval_barycentricRatFunc_node {t : ι → K} (ht : Function.Injective t) (α : ι → K)
    {β : ι → K} {k : ι} (hβ : β k ≠ 0) :
    eval (RingHom.id K) (t k) (barycentricRatFunc t α β) = α k / β k := by
  have hβz : (barycentricClearPoly t β).eval (t k) ≠ 0 := by
    rw [eval_barycentricClearPoly_node]
    exact mul_ne_zero hβ (prod_node_sub_ne_zero ht k)
  rw [eval_barycentricRatFunc_of_eval_ne_zero t α β hβz,
    eval_barycentricClearPoly_div_node ht α β k]

end BarycentricClearPoly

/-! ### Removable-singularity nodal limit over normed fields -/

section NormedField

variable {K : Type*} [NormedField K] {ι : Type*} [Fintype ι]

/-- Removable-singularity limit of the barycentric quotient at a support point: over any normed
field `K`, if `t : ι → K` is injective and `β k ≠ 0`, then `barycentricQuotient t α β z`
converges to `α k / β k` along the punctured neighborhood filter `𝓝[≠] (t k)`. -/
theorem tendsto_barycentricQuotient_nhdsWithin_ne {t : ι → K} (ht : Function.Injective t)
    (α : ι → K) {β : ι → K} {k : ι} (hβ : β k ≠ 0) :
    Filter.Tendsto (barycentricQuotient t α β) (𝓝[≠] (t k)) (𝓝 (α k / β k)) := by
  classical
  have hev_ne : ∀ᶠ z in 𝓝[≠] (t k), ∀ j, z ≠ t j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hjk : j = k
    · exact hjk ▸ self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (ht.ne (Ne.symm hjk)))
  have hβ_node : (barycentricClearPoly t β).eval (t k) ≠ 0 :=
    eval_barycentricClearPoly_node t β k ▸ mul_ne_zero hβ (prod_node_sub_ne_zero ht k)
  have hlim_poly : Filter.Tendsto
      (fun z ↦ (barycentricClearPoly t α).eval z / (barycentricClearPoly t β).eval z)
      (𝓝[≠] (t k)) (𝓝 (α k / β k)) :=
    eval_barycentricClearPoly_div_node ht α β k ▸
      ((barycentricClearPoly t α).continuousWithinAt).div
        ((barycentricClearPoly t β).continuousWithinAt) hβ_node
  exact hlim_poly.congr' (hev_ne.mono fun z hz ↦
    eval_barycentricClearPoly_div_eq_barycentricQuotient t α β hz)

end NormedField

/-! ### Nakatsukasa–Sète–Trefethen arrowhead generalized eigenvalue pencil -/

section ArrowheadPencilDefs

variable {ι K : Type*} [Zero K] [One K] [DecidableEq ι]

/-- The mass/weight matrix `B` of the `(card ι + 1) × (card ι + 1)` bordered arrowhead pencil on
`Option ι`, equal to `0` on the border row/column `none` and the identity matrix on `some j`. -/
def barycentricPencilB : Matrix (Option ι) (Option ι) K :=
  Matrix.of fun | none, _ => 0 | _, none => 0 | some j, some k => if j = k then 1 else 0

/-- Definitional equation for `RatFunc.barycentricPencilB`. -/
theorem barycentricPencilB_def :
    (barycentricPencilB : Matrix (Option ι) (Option ι) K) =
      Matrix.of fun | none, _ => 0 | _, none => 0 | some j, some k => if j = k then 1 else 0 := rfl

@[simp, grind =] theorem barycentricPencilB_none_left (col : Option ι) :
    (barycentricPencilB : Matrix (Option ι) (Option ι) K) none col = 0 := rfl

@[simp, grind =] theorem barycentricPencilB_none_right (row : Option ι) :
    (barycentricPencilB : Matrix (Option ι) (Option ι) K) row none = 0 := by cases row <;> rfl

@[simp, grind =] theorem barycentricPencilB_some_some (j k : ι) :
    (barycentricPencilB : Matrix (Option ι) (Option ι) K) (some j) (some k) =
      if j = k then 1 else 0 := rfl

/-- The bordered arrowhead matrix `E` of the Nakatsukasa–Sète–Trefethen (`prz`) generalized
eigenvalue pencil on `Option ι` associated to support points `t` and weights `β`. -/
def barycentricPencilE (t β : ι → K) : Matrix (Option ι) (Option ι) K :=
  Matrix.of fun
    | none, none => 0 | none, some k => β k | some _, none => 1
    | some j, some k => if j = k then t j else 0

/-- Definitional equation for `RatFunc.barycentricPencilE`. -/
theorem barycentricPencilE_def (t β : ι → K) :
    barycentricPencilE t β = Matrix.of fun
      | none, none => 0 | none, some k => β k | some _, none => 1
      | some j, some k => if j = k then t j else 0 := rfl

@[simp, grind =] theorem barycentricPencilE_none_none (t β : ι → K) :
    barycentricPencilE t β none none = 0 := rfl

@[simp, grind =] theorem barycentricPencilE_none_some (t β : ι → K) (k : ι) :
    barycentricPencilE t β none (some k) = β k := rfl

@[simp, grind =] theorem barycentricPencilE_some_none (t β : ι → K) (j : ι) :
    barycentricPencilE t β (some j) none = 1 := rfl

@[simp, grind =] theorem barycentricPencilE_some_some (t β : ι → K) (j k : ι) :
    barycentricPencilE t β (some j) (some k) = if j = k then t j else 0 := rfl

end ArrowheadPencilDefs

section ArrowheadPencilDet

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

private def unitSumEquivOption (ι : Type*) : Unit ⊕ ι ≃ Option ι where
  toFun | Sum.inl _ => none | Sum.inr j => some j
  invFun | none => Sum.inl () | some j => Sum.inr j
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Exact polynomial determinant identity for the bordered arrowhead pencil `(E, B)` over `K[X]`:
`det(X • B - E) = -barycentricClearPoly t β`. -/
theorem det_X_smul_barycentricPencilB_sub_E (t β : ι → K) :
    ((Polynomial.X : K[X]) •
          (barycentricPencilB : Matrix (Option ι) (Option ι) K).map Polynomial.C -
        (barycentricPencilE t β).map Polynomial.C).det =
      -barycentricClearPoly t β := by
  apply algebraMap_injective K
  set P : Matrix (Option ι) (Option ι) K[X] :=
    (Polynomial.X : K[X]) •
        (barycentricPencilB : Matrix (Option ι) (Option ι) K).map Polynomial.C -
      (barycentricPencilE t β).map Polynomial.C
  rw [RingHom.map_det (algebraMap K[X] (RatFunc K)) P]
  let A : Matrix Unit Unit (RatFunc K) := 0
  let B₁₂ : Matrix Unit ι (RatFunc K) := Matrix.of fun _ k ↦ -C (β k)
  let C₂₁ : Matrix ι Unit (RatFunc K) := Matrix.of fun _ _ ↦ -1
  let D : Matrix ι ι (RatFunc K) := Matrix.diagonal fun j ↦ X - C (t j)
  let Dinv : Matrix ι ι (RatFunc K) := Matrix.diagonal fun j ↦ (X - C (t j))⁻¹
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun j ↦
      mul_inv_cancel₀ (TauCeti.RatFunc.X_sub_C_ne_zero (t j)))).trans Matrix.diagonal_one
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun j ↦
      inv_mul_cancel₀ (TauCeti.RatFunc.X_sub_C_ne_zero (t j)))).trans Matrix.diagonal_one
  let _ : Invertible D := ⟨Dinv, hDinvD, hDD⟩
  have hblock :
      ((algebraMap K[X] (RatFunc K)).mapMatrix P).submatrix
        (unitSumEquivOption ι) (unitSumEquivOption ι) =
      Matrix.fromBlocks A B₁₂ C₂₁ D := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [P, A, unitSumEquivOption]
    · simp [P, B₁₂, unitSumEquivOption]
    · simp [P, C₂₁, unitSumEquivOption]
    · by_cases hij : i = j <;> simp [P, D, unitSumEquivOption, hij, Matrix.diagonal]
  rw [← Matrix.det_submatrix_equiv_self (unitSumEquivOption ι), hblock,
    Matrix.det_fromBlocks₂₂, Matrix.det_diagonal, Matrix.det_unique]
  have hschur : (A - B₁₂ * ⅟D * C₂₁) () () = -∑ k, C (β k) * (X - C (t k))⁻¹ := by
    have hd : (⅟D : Matrix ι ι (RatFunc K)) = Dinv := rfl
    rw [hd, Matrix.sub_apply, show A () () = 0 from rfl, zero_sub, neg_inj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp [B₁₂, C₂₁]
  rw [hschur, mul_neg, map_neg, barycentricClearPoly_def, map_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j : ι ↦ X - C (t j)) (Finset.mem_univ k)]
  have hne : (X - C (t k) : RatFunc K) ≠ 0 := TauCeti.RatFunc.X_sub_C_ne_zero (t k)
  simp only [map_mul, map_prod, map_sub, algebraMap_C, algebraMap_X]
  calc
    ((X - C (t k)) * ∏ x ∈ Finset.univ.erase k, (X - C (t x))) *
        (C (β k) * (X - C (t k))⁻¹) =
      C (β k) * ((X - C (t k)) * (X - C (t k))⁻¹) *
        ∏ x ∈ Finset.univ.erase k, (X - C (t x)) := by ring
    _ = C (β k) * ∏ x ∈ Finset.univ.erase k, (X - C (t x)) := by
      rw [mul_inv_cancel₀ hne, mul_one]

/-- **Nakatsukasa–Sète–Trefethen arrowhead determinant formula**: for any support points `t`,
weights `β`, and scalar `z : K`, `det(z • B - E_{t,β}) = -(barycentricClearPoly t β).eval z`. -/
theorem det_zsmul_barycentricPencilB_sub_E (t β : ι → K) (z : K) :
    (z • barycentricPencilB - barycentricPencilE t β).det =
      -(barycentricClearPoly t β).eval z := by
  set P : Matrix (Option ι) (Option ι) K[X] :=
    (Polynomial.X : K[X]) •
        (barycentricPencilB : Matrix (Option ι) (Option ι) K).map Polynomial.C -
      (barycentricPencilE t β).map Polynomial.C
  have heval : (Polynomial.evalRingHom z).mapMatrix P =
      z • barycentricPencilB - barycentricPencilE t β := by
    ext i j
    simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  rw [← heval, ← RingHom.map_det, Polynomial.coe_evalRingHom,
    det_X_smul_barycentricPencilB_sub_E, Polynomial.eval_neg]

/-- `det(z • B - E_{t,β}) = 0` if and only if `z` is a root of `barycentricClearPoly t β`. -/
theorem det_zsmul_barycentricPencilB_sub_E_eq_zero_iff (t β : ι → K) (z : K) :
    (z • barycentricPencilB - barycentricPencilE t β).det = 0 ↔
      (barycentricClearPoly t β).eval z = 0 := by
  rw [det_zsmul_barycentricPencilB_sub_E, neg_eq_zero]

/-- **Arrowhead generalized eigenvalue characterization**: `z : K` is a generalized eigenvalue of
`(barycentricPencilE t β, barycentricPencilB)` (`E v = z • (B v)` for some `v ≠ 0`) if and only if
`(barycentricClearPoly t β).eval z = 0`. -/
theorem exists_barycentricPencil_eigenvector_iff (t β : ι → K) (z : K) :
    (∃ v : Option ι → K, v ≠ 0 ∧ barycentricPencilE t β *ᵥ v = z • (barycentricPencilB *ᵥ v)) ↔
      (barycentricClearPoly t β).eval z = 0 := by
  rw [← det_zsmul_barycentricPencilB_sub_E_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm]

/-- Level-set / zero characterization via the shifted arrowhead generalized eigenvalue problem:
whenever `(barycentricClearPoly t β).eval z ≠ 0`, `barycentricRatFunc t α β` evaluates at `z` to
`c` if and only if `z` is a generalized eigenvalue of
`(barycentricPencilE t (α - c • β), barycentricPencilB)`. -/
theorem eval_barycentricRatFunc_eq_iff_exists_eigenvector (t α β : ι → K) (c z : K)
    (hβz : (barycentricClearPoly t β).eval z ≠ 0) :
    eval (RingHom.id K) z (barycentricRatFunc t α β) = c ↔
      ∃ v : Option ι → K,
        v ≠ 0 ∧ barycentricPencilE t (α - c • β) *ᵥ v = z • (barycentricPencilB *ᵥ v) := by
  rw [eval_barycentricRatFunc_of_eval_ne_zero t α β hβz, div_eq_iff hβz, ← sub_eq_zero,
    exists_barycentricPencil_eigenvector_iff, barycentricClearPoly_sub_smul]
  simp [mul_comm]

end ArrowheadPencilDet

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples over `ℚ` -/

section Witnesses

/-- Positive witness for `RatFunc.IsOfDegreeLE`: over `ℚ`, `(X + 1) / (X - 1)` has rational degree
at most `1` and does not have rational degree `0`. -/
theorem isOfDegreeLE_one_X_add_one_div_X_sub_one_rat :
    ((X + 1) / (X - 1) : RatFunc ℚ).IsOfDegreeLE 1 ∧
      ¬ ((X + 1) / (X - 1) : RatFunc ℚ).IsOfDegreeLE 0 := by
  have hmap : ((X + 1) / (X - 1) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1) := by simp [map_add, map_sub]
  have hcop : IsCoprime (Polynomial.X + 1 : ℚ[X]) (Polynomial.X - 1) :=
    ⟨Polynomial.C (2⁻¹ : ℚ), -Polynomial.C (2⁻¹ : ℚ), by
      calc
        Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1) +
            (-Polynomial.C (2⁻¹ : ℚ)) * (Polynomial.X - 1)
          = Polynomial.C (2⁻¹ : ℚ) * 2 := by ring
        _ = Polynomial.C (2⁻¹ : ℚ) * Polynomial.C 2 := by rw [Polynomial.C_ofNat]
        _ = 1 := by rw [← map_mul]; norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact isOfDegreeLE_div_of_natDegree_le
      (Polynomial.natDegree_X_add_C (1 : ℚ)).le (Polynomial.natDegree_X_sub_C (1 : ℚ)).le
  · rw [isOfDegreeLE_zero_iff, hmap]
    exact div_ne_C_of_isCoprime hcop (Polynomial.X_sub_C_ne_zero 1) (by simp)

/-- Negative witness for `RatFunc.IsOfDegreeLE 1`: over `ℚ`, `(X ^ 2 + 1) / (X - 1)` has rational
degree at most `2` and does not have rational degree at most `1`. -/
theorem not_isOfDegreeLE_one_X_sq_add_one_div_X_sub_one_rat :
    ((X ^ 2 + 1) / (X - 1) : RatFunc ℚ).IsOfDegreeLE 2 ∧
      ¬ ((X ^ 2 + 1) / (X - 1) : RatFunc ℚ).IsOfDegreeLE 1 := by
  have hmap : ((X ^ 2 + 1) / (X - 1) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 + 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1) := by simp [map_add, map_sub, map_pow]
  have hdeg2 : (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by simp
  have hcop : IsCoprime (Polynomial.X ^ 2 + 1 : ℚ[X]) (Polynomial.X - 1) :=
    ⟨Polynomial.C (2⁻¹ : ℚ), -Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1), by
      calc
        Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X ^ 2 + 1) +
            (-Polynomial.C (2⁻¹ : ℚ) * (Polynomial.X + 1)) * (Polynomial.X - 1)
          = Polynomial.C (2⁻¹ : ℚ) * 2 := by ring
        _ = Polynomial.C (2⁻¹ : ℚ) * Polynomial.C 2 := by rw [Polynomial.C_ofNat]
        _ = 1 := by rw [← map_mul]; norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact isOfDegreeLE_div_of_natDegree_le hdeg2.le
      ((Polynomial.natDegree_X_sub_C (1 : ℚ)).le.trans (by norm_num))
  · rw [hmap, isOfDegreeLE_iff,
      natDegree_num_div_of_isCoprime hcop (Polynomial.X_sub_C_ne_zero 1), hdeg2]
    omega

/-- Explicit two-node barycentric and arrowhead witness on `Fin 2` over `ℚ`: with nodes
`t = ![-1, 1]`, `α = ![-1, 1]`, and `β = ![1, 1]`, `barycentricRatFunc t α β = X⁻¹`, the punctured
nodal limits at `-1` and `1` equal `-1` and `1`, and the arrowhead determinant vanishes at the
pole `0` while taking the nonzero value `-4` at `z = 2`. -/
theorem twoNode_barycentric_inv_witness_rat :
    let t : Fin 2 → ℚ := ![-1, 1]
    let α : Fin 2 → ℚ := ![-1, 1]
    let β : Fin 2 → ℚ := ![1, 1]
    barycentricRatFunc t α β = X⁻¹ ∧
      Filter.Tendsto (barycentricQuotient t α β) (𝓝[≠] (-1 : ℚ)) (𝓝 (-1 : ℚ)) ∧
      Filter.Tendsto (barycentricQuotient t α β) (𝓝[≠] (1 : ℚ)) (𝓝 (1 : ℚ)) ∧
      ((0 : ℚ) • barycentricPencilB - barycentricPencilE t β).det = 0 ∧
      ((2 : ℚ) • barycentricPencilB - barycentricPencilE t β).det = -4 := by
  intro t α β
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [t] at hij
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hα : barycentricClearPoly t α = Polynomial.C 2 := by
    rw [barycentricClearPoly_def, Fin.sum_univ_two, h0, h1, Polynomial.C_ofNat]
    simp only [Finset.prod_singleton, t, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_neg, map_one]
    ring
  have hβ : barycentricClearPoly t β = Polynomial.C 2 * Polynomial.X := by
    rw [barycentricClearPoly_def, Fin.sum_univ_two, h0, h1, Polynomial.C_ofNat]
    simp only [Finset.prod_singleton, t, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_neg, map_one]
    ring
  have hβ0 : β 0 ≠ 0 := by norm_num [β]
  have hβ1 : β 1 ≠ 0 := by norm_num [β]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [barycentricRatFunc_def, hα, hβ, map_mul, algebraMap_C, algebraMap_X,
      div_mul_eq_div_div, div_self (by simp : (C (2 : ℚ) : RatFunc ℚ) ≠ 0), one_div]
  · simpa [t, α, β] using tendsto_barycentricQuotient_nhdsWithin_ne ht α hβ0
  · simpa [t, α, β] using tendsto_barycentricQuotient_nhdsWithin_ne ht α hβ1
  · rw [det_zsmul_barycentricPencilB_sub_E, hβ]; simp
  · rw [det_zsmul_barycentricPencilB_sub_E, hβ]; norm_num

/-- Sharpness witness for the nonzero-weight hypothesis `β k ≠ 0` in
`RatFunc.tendsto_barycentricQuotient_nhdsWithin_ne`: on `t = ![-1, 1]` with `α = β = ![0, 1]`,
`β 0 = 0`, `barycentricRatFunc t α β = 1`, and `barycentricQuotient t α β` converges along
`𝓝[≠] (-1)` to `1 ≠ 0 = α 0 / β 0`. -/
theorem twoNode_barycentric_zero_weight_sharpness_rat :
    let t : Fin 2 → ℚ := ![-1, 1]
    let α : Fin 2 → ℚ := ![0, 1]
    let β : Fin 2 → ℚ := ![0, 1]
    Function.Injective t ∧ β 0 = 0 ∧ barycentricRatFunc t α β = 1 ∧
      Filter.Tendsto (barycentricQuotient t α β) (𝓝[≠] (-1 : ℚ)) (𝓝 (1 : ℚ)) ∧
      α 0 / β 0 = 0 := by
  intro t α β
  have ht : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [t] at hij
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hβ_poly : barycentricClearPoly t β = Polynomial.X + 1 := by
    rw [barycentricClearPoly_def, Fin.sum_univ_two, h0, h1]; simp [t, β, sub_neg_eq_add]
  refine ⟨ht, rfl, ?_, ?_, by simp [α, β]⟩
  · change algebraMap ℚ[X] (RatFunc ℚ) (barycentricClearPoly t β) /
        algebraMap ℚ[X] (RatFunc ℚ) (barycentricClearPoly t β) = 1
    exact div_self (algebraMap_ne_zero (hβ_poly ▸ Polynomial.X_add_C_ne_zero 1))
  · have hmem : ({(-1 : ℚ)}ᶜ ∩ {(1 : ℚ)}ᶜ : Set ℚ) ∈ 𝓝[≠] (-1 : ℚ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num)))
    refine tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem fun z ⟨hz0, hz1⟩ ↦ ?_)
    have hz_all : ∀ k : Fin 2, z ≠ t k := fun k ↦ by
      fin_cases k
      · simpa [t] using hz0
      · simpa [t] using hz1
    rw [← eval_barycentricClearPoly_div_eq_barycentricQuotient t α β hz_all]
    change 1 = (barycentricClearPoly t β).eval z / (barycentricClearPoly t β).eval z
    rw [hβ_poly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact (div_self (fun hsum ↦ hz_all 0 (by simp [t]; linarith))).symm

end Witnesses

end RatFunc
