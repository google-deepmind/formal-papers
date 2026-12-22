module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Multidimensional Tensor-Product Bartlett, Dirichlet, and Fejér Kernels on the Unit Torus

This module constructs the anisotropic `d`-dimensional Bartlett lag weights, Dirichlet kernels,
Fejér kernels, associated Fejér probability measures, and Fejér–Cesàro convolution operators on the
compact additive torus `UnitAddTorus d = (ℝ / ℤ)^d` for any finite index type `d` (`[Fintype d]`)
and bandwidth tuple `N : d → ℕ`:

1. **Multidimensional Bartlett weight** `PaperLib.UnitAddTorus.mBartlettWeight N k = ∏ i,
   bartlettWeight (N i) (k i)`, with rectangular support `{k : ∀ i, |k i| < N i}` and
   coordinatewise limit `1` along `Filter.pi fun _ ↦ Filter.atTop`.
2. **Multidimensional Dirichlet kernel** `PaperLib.UnitAddTorus.mDirichletKernel N x`, its
   rectangular Fourier exponential expansion over `∏ i, [-N i, N i]`, symmetry, continuity, and
   unit integral.
3. **Multidimensional Fejér kernel** `PaperLib.UnitAddTorus.mFejerKernel N x`, its three canonical
   tensor identities (normalized squared modulus of a rectangular exponential sum,
   Bartlett-weighted trigonometric polynomial, and anisotropic Cesàro average of Dirichlet
   kernels), multivariate Fourier coefficients, unit mass under `∀ i, 0 < N i`, and induced
   probability measure `PaperLib.UnitAddTorus.mFejerMeasure N` (together with non-vacuity and
   boundary witnesses).
4. **Multidimensional Fejér–Cesàro convolution** `PaperLib.UnitAddTorus.mFejerConv N f` on
   Bochner-integrable functions `UnitAddTorus d → E`, change-of-variables symmetry, linearity,
   Bartlett–Fourier finite-sum representation on `UnitAddTorus d → ℂ`, and Fourier multiplier
   identity.

## Main declarations

* `PaperLib.UnitAddTorus.mBartlettWeight`, `PaperLib.UnitAddTorus.mBartlettWeight_ne_zero_iff`,
  `PaperLib.UnitAddTorus.mul_mBartlettWeight_eq_card_diag`: anisotropic product Bartlett weight on
  `d → ℤ`, its rectangular support `{k : ∀ i, |k i| < N i}`, and its diagonal pair-counting
  identity.
* `PaperLib.UnitAddTorus.mDirichletKernel`: anisotropic tensor-product Dirichlet kernel on
  `UnitAddTorus d`.
* `PaperLib.UnitAddTorus.ofReal_mDirichletKernel_eq_sum_mFourier`,
  `PaperLib.UnitAddTorus.mDirichletKernel_eq_sum_re_mFourier`: complex and real rectangular Fourier
  sum identities for `mDirichletKernel`.
* `PaperLib.UnitAddTorus.mFejerKernel`: anisotropic tensor-product Fejér kernel on `UnitAddTorus d`.
* `PaperLib.UnitAddTorus.mFejerKernel_eq_inv_prod_mul_norm_sum_sq`: squared-modulus exponential sum
  form.
* `PaperLib.UnitAddTorus.ofReal_mFejerKernel_eq_sum_mBartlettWeight`,
  `PaperLib.UnitAddTorus.mFejerKernel_eq_sum_mBartlettWeight`: complex and real multidimensional
  Bartlett–Fourier expansions.
* `PaperLib.UnitAddTorus.mFejerKernel_eq_cesaro_mDirichletKernel`: multidimensional Cesàro–Dirichlet
  representation.
* `PaperLib.UnitAddTorus.mFourierCoeff_mFejerKernel`: Fourier coefficients of `mFejerKernel N` equal
  `mBartlettWeight N`.
* `PaperLib.UnitAddTorus.integral_mFejerKernel`,
  `PaperLib.UnitAddTorus.integral_mFejerKernel_of_exists_zero`: unit integral when `∀ i, 0 < N i`
  and zero integral when `∃ i, N i = 0`.
* `PaperLib.UnitAddTorus.mFejerMeasure`, `PaperLib.UnitAddTorus.isProbabilityMeasure_mFejerMeasure`,
  `PaperLib.UnitAddTorus.not_isProbabilityMeasure_mFejerMeasure_of_exists_zero`: bundled Fejér
  measure with density `mFejerKernel N` on `UnitAddTorus d` and its probability-measure dichotomy.
* `PaperLib.UnitAddTorus.mFejerConv`: multidimensional Fejér–Cesàro convolution operator.
* `PaperLib.UnitAddTorus.mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff`,
  `PaperLib.UnitAddTorus.mFourierCoeff_mFejerConv`: Bartlett–Fourier polynomial expansion and
  multiplier identity for `mFejerConv`.

## References

* Nir Lev, Anton Tselishchev, *There are no unconditional Schauder frames of exponentials in
  $L^p$ spaces, $p \ne 2$*, arXiv:2610.14842 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Finset Topology

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

section Kernels

variable {d : Type*} [Fintype d]

/-! ### 1. Multidimensional Bartlett weight -/

/-- Anisotropic `d`-dimensional **Bartlett lag weight** `∏ i, bartlettWeight (N i) (k i)` for
coordinate bandwidths `N : d → ℕ` and multi-index lag `k : d → ℤ`. -/
def mBartlettWeight (N : d → ℕ) (k : d → ℤ) : ℝ :=
  ∏ i : d, AddCircle.bartlettWeight (N i) (k i)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mBartlettWeight`. -/
theorem mBartlettWeight_def (N : d → ℕ) (k : d → ℤ) :
    mBartlettWeight N k = ∏ i : d, AddCircle.bartlettWeight (N i) (k i) := by
  rfl

/-- At zero lag `k = 0`, `mBartlettWeight N 0 = 1` whenever every coordinate bandwidth `N i` is
positive. -/
@[simp, grind =]
theorem mBartlettWeight_zero_right {N : d → ℕ} (hN : ∀ i, 0 < N i) :
    mBartlettWeight N 0 = 1 :=
  Finset.prod_eq_one fun i _ ↦ AddCircle.bartlettWeight_zero_right (hN i)

/-- The multidimensional Bartlett lag weight is even in the multi-index lag `k`. -/
@[simp, grind =]
theorem mBartlettWeight_neg (N : d → ℕ) (k : d → ℤ) :
    mBartlettWeight N (-k) = mBartlettWeight N k := by
  simp [mBartlettWeight]

/-- Multidimensional Bartlett weights are nonnegative everywhere. -/
theorem mBartlettWeight_nonneg (N : d → ℕ) (k : d → ℤ) : 0 ≤ mBartlettWeight N k :=
  Finset.prod_nonneg fun i _ ↦ AddCircle.bartlettWeight_nonneg (N i) (k i)

/-- Multidimensional Bartlett weights are bounded above by `1`. -/
theorem mBartlettWeight_le_one (N : d → ℕ) (k : d → ℤ) : mBartlettWeight N k ≤ 1 := by
  rw [mBartlettWeight, show (1 : ℝ) = ∏ _i : d, (1 : ℝ) by simp]
  gcongr with i
  · intro j _
    exact AddCircle.bartlettWeight_nonneg (N j) (k j)
  · exact AddCircle.bartlettWeight_le_one (N i) (k i)

/-- `mBartlettWeight N k` vanishes whenever at least one coordinate satisfies `N i ≤ |k i|`. -/
theorem mBartlettWeight_eq_zero_of_exists_le {N : d → ℕ} {k : d → ℤ}
    (h : ∃ i, N i ≤ (k i).natAbs) : mBartlettWeight N k = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (AddCircle.bartlettWeight_of_le hi)

/-- The support of `mBartlettWeight N` is the open-boundary rectangular box
`{k : d → ℤ | ∀ i, |k i| < N i}`: `mBartlettWeight N k ≠ 0` if and only if `(k i).natAbs < N i`
for all `i : d`. -/
theorem mBartlettWeight_ne_zero_iff (N : d → ℕ) (k : d → ℤ) :
    mBartlettWeight N k ≠ 0 ↔ ∀ i : d, (k i).natAbs < N i := by
  simp [mBartlettWeight_def, Finset.prod_ne_zero_iff, AddCircle.bartlettWeight_ne_zero_iff]

/-- **Multidimensional diagonal pair-counting identity**: `(∏ i, N i) * mBartlettWeight N k`
counts the ordered grid pairs `(a, b) ∈ (∏ i, {0, …, N i - 1})²` at multi-index lag
`a - b = k`. -/
theorem mul_mBartlettWeight_eq_card_diag [DecidableEq d] (N : d → ℕ) (k : d → ℤ) :
    (∏ i : d, (N i : ℝ)) * mBartlettWeight N k =
      (#{p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
          (Fintype.piFinset fun i ↦ Finset.range (N i)) |
        (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k} : ℝ) := by
  rw [mBartlettWeight_def, ← Finset.prod_mul_distrib]
  simp_rw [AddCircle.mul_bartlettWeight_eq_card_diag, ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 1
  refine Finset.card_bij (fun f _ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, funext fun i ↦ ?_⟩
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).1
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).2
    · exact (Finset.mem_filter.mp (hf i)).2
  · intro f₁ _ f₂ _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact funext fun i ↦ Prod.ext (congr_fun h₁ i) (congr_fun h₂ i)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    refine ⟨fun i ↦ (p.1 i, p.2 i), Fintype.mem_piFinset.mpr fun i ↦ ?_, Prod.ext rfl rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.1 i, hp.1.2 i⟩, congr_fun hp.2 i⟩

/-- As every coordinate bandwidth `N i → ∞`, `mBartlettWeight N k → 1` for each fixed
`k : d → ℤ`. -/
theorem tendsto_mBartlettWeight (k : d → ℤ) :
    Tendsto (fun N : d → ℕ ↦ mBartlettWeight N k) (Filter.pi fun _ ↦ atTop) (nhds 1) := by
  have hpi : Tendsto (fun (N : d → ℕ) (i : d) ↦ AddCircle.bartlettWeight (N i) (k i))
      (Filter.pi fun _ ↦ atTop) (nhds fun _ : d ↦ (1 : ℝ)) :=
    tendsto_pi_nhds.mpr fun i ↦
      (AddCircle.tendsto_bartlettWeight_atTop (k i)).comp (tendsto_pi.mp tendsto_id i)
  have hcont : Continuous fun y : d → ℝ ↦ ∏ i : d, y i := by fun_prop
  simpa [mBartlettWeight, Function.comp_def] using
    (hcont.tendsto (fun _ : d ↦ (1 : ℝ))).comp hpi

/-! ### 2. Multidimensional Dirichlet kernel -/

/-- Anisotropic `d`-dimensional **Dirichlet kernel** on `UnitAddTorus d`, defined as the tensor
product `∏ i, dirichletKernel (N i) (x i)`. -/
def mDirichletKernel (N : d → ℕ) (x : UnitAddTorus d) : ℝ :=
  ∏ i : d, AddCircle.dirichletKernel (N i) (x i)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mDirichletKernel`. -/
theorem mDirichletKernel_def (N : d → ℕ) (x : UnitAddTorus d) :
    mDirichletKernel N x = ∏ i : d, AddCircle.dirichletKernel (N i) (x i) := by
  rfl

/-- Rectangular Fourier exponential expansion of the multidimensional Dirichlet kernel over the
hyperrectangle `∏ i, [-N i, N i]`. -/
theorem ofReal_mDirichletKernel_eq_sum_mFourier [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    (mDirichletKernel N x : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)), mFourier k x := by
  rw [mDirichletKernel, Complex.ofReal_prod]
  simp_rw [AddCircle.ofReal_dirichletKernel]
  rw [Finset.prod_univ_sum]
  rfl

/-- Real-part rectangular Fourier expansion of the multidimensional Dirichlet kernel over the
hyperrectangle `∏ i, [-N i, N i]`. -/
theorem mDirichletKernel_eq_sum_re_mFourier [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    mDirichletKernel N x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)), (mFourier k x).re := by
  have h := congrArg Complex.re (ofReal_mDirichletKernel_eq_sum_mFourier N x)
  simpa [Complex.re_sum] using h

/-- At the origin `0 : UnitAddTorus d`, `mDirichletKernel N 0 = ∏ i, (2 * N i + 1)`. -/
@[simp, grind =]
theorem mDirichletKernel_zero_right (N : d → ℕ) :
    mDirichletKernel N 0 = ∏ i : d, (2 * (N i : ℝ) + 1) := by
  simp [mDirichletKernel]

/-- The multidimensional Dirichlet kernel is even on `UnitAddTorus d`. -/
@[simp, grind =]
theorem mDirichletKernel_neg (N : d → ℕ) (x : UnitAddTorus d) :
    mDirichletKernel N (-x) = mDirichletKernel N x := by
  simp [mDirichletKernel]

/-- `mDirichletKernel N` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_mDirichletKernel (N : d → ℕ) : Continuous (mDirichletKernel N) := by
  rw [show mDirichletKernel N = _ from funext (mDirichletKernel_def N)]
  fun_prop

/-- Every multidimensional Dirichlet kernel integrates to `1` over `UnitAddTorus d`. -/
theorem integral_mDirichletKernel (N : d → ℕ) :
    ∫ x : UnitAddTorus d, mDirichletKernel N x = 1 := by
  change ∫ x : d → UnitAddCircle, ∏ i : d, AddCircle.dirichletKernel (N i) (x i) = 1
  rw [integral_fintype_prod_volume_eq_prod]
  simp [AddCircle.integral_dirichletKernel]

/-! ### 3. Multidimensional Fejér kernel & probability measure -/

/-- Anisotropic `d`-dimensional **Fejér kernel** on `UnitAddTorus d`, defined as the tensor product
`∏ i, fejerKernel (N i) (x i)`. -/
def mFejerKernel (N : d → ℕ) (x : UnitAddTorus d) : ℝ :=
  ∏ i : d, AddCircle.fejerKernel (N i) (x i)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mFejerKernel`. -/
theorem mFejerKernel_def (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerKernel N x = ∏ i : d, AddCircle.fejerKernel (N i) (x i) := by
  rfl

/-- At the origin `0 : UnitAddTorus d`, `mFejerKernel N 0 = ∏ i, N i`. -/
@[simp, grind =]
theorem mFejerKernel_zero_right (N : d → ℕ) :
    mFejerKernel N 0 = ∏ i : d, (N i : ℝ) := by
  simp [mFejerKernel]

/-- The multidimensional Fejér kernel is even on `UnitAddTorus d`. -/
@[simp, grind =]
theorem mFejerKernel_neg (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerKernel N (-x) = mFejerKernel N x := by
  simp [mFejerKernel]

/-- At all-ones bandwidth `fun _ ↦ 1`, the multidimensional Fejér kernel is identically `1`. -/
@[simp, grind =]
theorem mFejerKernel_const_one (x : UnitAddTorus d) :
    mFejerKernel (fun _ ↦ 1) x = 1 := by
  simp [mFejerKernel]

/-- `mFejerKernel N x = 0` whenever some coordinate bandwidth `N i` vanishes. -/
theorem mFejerKernel_eq_zero_of_exists_zero {N : d → ℕ} (h : ∃ i, N i = 0)
    (x : UnitAddTorus d) : mFejerKernel N x = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The multidimensional Fejér kernel is everywhere nonnegative. -/
theorem mFejerKernel_nonneg (N : d → ℕ) (x : UnitAddTorus d) : 0 ≤ mFejerKernel N x :=
  Finset.prod_nonneg fun i _ ↦ AddCircle.fejerKernel_nonneg (N i) (x i)

/-- Pointwise upper bound `mFejerKernel N x ≤ ∏ i, N i` on `UnitAddTorus d`. -/
theorem mFejerKernel_le_prod (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerKernel N x ≤ ∏ i : d, (N i : ℝ) := by
  rw [mFejerKernel]
  gcongr with i
  · intro j _
    exact AddCircle.fejerKernel_nonneg (N j) (x j)
  · exact AddCircle.fejerKernel_le (N i) (x i)

/-- `mFejerKernel N` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_mFejerKernel (N : d → ℕ) : Continuous (mFejerKernel N) := by
  rw [show mFejerKernel N = _ from funext (mFejerKernel_def N)]
  fun_prop

/-- `mFejerKernel N` is integrable on `UnitAddTorus d`. -/
theorem integrable_mFejerKernel (N : d → ℕ) : Integrable (mFejerKernel N) :=
  (continuous_mFejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **First multidimensional structural identity**: `mFejerKernel N x` equals the normalized squared
modulus `(∏ i, N i)⁻¹ * ‖∑_{m ∈ ∏ [0, N i)} e_m(x)‖²`. -/
theorem mFejerKernel_eq_inv_prod_mul_norm_sum_sq [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    mFejerKernel N x =
      (∏ i : d, (N i : ℝ))⁻¹ *
        ‖∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)),
          mFourier (fun i ↦ (m i : ℤ)) x‖ ^ 2 := by
  rw [mFejerKernel]
  simp_rw [AddCircle.fejerKernel_def]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow,
    ← norm_prod, Finset.prod_univ_sum]
  rfl

/-- **Second multidimensional structural identity**: Bartlett–Fourier expansion of `mFejerKernel N`
over the rectangular frequency grid `∏ i, [-N i, N i]`. -/
theorem ofReal_mFejerKernel_eq_sum_mBartlettWeight [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    (mFejerKernel N x : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        (mBartlettWeight N k : ℂ) * mFourier k x := by
  rw [mFejerKernel, Complex.ofReal_prod]
  simp_rw [AddCircle.ofReal_fejerKernel_eq_sum_bartlettWeight]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  rfl

/-- **Second multidimensional structural identity** (real form): `mFejerKernel N x` equals the
`mBartlettWeight N`-weighted sum of `(mFourier k x).re` over `∏ i, [-N i, N i]`. -/
theorem mFejerKernel_eq_sum_mBartlettWeight [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    mFejerKernel N x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        mBartlettWeight N k * (mFourier k x).re := by
  have h := congrArg Complex.re (ofReal_mFejerKernel_eq_sum_mBartlettWeight N x)
  simpa [Complex.re_sum, Complex.re_ofReal_mul] using h

/-- **Third multidimensional structural identity**: `mFejerKernel N` is the anisotropic Cesàro mean
of `mDirichletKernel m` over `m ∈ ∏ i, {0, …, N i - 1}`. -/
theorem mFejerKernel_eq_cesaro_mDirichletKernel [DecidableEq d] (N : d → ℕ)
    (x : UnitAddTorus d) :
    mFejerKernel N x =
      (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)), mDirichletKernel m x := by
  rw [mFejerKernel]
  simp_rw [AddCircle.fejerKernel_eq_cesaro_dirichletKernel]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_univ_sum]
  rfl

/-- **Fourier coefficients of the multidimensional Fejér kernel**: the `k`-th Fourier coefficient of
`mFejerKernel N` equals `mBartlettWeight N k`. -/
theorem mFourierCoeff_mFejerKernel (N : d → ℕ) (k : d → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus d ↦ (mFejerKernel N x : ℂ)) k = mBartlettWeight N k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hprod (x : UnitAddTorus d) :
      mFourier (-k) x • (mFejerKernel N x : ℂ) =
        ∏ i : d, (AddCircle.fourier (-k i) (x i) * (AddCircle.fejerKernel (N i) (x i) : ℂ)) := by
    rw [smul_eq_mul, mFourier, ContinuousMap.coe_mk, mFejerKernel, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    simp
  simp_rw [hprod]
  rw [show (∫ z : UnitAddTorus d,
        ∏ i : d, AddCircle.fourier (-k i) (z i) * (AddCircle.fejerKernel (N i) (z i) : ℂ)) =
      ∫ z : d → UnitAddCircle,
        ∏ i : d, AddCircle.fourier (-k i) (z i) * (AddCircle.fejerKernel (N i) (z i) : ℂ) from rfl,
    integral_fintype_prod_volume_eq_prod
      (fun i (t : UnitAddCircle) ↦ AddCircle.fourier (-k i) t * (AddCircle.fejerKernel
          (N i) t : ℂ))]
  have hcoord (i : d) :
      ∫ t : UnitAddCircle, AddCircle.fourier (-k i) t * (AddCircle.fejerKernel (N i) t : ℂ) =
        (AddCircle.bartlettWeight (N i) (k i) : ℂ) := by
    rw [← AddCircle.fourierCoeff_fejerKernel (N i) (k i), AddCircle.fourierCoeff,
      AddCircle.integral_haarAddCircle, inv_one, one_smul]
    rfl
  simp_rw [hcoord, ← Complex.ofReal_prod]
  rfl

/-- When every coordinate bandwidth is positive (`∀ i, 0 < N i`), `mFejerKernel N` has total mass
`1` on `UnitAddTorus d`. -/
theorem integral_mFejerKernel {N : d → ℕ} (hN : ∀ i, 0 < N i) :
    ∫ x : UnitAddTorus d, mFejerKernel N x = 1 := by
  change ∫ x : d → UnitAddCircle, ∏ i : d, AddCircle.fejerKernel (N i) (x i) = 1
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦ AddCircle.integral_fejerKernel (hN i)

/-- Whenever at least one coordinate bandwidth vanishes (`∃ i, N i = 0`), `mFejerKernel N`
integrates to `0` on `UnitAddTorus d`. -/
theorem integral_mFejerKernel_of_exists_zero {N : d → ℕ} (h : ∃ i, N i = 0) :
    ∫ x : UnitAddTorus d, mFejerKernel N x = 0 := by
  simp [mFejerKernel_eq_zero_of_exists_zero h]

/-- The **Fejér measure** on `UnitAddTorus d` with density `mFejerKernel N` relative to Haar volume.
When `∀ i, 0 < N i`, this is a probability measure (`isProbabilityMeasure_mFejerMeasure`). -/
def mFejerMeasure (N : d → ℕ) : Measure (UnitAddTorus d) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (mFejerKernel N x)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mFejerMeasure`. -/
theorem mFejerMeasure_def (N : d → ℕ) :
    mFejerMeasure N = volume.withDensity fun x ↦ ENNReal.ofReal (mFejerKernel N x) := by
  rfl

/-- At all-ones bandwidth `fun _ ↦ 1`, `mFejerMeasure` coincides with Haar `volume`. -/
@[simp, grind =]
theorem mFejerMeasure_const_one : mFejerMeasure (fun _ : d ↦ 1) = volume := by
  simp [mFejerMeasure]

/-- At zero bandwidth tuple `0 : d → ℕ` on a nonempty index type `d`, `mFejerMeasure 0 = 0`. -/
@[simp, grind =]
theorem mFejerMeasure_zero [Nonempty d] : mFejerMeasure (0 : d → ℕ) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hzero : (fun x : UnitAddTorus d ↦ ENNReal.ofReal (mFejerKernel (0 : d → ℕ) x)) = 0 := by
    ext x
    rw [mFejerKernel_eq_zero_of_exists_zero ⟨i₀, rfl⟩]
    simp
  rw [mFejerMeasure, hzero, withDensity_zero]

/-- For positive coordinate bandwidths `∀ i, 0 < N i`, `mFejerMeasure N` is a probability measure
on `UnitAddTorus d`. -/
theorem isProbabilityMeasure_mFejerMeasure {N : d → ℕ} (hN : ∀ i, 0 < N i) :
    IsProbabilityMeasure (mFejerMeasure N) := by
  refine ⟨?_⟩
  rw [mFejerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mFejerKernel N)
      (Eventually.of_forall (mFejerKernel_nonneg N)),
    integral_mFejerKernel hN, ENNReal.ofReal_one]

/-- Whenever at least one coordinate bandwidth vanishes (`∃ i, N i = 0`), `mFejerMeasure N` is
the zero measure and therefore fails to be a probability measure, witnessing coordinatewise
sharpness of `∀ i, 0 < N i` in `isProbabilityMeasure_mFejerMeasure`. -/
theorem not_isProbabilityMeasure_mFejerMeasure_of_exists_zero {N : d → ℕ}
    (h : ∃ i, N i = 0) :
    ¬ IsProbabilityMeasure (mFejerMeasure N) := by
  have hzero : mFejerMeasure N = 0 := by
    have hdens : (fun x : UnitAddTorus d ↦ ENNReal.ofReal (mFejerKernel N x)) = 0 := by
      ext x
      simp [mFejerKernel_eq_zero_of_exists_zero h]
    rw [mFejerMeasure_def, hdens, withDensity_zero]
  rw [hzero, isProbabilityMeasure_iff]
  simp

/-- On any nonempty index set `d`, `mFejerMeasure 0` has total mass `0` and is therefore not a
probability measure, witnessing sharpness of `∀ i, 0 < N i`. -/
theorem not_isProbabilityMeasure_mFejerMeasure_zero [Nonempty d] :
    ¬ IsProbabilityMeasure (mFejerMeasure (0 : d → ℕ)) := by
  rw [mFejerMeasure_zero, isProbabilityMeasure_iff]
  simp

/-- Domain-authentic positive witness on the two-dimensional torus `UnitAddTorus (Fin 2)`. -/
theorem isProbabilityMeasure_mFejerMeasure_fin_two :
    IsProbabilityMeasure (mFejerMeasure (fun _ : Fin 2 ↦ 2)) :=
  isProbabilityMeasure_mFejerMeasure fun _ ↦ Nat.zero_lt_two

/-- Domain-authentic negative witness on the two-dimensional torus `UnitAddTorus (Fin 2)`. -/
theorem not_isProbabilityMeasure_mFejerMeasure_zero_fin_two :
    ¬ IsProbabilityMeasure (mFejerMeasure (0 : Fin 2 → ℕ)) :=
  not_isProbabilityMeasure_mFejerMeasure_zero

end Kernels

/-! ### 4. Multidimensional Fejér–Cesàro convolution -/

section Convolution

variable {d : Type*} [Fintype d]

section RealSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Multidimensional Fejér–Cesàro convolution** `(K_N * f)(x) = ∫ y, mFejerKernel N y • f (x - y)`
for Bochner-valued functions on `UnitAddTorus d`. -/
def mFejerConv (N : d → ℕ) (f : UnitAddTorus d → E) (x : UnitAddTorus d) : E :=
  ∫ y : UnitAddTorus d, mFejerKernel N y • f (x - y)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mFejerConv`. -/
theorem mFejerConv_def (N : d → ℕ) (f : UnitAddTorus d → E) (x : UnitAddTorus d) :
    mFejerConv N f x = ∫ y : UnitAddTorus d, mFejerKernel N y • f (x - y) := by
  rfl

private lemma measurePreserving_sub_left_torus (x : UnitAddTorus d) :
    MeasurePreserving (fun y : UnitAddTorus d ↦ x - y) volume volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact measurePreserving_pi _ _ fun i ↦
    Measure.measurePreserving_sub_left AddCircle.haarAddCircle (x i)

/-- Change-of-variables form `mFejerConv N f x = ∫ y, mFejerKernel N (x - y) • f y`. -/
theorem mFejerConv_eq_integral_sub (N : d → ℕ) (f : UnitAddTorus d → E) (x : UnitAddTorus d) :
    mFejerConv N f x = ∫ y : UnitAddTorus d, mFejerKernel N (x - y) • f y := by
  let e : UnitAddTorus d ≃ᵐ UnitAddTorus d :=
    { toEquiv :=
        { toFun := fun y ↦ x - y
          invFun := fun y ↦ x - y
          left_inv := sub_sub_cancel x
          right_inv := sub_sub_cancel x }
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  have h := (measurePreserving_sub_left_torus x).integral_comp e.measurableEmbedding
    (fun y : UnitAddTorus d ↦ mFejerKernel N y • f (x - y))
  simpa only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mFejerConv, sub_sub_cancel]
    using h.symm

/-- Fejér–Cesàro convolution of the zero function vanishes identically. -/
@[simp, grind =]
theorem mFejerConv_zero_right (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerConv N (0 : UnitAddTorus d → E) x = 0 := by
  simp [mFejerConv]

private lemma integrable_mFejerKernel_smul_sub {f : UnitAddTorus d → E} (hf : Integrable f)
    (N : d → ℕ) (x : UnitAddTorus d) :
    Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y • f (x - y) := by
  have hf_sub : Integrable fun y : UnitAddTorus d ↦ f (x - y) :=
    (measurePreserving_sub_left_torus x).integrable_comp_of_integrable hf
  refine hf_sub.bdd_smul (∏ i : d, (N i : ℝ)) (continuous_mFejerKernel N).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mFejerKernel_nonneg N y)]
  exact mFejerKernel_le_prod N y

/-- `mFejerConv N` is additive on Bochner-integrable functions. -/
theorem mFejerConv_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerConv N (f + g) x = mFejerConv N f x + mFejerConv N g x := by
  simp only [mFejerConv, Pi.add_apply, smul_add]
  exact integral_add (integrable_mFejerKernel_smul_sub hf N x)
    (integrable_mFejerKernel_smul_sub hg N x)

/-- `mFejerConv N` commutes with scalar multiplication by any scalar commuting with `ℝ`. -/
theorem mFejerConv_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) (f : UnitAddTorus d → E) (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerConv N (c • f) x = c • mFejerConv N f x := by
  simp only [mFejerConv, Pi.smul_apply, smul_comm (mFejerKernel N _) c, integral_smul]

end RealSpace

/-- **Bartlett–Fourier polynomial representation of Fejér convolution**: for integrable
`f : UnitAddTorus d → ℂ`, `mFejerConv N f` is the finite trigonometric polynomial with coefficients
`mBartlettWeight N k * mFourierCoeff f k` over `∏ i, [-N i, N i]`. -/
theorem mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff [DecidableEq d]
    {f : UnitAddTorus d → ℂ} (hf : Integrable f) (N : d → ℕ) (x : UnitAddTorus d) :
    mFejerConv N f x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        (mBartlettWeight N k : ℂ) * mFourierCoeff f k * mFourier k x := by
  rw [mFejerConv_eq_integral_sub]
  have hsub_mode (k : d → ℤ) (y : UnitAddTorus d) :
      mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
    rw [sub_eq_add_neg, mFourier_apply_add]
    congr 1
    simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, AddCircle.fourier_apply, smul_neg,
        neg_smul]
  have hexpand (y : UnitAddTorus d) :
      mFejerKernel N (x - y) • f y =
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
          ((mBartlettWeight N k : ℂ) * mFourier k x) * (mFourier (-k) y * f y) := by
    rw [Complex.real_smul, ofReal_mFejerKernel_eq_sum_mBartlettWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsub_mode]
    ring
  simp_rw [hexpand]
  have hint (k : d → ℤ) :
      Integrable fun y : UnitAddTorus d ↦
        ((mBartlettWeight N k : ℂ) * mFourier k x) * (mFourier (-k) y * f y) := by
    have hmode : Integrable fun y : UnitAddTorus d ↦ mFourier (-k) y * f y :=
      hf.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ (norm_mFourier_apply (-k) y).le)
    exact hmode.const_mul _
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← smul_eq_mul]
  have hcoeff : ∫ y : UnitAddTorus d, mFourier (-k) y * f y = mFourierCoeff f k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    rfl
  rw [hcoeff, smul_eq_mul]
  ring

/-- **Fourier multiplier identity for Fejér convolution**: for integrable `f : UnitAddTorus d → ℂ`,
`mFourierCoeff (mFejerConv N f) k = mBartlettWeight N k * mFourierCoeff f k`. -/
theorem mFourierCoeff_mFejerConv {f : UnitAddTorus d → ℂ} (hf : Integrable f)
    (N : d → ℕ) (k : d → ℤ) :
    mFourierCoeff (mFejerConv N f) k = (mBartlettWeight N k : ℂ) * mFourierCoeff f k := by
  classical
  set S := Fintype.piFinset fun i : d ↦ Finset.Icc (-(N i : ℤ)) (N i)
  have hconv : mFejerConv N f = fun x ↦
      ∑ m ∈ S, ((mBartlettWeight N m : ℂ) * mFourierCoeff f m) * mFourier m x :=
    funext fun x ↦ mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff hf N x
  rw [hconv, TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier]
  split_ifs with hk
  · rfl
  · have hex : ∃ i : d, N i ≤ (k i).natAbs := by
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
      obtain ⟨i, hi⟩ := hk
      exact ⟨i, by omega⟩
    rw [mBartlettWeight_eq_zero_of_exists_le hex]
    simp

end Convolution

end PaperLib.UnitAddTorus
