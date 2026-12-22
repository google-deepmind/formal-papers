module

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

/-!
# One-Dimensional Dirichlet Sine Basis and Uniform-Mesh `P_1` Finite Elements on `(0, 1)`

Canonical 1D Dirichlet sine Hilbert basis on `L^2((0, 1))`, uniform-mesh piecewise-linear (`P_1`)
finite element subspace `V_N ⊆ L^2((0, 1))` (`h = 1 / (N + 1)`), discrete Dirichlet Laplacian
`Λ_N : V_N →L[ℝ] V_N`, exact `N = 1` (`h = 1 / 2`) normalized tent witness, and `L^2`/`H^1`
interpolation and Ritz error bounds bridging `BrambleHilbert` and `StiffnessMatrix.Poisson`.

## Main declarations (namespace `MeasureTheory`)

* Sine basis & inverse Laplacian: `UnitIntervalL2`, `dirichletSineFun`, `dirichletEigenvalue`,
  `dirichletSineL2`, `orthonormal_dirichletSineL2`, `dirichletSineBasis`,
  `summable_dirichletEigenvalue_rpow_iff`, `dirichletLaplacianInv`.
* Uniform-mesh `P_1` subspace `V_N`: `unitP1HatL2`, `inner_unitP1HatL2`, `gramMass_unitP1HatL2`,
  `linearIndependent_unitP1HatL2`, `unitP1Submodule`, `unitP1Basis`, `unitP1CoordEquiv`,
  `unitP1Proj`.
* Discrete Dirichlet Laplacian `Λ_N`: `unitP1Laplacian`, `unitP1LaplacianInv`,
  `inner_unitP1Laplacian`, `isSymmetric_unitP1Laplacian`, `inner_unitP1Laplacian_pos`,
  `inner_unitP1Laplacian_le_inverse`, `hasSum_dirichletEigenvalue_mul_sq_unitP1`,
  `pi_sq_mul_norm_sq_le_inner_unitP1Laplacian`.
* Exact `N = 1` tent witness (`Λ_1 = 12 I`) & `N = 1, 2` witnesses: `unitP1NormalizedTent`,
  `norm_unitP1NormalizedTent`, `unitP1Laplacian_one_eq`,
  `inner_dirichletSineL2_unitP1NormalizedTent`,
  `inner_dirichletSineL2_unitP1NormalizedTent_zero_sq`,
  `inner_dirichletSineL2_unitP1NormalizedTent_two_sq`,
  `tsum_dirichletEigenvalue_mul_sq_unitP1NormalizedTent`, `exists_unitP1_witness_one_two`.
* Interpolation & Ritz error rates: `unitP1InterpL2`, `unitP1Laplacian_unitP1InterpL2`,
  `norm_sub_unitP1InterpL2_sq_le`, `norm_sub_unitP1Proj_le_of_contDiff`,
  `sum_intervalIntegral_deriv_sub_unitP1Interp_sq_le`,
  `norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le`.
-/

public section

noncomputable section

open Set Matrix
open scoped RealInnerProductSpace

namespace MeasureTheory

/-! ### `L^2((0, 1))` and the 1D Dirichlet Sine Orthonormal Basis -/

/-- The canonical real Hilbert space `L^2((0, 1))` equipped with restricted Lebesgue measure. -/
abbrev UnitIntervalL2 : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- Any function continuous on `[0, 1]` belongs to `L^2((0, 1))`. -/
theorem memLp_unitInterval_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hIcc : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Inner product of two `MemLp.toLp` elements in `UnitIntervalL2` as an interval integral. -/
theorem inner_toLp_unitInterval {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_toLp_unitInterval {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖hf.toLp f‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_unitInterval hf hf]; simp_rw [sq]

private lemma toLp_sum_unitInterval {ι : Type*} (s : Finset ι) (β : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsum : MemLp (fun x ↦ ∑ i ∈ s, β i * f i x) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hsum.toLp (fun x ↦ ∑ i ∈ s, β i * f i x) = ∑ i ∈ s, β i • (hf i).toLp (f i) := by
  have hae : (fun x ↦ ∑ i ∈ s, β i * f i x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (∑ i ∈ s, β i • (hf i).toLp (f i) : UnitIntervalL2) := by
    clear hsum
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Filter.EventuallyEq.of_eq rfl).trans
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      filter_upwards [ih, (hf a).coeFn_toLp, Lp.coeFn_smul (β a) ((hf a).toLp (f a)),
        Lp.coeFn_add (β a • (hf a).toLp (f a)) (∑ i ∈ s, β i • (hf i).toLp (f i))] with
        x h1 h2 h3 h4
      rw [h4, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h2, ← h1]
  exact Lp.ext (hsum.coeFn_toLp.trans hae)

/-- The `k`-th `L^2((0, 1))`-normalized Dirichlet sine mode `e_k(x) = √2 sin((k + 1) π x)`. -/
def dirichletSineFun (k : ℕ) (x : ℝ) : ℝ := Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)

/-- Definitional unfolding of `MeasureTheory.dirichletSineFun`. -/
theorem dirichletSineFun_def (k : ℕ) (x : ℝ) :
    dirichletSineFun k x = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x) := by rfl

/-- Each Dirichlet sine eigenfunction is continuous on `ℝ`. -/
theorem continuous_dirichletSineFun (k : ℕ) : Continuous (dirichletSineFun k) := by
  unfold dirichletSineFun; fun_prop

/-- Each Dirichlet sine eigenfunction belongs to `L^2((0, 1))`. -/
theorem memLp_dirichletSineFun (k : ℕ) :
    MemLp (dirichletSineFun k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn (continuous_dirichletSineFun k).continuousOn

@[simp, grind =]
theorem dirichletSineFun_zero (k : ℕ) : dirichletSineFun k 0 = 0 := by simp [dirichletSineFun_def]

@[simp, grind =]
theorem dirichletSineFun_one (k : ℕ) : dirichletSineFun k 1 = 0 := by
  rw [dirichletSineFun_def, mul_one,
    show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- The `k`-th Dirichlet Laplacian eigenvalue `λ_k = ((k + 1) π)^2` on `(0, 1)`. -/
def dirichletEigenvalue (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi) ^ 2

/-- Definitional unfolding of `MeasureTheory.dirichletEigenvalue`. -/
theorem dirichletEigenvalue_def (k : ℕ) :
    dirichletEigenvalue k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Every Dirichlet eigenvalue `λ_k = ((k + 1) π)^2` is strictly positive. -/
theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue k := by
  rw [dirichletEigenvalue_def]; positivity

/-- Uniform spectral gap `π^2 ≤ λ_k` for every `k : ℕ`. -/
theorem dirichletEigenvalue_ge_pi_sq (k : ℕ) : Real.pi ^ 2 ≤ dirichletEigenvalue k := by
  rw [dirichletEigenvalue_def]
  exact pow_le_pow_left₀ Real.pi_pos.le
    (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) 2

/-- The Dirichlet eigenvalues `λ_k = ((k + 1) π)^2` are strictly increasing in `k`. -/
theorem dirichletEigenvalue_strictMono : StrictMono dirichletEigenvalue := fun j k hjk ↦ by
  rw [dirichletEigenvalue_def, dirichletEigenvalue_def]
  exact pow_lt_pow_left₀ (by nlinarith [Real.pi_pos, (Nat.cast_lt.mpr hjk : (j : ℝ) < k)])
    (by positivity) two_ne_zero

/-- **One-dimensional Weyl summability threshold**: `∑_k λ_k^(-α)` converges iff `α > 1 / 2`. -/
theorem summable_dirichletEigenvalue_rpow_iff (α : ℝ) :
    Summable (fun k : ℕ ↦ (dirichletEigenvalue k) ^ (-α)) ↔ (1 / 2 : ℝ) < α := by
  have hterm : (fun k : ℕ ↦ (dirichletEigenvalue k) ^ (-α)) =
      fun k : ℕ ↦ (Real.pi ^ 2) ^ (-α) * (((k + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
    ext k
    rw [dirichletEigenvalue_def, mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      mul_comm ((Real.pi ^ 2) ^ (-α)), show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      Nat.cast_ofNat, mul_neg, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [hterm, summable_mul_left_iff (Real.rpow_pos_of_pos (sq_pos_of_pos Real.pi_pos) (-α)).ne',
    summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * α))⁻¹) 1, Real.summable_nat_rpow_inv]
  constructor <;> intro h <;> linarith

/-- The `k`-th Dirichlet sine eigenfunction as an element of `UnitIntervalL2`. -/
def dirichletSineL2 (k : ℕ) : UnitIntervalL2 := (memLp_dirichletSineFun k).toLp (dirichletSineFun k)

/-- Definitional unfolding of `MeasureTheory.dirichletSineL2`. -/
theorem dirichletSineL2_def (k : ℕ) :
    dirichletSineL2 k = (memLp_dirichletSineFun k).toLp (dirichletSineFun k) := by rfl

/-- Inner product of any `MemLp.toLp` function against `MeasureTheory.dirichletSineL2 k`. -/
theorem inner_dirichletSineL2_toLp (k : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪hf.toLp f, dirichletSineL2 k⟫ = ∫ x in (0 : ℝ)..1, f x * dirichletSineFun k x :=
  inner_toLp_unitInterval hf (memLp_dirichletSineFun k)

private lemma intervalIntegral_cos_int_mul_pi (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hω : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
      (fun x _ ↦ by
        convert ((hasDerivAt_id' x).const_mul ((m : ℝ) * Real.pi)).sin.div_const
          ((m : ℝ) * Real.pi) using 1; field_simp [hω])
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x)).intervalIntegrable
        0 1)]
    simp [Real.sin_int_mul_pi]

/-- Exact Kronecker-delta inner products of the Dirichlet sine family in `UnitIntervalL2`. -/
theorem inner_dirichletSineL2 (j k : ℕ) :
    ⟪dirichletSineL2 j, dirichletSineL2 k⟫ = if j = k then 1 else 0 := by
  rw [dirichletSineL2_def, dirichletSineL2_def, inner_toLp_unitInterval]
  have hprod : ∀ x : ℝ, dirichletSineFun j x * dirichletSineFun k x =
      Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
    rw [dirichletSineFun_def, dirichletSineFun_def,
      show (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x =
        (((j : ℝ) + 1) * Real.pi * x) - (((k : ℝ) + 1) * Real.pi * x) by push_cast; ring,
      show (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x =
        (((j : ℝ) + 1) * Real.pi * x) + (((k : ℝ) + 1) * Real.pi * x) by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (((j : ℝ) + 1) * Real.pi * x) *
      Real.sin (((k : ℝ) + 1) * Real.pi * x)) * Real.mul_self_sqrt zero_le_two
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    intervalIntegral_cos_int_mul_pi, intervalIntegral_cos_int_mul_pi]
  simp [show (j : ℤ) + (k : ℤ) + 2 ≠ 0 by omega, show ((j : ℤ) - (k : ℤ) = 0) ↔ j = k by omega]

/-- Orthonormality of the 1D Dirichlet sine modes in `UnitIntervalL2`. -/
theorem orthonormal_dirichletSineL2 : Orthonormal ℝ dirichletSineL2 :=
  orthonormal_iff_ite.mpr inner_dirichletSineL2

/-- Completeness of the 1D Dirichlet sine system in `UnitIntervalL2`, deduced from
`TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`. -/
theorem orthogonal_span_dirichletSineL2_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSineL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hmem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
  have horth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro k hk
    have h0 : ⟪dirichletSineL2 (k - 1), f⟫ = 0 := hf _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    rw [L2.inner_def] at h0
    have h1 : ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * dirichletSineFun (k - 1) x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae ?_).trans h0
      filter_upwards [(memLp_dirichletSineFun (k - 1)).coeFn_toLp] with x hx
      rw [dirichletSineL2_def, hx, RCLike.inner_apply, conj_trivial]
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    rw [show (fun x : ℝ ↦ (f : ℝ → ℝ) x * dirichletSineFun (k - 1) x) = fun x ↦ Real.sqrt 2 *
          ((f : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0))) by
        ext x; rw [dirichletSineFun_def, hcast, sub_zero, sub_zero, div_one]; ring,
      intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hae :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem.integrable one_le_two) horth
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm)

/-- The canonical 1D **Dirichlet sine Hilbert basis** `{e_k}_{k : ℕ}` of `L^2((0, 1))`. -/
def dirichletSineBasis : HilbertBasis ℕ ℝ UnitIntervalL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineL2
    orthogonal_span_dirichletSineL2_eq_bot

@[simp, grind =]
theorem dirichletSineBasis_apply (k : ℕ) : dirichletSineBasis k = dirichletSineL2 k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_dirichletSineL2
    orthogonal_span_dirichletSineL2_eq_bot) k

/-- Spectral coordinate formula `dirichletSineBasis.repr f k = ⟪dirichletSineL2 k, f⟫`. -/
theorem dirichletSineBasis_repr_apply (f : UnitIntervalL2) (k : ℕ) :
    dirichletSineBasis.repr f k = ⟪dirichletSineL2 k, f⟫ := by
  rw [HilbertBasis.repr_apply_apply, dirichletSineBasis_apply]

private lemma memℓp_invDirichletEigenvalue :
    Memℓp (fun k : ℕ ↦ (dirichletEigenvalue k)⁻¹) ⊤ :=
  memℓp_infty_iff.mpr ⟨(Real.pi ^ 2)⁻¹, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (dirichletEigenvalue_pos k).le)]
    exact inv_anti₀ (sq_pos_of_pos Real.pi_pos) (dirichletEigenvalue_ge_pi_sq k)⟩

/-- The continuous inverse Dirichlet Laplacian `Λ⁻¹ : L^2((0, 1)) →L[ℝ] L^2((0, 1))`, acting
diagonally on the sine basis by `Λ⁻¹ e_k = λ_k⁻¹ e_k`. -/
def dirichletLaplacianInv : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  dirichletSineBasis.diagonal
    ⟨fun k ↦ (dirichletEigenvalue k)⁻¹, memℓp_invDirichletEigenvalue⟩

/-- Spectral coordinate formula for `MeasureTheory.dirichletLaplacianInv`. -/
@[simp, grind =]
theorem dirichletSineBasis_repr_dirichletLaplacianInv (f : UnitIntervalL2) (k : ℕ) :
    dirichletSineBasis.repr (dirichletLaplacianInv f) k =
      (dirichletEigenvalue k)⁻¹ * dirichletSineBasis.repr f k :=
  dirichletSineBasis.repr_diagonal _ f k

/-- Action of `MeasureTheory.dirichletLaplacianInv` on the `k`-th Dirichlet sine mode. -/
@[simp, grind =]
theorem dirichletLaplacianInv_dirichletSineL2 (k : ℕ) :
    dirichletLaplacianInv (dirichletSineL2 k) = (dirichletEigenvalue k)⁻¹ • dirichletSineL2 k := by
  rw [← dirichletSineBasis_apply, dirichletLaplacianInv, HilbertBasis.diagonal_apply_self]
  rfl

/-! ### Uniform-Mesh `P_1` Finite Element Subspace `V_N ⊆ L^2((0, 1))` -/

/-- The `j`-th interior uniform-mesh `P_1` nodal hat function (`j : Fin N`, node `(j + 1)/(N + 1)`)
embedded in `UnitIntervalL2`. -/
def unitP1HatL2 (N : ℕ) (j : Fin N) : UnitIntervalL2 :=
  (memLp_unitInterval_of_continuousOn
    (Real.continuous_hatBasisFun 0 1 (N + 1) (j.val + 1)).continuousOn).toLp
    (Real.hatBasisFun 0 1 (N + 1) (j.val + 1))

/-- Definitional unfolding of `MeasureTheory.unitP1HatL2`. -/
theorem unitP1HatL2_def (N : ℕ) (j : Fin N) :
    unitP1HatL2 N j =
      (memLp_unitInterval_of_continuousOn
        (Real.continuous_hatBasisFun 0 1 (N + 1) (j.val + 1)).continuousOn).toLp
        (Real.hatBasisFun 0 1 (N + 1) (j.val + 1)) := by rfl

private lemma unitMeshStep_eq (N : ℕ) :
    Real.uniformMeshStep 0 1 (N + 1) = 1 / ((N : ℝ) + 1) := by
  rw [Real.uniformMeshStep_def, sub_zero, Nat.cast_add, Nat.cast_one]

private lemma hatBasisFun_on_cell_right (N m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    Real.hatBasisFun 0 1 (N + 1) m x =
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / Real.uniformMeshStep 0 1 (N + 1) := by
  have hh_pos := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)
  have hdiff := Real.uniformMeshNode_succ_sub 0 1 (N + 1) m
  rw [Real.hatBasisFun_def, abs_of_nonneg (sub_nonneg.mpr hx.1), show 1 - (x -
      Real.uniformMeshNode 0 1 (N + 1) m) / Real.uniformMeshStep 0 1 (N + 1) =
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / Real.uniformMeshStep 0 1 (N + 1) by
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (x - Real.uniformMeshNode 0 1 (N + 1) m) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh_pos.le)]

private lemma hatBasisFun_on_cell_left (N m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    Real.hatBasisFun 0 1 (N + 1) (m + 1) x =
      (x - Real.uniformMeshNode 0 1 (N + 1) m) / Real.uniformMeshStep 0 1 (N + 1) := by
  have hh_pos := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)
  have hdiff := Real.uniformMeshNode_succ_sub 0 1 (N + 1) m
  rw [Real.hatBasisFun_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2), show 1 -
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) / Real.uniformMeshStep 0 1 (N + 1) =
      (x - Real.uniformMeshNode 0 1 (N + 1) m) / Real.uniformMeshStep 0 1 (N + 1) by
      rw [eq_div_iff hh_pos.ne']
      linarith [div_mul_cancel₀ (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - x) hh_pos.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le)]

private lemma hatBasisFun_on_cell_other (N m r : ℕ) (hrm : r ≠ m) (hrm1 : r ≠ m + 1) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    Real.hatBasisFun 0 1 (N + 1) r x = 0 := by
  rcases lt_or_gt_of_ne hrm with hlt | hgt
  · exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) r
      ((Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)).trans hx.1)
  · exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (by omega)
      (hx.2.trans (Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)))

private lemma intervalIntegral_linear_sq_left {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((x - a) / (b - a)) ^ 2 = (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (t - a) ^ 3 / (3 * (b - a) ^ 2))
    (fun x _ ↦ by
      convert (((hasDerivAt_id' x).sub_const a).pow 3).div_const (3 * (b - a) ^ 2) using 1
      norm_num; field_simp [hba])
    ((by fun_prop : Continuous fun x ↦ ((x - a) / (b - a)) ^ 2).intervalIntegrable a b)]
  field_simp [hba]; ring

private lemma intervalIntegral_linear_sq_right {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((b - x) / (b - a)) ^ 2 = (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -((b - t) ^ 3) / (3 * (b - a) ^ 2)) (fun x _ ↦ by
      convert ((((hasDerivAt_id' x).const_sub b).pow 3).neg).div_const (3 * (b - a) ^ 2) using 1
      norm_num; field_simp [hba])
    ((by fun_prop : Continuous fun x ↦ ((b - x) / (b - a)) ^ 2).intervalIntegrable a b)]
  field_simp [hba]; ring

private lemma intervalIntegral_linear_cross {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, ((b - x) / (b - a)) * ((x - a) / (b - a)) = (b - a) / 6 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ ((b - a) * (t - a) ^ 2 / 2 - (t - a) ^ 3 / 3) / (b - a) ^ 2) (fun x _ ↦ by
      convert (((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (b - a)).div_const 2 |>.sub
        ((((hasDerivAt_id' x).sub_const a).pow 3).div_const 3)).div_const ((b - a) ^ 2) using 1
      norm_num; field_simp [hba]; ring)
    ((by fun_prop : Continuous fun x ↦
      ((b - x) / (b - a)) * ((x - a) / (b - a))).intervalIntegrable a b)]
  field_simp [hba]; ring

private lemma sum_intervalIntegral_unitMesh (N : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∑ m : Fin (N + 1),
        (∫ x in Real.uniformMeshNode 0 1 (N + 1) m.val..Real.uniformMeshNode 0 1 (N +
            1) (m.val + 1),
          f x) = ∫ x in (0 : ℝ)..1, f x := by
  have hmem : ∀ r ≤ N + 1, Real.uniformMeshNode 0 1 (N + 1) r ∈ uIcc (0 : ℝ) 1 := fun r hr ↦ by
    rw [uIcc_of_le zero_le_one]
    exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
        (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le r)),
      (Real.uniformMeshNode_mono zero_le_one (N + 1) hr).trans_eq
        (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
      ∫ x in Real.uniformMeshNode 0 1 (N + 1) m..Real.uniformMeshNode 0 1 (N + 1) (m + 1), f x),
    intervalIntegral.sum_integral_adjacent_intervals fun m hm ↦
      hf.mono_set (uIcc_subset_uIcc (hmem m (by omega)) (hmem (m + 1) (by omega))),
    Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)]

/-- **Exact `L^2((0, 1))` Gram identity for uniform-mesh `P_1` hat basis functions**:
`⟪φ_i, φ_j⟫ = (Matrix.poissonP1Mass N) i j`. -/
theorem inner_unitP1HatL2 (N : ℕ) (i j : Fin N) :
    ⟪unitP1HatL2 N i, unitP1HatL2 N j⟫ = Matrix.poissonP1Mass N i j := by
  let xNode := Real.uniformMeshNode 0 1 (N + 1)
  let φ := Real.hatBasisFun 0 1 (N + 1)
  have hint : IntervalIntegrable (fun x ↦ φ (i.val + 1) x * φ (j.val + 1) x) volume 0 1 :=
    ((Real.continuous_hatBasisFun 0 1 (N + 1) (i.val + 1)).mul
      (Real.continuous_hatBasisFun 0 1 (N + 1) (j.val + 1))).intervalIntegrable 0 1
  rw [unitP1HatL2_def, unitP1HatL2_def, inner_toLp_unitInterval,
    ← sum_intervalIntegral_unitMesh N hint, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply]
  have hh := unitMeshStep_eq N
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hlt_cell : ∀ r : ℕ, xNode r < xNode (r + 1) :=
    fun r ↦ Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N) (Nat.lt_succ_self r)
  have hcell0 : ∀ m : Fin (N + 1),
      (i.val + 1 ≠ m.val ∧ i.val + 1 ≠ m.val + 1) ∨ (j.val + 1 ≠ m.val ∧ j.val + 1 ≠ m.val + 1) →
      ∫ x in xNode m.val..xNode (m.val + 1), φ (i.val + 1) x * φ (j.val + 1) x = 0 := fun m hm ↦ by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    have hx' : x ∈ Icc (xNode m.val) (xNode (m.val + 1)) := (uIcc_of_le (hlt_cell m.val).le) ▸ hx
    dsimp only [φ]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hatBasisFun_on_cell_other N m.val (i.val + 1) h1 h2 hx', zero_mul]
    · rw [hatBasisFun_on_cell_other N m.val (j.val + 1) h1 h2 hx', mul_zero]
  by_cases hij : i.val = j.val
  · simp only [hij, ↓reduceIte]; have hji : j = i := Fin.ext hij.symm; subst hji
    let m0 : Fin (N + 1) := ⟨j.val, by omega⟩; let m1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
    have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self j.val) (congrArg Fin.val h)
    have hsum : (∑ m : Fin (N + 1),
          ∫ x in xNode m.val..xNode (m.val + 1), φ (j.val + 1) x * φ (j.val + 1) x) =
        (∫ x in xNode m0.val..xNode (m0.val + 1), φ (j.val + 1) x * φ (j.val + 1) x) +
        (∫ x in xNode m1.val..xNode (m1.val + 1), φ (j.val + 1) x * φ (j.val + 1) x) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin (N + 1))))]
      · exact Finset.sum_pair hmne
      · intro m _ hmn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
        exact hcell0 m (Or.inl ⟨fun h ↦ hmn.2 (Fin.ext h.symm),
          fun h ↦ hmn.1 (Fin.ext (Nat.succ.inj h).symm)⟩)
    have hI0 : ∫ x in xNode m0.val..xNode (m0.val + 1), φ (j.val + 1) x * φ (j.val + 1) x =
        Real.uniformMeshStep 0 1 (N + 1) / 3 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
        ((intervalIntegral_linear_sq_left (hlt_cell m0.val)).trans
          (by rw [Real.uniformMeshNode_succ_sub]))
      dsimp only [φ]
      rw [show j.val + 1 = m0.val + 1 from rfl,
        hatBasisFun_on_cell_left N m0.val ((uIcc_of_le (hlt_cell m0.val).le) ▸ hx),
        ← Real.uniformMeshNode_succ_sub 0 1 (N + 1) m0.val, sq]
    have hI1 : ∫ x in xNode m1.val..xNode (m1.val + 1), φ (j.val + 1) x * φ (j.val + 1) x =
        Real.uniformMeshStep 0 1 (N + 1) / 3 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
        ((intervalIntegral_linear_sq_right (hlt_cell m1.val)).trans
          (by rw [Real.uniformMeshNode_succ_sub]))
      dsimp only [φ]
      rw [show j.val + 1 = m1.val from rfl,
        hatBasisFun_on_cell_right N m1.val ((uIcc_of_le (hlt_cell m1.val).le) ▸ hx),
        ← Real.uniformMeshNode_succ_sub 0 1 (N + 1) m1.val, sq]
    change ∑ m : Fin (N + 1), ∫ x in xNode m.val..xNode (m.val + 1), φ (j.val +
        1) x * φ (j.val + 1) x = _
    rw [hsum, hI0, hI1, hh]; field_simp [hN1]; ring
  · by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp only [hij, hadj, ↓reduceIte, mul_one]
      let m : Fin (N + 1) := ⟨min i.val j.val + 1, by omega⟩
      have hsum : (∑ r : Fin (N + 1),
            ∫ x in xNode r.val..xNode (r.val + 1), φ (i.val + 1) x * φ (j.val + 1) x) =
          ∫ x in xNode m.val..xNode (m.val + 1), φ (i.val + 1) x * φ (j.val + 1) x := by
        rw [Finset.sum_eq_single m]
        · intro r _ hrm; apply hcell0 r; have := Fin.val_ne_of_ne hrm; dsimp [m] at this; omega
        · exact fun h ↦ absurd (Finset.mem_univ m) h
      change ∑ r : Fin (N + 1), ∫ x in xNode r.val..xNode (r.val + 1), φ (i.val +
          1) x * φ (j.val + 1) x = _
      rw [hsum]
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
        ((intervalIntegral_linear_cross (hlt_cell m.val)).trans
          (by rw [Real.uniformMeshNode_succ_sub, hh]; field_simp [hN1]))
      have hx' : x ∈ Icc (xNode m.val) (xNode (m.val + 1)) := (uIcc_of_le (hlt_cell m.val).le) ▸ hx
      dsimp only [φ]
      rcases hadj with h1 | h2
      · rw [show i.val + 1 = m.val by dsimp [m]; omega, show j.val + 1 =
          m.val + 1 by dsimp [m]; omega,
          hatBasisFun_on_cell_right N m.val hx', hatBasisFun_on_cell_left N m.val hx',
          ← Real.uniformMeshNode_succ_sub 0 1 (N + 1) m.val]
      · rw [show j.val + 1 = m.val by dsimp [m]; omega, show i.val + 1 =
          m.val + 1 by dsimp [m]; omega,
          hatBasisFun_on_cell_left N m.val hx', hatBasisFun_on_cell_right N m.val hx',
          ← Real.uniformMeshNode_succ_sub 0 1 (N + 1) m.val, mul_comm]
    · simp only [hij, hadj, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun m _ ↦ hcell0 m (by omega)

/-- The `L^2((0, 1))` Gram mass matrix of `unitP1HatL2 N` equals `Matrix.poissonP1Mass N`. -/
theorem gramMass_unitP1HatL2 (N : ℕ) :
    Matrix.gramMass (LinearMap.id : UnitIntervalL2 →ₗ[ℝ] UnitIntervalL2) (unitP1HatL2 N) =
      Matrix.poissonP1Mass N := by
  ext i j; rw [Matrix.gramMass_apply, LinearMap.id_apply, LinearMap.id_apply, inner_unitP1HatL2,
    ← (Matrix.isSymm_poissonP1Mass N).apply i j]

/-- Exact squared `L^2((0, 1))` norm of a linear combination of `P_1` hat basis functions. -/
theorem norm_sum_smul_unitP1HatL2_sq (N : ℕ) (c : Fin N → ℝ) :
    ‖∑ j : Fin N, c j • unitP1HatL2 N j‖ ^ 2 = dotProduct c (Matrix.poissonP1Mass N *ᵥ c) := by
  rw [← gramMass_unitP1HatL2 N,
    Matrix.dotProduct_mulVec_gramMass_self (LinearMap.id : UnitIntervalL2 →ₗ[ℝ] UnitIntervalL2),
    LinearMap.id_apply]

/-- Linear independence of the `N` interior uniform-mesh `P_1` hat functions in `L^2((0, 1))`. -/
theorem linearIndependent_unitP1HatL2 (N : ℕ) : LinearIndependent ℝ (unitP1HatL2 N) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  have hpos : 0 < dotProduct c (Matrix.poissonP1Mass N *ᵥ c) := by
    simpa only [star_trivial] using
      (Matrix.posDef_poissonP1Mass N).dotProduct_mulVec_pos (fun h0 ↦ hne fun i ↦ congrFun h0 i)
  rw [← norm_sum_smul_unitP1HatL2_sq N c, hc, norm_zero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The uniform-mesh `P_1` finite element subspace `V_N ⊆ L^2((0, 1))` (`h = 1 / (N + 1)`). -/
def unitP1Submodule (N : ℕ) : Submodule ℝ UnitIntervalL2 := Submodule.span ℝ (range (unitP1HatL2 N))

/-- Definitional unfolding of `MeasureTheory.unitP1Submodule`. -/
theorem unitP1Submodule_def (N : ℕ) :
    unitP1Submodule N = Submodule.span ℝ (range (unitP1HatL2 N)) := by rfl

@[simp] theorem unitP1HatL2_mem_unitP1Submodule (N : ℕ) (j : Fin N) :
    unitP1HatL2 N j ∈ unitP1Submodule N := Submodule.subset_span ⟨j, rfl⟩

/-- `unitP1Submodule N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional_unitP1Submodule (N : ℕ) : FiniteDimensional ℝ (unitP1Submodule N) :=
  FiniteDimensional.span_of_finite ℝ (finite_range (unitP1HatL2 N))

/-- `unitP1Submodule N` is a complete subspace of `UnitIntervalL2`. -/
instance instCompleteSpace_unitP1Submodule (N : ℕ) : CompleteSpace (unitP1Submodule N) :=
  FiniteDimensional.completeSpace ℝ (unitP1Submodule N)

/-- The canonical nodal hat basis of `unitP1Submodule N`. -/
def unitP1Basis (N : ℕ) : Module.Basis (Fin N) ℝ (unitP1Submodule N) :=
  Module.Basis.span (linearIndependent_unitP1HatL2 N)

@[simp, grind =] theorem coe_unitP1Basis_apply (N : ℕ) (j : Fin N) :
    (unitP1Basis N j : UnitIntervalL2) = unitP1HatL2 N j :=
  congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_unitP1HatL2 N) j)

/-- Exact dimension `dim V_N = N` of the uniform-mesh `P_1` finite element subspace. -/
@[simp] theorem finrank_unitP1Submodule (N : ℕ) : Module.finrank ℝ (unitP1Submodule N) = N := by
  rw [Module.finrank_eq_card_basis (unitP1Basis N), Fintype.card_fin]

/-- Canonical nodal coordinate linear equivalence `(Fin N → ℝ) ≃ₗ[ℝ] unitP1Submodule N`. -/
def unitP1CoordEquiv (N : ℕ) : (Fin N → ℝ) ≃ₗ[ℝ] unitP1Submodule N := (unitP1Basis N).equivFun.symm

@[simp, grind =] theorem coe_unitP1CoordEquiv_apply (N : ℕ) (c : Fin N → ℝ) :
    (unitP1CoordEquiv N c : UnitIntervalL2) = ∑ j : Fin N, c j • unitP1HatL2 N j := by
  change (Submodule.subtype (unitP1Submodule N)) ((unitP1Basis N).equivFun.symm c) = _
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Submodule.coe_subtype, coe_unitP1Basis_apply]

/-- Inner product on `unitP1Submodule N` in nodal coordinates via `Matrix.poissonP1Mass N`. -/
theorem inner_unitP1Submodule_eq_mass (N : ℕ) (u v : unitP1Submodule N) :
    ⟪u, v⟫ = dotProduct ((unitP1CoordEquiv N).symm u)
      (Matrix.poissonP1Mass N *ᵥ (unitP1CoordEquiv N).symm v) := by
  have hu : (u : UnitIntervalL2) = ∑ i : Fin N, (unitP1CoordEquiv N).symm u i • unitP1HatL2 N i :=
    by rw [← coe_unitP1CoordEquiv_apply, LinearEquiv.apply_symm_apply]
  have hv : (v : UnitIntervalL2) = ∑ j : Fin N, (unitP1CoordEquiv N).symm v j • unitP1HatL2 N j :=
    by rw [← coe_unitP1CoordEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [← gramMass_unitP1HatL2 N,
    Matrix.dotProduct_mulVec_gramMass (LinearMap.id : UnitIntervalL2 →ₗ[ℝ] UnitIntervalL2),
    LinearMap.id_apply, LinearMap.id_apply, ← hu, ← hv, real_inner_comm]; rfl

/-- Squared norm on `unitP1Submodule N` in nodal coordinates via `Matrix.poissonP1Mass N`. -/
theorem norm_sq_unitP1Submodule_eq_mass (N : ℕ) (u : unitP1Submodule N) :
    ‖u‖ ^ 2 = dotProduct ((unitP1CoordEquiv N).symm u)
      (Matrix.poissonP1Mass N *ᵥ (unitP1CoordEquiv N).symm u) := by
  rw [← real_inner_self_eq_norm_sq, inner_unitP1Submodule_eq_mass]

/-- The orthogonal `L^2((0, 1))` projection `P_N : L^2((0, 1)) →L[ℝ] V_N`. -/
def unitP1Proj (N : ℕ) : UnitIntervalL2 →L[ℝ] unitP1Submodule N :=
  (unitP1Submodule N).orthogonalProjectionOnto

/-- Definitional unfolding of `MeasureTheory.unitP1Proj`. -/
theorem unitP1Proj_def (N : ℕ) :
    unitP1Proj N = (unitP1Submodule N).orthogonalProjectionOnto := by rfl

theorem inner_unitP1Proj_eq (N : ℕ) (f : UnitIntervalL2) (v : unitP1Submodule N) :
    ⟪unitP1Proj N f, v⟫ = ⟪f, (v : UnitIntervalL2)⟫ := by
  have h := (unitP1Submodule N).starProjection_inner_eq_zero f (v : UnitIntervalL2) v.property
  rw [inner_sub_left, sub_eq_zero] at h; exact h.symm

/-- Best `L^2((0, 1))` approximation property of `unitP1Proj N`. -/
theorem norm_sub_unitP1Proj_le (N : ℕ) (f : UnitIntervalL2) (v : unitP1Submodule N) :
    ‖f - (unitP1Proj N f : UnitIntervalL2)‖ ≤ ‖f - (v : UnitIntervalL2)‖ := by
  have horth : ⟪f - (unitP1Proj N f : UnitIntervalL2),
      ((unitP1Proj N f : UnitIntervalL2) - (v : UnitIntervalL2))⟫ = 0 :=
    (unitP1Submodule N).starProjection_inner_eq_zero f _
      ((unitP1Submodule N).sub_mem (unitP1Proj N f).property v.property)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show f - (v : UnitIntervalL2) = (f - (unitP1Proj N f : UnitIntervalL2)) +
      ((unitP1Proj N f : UnitIntervalL2) - (v : UnitIntervalL2)) by abel, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖(unitP1Proj N f : UnitIntervalL2) - (v : UnitIntervalL2)‖]

/-! ### Discrete Dirichlet Laplacian `Λ_N`, Inverse Inequality, and `H^1_0` Spectral Energy -/

private lemma isUnit_det_poissonP1Mass (N : ℕ) : IsUnit (Matrix.poissonP1Mass N).det :=
  isUnit_iff_ne_zero.mpr (Matrix.posDef_poissonP1Mass N).det_pos.ne'

private lemma isUnit_det_poissonP1Stiffness (N : ℕ) : IsUnit (Matrix.poissonP1Stiffness N).det :=
  isUnit_iff_ne_zero.mpr (Matrix.posDef_poissonP1Stiffness N).det_pos.ne'

/-- The **discrete Dirichlet Laplacian** `Λ_N : V_N →L[ℝ] V_N`, represented in nodal hat
coordinates by `M_N⁻¹ S_N` so that `⟪Λ_N u, v⟫ = c ⬝ᵥ (S_N *ᵥ d)`. -/
def unitP1Laplacian (N : ℕ) : unitP1Submodule N →L[ℝ] unitP1Submodule N :=
  LinearMap.toContinuousLinearMap ((unitP1CoordEquiv N).toLinearMap.comp
    ((Matrix.toLin' ((Matrix.poissonP1Mass N)⁻¹ * Matrix.poissonP1Stiffness N)).comp
      (unitP1CoordEquiv N).symm.toLinearMap))

/-- The inverse discrete Dirichlet Laplacian `Λ_N⁻¹ : V_N →L[ℝ] V_N` (`S_N⁻¹ M_N` in hat basis). -/
def unitP1LaplacianInv (N : ℕ) : unitP1Submodule N →L[ℝ] unitP1Submodule N :=
  LinearMap.toContinuousLinearMap ((unitP1CoordEquiv N).toLinearMap.comp
    ((Matrix.toLin' ((Matrix.poissonP1Stiffness N)⁻¹ * Matrix.poissonP1Mass N)).comp
      (unitP1CoordEquiv N).symm.toLinearMap))

@[simp, grind =] theorem unitP1CoordEquiv_symm_unitP1Laplacian (N : ℕ) (u : unitP1Submodule N) :
    (unitP1CoordEquiv N).symm (unitP1Laplacian N u) =
      ((Matrix.poissonP1Mass N)⁻¹ * Matrix.poissonP1Stiffness N) *ᵥ (unitP1CoordEquiv N).symm u :=
  by simp [unitP1Laplacian]

@[simp, grind =] theorem unitP1CoordEquiv_symm_unitP1LaplacianInv (N : ℕ) (u : unitP1Submodule N) :
    (unitP1CoordEquiv N).symm (unitP1LaplacianInv N u) =
      ((Matrix.poissonP1Stiffness N)⁻¹ * Matrix.poissonP1Mass N) *ᵥ (unitP1CoordEquiv N).symm u :=
  by simp [unitP1LaplacianInv]

@[simp] theorem unitP1Laplacian_unitP1LaplacianInv (N : ℕ) (u : unitP1Submodule N) :
    unitP1Laplacian N (unitP1LaplacianInv N u) = u := by
  apply (unitP1CoordEquiv N).symm.injective
  rw [unitP1CoordEquiv_symm_unitP1Laplacian, unitP1CoordEquiv_symm_unitP1LaplacianInv,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.poissonP1Stiffness N),
    Matrix.mul_nonsing_inv _ (isUnit_det_poissonP1Stiffness N), Matrix.one_mul,
    Matrix.nonsing_inv_mul _ (isUnit_det_poissonP1Mass N), Matrix.one_mulVec]

@[simp] theorem unitP1LaplacianInv_unitP1Laplacian (N : ℕ) (u : unitP1Submodule N) :
    unitP1LaplacianInv N (unitP1Laplacian N u) = u := by
  apply (unitP1CoordEquiv N).symm.injective
  rw [unitP1CoordEquiv_symm_unitP1LaplacianInv, unitP1CoordEquiv_symm_unitP1Laplacian,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.poissonP1Mass N),
    Matrix.mul_nonsing_inv _ (isUnit_det_poissonP1Mass N), Matrix.one_mul,
    Matrix.nonsing_inv_mul _ (isUnit_det_poissonP1Stiffness N), Matrix.one_mulVec]

/-- **Stiffness bilinear identity for `MeasureTheory.unitP1Laplacian`**:
`⟪Λ_N u, v⟫ = c ⬝ᵥ (Matrix.poissonP1Stiffness N *ᵥ d)` in nodal hat coordinates. -/
theorem inner_unitP1Laplacian (N : ℕ) (u v : unitP1Submodule N) :
    ⟪unitP1Laplacian N u, v⟫ = dotProduct ((unitP1CoordEquiv N).symm u)
      (Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm v) := by
  rw [inner_unitP1Submodule_eq_mass, unitP1CoordEquiv_symm_unitP1Laplacian, ← Matrix.mulVec_mulVec]
  set s := Matrix.poissonP1Stiffness N *ᵥ (unitP1CoordEquiv N).symm u
  have hvec : s ᵥ* (Matrix.poissonP1Mass N)⁻¹ = (Matrix.poissonP1Mass N)⁻¹ *ᵥ s := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, (Matrix.isSymm_poissonP1Mass N).eq]
  rw [← hvec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_det_poissonP1Mass N), Matrix.vecMul_one, dotProduct_comm]
  exact (Matrix.isSymm_poissonP1Stiffness N).dotProduct_mulVec_comm.symm

/-- Symmetry of the discrete Dirichlet Laplacian `Λ_N` on `V_N`. -/
theorem isSymmetric_unitP1Laplacian (N : ℕ) :
    (unitP1Laplacian N : unitP1Submodule N →ₗ[ℝ] unitP1Submodule N).IsSymmetric := fun u v ↦ by
  change ⟪unitP1Laplacian N u, v⟫ = ⟪u, unitP1Laplacian N v⟫
  rw [inner_unitP1Laplacian, real_inner_comm, inner_unitP1Laplacian]
  exact (Matrix.isSymm_poissonP1Stiffness N).dotProduct_mulVec_comm.symm

/-- Strict positivity `0 < ⟪Λ_N u, u⟫` for every nonzero `u ∈ V_N`. -/
theorem inner_unitP1Laplacian_pos (N : ℕ) {u : unitP1Submodule N} (hu : u ≠ 0) :
    0 < ⟪unitP1Laplacian N u, u⟫ := by
  rw [inner_unitP1Laplacian]
  simpa only [star_trivial] using (Matrix.posDef_poissonP1Stiffness N).dotProduct_mulVec_pos
    (fun h0 ↦ hu ((unitP1CoordEquiv N).symm.injective (by simpa using h0)))

/-- Nonnegativity `0 ≤ ⟪Λ_N u, u⟫` for every `u ∈ V_N`. -/
theorem inner_unitP1Laplacian_nonneg (N : ℕ) (u : unitP1Submodule N) :
    0 ≤ ⟪unitP1Laplacian N u, u⟫ := by
  by_cases hu : u = 0; · subst hu; simp
  · exact (inner_unitP1Laplacian_pos N hu).le

/-- **Sharp 1D `P_1` discrete inverse inequality**:
`⟪Λ_N u, u⟫ ≤ 12 (N + 1)^2 ‖u‖^2` for every `u ∈ V_N`. -/
theorem inner_unitP1Laplacian_le_inverse (N : ℕ) (u : unitP1Submodule N) :
    ⟪unitP1Laplacian N u, u⟫ ≤ 12 * ((N : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 := by
  rw [inner_unitP1Laplacian, norm_sq_unitP1Submodule_eq_mass]
  have h := Matrix.dotProduct_mulVec_poissonP1Stiffness_le_mass N ((unitP1CoordEquiv N).symm u)
  dsimp only at h
  rwa [show 12 / (1 / ((N : ℝ) + 1)) ^ 2 = 12 * ((N : ℝ) + 1) ^ 2 by
    have hm : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]] at h

/-- Pointwise continuous representative `∑ j, c j * φ_j(x)` of a nodal vector `c : Fin N → ℝ`. -/
def unitP1Fun (N : ℕ) (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, c j * Real.hatBasisFun 0 1 (N + 1) (j.val + 1) x

private def unitP1ExtCoord (N : ℕ) (c : Fin N → ℝ) (r : ℕ) : ℝ :=
  if hr : 1 ≤ r ∧ r ≤ N then c ⟨r - 1, by omega⟩ else 0

/-- Constant slope of `unitP1Fun N c` on the `m`-th mesh cell `[x_m, x_{m + 1}]`. -/
def unitP1Slope (N : ℕ) (c : Fin N → ℝ) (m : ℕ) : ℝ :=
  ((N : ℝ) + 1) * (unitP1ExtCoord N c (m + 1) - unitP1ExtCoord N c m)

private lemma continuous_unitP1Fun (N : ℕ) (c : Fin N → ℝ) : Continuous (unitP1Fun N c) := by
  have : ∀ j : Fin N, Continuous fun x ↦ c j * Real.hatBasisFun 0 1 (N + 1) (j.val + 1) x :=
    fun j ↦ continuous_const.mul (Real.continuous_hatBasisFun 0 1 (N + 1) (j.val + 1))
  rw [show unitP1Fun N c =
      fun x ↦ ∑ j : Fin N, c j * Real.hatBasisFun 0 1 (N + 1) (j.val + 1) x from rfl]; fun_prop

private lemma unitP1CoordEquiv_eq_toLp (N : ℕ) (c : Fin N → ℝ) :
    (unitP1CoordEquiv N c : UnitIntervalL2) =
      (memLp_unitInterval_of_continuousOn (continuous_unitP1Fun N c).continuousOn).toLp
        (unitP1Fun N c) := by
  rw [coe_unitP1CoordEquiv_apply]
  exact (toLp_sum_unitInterval Finset.univ c
    (fun j : Fin N ↦ Real.hatBasisFun 0 1 (N + 1) (j.val + 1))
    (fun j ↦ memLp_unitInterval_of_continuousOn
      (Real.continuous_hatBasisFun 0 1 (N + 1) (j.val + 1)).continuousOn)
    (memLp_unitInterval_of_continuousOn (continuous_unitP1Fun N c).continuousOn)).symm

private lemma unitP1Fun_node (N : ℕ) (c : Fin N → ℝ) (r : ℕ) :
    unitP1Fun N c (Real.uniformMeshNode 0 1 (N + 1) r) = unitP1ExtCoord N c r := by
  rw [unitP1Fun]
  by_cases hr : 1 ≤ r ∧ r ≤ N
  · let jr : Fin N := ⟨r - 1, by omega⟩
    rw [Finset.sum_eq_single jr]
    · simp [jr, Nat.sub_add_cancel hr.1, unitP1ExtCoord, hr]
    · intro j _ hne
      rw [Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N)
        (fun h ↦ hne (Fin.ext (by dsimp [jr]; omega))), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ jr) h
  · simp only [unitP1ExtCoord, hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N) (by omega), mul_zero]

private lemma unitP1Fun_on_cell (N : ℕ) (c : Fin N → ℝ) {m : ℕ} (hm : m < N + 1) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) m)
      (Real.uniformMeshNode 0 1 (N + 1) (m + 1))) :
    unitP1Fun N c x = unitP1ExtCoord N c m +
      unitP1Slope N c m * (x - Real.uniformMeshNode 0 1 (N + 1) m) := by
  have hmem : unitP1Fun N c ∈ Real.homogP1Submodule 0 1 (N + 1) := by
    rw [show unitP1Fun N c = ∑ j : Fin N, c j • Real.hatBasisFun 0 1 (N + 1) (j.val + 1) by
      ext t; simp [unitP1Fun, Finset.sum_apply, Pi.smul_apply]]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _
      (Real.hatBasisFun_mem_homogP1Submodule 0 1 (N + 1) (Nat.succ_pos _) (Nat.succ_lt_succ j.isLt))
  have h0 : unitP1Fun N c 0 = 0 := by simpa [unitP1ExtCoord] using unitP1Fun_node N c 0
  have h1 : unitP1Fun N c 1 = 0 := by
    simpa [Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N), unitP1ExtCoord] using
      unitP1Fun_node N c (N + 1)
  have hloc := Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos N) h0 h1
    (j := m + 1) (Nat.succ_pos m) (Nat.succ_le_of_lt hm) (by simpa using hx)
  rw [Real.globalP1Interp_eq_self_of_mem_homogP1Submodule zero_lt_one hmem] at hloc
  rw [hloc, Real.endpointLinearInterp_def, Nat.add_sub_cancel, Real.uniformMeshNode_succ_sub,
    unitP1Fun_node, unitP1Fun_node, unitMeshStep_eq, unitP1Slope]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]

/-- **Exact cellwise Dirichlet energy representation** of `⟪Λ_N u, u⟫`:
`⟪Λ_N u, u⟫ = ∑ m : Fin (N + 1), (1 / (N + 1)) * (unitP1Slope N c m)^2`. -/
theorem inner_unitP1Laplacian_eq_sum_slope_sq (N : ℕ) (u : unitP1Submodule N) :
    ⟪unitP1Laplacian N u, u⟫ =
      ∑ m : Fin (N + 1), (1 / ((N : ℝ) + 1)) *
        (unitP1Slope N ((unitP1CoordEquiv N).symm u) m.val) ^ 2 := by
  set c := (unitP1CoordEquiv N).symm u
  rw [inner_unitP1Laplacian, Matrix.poissonP1Stiffness_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  simp_rw [show ∀ m : Fin (N + 1), (1 / ((N : ℝ) + 1)) * (unitP1Slope N c m.val) ^ 2 =
      ((N : ℝ) + 1) * (unitP1ExtCoord N c (m.val + 1) - unitP1ExtCoord N c m.val) ^ 2 from
      fun m ↦ by rw [unitP1Slope]; field_simp [hN1], ← Finset.mul_sum]; congr 1
  cases N with
  | zero => simp [unitP1ExtCoord]
  | succ n =>
    rw [Matrix.dotProduct_mulVec_poissonTridiag_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (unitP1ExtCoord (n + 1) c 1 - unitP1ExtCoord (n + 1) c 0) ^ 2 = c 0 ^ 2 := by
      simp [unitP1ExtCoord]
    have hlast : (unitP1ExtCoord (n + 1) c (n + 2) - unitP1ExtCoord (n + 1) c (n + 1)) ^ 2 =
        c (Fin.last n) ^ 2 := by
      rw [show unitP1ExtCoord (n + 1) c (n + 2) = 0 by simp [unitP1ExtCoord],
        show unitP1ExtCoord (n + 1) c (n + 1) = c (Fin.last n) by simp [unitP1ExtCoord, Fin.last],
        zero_sub, neg_sq]
    have hmid : (∑ k : Fin n, (unitP1ExtCoord (n + 1) c (k.val + 1 + 1) -
          unitP1ExtCoord (n + 1) c (k.val + 1)) ^ 2) =
        ∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      have h1 : 1 ≤ k.val + 2 ∧ k.val + 2 ≤ n + 1 := ⟨by omega, by omega⟩
      have h2 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ n + 1 := ⟨by omega, by omega⟩
      rw [show unitP1ExtCoord (n + 1) c (k.val + 1 + 1) = c k.succ by
            simp [unitP1ExtCoord, h1]; rfl,
          show unitP1ExtCoord (n + 1) c (k.val + 1) = c k.castSucc by
            simp [unitP1ExtCoord, h2]; rfl]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    rw [h0, hlast, hmid]; ring

private lemma unitP1ExtCoord_zero (N : ℕ) (c : Fin N → ℝ) : unitP1ExtCoord N c 0 = 0 := by
  simp [unitP1ExtCoord]

private lemma unitP1ExtCoord_succ (N : ℕ) (c : Fin N → ℝ) : unitP1ExtCoord N c (N + 1) = 0 := by
  dsimp only [unitP1ExtCoord]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma hasDerivAt_unitP1CellAffine (N : ℕ) (c : Fin N → ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ unitP1ExtCoord N c m +
        unitP1Slope N c m * (t - Real.uniformMeshNode 0 1 (N + 1) m))
      (unitP1Slope N c m) x := by
  convert (((hasDerivAt_id' x).sub_const (Real.uniformMeshNode 0 1 (N + 1) m)).const_mul
    (unitP1Slope N c m)).const_add (unitP1ExtCoord N c m) using 1; ring

private lemma unitP1CellAffine_right (N : ℕ) (c : Fin N → ℝ) (m : ℕ) :
    unitP1ExtCoord N c m + unitP1Slope N c m *
        (Real.uniformMeshNode 0 1 (N + 1) (m + 1) - Real.uniformMeshNode 0 1 (N + 1) m) =
      unitP1ExtCoord N c (m + 1) := by
  rw [Real.uniformMeshNode_succ_sub, unitMeshStep_eq, unitP1Slope]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]; ring

private def evenExt (g : ℝ → ℝ) (x : ℝ) : ℂ := if 0 < x then (g x : ℂ) else (g (-x) : ℂ)

private lemma memLp_evenExt {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    MemLp (evenExt g) 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  rw [show evenExt g = (Ioi (0 : ℝ)).piecewise (fun x ↦ (g x : ℂ)) (fun x ↦ (g (-x) : ℂ)) by
    ext x; simp [evenExt, Set.piecewise]]
  have h1 : Ioi (0 : ℝ) ∩ Ioc (-1 : ℝ) 1 = Ioc 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith, h.2⟩⟩
  have h2 : (Ioi (0 : ℝ))ᶜ ∩ Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith⟩⟩
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet
    (by rw [Measure.restrict_restrict measurableSet_Ioi, h1]; exact hg.ofReal) ?_
  rw [Measure.restrict_restrict measurableSet_Ioi.compl, h2]
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Ioc (-1 : ℝ) 0))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    have h := ((volume : Measure ℝ).measurePreserving_sub_left (0 : ℝ)).restrict_preimage
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    rw [show (fun x : ℝ ↦ 0 - x) ⁻¹' Ico (0 : ℝ) 1 = Ioc (-1 : ℝ) 0 by
      rw [preimage_const_sub_Ico]; norm_num] at h
    simpa only [zero_sub] using h
  exact (show MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)) by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]).ofReal.comp_measurePreserving hmp

private lemma integral_fold_neg_one_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h f k : ℝ → E} (hf : IntervalIntegrable f volume 0 1) (hk : IntervalIntegrable k volume 0 1)
    (hR : ∀ x ∈ Ioc (0 : ℝ) 1, h x = f x) (hL : ∀ x ∈ Icc (-1 : ℝ) 0, h x = k (-x)) :
    ∫ x in (-1 : ℝ)..1, h x = ∫ x in (0 : ℝ)..1, (k x + f x) := by
  have hk' : IntervalIntegrable (fun x ↦ k (-x)) volume (-1) 0 := by
    simpa [zero_sub] using (hk.comp_sub_left (0 : ℝ)).symm
  have hintR : IntervalIntegrable h volume 0 1 := by
    refine hf.congr_ae ?_; rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact (hR x hx).symm
  have hintL : IntervalIntegrable h volume (-1) 0 := by
    refine hk'.congr_ae ?_; rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact (hL x ⟨hx.1.le, hx.2⟩).symm
  have hiR : ∫ x in (0 : ℝ)..1, h x = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦
      hR x ((uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hx))
  have hiL : ∫ x in (-1 : ℝ)..0, h x = ∫ x in (0 : ℝ)..1, k x := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ k (-x))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (0 : ℝ)
    simp only [zero_sub, neg_neg, neg_zero] at hsub
    rw [hsub]
    exact intervalIntegral.integral_congr fun x hx ↦
      hL x ((uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)) ▸ hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hiL, hiR,
    ← intervalIntegral.integral_add hk hf]

private lemma hasSum_cosine_parseval {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) (hmean : ∫ x in (0 : ℝ)..1, g x = 0) :
    HasSum (fun k : ℕ ↦ (∫ x in (0 : ℝ)..1,
        g x * (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * Real.pi * x))) ^ 2)
      (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hab (memLp_evenExt hg)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 (by simp)
  have hgi : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hg.ofReal.integrable one_le_two)
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeffOn hab (evenExt g) n =
      ((∫ x in (0 : ℝ)..1, g x * Real.cos ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := fun n ↦ by
    set F : ℝ → ℂ := fun x ↦ AddCircle.fourier (-n) (x : AddCircle (2 : ℝ))
    have hFc : Continuous F := (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    rw [AddCircle.fourierCoeffOn_eq_integral, show (1 : ℝ) - (-1 : ℝ) =
        2 by norm_num, Complex.real_smul]
    simp only [smul_eq_mul]
    rw [show ∫ x in (-1 : ℝ)..1, AddCircle.fourier (-n) (x : AddCircle (2 : ℝ)) * evenExt g x =
        ∫ x in (0 : ℝ)..1, (F (-x) * (g x : ℂ) + F x * (g x : ℂ)) from
      integral_fold_neg_one_one (h := fun x ↦ F x * evenExt g x)
        (hgi.continuousOn_mul hFc.continuousOn)
        (hgi.continuousOn_mul (hFc.comp continuous_neg).continuousOn)
        (fun x hx ↦ by simp [evenExt, hx.1]) (fun x hx ↦ by simp [evenExt, not_lt.mpr hx.2])]
    have hpt : ∀ x : ℝ, F (-x) * (g x : ℂ) + F x * (g x : ℂ) =
        2 * ((g x * Real.cos ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := fun x ↦ by
      have hF : F (-x) + F x = 2 * (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
        simp only [F, AddCircle.fourier_coe_apply, Complex.ofReal_cos, Complex.cos]
        have harg : ∀ y : ℝ, 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑y / ((2 : ℝ) : ℂ) =
            -(((n : ℝ) * Real.pi * y : ℝ) : ℂ) * Complex.I := fun y ↦ by push_cast; field_simp
        rw [harg (-x), harg x]; push_cast
        rw [show -((n : ℂ) * Real.pi * -x) * Complex.I = ((n : ℂ) * Real.pi * x) * Complex.I
              by ring,
            show -((n : ℂ) * Real.pi * x) * Complex.I = -(((n : ℂ) * Real.pi * x) * Complex.I)
              by ring]; ring
      linear_combination (g x : ℂ) * hF + (by push_cast; ring : (2 : ℂ) *
        (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * (g x : ℂ) -
        2 * ((g x * Real.cos ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) = 0)
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    push_cast; ring
  have hsq : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (by
      simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow' (p := 2))
  have hrhs : (1 - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖evenExt g x‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (g x) ^ 2 := by
    rw [integral_fold_neg_one_one (h := fun x ↦ ‖evenExt g x‖ ^ 2) hsq hsq
        (fun x hx ↦ by simp [evenExt, hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs])
        (fun x hx ↦ by
          simp [evenExt, not_lt.mpr hx.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]),
      intervalIntegral.integral_add hsq hsq, smul_eq_mul]; ring
  rw [hrhs] at hparseval
  let a : ℤ → ℝ := fun n ↦ (∫ x in (0 : ℝ)..1, g x * Real.cos ((n : ℝ) * Real.pi * x)) ^ 2
  have hp : HasSum a (∫ x in (0 : ℝ)..1, (g x) ^ 2) := hparseval.congr_fun fun n ↦ by
    dsimp [a]; rw [hcoeff n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_nat : Summable fun n : ℕ ↦ a (n : ℤ) := hp.summable.comp_injective Int.ofNat_injective
  have hsum_pos : Summable fun k : ℕ ↦ a ((k + 1 : ℕ) : ℤ) := (summable_nat_add_iff 1).mpr hsum_nat
  have haneg : ∀ k : ℕ, a (-((k : ℤ) + 1)) = a ((k + 1 : ℕ) : ℤ) := fun k ↦ by
    dsimp [a]; congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x =
      -((((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) by push_cast; ring, Real.cos_neg]; push_cast; rfl
  have htsum_int : ∑' n : ℤ, a n = 2 * ∑' k : ℕ, a ((k + 1 : ℕ) : ℤ) := by
    rw [tsum_of_nat_of_neg_add_one hsum_nat (hsum_pos.congr fun k ↦ (haneg k).symm),
      hsum_nat.tsum_eq_zero_add, Nat.cast_zero, show a 0 = 0 by dsimp [a]; simp [hmean], zero_add,
      tsum_congr haneg]; ring
  have h2 := hsum_pos.hasSum.mul_left 2
  rw [← hp.tsum_eq.symm.trans htsum_int] at h2
  refine h2.congr_fun fun k ↦ ?_
  have hpull : ∫ x in (0 : ℝ)..1, g x * (Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * Real.pi * x)) =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1, g x * Real.cos (((k : ℝ) + 1) * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  dsimp [a]; rw [hpull, mul_pow, Real.sq_sqrt zero_le_two]
  congr 1; congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; rfl

private lemma mul_inner_dirichletSineL2_unitP1 (N : ℕ) (c : Fin N → ℝ) (k : ℕ) :
    (((k : ℝ) + 1) * Real.pi) * ⟪(unitP1CoordEquiv N c : UnitIntervalL2), dirichletSineL2 k⟫ =
      ∑ m : Fin (N + 1), unitP1Slope N c m.val *
        ∫ x in Real.uniformMeshNode 0 1 (N + 1) m.val..Real.uniformMeshNode 0 1 (N + 1) (m.val + 1),
          Real.sqrt 2 * Real.cos ((((k : ℝ) + 1) * Real.pi) * x) := by
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  let xNode := Real.uniformMeshNode 0 1 (N + 1)
  have hint : IntervalIntegrable (fun x ↦ unitP1Fun N c x * dirichletSineFun k x) volume 0 1 :=
    ((continuous_unitP1Fun N c).mul (continuous_dirichletSineFun k)).intervalIntegrable 0 1
  rw [unitP1CoordEquiv_eq_toLp, inner_dirichletSineL2_toLp, ← sum_intervalIntegral_unitMesh N hint,
    Finset.mul_sum]
  let bdy : ℕ → ℝ := fun m ↦ -(unitP1ExtCoord N c m * (Real.sqrt 2 * Real.cos (ω * xNode m)))
  have hcell : ∀ m : Fin (N + 1),
      ω * (∫ x in xNode m.val..xNode (m.val + 1), unitP1Fun N c x * dirichletSineFun k x) -
        unitP1Slope N c m.val * (∫ x in xNode m.val..xNode (m.val +
            1), Real.sqrt 2 * Real.cos (ω * x)) =
        bdy (m.val + 1) - bdy m.val := fun m ↦ by
    have hlt := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N)
        (Nat.lt_succ_self m.val)
    let a : ℝ → ℝ := fun x ↦ unitP1ExtCoord N c m.val + unitP1Slope N c m.val * (x - xNode m.val)
    rw [intervalIntegral.integral_congr fun x hx ↦ by
        rw [unitP1Fun_on_cell N c m.isLt ((uIcc_of_le hlt.le) ▸ hx), dirichletSineFun_def],
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x ↦
          ω * (a x * (Real.sqrt 2 * Real.sin (ω * x)))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x ↦
          unitP1Slope N c m.val * (Real.sqrt 2 * Real.cos (ω * x))).intervalIntegrable _ _)]
    have hderiv : ∀ x ∈ uIcc (xNode m.val) (xNode (m.val + 1)),
        HasDerivAt (fun t ↦ -(a t * (Real.sqrt 2 * Real.cos (ω * t))))
          (ω * (a x * (Real.sqrt 2 * Real.sin (ω * x))) -
            unitP1Slope N c m.val * (Real.sqrt 2 * Real.cos (ω * x))) x := fun x _ ↦ by
      have hdc : HasDerivAt (fun t ↦ Real.sqrt 2 * Real.cos (ω * t))
          (Real.sqrt 2 * (-Real.sin (ω * x) * ω)) x := by
        convert ((hasDerivAt_id' x).const_mul ω).cos.const_mul (Real.sqrt 2) using 1; ring
      convert ((hasDerivAt_unitP1CellAffine N c m.val x).mul hdc).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x ↦ ω * (a x * (Real.sqrt 2 * Real.sin (ω * x))) -
        unitP1Slope N c m.val * (Real.sqrt 2 * Real.cos (ω * x))).intervalIntegrable _ _),
      show a (xNode m.val) = unitP1ExtCoord N c m.val by simp [a],
      show a (xNode (m.val + 1)) =
          unitP1ExtCoord N c (m.val + 1) from unitP1CellAffine_right N c m.val]
  have htele : (∑ m : Fin (N + 1),
      (ω * (∫ x in xNode m.val..xNode (m.val + 1), unitP1Fun N c x * dirichletSineFun k x) -
        unitP1Slope N c m.val *
          (∫ x in xNode m.val..xNode (m.val + 1), Real.sqrt 2 * Real.cos (ω * x)))) = 0 := by
    simp_rw [hcell]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ bdy (m + 1) - bdy m), Finset.sum_range_sub bdy]
    dsimp [bdy]; rw [unitP1ExtCoord_zero, unitP1ExtCoord_succ]; ring
  rwa [Finset.sum_sub_distrib, sub_eq_zero] at htele

/-- **Exact `H^1_0` spectral Parseval identity on `V_N`**: for every `u ∈ V_N`,
`∑' k, λ_k ⟪e_k, u⟫^2 = ⟪Λ_N u, u⟫`. -/
theorem hasSum_dirichletEigenvalue_mul_sq_unitP1 (N : ℕ) (u : unitP1Submodule N) :
    HasSum (fun k : ℕ ↦ dirichletEigenvalue k *
        (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2)
      ⟪unitP1Laplacian N u, u⟫ := by
  set c := (unitP1CoordEquiv N).symm u
  let xNode := Real.uniformMeshNode 0 1 (N + 1)
  let g : ℝ → ℝ := fun x ↦
    ∑ m : Fin (N + 1), (Ico (xNode m.val) (xNode (m.val +
        1))).indicator (fun _ ↦ unitP1Slope N c m.val) x
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 (by simp)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [show g = ∑ m : Fin (N + 1), (Ico (xNode m.val) (xNode (m.val + 1))).indicator
        (fun _ ↦ unitP1Slope N c m.val) by ext x; simp [g]]
    exact Finset.sum_induction _ (fun f ↦ MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
      (fun _ _ ha hb ↦ ha.add hb) (MemLp.zero) fun m _ ↦
      (memLp_const (unitP1Slope N c m.val)).indicator measurableSet_Ico.nullMeasurableSet
  have hg_cell : ∀ (m : Fin (N + 1)) {x : ℝ}, x ∈ Ioo (xNode m.val) (xNode (m.val + 1)) →
      g x = unitP1Slope N c m.val := fun m x hx ↦ by
    dsimp [g]; rw [Finset.sum_eq_single m]
    · exact Set.indicator_of_mem (⟨hx.1.le, hx.2⟩ : x ∈ Ico _ _) _
    · intro r _ hrm; refine Set.indicator_of_notMem (fun hxr ↦ ?_) _
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrm) with hlt | hgt
      · linarith [Real.uniformMeshNode_mono zero_le_one (N + 1) hlt, hx.1, hxr.2]
      · linarith [Real.uniformMeshNode_mono zero_le_one (N + 1) hgt, hx.2, hxr.1]
    · exact fun h ↦ absurd (Finset.mem_univ m) h
  have hg_split : ∀ (F : ℝ → ℝ), Continuous F →
      ∫ x in (0 : ℝ)..1, g x * F x =
        ∑ m : Fin (N + 1), unitP1Slope N c m.val * ∫ x in xNode m.val..xNode (m.val + 1), F x := by
    intro F hF
    have h1 : IntervalIntegrable g volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hg_mem.integrable one_le_two)
    rw [← sum_intervalIntegral_unitMesh N
      (by simpa only [mul_comm] using h1.continuousOn_mul hF.continuousOn)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N)
        (Nat.lt_succ_self m.val)
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hg_cell m hx]
  have hmean : ∫ x in (0 : ℝ)..1, g x = 0 := by
    have h1 := hg_split (fun _ ↦ (1 : ℝ)) continuous_const
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [h1, Fin.sum_univ_eq_sum_range (fun m ↦ unitP1Slope N c m * (xNode (m + 1) - xNode m))]
    simp_rw [show ∀ m : ℕ, unitP1Slope N c m * (xNode (m + 1) - xNode m) =
        unitP1ExtCoord N c (m + 1) - unitP1ExtCoord N c m from
        fun m ↦ by linarith [unitP1CellAffine_right N c m],
      Finset.sum_range_sub (unitP1ExtCoord N c), unitP1ExtCoord_zero, unitP1ExtCoord_succ, sub_self]
  have hsq_eq : ∫ x in (0 : ℝ)..1, (g x) ^ 2 = ⟪unitP1Laplacian N u, u⟫ := by
    have hsq_int : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (by
        simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
          hg_mem.integrable_norm_pow' (p := 2))
    rw [inner_unitP1Laplacian_eq_sum_slope_sq, ← sum_intervalIntegral_unitMesh N hsq_int]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N)
        (Nat.lt_succ_self m.val)
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hg_cell m hx],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_const, smul_eq_mul, Real.uniformMeshNode_succ_sub, unitMeshStep_eq]
  have hp := hasSum_cosine_parseval hg_mem hmean
  rw [hsq_eq] at hp
  refine hp.congr_fun fun k ↦ ?_
  have hibp := mul_inner_dirichletSineL2_unitP1 N c k
  rw [← hg_split (fun x ↦ Real.sqrt 2 * Real.cos (((k : ℝ) + 1) * Real.pi * x)) (by fun_prop),
    show (unitP1CoordEquiv N c : UnitIntervalL2) = (u : UnitIntervalL2) by simp [c],
    real_inner_comm (dirichletSineL2 k) (u : UnitIntervalL2),
    ← dirichletSineBasis_repr_apply] at hibp
  rw [← hibp, mul_pow, dirichletEigenvalue_def]

/-- Summability of the `H^1_0` spectral series `∑ λ_k ⟪e_k, u⟫^2` for every `u ∈ V_N`. -/
theorem summable_dirichletEigenvalue_mul_sq_unitP1 (N : ℕ) (u : unitP1Submodule N) :
    Summable (fun k : ℕ ↦ dirichletEigenvalue k *
      (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2) :=
  (hasSum_dirichletEigenvalue_mul_sq_unitP1 N u).summable

/-- Exact `tsum` identity `∑' k, λ_k ⟪e_k, u⟫^2 = ⟪Λ_N u, u⟫` for every `u ∈ V_N`. -/
theorem tsum_dirichletEigenvalue_mul_sq_unitP1 (N : ℕ) (u : unitP1Submodule N) :
    ∑' k : ℕ, dirichletEigenvalue k * (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2 =
      ⟪unitP1Laplacian N u, u⟫ :=
  (hasSum_dirichletEigenvalue_mul_sq_unitP1 N u).tsum_eq

/-- **Sharp Poincaré coercivity of the discrete Dirichlet Laplacian**:
`π^2 ‖u‖^2 ≤ ⟪Λ_N u, u⟫` for every `N : ℕ` and `u ∈ V_N`. -/
theorem pi_sq_mul_norm_sq_le_inner_unitP1Laplacian (N : ℕ) (u : unitP1Submodule N) :
    Real.pi ^ 2 * ‖u‖ ^ 2 ≤ ⟪unitP1Laplacian N u, u⟫ := by
  have hpt : ∀ k : ℕ, (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2 =
      ⟪(u : UnitIntervalL2), dirichletSineBasis k⟫ *
        ⟪dirichletSineBasis k, (u : UnitIntervalL2)⟫ := fun k ↦ by
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_apply,
      real_inner_comm (u : UnitIntervalL2), sq]
  have htsum : ∑' k : ℕ, (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2 = ‖u‖ ^ 2 := by
    simp_rw [hpt]; have hcoe : ‖(u : UnitIntervalL2)‖ = ‖u‖ := rfl
    simpa only [hcoe, real_inner_self_eq_norm_sq] using
      dirichletSineBasis.tsum_inner_mul_inner (u : UnitIntervalL2) (u : UnitIntervalL2)
  have hsum : Summable fun k : ℕ ↦ (dirichletSineBasis.repr (u : UnitIntervalL2) k) ^ 2 :=
    (dirichletSineBasis.summable_inner_mul_inner (u : UnitIntervalL2) (u : UnitIntervalL2)).congr
      fun k ↦ (hpt k).symm
  rw [← htsum, ← tsum_mul_left, ← tsum_dirichletEigenvalue_mul_sq_unitP1 N u]
  exact (hsum.mul_left (Real.pi ^ 2)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (dirichletEigenvalue_ge_pi_sq k) (sq_nonneg _))
    (summable_dirichletEigenvalue_mul_sq_unitP1 N u)

/-! ### Exact `N = 1` (`h = 1 / 2`) Normalized Tent Witness and `N = 1, 2` Non-Vacuity -/

/-- The `L^2((0, 1))`-normalized tent function `ψ̂ = √3 φ_1 ∈ V_1` on `h = 1 / 2`. -/
def unitP1NormalizedTent : unitP1Submodule 1 :=
  Real.sqrt 3 • ⟨unitP1HatL2 1 0, unitP1HatL2_mem_unitP1Submodule 1 0⟩

/-- Definitional unfolding of `MeasureTheory.unitP1NormalizedTent`. -/
theorem unitP1NormalizedTent_def :
    unitP1NormalizedTent = Real.sqrt 3 • ⟨unitP1HatL2 1 0, unitP1HatL2_mem_unitP1Submodule 1 0⟩ :=
  by rfl

/-- Unit `L^2((0, 1))` norm `‖unitP1NormalizedTent‖ = 1`. -/
theorem norm_unitP1NormalizedTent : ‖unitP1NormalizedTent‖ = 1 := by
  have hhat_sq : ‖unitP1HatL2 1 0‖ ^ 2 = 1 / 3 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitP1HatL2, Matrix.poissonP1Mass_apply,
      Matrix.massTridiag_apply]; norm_num
  have hsq : ‖unitP1NormalizedTent‖ ^ 2 = 1 := by
    rw [unitP1NormalizedTent_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    change 3 * ‖unitP1HatL2 1 0‖ ^ 2 = 1; rw [hhat_sq]; norm_num
  nlinarith [norm_nonneg unitP1NormalizedTent]

/-- Exact discrete Laplacian on `V_1` (`h = 1 / 2`): `Λ_1 = 12 • id`. -/
theorem unitP1Laplacian_one_eq :
    unitP1Laplacian 1 = (12 : ℝ) • ContinuousLinearMap.id ℝ (unitP1Submodule 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  change ⟪unitP1Laplacian 1 u, v⟫ = ⟪(12 : ℝ) • u, v⟫
  rw [inner_unitP1Laplacian, real_inner_smul_left, inner_unitP1Submodule_eq_mass]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.poissonP1Stiffness_apply,
    Matrix.poissonTridiag_apply, Matrix.poissonP1Mass_apply, Matrix.massTridiag_apply,
    ↓reduceIte, Nat.cast_one]; ring

/-- **Exact Dirichlet sine Fourier coefficients of the normalized tent `ψ̂ ∈ V_1`**:
`⟪ψ̂, e_k⟫ = (4 √6 / (π^2 (k + 1)^2)) sin((k + 1) π / 2)`. -/
theorem inner_dirichletSineL2_unitP1NormalizedTent (k : ℕ) :
    ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ =
      4 * Real.sqrt 6 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) *
        Real.sin (((k : ℝ) + 1) * Real.pi / 2) := by
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  have hω : ω ≠ 0 := by positivity
  let c : Fin 1 → ℝ := fun _ ↦ Real.sqrt 3
  have htent : (unitP1NormalizedTent : UnitIntervalL2) = (unitP1CoordEquiv 1 c : UnitIntervalL2) :=
    by rw [unitP1NormalizedTent_def, coe_unitP1CoordEquiv_apply, Fin.sum_univ_one]; rfl
  have hibp := mul_inner_dirichletSineL2_unitP1 1 c k
  rw [← htent, Fin.sum_univ_two] at hibp
  have hcos_int : ∀ a b : ℝ, ∫ x in a..b, Real.sqrt 2 * Real.cos ((((k : ℝ) + 1) * Real.pi) * x) =
      Real.sqrt 2 * (Real.sin (ω * b) - Real.sin (ω * a)) / ω := fun a b ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sqrt 2 * Real.sin (ω * t) / ω) (fun x _ ↦ by
        convert (((hasDerivAt_id' x).const_mul ω).sin.const_mul (Real.sqrt 2)).div_const ω using 1
        field_simp [hω])
      ((by fun_prop : Continuous fun x ↦ Real.sqrt 2 * Real.cos (ω * x)).intervalIntegrable a b)]
    ring
  simp only [Fin.val_zero, Fin.val_one, hcos_int, Real.uniformMeshNode_def,
    Real.uniformMeshStep_def, unitP1Slope, unitP1ExtCoord, c] at hibp
  have hsinω : Real.sin ω = 0 := by
    rw [show ω = ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp [ω]; push_cast; ring, Real.sin_nat_mul_pi]
  have hsqrt6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  norm_num at hibp; rw [hsinω, show ω * (1 / 2) = ω / 2 by ring] at hibp
  have hω_mul : ω * ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ =
      4 * Real.sqrt 6 / ω * Real.sin (ω / 2) := by
    change ω * ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ = _ at hibp
    rw [hibp, ← hsqrt6]; ring
  rw [show ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ =
        (ω * ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫) / ω by field_simp [hω],
      hω_mul, show 4 * Real.sqrt 6 / ω * Real.sin (ω / 2) / ω =
        4 * Real.sqrt 6 / ω ^ 2 * Real.sin (ω / 2) by field_simp [hω],
      show ω ^ 2 = Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 by dsimp [ω]; ring]

/-- Explicit `k = 0` squared sine coefficient of `unitP1NormalizedTent`: `96 / π^4 ∈ (0, 1)`. -/
theorem inner_dirichletSineL2_unitP1NormalizedTent_zero_sq :
    ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 0⟫ ^ 2 = 96 / Real.pi ^ 4 ∧
      0 < 96 / Real.pi ^ 4 ∧ 96 / Real.pi ^ 4 < 1 := by
  refine ⟨by rw [inner_dirichletSineL2_unitP1NormalizedTent 0]
             simp only [Nat.cast_zero, zero_add, one_pow, mul_one, one_mul, Real.sin_pi_div_two]
             rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring,
    by positivity, ?_⟩
  rw [div_lt_one (pow_pos Real.pi_pos 4)]
  linarith [pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by norm_num : 4 ≠ 0),
    show (96 : ℝ) < (3.14 : ℝ) ^ 4 by norm_num]

/-- Explicit `k = 2` squared sine coefficient of `unitP1NormalizedTent`: `96 / (81 π^4) > 0`. -/
theorem inner_dirichletSineL2_unitP1NormalizedTent_two_sq :
    ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 2⟫ ^ 2 =
        96 / (81 * Real.pi ^ 4) ∧
      0 < 96 / (81 * Real.pi ^ 4) := by
  have hsin : Real.sin (((2 : ℝ) + 1) * Real.pi / 2) = -1 := by
    rw [show ((2 : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨?_, by positivity⟩
  rw [inner_dirichletSineL2_unitP1NormalizedTent 2]; simp only [Nat.cast_ofNat]
  rw [hsin, mul_neg_one, neg_sq, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring

/-- **Exact `H^1_0` Parseval identity for the normalized tent `ψ̂ ∈ V_1`**:
`∑' k, λ_k ⟪ψ̂, e_k⟫^2 = 12`. -/
theorem tsum_dirichletEigenvalue_mul_sq_unitP1NormalizedTent :
    ∑' k : ℕ, dirichletEigenvalue k *
        ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ ^ 2 = 12 := by
  have h := tsum_dirichletEigenvalue_mul_sq_unitP1 1 unitP1NormalizedTent
  have hrew : (fun k : ℕ ↦ dirichletEigenvalue k *
        (dirichletSineBasis.repr (unitP1NormalizedTent : UnitIntervalL2) k) ^ 2) =
      fun k : ℕ ↦ dirichletEigenvalue k *
        ⟪(unitP1NormalizedTent : UnitIntervalL2), dirichletSineL2 k⟫ ^ 2 := by
    ext k; rw [dirichletSineBasis_repr_apply, real_inner_comm]
  rw [hrew, unitP1Laplacian_one_eq] at h
  change _ = ⟪(12 : ℝ) • unitP1NormalizedTent, unitP1NormalizedTent⟫ at h
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitP1NormalizedTent, one_pow,
    mul_one] at h

/-- Domain-authentic non-vacuity witnesses at `N = 1` and `N = 2` confirming `finrank = 1, 2`,
`Λ_1 = 12 • id`, and strict positivity of `⟪Λ_2 u, u⟫` on a nontrivial vector. -/
theorem exists_unitP1_witness_one_two :
    Module.finrank ℝ (unitP1Submodule 1) = 1 ∧
      Module.finrank ℝ (unitP1Submodule 2) = 2 ∧
      unitP1Laplacian 1 = (12 : ℝ) • ContinuousLinearMap.id ℝ (unitP1Submodule 1) ∧
      ∃ u : unitP1Submodule 2, u ≠ 0 ∧ 0 < ⟪unitP1Laplacian 2 u, u⟫ := by
  refine ⟨finrank_unitP1Submodule 1, finrank_unitP1Submodule 2, unitP1Laplacian_one_eq,
    ⟨unitP1HatL2 2 0, unitP1HatL2_mem_unitP1Submodule 2 0⟩,
    fun h0 ↦ (linearIndependent_unitP1HatL2 2).ne_zero 0 (congrArg Subtype.val h0),
    inner_unitP1Laplacian_pos 2 fun h0 ↦
      (linearIndependent_unitP1HatL2 2).ne_zero 0 (congrArg Subtype.val h0)⟩

/-! ### `L^2` and `H^1` Interpolation and Ritz Projection Error Rates on `V_N` -/

/-- The global uniform-mesh `P_1` nodal interpolant of `u : ℝ → ℝ` in `unitP1Submodule N`. -/
def unitP1InterpL2 (N : ℕ) (u : ℝ → ℝ) : unitP1Submodule N :=
  unitP1CoordEquiv N (fun j : Fin N ↦ u (Real.uniformMeshNode 0 1 (N + 1) (j.val + 1)))

/-- Pointwise identification of `unitP1InterpL2 N u` with `Real.globalP1Interp 0 1 (N + 1) u`. -/
theorem coe_unitP1InterpL2_eq_toLp (N : ℕ) (u : ℝ → ℝ) :
    (unitP1InterpL2 N u : UnitIntervalL2) =
      (memLp_unitInterval_of_continuousOn
        (Real.continuous_globalP1Interp 0 1 (N + 1) u).continuousOn).toLp
        (Real.globalP1Interp 0 1 (N + 1) u) := by
  rw [unitP1InterpL2, unitP1CoordEquiv_eq_toLp]; congr 1; ext x
  rw [unitP1Fun, Real.globalP1Interp_def]
  refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun r hr ↦ ⟨⟨r - 1, by rw [Finset.mem_Ioo] at hr; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Ioo.mp hr).1⟩) (fun _ _ ↦ rfl)

/-- **Exact `L^2` `P_1` interpolation error bound in `UnitIntervalL2`** (bridging
`Real.intervalIntegral_sub_globalP1Interp_sq_le`). -/
theorem norm_sub_unitP1InterpL2_sq_le (N : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ‖(memLp_unitInterval_of_continuousOn hu.continuous.continuousOn).toLp u -
        (unitP1InterpL2 N u : UnitIntervalL2)‖ ^ 2 ≤
      (1 / ((N : ℝ) + 1)) ^ 4 * ∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2 := by
  have huLp := memLp_unitInterval_of_continuousOn hu.continuous.continuousOn
  have hiLp := memLp_unitInterval_of_continuousOn
    (Real.continuous_globalP1Interp 0 1 (N + 1) u).continuousOn
  have hsub : huLp.toLp u - (unitP1InterpL2 N u : UnitIntervalL2) =
      (huLp.sub hiLp).toLp (fun x ↦ u x - Real.globalP1Interp 0 1 (N + 1) u x) := by
    rw [coe_unitP1InterpL2_eq_toLp]; exact (MemLp.toLp_sub huLp hiLp).symm
  rw [hsub, norm_sq_toLp_unitInterval, ← unitMeshStep_eq N]
  exact Real.intervalIntegral_sub_globalP1Interp_sq_le zero_lt_one (Nat.succ_pos N) hu hu0 hu1

/-- **`O(h^2)` `L^2`-projection error bound onto `V_N`** for `C^2` functions vanishing at `0` and
`1`. -/
theorem norm_sub_unitP1Proj_le_of_contDiff (N : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    let uL2 := (memLp_unitInterval_of_continuousOn hu.continuous.continuousOn).toLp u
    ‖uL2 - (unitP1Proj N uL2 : UnitIntervalL2)‖ ≤
      (1 / ((N : ℝ) + 1)) ^ 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2) := by
  intro uL2
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  refine (norm_sub_unitP1Proj_le N uL2 (unitP1InterpL2 N u)).trans
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt hint_nn, ← pow_mul]
  exact norm_sub_unitP1InterpL2_sq_le N hu hu0 hu1

private lemma unitP1ExtCoord_interp (N : ℕ) {u : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    {r : ℕ} (hr : r ≤ N + 1) :
    unitP1ExtCoord N (fun j : Fin N ↦ u (Real.uniformMeshNode 0 1 (N + 1) (j.val + 1))) r =
      u (Real.uniformMeshNode 0 1 (N + 1) r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [unitP1ExtCoord_zero, hu0]
  · by_cases hrN : r = N + 1
    · subst hrN; simp [unitP1ExtCoord_succ, hu1]
    · have hrange : 1 ≤ r ∧ r ≤ N := ⟨by omega, by omega⟩
      dsimp only [unitP1ExtCoord]; rw [dite_eq_left_of_eq_true (eq_true hrange)]
      exact congrArg (fun t ↦ u (Real.uniformMeshNode 0 1 (N + 1) t)) (Nat.sub_add_cancel hrange.1)

/-- **Broken `H^1` `P_1` interpolation error bound on `V_N`** (bridging
`Real.sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le`). -/
theorem sum_intervalIntegral_deriv_sub_unitP1Interp_sq_le (N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ∑ m : Fin (N + 1),
        (∫ x in Real.uniformMeshNode 0 1 (N + 1) m.val..Real.uniformMeshNode 0 1 (N +
            1) (m.val + 1),
          (deriv u x - unitP1Slope N
            (fun j : Fin N ↦ u (Real.uniformMeshNode 0 1 (N + 1) (j.val + 1))) m.val) ^ 2) ≤
      (1 / ((N : ℝ) + 1)) ^ 2 * ∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2 := by
  have hbh := Real.sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le
    zero_lt_one (Nat.succ_pos N) hu
  rw [unitMeshStep_eq N] at hbh
  have hsum_eq : (∑ m : Fin (N + 1),
        (∫ x in Real.uniformMeshNode 0 1 (N + 1) m.val..Real.uniformMeshNode 0 1 (N +
            1) (m.val + 1),
          (deriv u x - unitP1Slope N
            (fun j : Fin N ↦ u (Real.uniformMeshNode 0 1 (N + 1) (j.val + 1))) m.val) ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (N + 1),
        (∫ x in Real.uniformMeshNode 0 1 (N + 1) (j - 1)..Real.uniformMeshNode 0 1 (N + 1) j,
          (deriv u x - (u (Real.uniformMeshNode 0 1 (N + 1) j) -
            u (Real.uniformMeshNode 0 1 (N + 1) (j - 1))) / (1 / ((N : ℝ) + 1))) ^ 2) := by
    refine Finset.sum_bij (fun (m : Fin (N + 1)) _ ↦ m.val + 1)
      (fun m _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.le_of_lt_succ m.isLt)⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun r hr ↦ ⟨⟨r - 1, by rw [Finset.mem_Icc] at hr; omega⟩, Finset.mem_univ _,
        Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1⟩) fun m _ ↦ by
        simp only [Nat.add_sub_cancel]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [unitP1Slope, unitP1ExtCoord_interp N hu0 hu1 m.isLt,
          unitP1ExtCoord_interp N hu0 hu1 (Nat.le_of_lt m.isLt)]
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        congr 1; field_simp [hN1]
  rwa [hsum_eq]

/-- **Exact 1D Ritz projection identity**: for `u ∈ C^2(ℝ)` with `u 0 = u 1 = 0`, the nodal
interpolant `I_h u ∈ V_N` satisfies `Λ_N (I_h u) = P_N (-u'')`. -/
theorem unitP1Laplacian_unitP1InterpL2 (N : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    unitP1Laplacian N (unitP1InterpL2 N u) =
      unitP1Proj N ((memLp_unitInterval_of_continuousOn
        (hu.deriv'.continuous_deriv_one.neg).continuousOn).toLp (fun x ↦ -deriv (deriv u) x)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  set c : Fin N → ℝ := fun j ↦ u (Real.uniformMeshNode 0 1 (N + 1) (j.val + 1))
  set d : Fin N → ℝ := (unitP1CoordEquiv N).symm v
  let xNode := Real.uniformMeshNode 0 1 (N + 1)
  have hu_coord : (unitP1CoordEquiv N).symm (unitP1InterpL2 N u) = c :=
    LinearEquiv.symm_apply_apply _ _
  have hv_eq : (v : UnitIntervalL2) = (unitP1CoordEquiv N d : UnitIntervalL2) := by simp [d]
  have hint : IntervalIntegrable (fun x ↦ (-deriv (deriv u) x) * unitP1Fun N d x) volume 0 1 :=
    ((hu.deriv'.continuous_deriv_one.neg).mul (continuous_unitP1Fun N d)).intervalIntegrable 0 1
  rw [inner_unitP1Proj_eq, hv_eq, unitP1CoordEquiv_eq_toLp, inner_toLp_unitInterval,
    inner_unitP1Laplacian, hu_coord, ← sum_intervalIntegral_unitMesh N hint]
  have hcell : ∀ m : Fin (N + 1),
      ∫ x in xNode m.val..xNode (m.val + 1), (-deriv (deriv u) x) * unitP1Fun N d x =
        (unitP1Slope N d m.val * (u (xNode (m.val + 1)) - u (xNode m.val))) -
          (deriv u (xNode (m.val + 1)) * unitP1ExtCoord N d (m.val + 1) -
            deriv u (xNode m.val) * unitP1ExtCoord N d m.val) := fun m ↦ by
    have hlt := Real.uniformMeshNode_strictMono zero_lt_one (Nat.succ_pos N)
        (Nat.lt_succ_self m.val)
    let a : ℝ → ℝ := fun x ↦ unitP1ExtCoord N d m.val + unitP1Slope N d m.val * (x - xNode m.val)
    have hderiv : ∀ x ∈ uIcc (xNode m.val) (xNode (m.val + 1)),
        HasDerivAt (fun t ↦ unitP1Slope N d m.val * u t - deriv u t * a t)
          ((-deriv (deriv u) x) * a x) x := fun x _ ↦ by
      convert ((((hu.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt).const_mul
        (unitP1Slope N d m.val)).sub (((hu.deriv'.differentiable one_ne_zero x).hasDerivAt).mul
          (hasDerivAt_unitP1CellAffine N d m.val x)) using 1; ring
    rw [intervalIntegral.integral_congr fun x hx ↦ by
        rw [unitP1Fun_on_cell N d m.isLt ((uIcc_of_le hlt.le) ▸ hx)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((hu.deriv'.continuous_deriv_one.neg).mul (by fun_prop)).intervalIntegrable _ _),
      show a (xNode m.val) = unitP1ExtCoord N d m.val by simp [a],
      show a (xNode (m.val + 1)) =
          unitP1ExtCoord N d (m.val + 1) from unitP1CellAffine_right N d m.val]
    ring
  rw [Finset.sum_congr rfl fun m _ ↦ hcell m, Finset.sum_sub_distrib]
  have htele : (∑ m : Fin (N + 1), (deriv u (xNode (m.val + 1)) * unitP1ExtCoord N d (m.val + 1) -
        deriv u (xNode m.val) * unitP1ExtCoord N d m.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ deriv u (xNode (m + 1)) * unitP1ExtCoord N d (m + 1) -
        deriv u (xNode m) * unitP1ExtCoord N d m),
      Finset.sum_range_sub (fun m ↦ deriv u (xNode m) * unitP1ExtCoord N d m),
      unitP1ExtCoord_zero, unitP1ExtCoord_succ]; ring
  rw [htele, sub_zero]
  set u0 := unitP1CoordEquiv N c; set v0 := unitP1CoordEquiv N d
  have hpol : dotProduct c (Matrix.poissonP1Stiffness N *ᵥ d) =
      (1 / 2 : ℝ) * (⟪unitP1Laplacian N (u0 + v0), u0 + v0⟫ -
        ⟪unitP1Laplacian N u0, u0⟫ - ⟪unitP1Laplacian N v0, v0⟫) := by
    have hsym : ⟪unitP1Laplacian N u0, v0⟫ = ⟪u0, unitP1Laplacian N v0⟫ :=
      isSymmetric_unitP1Laplacian N u0 v0
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm u0 (unitP1Laplacian N v0), ← hsym, inner_unitP1Laplacian N u0 v0,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; ring
  rw [hpol, inner_unitP1Laplacian_eq_sum_slope_sq, inner_unitP1Laplacian_eq_sum_slope_sq,
    inner_unitP1Laplacian_eq_sum_slope_sq, map_add, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hadd : unitP1Slope N (c + d) m.val = unitP1Slope N c m.val + unitP1Slope N d m.val := by
    simp only [unitP1Slope, unitP1ExtCoord]; split_ifs <;> simp <;> ring
  rw [hadd, unitP1Slope, unitP1ExtCoord_interp N hu0 hu1 m.isLt,
    unitP1ExtCoord_interp N hu0 hu1 (Nat.le_of_lt m.isLt)]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]; ring

/-- **Unconditional `O(h^2)` Ritz `L^2` approximation theorem on all of `L^2((0, 1))`**:
for every `N : ℕ` and every `w ∈ L^2((0, 1))`, the discrete Ritz solution
`r_N = Λ_N⁻¹ (P_N w) ∈ V_N` satisfies `‖r_N - Λ⁻¹ w‖ ≤ (1 / (N + 1))^2 * ‖w‖`. -/
theorem norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le
    (N : ℕ) (w : UnitIntervalL2) :
    ‖(unitP1LaplacianInv N (unitP1Proj N w) : UnitIntervalL2) - dirichletLaplacianInv w‖ ≤
      (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := by
  let S : Set UnitIntervalL2 :=
    {z | ‖(unitP1LaplacianInv N (unitP1Proj N z) : UnitIntervalL2) - dirichletLaplacianInv z‖ ≤
      (1 / ((N : ℝ) + 1)) ^ 2 * ‖z‖}
  have hclosed : IsClosed S := isClosed_le
    (((Submodule.subtypeL (unitP1Submodule N)).comp
      ((unitP1LaplacianInv N).comp (unitP1Proj N))).continuous.sub
      dirichletLaplacianInv.continuous).norm (continuous_const.mul continuous_norm)
  have hdense : Dense (Submodule.span ℝ (range dirichletSineL2) : Set UnitIntervalL2) := by
    have hr : range (dirichletSineBasis : ℕ → UnitIntervalL2) = range dirichletSineL2 := by
      ext x; simp [dirichletSineBasis_apply]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (hr ▸ dirichletSineBasis.dense_span)
  suffices hsub : (Submodule.span ℝ (range dirichletSineL2) : Set UnitIntervalL2) ⊆ S from
    (hclosed.closure_subset_iff.mpr hsub) (hdense.closure_eq ▸ Set.mem_univ w)
  intro z hz; obtain ⟨α, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  let u : ℝ → ℝ := fun x ↦ ∑ k ∈ α.support, (α k / dirichletEigenvalue k) * dirichletSineFun k x
  have hu : ContDiff ℝ 2 u := ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const (by
    rw [show dirichletSineFun k = fun x ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)
      from rfl]; fun_prop)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  have hdu2 : (fun x ↦ -deriv (deriv u) x) =
      fun x ↦ ∑ k ∈ α.support, α k * dirichletSineFun k x := by
    ext x; have hdu_fn : deriv u = fun t ↦ ∑ k ∈ α.support, (α k / dirichletEigenvalue k) *
        (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * t)) :=
      funext fun t ↦ (HasDerivAt.fun_sum fun k _ ↦ (by
        rw [show dirichletSineFun k = fun s ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * s)
          from rfl]
        convert (((hasDerivAt_id' t).const_mul (((k : ℝ) + 1) * Real.pi)).sin).const_mul
          (Real.sqrt 2) using 1; ring : HasDerivAt (dirichletSineFun k) _ t).const_mul _).deriv
    have hd2u : HasDerivAt (deriv u) (∑ k ∈ α.support, -(α k * dirichletSineFun k x)) x := by
      rw [hdu_fn]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
      convert ((((hasDerivAt_id' x).const_mul (((k : ℝ) + 1) * Real.pi)).cos.const_mul
        (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi))).const_mul (α k / dirichletEigenvalue k)) using 1
      have hlam : dirichletEigenvalue k ≠ 0 := (dirichletEigenvalue_pos k).ne'
      rw [dirichletEigenvalue_def] at hlam ⊢; rw [dirichletSineFun_def]; field_simp [hlam]
    rw [hd2u.deriv, Finset.sum_neg_distrib, neg_neg]
  have hz_eq : α.sum (fun k a ↦ a • dirichletSineL2 k) =
      (memLp_unitInterval_of_continuousOn (hu.deriv'.continuous_deriv_one.neg).continuousOn).toLp
        (fun x ↦ -deriv (deriv u) x) := by
    symm; simp_rw [hdu2]
    exact toLp_sum_unitInterval α.support α dirichletSineFun memLp_dirichletSineFun _
  have huL2_eq : dirichletLaplacianInv (α.sum (fun k a ↦ a • dirichletSineL2 k)) =
      (memLp_unitInterval_of_continuousOn hu.continuous.continuousOn).toLp u := by
    rw [Finsupp.sum, map_sum, toLp_sum_unitInterval α.support (fun k ↦ α k / dirichletEigenvalue k)
      dirichletSineFun memLp_dirichletSineFun]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, dirichletLaplacianInv_dirichletSineL2, smul_smul, div_eq_mul_inv]; rfl
  have hritz_eq : unitP1LaplacianInv N (unitP1Proj N (α.sum (fun k a ↦ a • dirichletSineL2 k))) =
      unitP1InterpL2 N u := by
    rw [hz_eq, ← unitP1Laplacian_unitP1InterpL2 N hu hu0 hu1, unitP1LaplacianInv_unitP1Laplacian]
  change ‖(unitP1LaplacianInv N (unitP1Proj N (α.sum (fun k a ↦ a • dirichletSineL2 k))) :
      UnitIntervalL2) - dirichletLaplacianInv (α.sum (fun k a ↦ a • dirichletSineL2 k))‖ ≤
    (1 / ((N : ℝ) + 1)) ^ 2 * ‖α.sum (fun k a ↦ a • dirichletSineL2 k)‖
  rw [hritz_eq, huL2_eq, norm_sub_rev]; have hsq := norm_sub_unitP1InterpL2_sq_le N hu hu0 hu1
  have hnorm_z : ‖α.sum (fun k a ↦ a • dirichletSineL2 k)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2 := by
    rw [hz_eq, norm_sq_toLp_unitInterval]; simp_rw [neg_sq]
  rw [← hnorm_z] at hsq
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [mul_pow, ← pow_mul]; exact hsq
end MeasureTheory
end
