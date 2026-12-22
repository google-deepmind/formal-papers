module

public import PaperLib.Probability.GaussianCorrelation.Royen
public import PaperLib.Probability.GaussianDiscrepancy.Isoperimetry
public import PaperLib.Probability.GaussianTail.TaylorBounds
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetric Gaussian Strips, Subspace Restriction, and Coordinate Scaling

This module develops the convex-geometric Gaussian measure toolkit underlying constructive
discrepancy minimization:

1. **Symmetric Gaussian strips and inscribed balls (`ProbabilityTheory.gaussianSymStripMass`,
   `ProbabilityTheory.gaussianStrip`)**: symmetric strip mass
   $\Phi_{\mathrm{sym}}(r) = \gamma_1([-r, r])$, Gaussian tail bounds
   $\Phi_{\mathrm{sym}}(r) \ge 1 - e^{-r^2/2}$,
   $\Phi_{\mathrm{sym}}(r) \ge \exp(-2 e^{-r^2/2})$ for $r \ge 1$,
   $\Phi_{\mathrm{sym}}(1) \ge e^{-1/2}$, $\Phi_{\mathrm{sym}}(r) < r$ for $r > 0$, Šidák–Khatri
   single-strip and multi-slab polytope lower bounds, and the inscribed ball and Minkowski gauge
   bounds $\overline{B}(0, r) \subseteq K$ and $\mathrm{gauge}_K(z) \le \|z\| / r$ whenever
   $\gamma_E(K) \ge r > 0$.
2. **Prékopa–Leindler slice monotonicity and subspace restriction
   (`ProbabilityTheory.stdGaussian_subspace_slice_symm_and_mono`,
   `ProbabilityTheory.stdGaussian_subspace_preimage_ge`)**: for every linear subspace
   $H \subseteq E$ and measurable origin-symmetric convex set $K \subseteq E$, fiber measures
   $f(u) = \gamma_H(\{w \in H : u + w \in K\})$ ($u \in H^\perp$) are even and radially
   nonincreasing, so $\gamma_H(K \cap H) \ge \gamma_E(K)$.
3. **Directional and multi-coordinate Gaussian scaling
   (`ProbabilityTheory.stdGaussian_dirScale_preimage_ge`,
   `ProbabilityTheory.stdGaussian_coordScale_preimage_ge`,
   `ProbabilityTheory.stdGaussian_diagScale_preimage_ge`)**: scaling $K$ along one or all
   coordinates changes its Gaussian measure by at least $\prod_i \max(1, |\lambda_i|)^{-1}$.

## Main declarations

- `ProbabilityTheory.gaussianSymStripMass`, `ProbabilityTheory.gaussianStrip`: 1D symmetric strip
  mass $\gamma_1([-r, r])$ and symmetric affine strip $\{x \in E : |\langle v, x \rangle| \le
  \lambda\}$.
- `ProbabilityTheory.stdGaussian_real_inter_gaussianStrip_ge`,
  `ProbabilityTheory.stdGaussian_real_polytope_ge`: Šidák–Khatri single-strip and multi-slab
  polytope Gaussian measure lower bounds.
- `ProbabilityTheory.closedBall_subset_of_stdGaussian_real_ge`,
  `ProbabilityTheory.gauge_le_norm_div_of_stdGaussian_real_ge`: inscribed Euclidean ball and
  Minkowski gauge bound for symmetric convex bodies of Gaussian measure $\ge r$.
- `ProbabilityTheory.stdGaussian_subspace_preimage_ge`: subspace restriction monotonicity
  $\gamma_H(K \cap H) \ge \gamma_E(K)$.
- `ProbabilityTheory.stdGaussian_coordScale_preimage_ge`,
  `ProbabilityTheory.stdGaussian_diagScale_preimage_ge`: single- and multi-coordinate Gaussian
  scaling inequalities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Symmetric Gaussian Strip Mass and Affine Strips -/

section Strips

/-- One-dimensional symmetric standard Gaussian strip mass
$\Phi_{\mathrm{sym}}(r) = \gamma_1([-r, r])$. -/
def gaussianSymStripMass (r : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Icc (-r) r)

/-- Definitional unfolding of `gaussianSymStripMass r`. -/
theorem gaussianSymStripMass_def (r : ℝ) :
    gaussianSymStripMass r = (gaussianReal 0 1).real (Icc (-r) r) := by rfl

/-- Nonnegativity of `gaussianSymStripMass r`. -/
theorem gaussianSymStripMass_nonneg (r : ℝ) : 0 ≤ gaussianSymStripMass r :=
  measureReal_nonneg

/-- Upper bound `gaussianSymStripMass r ≤ 1`. -/
theorem gaussianSymStripMass_le_one (r : ℝ) : gaussianSymStripMass r ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq (by simp)

/-- Monotonicity of `gaussianSymStripMass`. -/
theorem gaussianSymStripMass_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    gaussianSymStripMass r₁ ≤ gaussianSymStripMass r₂ :=
  measureReal_mono (Icc_subset_Icc (neg_le_neg h) h)

/-- Reflection invariance of the standard scalar Gaussian measure `gaussianReal 0 1`. -/
theorem map_neg_gaussianReal_zero_one :
    (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  calc charFun ((gaussianReal 0 1).map Neg.neg) t
      = ∫ x : ℝ, Complex.exp (↑t * ↑(-x) * Complex.I) ∂gaussianReal 0 1 := by
          rw [charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop)]
    _ = ∫ x : ℝ, Complex.exp (↑(-t) * ↑x * Complex.I) ∂gaussianReal 0 1 := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; push_cast; ring_nf
    _ = charFun (gaussianReal 0 1) (-t) := by rw [← charFun_apply_real]
    _ = charFun (gaussianReal 0 1) t := by
          rw [charFun_gaussianReal, charFun_gaussianReal]; simp

/-- Tail-probability identity $\gamma_1([-r, r]) = 1 - 2 Q(r)$ for $r \ge 0$. -/
theorem gaussianSymStripMass_eq_one_sub_two_gaussianQ {r : ℝ} (hr : 0 ≤ r) :
    gaussianSymStripMass r = 1 - 2 * gaussianQ r := by
  let μ := gaussianReal 0 1
  have hdisj1 : Disjoint (Iio (-r)) (Icc (-r) r) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le_of_gt hx1 hx2.1
  have hdisj2 : Disjoint (Iio (-r) ∪ Icc (-r) r) (Ioi r) :=
    Set.disjoint_left.mpr fun x hx hxr ↦ by
      rcases hx with hx1 | hx2
      · linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hxr]
      · exact not_lt_of_ge hx2.2 hxr
  have hunion : (Iio (-r) ∪ Icc (-r) r) ∪ Ioi r = (univ : Set ℝ) := by
    ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge x (-r) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x r with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hneg_tail : μ.real (Iio (-r)) = gaussianQ r := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-r) = Ioi r := by
      ext x; simp
    change (gaussianReal 0 1).real (Iio (-r)) = gaussianQ r
    rw [gaussianQ_eq_measureReal_Ioi, ← hpre]
    nth_rw 1 [← map_neg_gaussianReal_zero_one]
    simp [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iio]
  have htot : μ.real ((Iio (-r) ∪ Icc (-r) r) ∪ Ioi r) = 1 := by simp [hunion, μ]
  rw [measureReal_union hdisj2 measurableSet_Ioi,
    measureReal_union hdisj1 measurableSet_Icc, hneg_tail,
    ← gaussianQ_eq_measureReal_Ioi] at htot
  unfold gaussianSymStripMass
  linarith

/-- Integral formula $\gamma_1([-r, r]) = \sqrt{2/\pi} \int_0^r e^{-u^2/2}\,du$ ($r \ge 0$). -/
theorem gaussianSymStripMass_eq_two_mul_intervalIntegral {r : ℝ} (hr : 0 ≤ r) :
    gaussianSymStripMass r =
      2 * (√(2 * π))⁻¹ * ∫ u in (0 : ℝ)..r, Real.exp (-u ^ 2 / 2) := by
  rw [gaussianSymStripMass_eq_one_sub_two_gaussianQ hr, gaussianQ_eq_half_sub_intervalIntegral]
  ring

/-- Sub-Gaussian lower bound $\gamma_1([-r, r]) \ge 1 - e^{-r^2/2}$ for $r \ge 0$. -/
theorem gaussianSymStripMass_ge_one_sub_exp {r : ℝ} (hr : 0 ≤ r) :
    1 - Real.exp (-r ^ 2 / 2) ≤ gaussianSymStripMass r := by
  rw [gaussianSymStripMass_eq_one_sub_two_gaussianQ hr]
  linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two hr]

/-- Exponential lower bound $\gamma_1([-r, r]) \ge \exp(-2 e^{-r^2/2})$ for $r \ge 1$. -/
theorem gaussianSymStripMass_ge_exp_neg_two_exp {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-2 * Real.exp (-r ^ 2 / 2)) ≤ gaussianSymStripMass r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine le_trans ?_ (gaussianSymStripMass_ge_one_sub_exp hr0)
  set u : ℝ := Real.exp (-r ^ 2 / 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 2 / 3 := by
    have hr2 : (1 : ℝ) / 2 ≤ r ^ 2 / 2 := by nlinarith
    have hexp_ge : (3 : ℝ) / 2 ≤ Real.exp (r ^ 2 / 2) :=
      (by linarith : (3 : ℝ) / 2 ≤ r ^ 2 / 2 + 1).trans (Real.add_one_le_exp (r ^ 2 / 2))
    have hmul : Real.exp (r ^ 2 / 2) * u = 1 := by
      dsimp [u]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * u) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hquad : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by linarith
  have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) := by
    calc (1 : ℝ) ≤ 1 + u - 2 * u ^ 3 := by nlinarith
      _ = (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by ring
      _ ≤ (1 - u) * Real.exp (2 * u) :=
          mul_le_mul_of_nonneg_left hquad (by linarith)
  have hmul_inv := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-2 * u)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero,
    mul_one] at hmul_inv

/-- Unit-strip lower bound $\gamma_1([-1, 1]) \ge e^{-1/2}$. -/
theorem gaussianSymStripMass_one_ge_exp_neg_half :
    Real.exp (-1 / 2) ≤ gaussianSymStripMass 1 := by
  rw [gaussianSymStripMass_eq_two_mul_intervalIntegral zero_le_one]
  have hint := Real.gaussianTailTaylorPoly_even_le_integral 1 (x := 1) zero_le_one
  have htaylor : Real.gaussianTailTaylorPoly 2 1 = (5 : ℝ) / 6 := by
    rw [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_succ,
      Real.gaussianTailTaylorPoly_zero]
    norm_num
  rw [htaylor] at hint
  have hpi := Real.inv_sqrt_two_pi_gt
  have hlo : (8 : ℝ) / 13 ≤ 2 * (√(2 * π))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by
    have hint_nn : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by linarith
    nlinarith
  have hexp_hi : Real.exp (-1 / 2) ≤ (8 : ℝ) / 13 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    have hpos_ge : (13 : ℝ) / 8 ≤ Real.exp (1 / 2) := by norm_num at hsum ⊢; linarith
    have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2)]
  exact hexp_hi.trans hlo

/-- Strict linear upper bound $\gamma_1([-r, r]) < r$ for $r > 0$. -/
theorem gaussianSymStripMass_lt_self {r : ℝ} (hr : 0 < r) :
    gaussianSymStripMass r < r := by
  rw [gaussianSymStripMass_eq_two_mul_intervalIntegral hr.le]
  have hint := Real.integral_le_gaussianTailTaylorPoly_odd 0 hr.le
  have ht1 : Real.gaussianTailTaylorPoly 1 r = r := by
    rw [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_zero]
    norm_num
  rw [ht1] at hint
  have hcoef_eq : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
    have h2 : (0 : ℝ) < 2 := by positivity
    rw [Real.sqrt_mul h2.le, mul_inv, Real.sqrt_div h2.le]
    field_simp [(Real.sqrt_pos.mpr h2).ne']
    rw [Real.sq_sqrt h2.le]
  rw [hcoef_eq]
  have hc_lt : √(2 / π) < 1 := Real.sqrt_two_div_pi_lt.trans (by norm_num)
  have hc_pos : 0 < √(2 / π) := by positivity
  calc √(2 / π) * (∫ u in (0 : ℝ)..r, Real.exp (-u ^ 2 / 2))
      ≤ √(2 / π) * r := mul_le_mul_of_nonneg_left hint hc_pos.le
    _ < 1 * r := mul_lt_mul_of_pos_right hc_lt hr
    _ = r := one_mul r

/-- Closed origin-symmetric affine strip $\{x \in E : |\langle v, x \rangle| \le \lambda\}$. -/
def gaussianStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : Set E :=
  {x : E | |⟪v, x⟫| ≤ lam}

/-- Definitional unfolding of `gaussianStrip v lam`. -/
theorem gaussianStrip_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) :
    gaussianStrip v lam = {x : E | |⟪v, x⟫| ≤ lam} := by rfl

/-- Membership characterization of `gaussianStrip v lam`. -/
@[simp]
theorem mem_gaussianStrip_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v x : E} {lam : ℝ} :
    x ∈ gaussianStrip v lam ↔ |⟪v, x⟫| ≤ lam := Iff.rfl

/-- Closedness of the symmetric strip `gaussianStrip v lam`. -/
theorem isClosed_gaussianStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : IsClosed (gaussianStrip v lam) :=
  isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const

/-- Borel measurability of `gaussianStrip v lam`. -/
theorem measurableSet_gaussianStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (v : E) (lam : ℝ) :
    MeasurableSet (gaussianStrip v lam) :=
  (isClosed_gaussianStrip v lam).measurableSet

/-- Convexity of `gaussianStrip v lam`. -/
theorem convex_gaussianStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (lam : ℝ) : Convex ℝ (gaussianStrip v lam) := fun x hx y hy a b ha hb hab ↦ by
  simp only [mem_gaussianStrip_iff, inner_add_right, inner_smul_right] at hx hy ⊢
  calc |a * ⟪v, x⟫ + b * ⟪v, y⟫|
      ≤ |a * ⟪v, x⟫| + |b * ⟪v, y⟫| := abs_add_le _ _
    _ = a * |⟪v, x⟫| + b * |⟪v, y⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * lam + b * lam :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * lam := by ring
    _ = lam := by rw [hab, one_mul]

/-- Origin symmetry of `gaussianStrip v lam`. -/
theorem neg_mem_gaussianStrip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v x : E} {lam : ℝ} (hx : x ∈ gaussianStrip v lam) : -x ∈ gaussianStrip v lam := by
  simpa [mem_gaussianStrip_iff, inner_neg_right] using hx

/-- Standard Gaussian measure of a unit-normal symmetric strip equals `gaussianSymStripMass lam`. -/
theorem stdGaussian_real_gaussianStrip_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (lam : ℝ) :
    (stdGaussian E).real (gaussianStrip u lam) = gaussianSymStripMass lam := by
  have hcont : Continuous (fun x : E ↦ ⟪u, x⟫) := continuous_const.inner continuous_id
  have hpre : gaussianStrip u lam = (fun x : E ↦ ⟪u, x⟫) ⁻¹' Icc (-lam) lam := by
    ext x; simp [mem_gaussianStrip_iff, abs_le]
  rw [hpre, gaussianSymStripMass_def, ← map_inner_stdGaussian_of_norm_eq_one hu]
  simp [measureReal_def, Measure.map_apply hcont.measurable measurableSet_Icc]

/-- **Šidák–Khatri Strip Correlation Inequality**: for any Borel-measurable convex origin-symmetric
set $K \subseteq E$, unit vector $u \in E$, and $\lambda \ge 0$,
$\gamma_E(K \cap \{|\langle u, x \rangle| \le \lambda\}) \ge
\gamma_E(K) \cdot \Phi_{\mathrm{sym}}(\lambda)$. -/
theorem stdGaussian_real_inter_gaussianStrip_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) {u : E} (hu : ‖u‖ = 1) (lam : ℝ) :
    (stdGaussian E).real K * gaussianSymStripMass lam ≤
      (stdGaussian E).real (K ∩ gaussianStrip u lam) := by
  have hroy := stdGaussian_mul_le_inter_of_convex_symmetric hK_conv hK_sym
    (convex_gaussianStrip u lam) (fun _ hx ↦ neg_mem_gaussianStrip hx)
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hroy
  rwa [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    stdGaussian_real_gaussianStrip_of_norm_eq_one hu lam] at hreal

/-- Finite-family Royen Gaussian correlation inequality specialized directly to `stdGaussian E`. -/
theorem stdGaussian_finset_prod_le_iInter_of_convex_symmetric {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (I : Finset ι) {K : ι → Set E}
    (hK_conv : ∀ i ∈ I, Convex ℝ (K i)) (hK_sym : ∀ i ∈ I, ∀ x ∈ K i, -x ∈ K i) :
    ∏ i ∈ I, stdGaussian E (K i) ≤ stdGaussian E (⋂ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    exact (mul_le_mul_right (ih (fun i hi ↦ hK_conv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hK_sym i (Finset.mem_insert_of_mem hi))) _).trans
      (stdGaussian_mul_le_inter_of_convex_symmetric
        (hK_conv a (Finset.mem_insert_self a s)) (hK_sym a (Finset.mem_insert_self a s))
        (convex_iInter fun i ↦ convex_iInter fun hi ↦ hK_conv i (Finset.mem_insert_of_mem hi))
        (fun x hx ↦ by
          simp only [mem_iInter] at hx ⊢
          exact fun i hi ↦ hK_sym i (Finset.mem_insert_of_mem hi) x (hx i hi)))

/-- **Šidák–Khatri Multi-Slab Polytope Lower Bound**: for any finite family of vectors
$a_i \in E$ with $\|a_i\| \le 1$ and thresholds $\lambda_i \ge 1$ ($i \in I$),
$\gamma_E(\bigcap_{i \in I} \{|\langle a_i, x \rangle| \le \lambda_i\}) \ge
\exp(-2 \sum_{i \in I} e^{-\lambda_i^2 / 2})$. -/
theorem stdGaussian_real_polytope_ge {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (I : Finset ι) (a : ι → E) (lam : ι → ℝ)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ 1) (hlam : ∀ i ∈ I, 1 ≤ lam i) :
    Real.exp (-2 * ∑ i ∈ I, Real.exp (-(lam i) ^ 2 / 2)) ≤
      (stdGaussian E).real (⋂ i ∈ I, gaussianStrip (a i) (lam i)) := by
  let μ := stdGaussian E
  have hroy := stdGaussian_finset_prod_le_iInter_of_convex_symmetric I
    (K := fun i ↦ gaussianStrip (a i) (lam i))
    (fun i _ ↦ convex_gaussianStrip (a i) (lam i))
    (fun i _ _ hx ↦ neg_mem_gaussianStrip hx)
  have hreal := ENNReal.toReal_mono (measure_ne_top μ _) hroy
  rw [ENNReal.toReal_prod, ← measureReal_def] at hreal
  have hterm : ∀ i ∈ I,
      Real.exp (-2 * Real.exp (-(lam i) ^ 2 / 2)) ≤ μ.real (gaussianStrip (a i) (lam i)) := by
    intro i hi
    rcases eq_or_ne (a i) 0 with h0 | hne
    · have huniv : gaussianStrip (a i) (lam i) = univ := by
        ext x; simp [h0, (zero_le_one.trans (hlam i hi))]
      rw [huniv]
      have hexp_le1 : Real.exp (-2 * Real.exp (-(lam i) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-(lam i) ^ 2 / 2)])
      simpa [μ] using hexp_le1
    · have hn_pos : 0 < ‖a i‖ := norm_pos_iff.mpr hne
      set u : E := ‖a i‖⁻¹ • a i
      have hu : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn_pos,
          inv_mul_cancel₀ hn_pos.ne']
      set t : ℝ := lam i / ‖a i‖
      have ht_ge : lam i ≤ t := by
        dsimp [t]
        calc lam i = lam i / 1 := (div_one _).symm
          _ ≤ lam i / ‖a i‖ :=
            div_le_div_of_nonneg_left (zero_le_one.trans (hlam i hi)) hn_pos (ha i hi)
      have hstrip_eq : gaussianStrip (a i) (lam i) = gaussianStrip u t := by
        ext x
        simp only [mem_gaussianStrip_iff, u, t, inner_smul_left, RCLike.conj_to_real, abs_mul,
          abs_inv, abs_of_pos hn_pos]
        rw [div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
      rw [hstrip_eq, stdGaussian_real_gaussianStrip_of_norm_eq_one hu t]
      exact (gaussianSymStripMass_ge_exp_neg_two_exp (hlam i hi)).trans
        (gaussianSymStripMass_mono ht_ge)
  calc Real.exp (-2 * ∑ i ∈ I, Real.exp (-(lam i) ^ 2 / 2))
      = Real.exp (∑ i ∈ I, (-2 * Real.exp (-(lam i) ^ 2 / 2))) := by rw [Finset.mul_sum]
    _ = ∏ i ∈ I, Real.exp (-2 * Real.exp (-(lam i) ^ 2 / 2)) := Real.exp_sum I _
    _ ≤ ∏ i ∈ I, μ.real (gaussianStrip (a i) (lam i)) :=
        by gcongr with i hi; exact hterm i hi
    _ = ∏ i ∈ I, (μ (gaussianStrip (a i) (lam i))).toReal := rfl
    _ ≤ μ.real (⋂ i ∈ I, gaussianStrip (a i) (lam i)) := hreal

/-- **Inscribed Euclidean Ball in a Symmetric Convex Body**: every closed convex origin-symmetric
body $K \subseteq E$ with $\gamma_E(K) \ge r > 0$ contains the closed Euclidean ball
$\overline{B}(0, r)$. -/
theorem closedBall_subset_of_stdGaussian_real_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (stdGaussian E).real K) :
    Metric.closedBall (0 : E) r ⊆ K := by
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hr
    linarith
  have h0_mem : (0 : E) ∈ K := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    simpa using hK_conv hx₀ (hK_sym x₀ hx₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  by_contra hzK
  obtain ⟨f, c, hfK, hcfz⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hzK
  have hc_pos : 0 < c := by simpa using hfK 0 h0_mem
  set v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_apply : ∀ w : E, f w = ⟪v, w⟫ := fun w ↦ by simp [v]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv_apply, hv0, inner_zero_left] at hcfz
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_pos,
      inv_mul_cancel₀ hv_pos.ne']
  set lam : ℝ := c / ‖v‖
  have hlam_pos : 0 < lam := div_pos hc_pos hv_pos
  have hlam_lt_r : lam < r := by
    rw [div_lt_iff₀ hv_pos, mul_comm]
    calc c < f z := hcfz
      _ = ⟪v, z⟫ := hv_apply z
      _ ≤ ‖v‖ * ‖z‖ := real_inner_le_norm v z
      _ ≤ ‖v‖ * r := mul_le_mul_of_nonneg_left hz hv_pos.le
  have hsub : K ⊆ gaussianStrip u lam := fun x hx ↦ by
    rw [mem_gaussianStrip_iff]
    have hpos_x : ⟪v, x⟫ < c := by simpa [hv_apply] using hfK x hx
    have hneg_x : -⟪v, x⟫ < c := by
      have hm := hfK (-x) (hK_sym x hx)
      rw [hv_apply, inner_neg_right] at hm; exact hm
    have habs : |⟪v, x⟫| ≤ c := abs_le.mpr ⟨by linarith, hpos_x.le⟩
    dsimp [u, lam]
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_inv, abs_of_pos hv_pos,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hv_pos.le)
  have hmeas_le : (stdGaussian E).real K ≤ gaussianSymStripMass lam := by
    calc (stdGaussian E).real K
        ≤ (stdGaussian E).real (gaussianStrip u lam) := measureReal_mono hsub
      _ = gaussianSymStripMass lam := stdGaussian_real_gaussianStrip_of_norm_eq_one hu lam
  linarith [gaussianSymStripMass_lt_self hlam_pos]

/-- **Minkowski Gauge Bound via Gaussian Measure**: if $K \subseteq E$ is closed, convex, and
origin-symmetric with $\gamma_E(K) \ge r > 0$, then $\mathrm{gauge}_K(z) \le \|z\| / r$ for all
$z \in E$. -/
theorem gauge_le_norm_div_of_stdGaussian_real_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (stdGaussian E).real K) (z : E) :
    gauge K z ≤ ‖z‖ / r := by
  have hball := closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym hr0 hr
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, zero_div, gauge_zero]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine gauge_le_of_mem (div_nonneg hzn.le hr0.le) ?_
    refine ⟨(r / ‖z‖) • z, hball ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr0 hzn), div_mul_cancel₀ r hzn.ne']
    · dsimp only
      rw [smul_smul, div_mul_div_cancel₀ hr0.ne', div_self hzn.ne', one_smul]

end Strips

/-! ### Section 2: Subspace Monotonicity and Directional / Coordinate Scaling -/

section Scaling

/-- Negation invariance of the standard Gaussian measure `stdGaussian E`. -/
instance instIsNegInvariantStdGaussian (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : (stdGaussian E).IsNegInvariant where
  neg_eq_self := map_linearIsometryEquiv_stdGaussian (LinearIsometryEquiv.neg ℝ (E := E))

/-- Orthogonal-complement product decomposition of `stdGaussian E` along a subspace $H$. -/
theorem map_orthogonalProd_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (H : Submodule ℝ E) :
    ((stdGaussian Hᗮ).prod (stdGaussian H)).map
      (fun p : Hᗮ × H ↦ (p.1 : E) + (p.2 : E)) = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext t
  have hcont : Continuous (fun p : Hᗮ × H ↦ (p.1 : E) + (p.2 : E)) :=
    (continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)
  let t1 : Hᗮ := Hᗮ.orthogonalProjectionOnto t
  let t2 : H := H.orthogonalProjectionOnto t
  have hinner : ∀ p : Hᗮ × H, ⟪(p.1 : E) + (p.2 : E), t⟫ = ⟪p.1, t1⟫ + ⟪p.2, t2⟫ := fun p ↦ by
    have ht_eq : t = (t1 : E) + (t2 : E) := by
      have h := (H.starProjection_add_starProjection_orthogonal t).symm
      dsimp [t1, t2]; rw [add_comm]; exact h
    have h12 : ⟪(p.1 : E), (t2 : E)⟫ = 0 :=
      (Submodule.mem_orthogonal' H p.1.val).mp p.1.property t2.val t2.property
    have h21 : ⟪(p.2 : E), (t1 : E)⟫ = 0 :=
      inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal' H t1.val).mp t1.property p.2.val p.2.property)
    calc ⟪(p.1 : E) + (p.2 : E), t⟫
        = ⟪(p.1 : E) + (p.2 : E), (t1 : E) + (t2 : E)⟫ := by rw [← ht_eq]
      _ = ⟪(p.1 : E), (t1 : E)⟫ + ⟪(p.1 : E), (t2 : E)⟫ +
            (⟪(p.2 : E), (t1 : E)⟫ + ⟪(p.2 : E), (t2 : E)⟫) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = ⟪p.1, t1⟫ + ⟪p.2, t2⟫ := by rw [h12, h21]; simp
  have hnorm : ‖t‖ ^ 2 = ‖t1‖ ^ 2 + ‖t2‖ ^ 2 := by
    have hn := Submodule.norm_sq_eq_add_norm_sq_starProjection t H
    dsimp [t1, t2]; linarith
  calc charFun (((stdGaussian Hᗮ).prod (stdGaussian H)).map
        (fun p : Hᗮ × H ↦ (p.1 : E) + (p.2 : E))) t
      = ∫ p : Hᗮ × H, Complex.exp (↑⟪(p.1 : E) + (p.2 : E), t⟫ * Complex.I)
          ∂((stdGaussian Hᗮ).prod (stdGaussian H)) := by
          rw [charFun_apply, integral_map hcont.aemeasurable (by fun_prop)]
    _ = ∫ p : Hᗮ × H, Complex.exp (↑⟪p.1, t1⟫ * Complex.I) *
          Complex.exp (↑⟪p.2, t2⟫ * Complex.I)
          ∂((stdGaussian Hᗮ).prod (stdGaussian H)) := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = (∫ y : Hᗮ, Complex.exp (↑⟪y, t1⟫ * Complex.I) ∂stdGaussian Hᗮ) *
          (∫ x : H, Complex.exp (↑⟪x, t2⟫ * Complex.I) ∂stdGaussian H) :=
          integral_prod_mul (fun y : Hᗮ ↦ Complex.exp (↑⟪y, t1⟫ * Complex.I))
            (fun x : H ↦ Complex.exp (↑⟪x, t2⟫ * Complex.I))
    _ = charFun (stdGaussian Hᗮ) t1 * charFun (stdGaussian H) t2 := by
          rw [← charFun_apply, ← charFun_apply]
    _ = charFun (stdGaussian E) t := by
          rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
          congr 1
          have hnormC : (‖t‖ : ℂ) ^ 2 = (‖t1‖ : ℂ) ^ 2 + (‖t2‖ : ℂ) ^ 2 := by
            exact_mod_cast hnorm
          rw [hnormC]; ring

/-- **Prékopa–Leindler Orthogonal-Complement Slice Symmetry and Radial Monotonicity**:
for every linear subspace $H \subseteq E$ and every Borel-measurable convex origin-symmetric set
$K \subseteq E$, the fiber Gaussian measure
$f(u) = \gamma_H(\{w \in H : u + w \in K\})$ ($u \in H^\perp$) satisfies $f(-u) = f(u)$ and
$f(u) \le f(\lambda u)$ for all $u \in H^\perp$ and $\lambda \in [0, 1]$. -/
theorem stdGaussian_subspace_slice_symm_and_mono {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : Submodule ℝ E) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (u : Hᗮ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (stdGaussian H).real {w : H | (-(u : E)) + (w : E) ∈ K} =
        (stdGaussian H).real {w : H | (u : E) + (w : E) ∈ K} ∧
      (stdGaussian H).real {w : H | (u : E) + (w : E) ∈ K} ≤
        (stdGaussian H).real {w : H | (lam • (u : E)) + (w : E) ∈ K} := by
  let φL : Hᗮ × H →ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.1 : E) + (p.2 : E)
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      map_smul' := fun c p ↦ by simp [smul_add] }
  have hcont : Continuous φL :=
    (continuous_subtypeVal.comp continuous_fst).add (continuous_subtypeVal.comp continuous_snd)
  let s : Set (Hᗮ × H) := φL ⁻¹' K
  have hs_meas : MeasurableSet s := hK_meas.preimage hcont.measurable
  have hs_conv : Convex ℝ s := hK_conv.linear_preimage φL
  have hs_sym : ∀ p ∈ s, -p ∈ s := fun p hp ↦ by
    change φL (-p) ∈ K; rw [map_neg]; exact hK_sym _ hp
  refine ⟨?_, ?_⟩
  · let Su : Set H := {w : H | (u : E) + (w : E) ∈ K}
    have hSu_meas : MeasurableSet Su :=
      hK_meas.preimage (continuous_const.add continuous_subtypeVal).measurable
    have hneg_pre : {w : H | (-(u : E)) + (w : E) ∈ K} = (Neg.neg : H → H) ⁻¹' Su := by
      ext w
      change -(u : E) + (w : E) ∈ K ↔ (u : E) + ((-w : H) : E) ∈ K
      rw [Submodule.coe_neg]
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have h := hK_sym _ hw; rwa [neg_add_rev, neg_neg, add_comm] at h
      · have h := hK_sym _ hw; rwa [neg_add_rev, neg_neg, add_comm] at h
    have hmap : (stdGaussian H).map (Neg.neg : H → H) = stdGaussian H :=
      map_linearIsometryEquiv_stdGaussian (LinearIsometryEquiv.neg ℝ (E := H))
    rw [hneg_pre, measureReal_def, ← Measure.map_apply continuous_neg.measurable hSu_meas, hmap,
      ← measureReal_def]
  · have hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → (stdGaussian H).HasPrekopaLeindler θ :=
      fun _ h0 h1 ↦ hasPrekopaLeindler_stdGaussian H h0 h1
    let F : Hᗮ → ℝ≥0∞ := fun v ↦ (stdGaussian H) (Prod.mk v ⁻¹' s)
    have hF_lc : TauCeti.LogConcave F := hs_conv.logConcave_measure_preimage_prodMk hPL hs_meas
    have hF_zero : F u ≤ F 0 :=
      hs_conv.measure_preimage_prodMk_le_measure_preimage_prodMk_zero hPL hs_meas hs_sym u
    have hseg := hF_lc.ge_on_segment' (x := (0 : Hᗮ)) (y := u) (a := 1 - lam) (b := lam)
      (by linarith) hlam0 (by ring)
    have hle_enn : F u ≤ F (lam • u) := by simpa [min_eq_right hF_zero] using hseg
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn

/-- **Gaussian Subspace Restriction Monotonicity**: for every linear subspace $H \subseteq E$ and
every Borel-measurable convex origin-symmetric set $K \subseteq E$,
$\gamma_H(K \cap H) \ge \gamma_E(K)$. -/
theorem stdGaussian_subspace_preimage_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : Submodule ℝ E) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) :
    (stdGaussian E).real K ≤ (stdGaussian H).real ((Subtype.val : H → E) ⁻¹' K) := by
  let φL : Hᗮ × H →ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.1 : E) + (p.2 : E)
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      map_smul' := fun c p ↦ by simp [smul_add] }
  have hcont : Continuous φL :=
    (continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)
  let s : Set (Hᗮ × H) := φL ⁻¹' K
  have hs_meas : MeasurableSet s := hK_meas.preimage hcont.measurable
  have hs_conv : Convex ℝ s := hK_conv.linear_preimage φL
  have hs_sym : ∀ p ∈ s, -p ∈ s := fun p hp ↦ by
    change φL (-p) ∈ K
    rw [map_neg]
    exact hK_sym _ hp
  have hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → (stdGaussian H).HasPrekopaLeindler θ :=
    fun _ h0 h1 ↦ hasPrekopaLeindler_stdGaussian H h0 h1
  have hslice : ∀ y : Hᗮ,
      (stdGaussian H) (Prod.mk y ⁻¹' s) ≤ (stdGaussian H) (Prod.mk 0 ⁻¹' s) :=
    fun y ↦ hs_conv.measure_preimage_prodMk_le_measure_preimage_prodMk_zero hPL hs_meas hs_sym y
  have h0_eq : Prod.mk (0 : Hᗮ) ⁻¹' s = (Subtype.val : H → E) ⁻¹' K := by
    ext x; simp [s, φL]
  have hle_enn : (stdGaussian E) K ≤ (stdGaussian H) ((Subtype.val : H → E) ⁻¹' K) := by
    have hm_raw : Measurable (fun p : Hᗮ × H ↦ (p.1 : E) + (p.2 : E)) := hcont.measurable
    rw [← map_orthogonalProd_stdGaussian H, Measure.map_apply hm_raw hK_meas]
    exact (Measure.prod_apply hs_meas).trans_le (by
      calc ∫⁻ y : Hᗮ, (stdGaussian H) (Prod.mk y ⁻¹' s) ∂stdGaussian Hᗮ
          ≤ ∫⁻ _y : Hᗮ, (stdGaussian H) (Prod.mk 0 ⁻¹' s) ∂stdGaussian Hᗮ :=
            lintegral_mono hslice
        _ = (stdGaussian H) ((Subtype.val : H → E) ⁻¹' K) := by simp [h0_eq])
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn

/-- Directional scaling continuous linear map $x \mapsto x + (\lambda - 1)\langle u, x\rangle u$. -/
def dirScale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (lam : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    (lam - 1) • ((innerSL ℝ u).smulRight u)

/-- Evaluation formula for `dirScale u lam x`. -/
@[simp]
theorem dirScale_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (lam : ℝ) (x : E) :
    dirScale u lam x = x + (lam - 1) • ⟪u, x⟫ • u := by
  simp [dirScale, smul_smul]

/-- Product-measure decomposition of `stdGaussian E` along a unit vector $u$ and $(ℝ ∙ u)^\perp$. -/
theorem map_unitLine_prod_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)).map
      (fun q : ℝ × (ℝ ∙ u)ᗮ ↦ q.1 • u + (q.2 : E)) = stdGaussian E := by
  let L := ℝ ∙ u
  apply Measure.ext_of_charFun
  funext t
  have hcont : Continuous (fun q : ℝ × Lᗮ ↦ q.1 • u + (q.2 : E)) :=
    (continuous_fst.smul continuous_const).add (continuous_subtypeVal.comp continuous_snd)
  let tperp : Lᗮ := Lᗮ.orthogonalProjectionOnto t
  let tL : L := L.orthogonalProjectionOnto t
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp tL.property
  have ht_eq : t = s • u + (tperp : E) := by
    have h : t = (tL : E) + (tperp : E) := (L.starProjection_add_starProjection_orthogonal t).symm
    rwa [← hs] at h
  have hu_perp : ⟪u, (tperp : E)⟫ = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal' L tperp.val).mp tperp.property u
          (Submodule.mem_span_singleton_self u))
  have hinner : ∀ q : ℝ × Lᗮ, ⟪q.1 • u + (q.2 : E), t⟫ = q.1 * s + ⟪q.2, tperp⟫ := fun q ↦ by
    have hq_u : ⟪(q.2 : E), u⟫ = 0 :=
      (Submodule.mem_orthogonal' L q.2.val).mp q.2.property u (Submodule.mem_span_singleton_self u)
    calc ⟪q.1 • u + (q.2 : E), t⟫
        = ⟪q.1 • u + (q.2 : E), s • u + (tperp : E)⟫ := by rw [← ht_eq]
      _ = ⟪q.1 • u, s • u⟫ + ⟪q.1 • u, (tperp : E)⟫ +
            (⟪(q.2 : E), s • u⟫ + ⟪(q.2 : E), (tperp : E)⟫) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = q.1 * s + ⟪q.2, tperp⟫ := by
          rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hu, hu_perp, hq_u]
          simp
  have hnorm : ‖t‖ ^ 2 = s ^ 2 + ‖tperp‖ ^ 2 := by
    have hn := Submodule.norm_sq_eq_add_norm_sq_starProjection t L
    have htL_sq : ‖(L.starProjection t : E)‖ ^ 2 = s ^ 2 := by
      change ‖(tL : E)‖ ^ 2 = s ^ 2
      rw [← hs, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [tperp]
    linarith
  calc charFun (((gaussianReal 0 1).prod (stdGaussian Lᗮ)).map
        (fun q : ℝ × Lᗮ ↦ q.1 • u + (q.2 : E))) t
      = ∫ q : ℝ × Lᗮ, Complex.exp (↑⟪q.1 • u + (q.2 : E), t⟫ * Complex.I)
          ∂((gaussianReal 0 1).prod (stdGaussian Lᗮ)) := by
          rw [charFun_apply, integral_map hcont.aemeasurable (by fun_prop)]
    _ = ∫ q : ℝ × Lᗮ, Complex.exp (↑(q.1 * s) * Complex.I) *
          Complex.exp (↑⟪q.2, tperp⟫ * Complex.I)
          ∂((gaussianReal 0 1).prod (stdGaussian Lᗮ)) := by
          refine integral_congr_ae (.of_forall fun q ↦ ?_)
          dsimp only
          rw [hinner q, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = (∫ r : ℝ, Complex.exp (↑(r * s) * Complex.I) ∂gaussianReal 0 1) *
          (∫ y : Lᗮ, Complex.exp (↑⟪y, tperp⟫ * Complex.I) ∂stdGaussian Lᗮ) :=
          integral_prod_mul (fun r : ℝ ↦ Complex.exp (↑(r * s) * Complex.I))
            (fun y : Lᗮ ↦ Complex.exp (↑⟪y, tperp⟫ * Complex.I))
    _ = charFun (gaussianReal 0 1) s * charFun (stdGaussian Lᗮ) tperp := by
          have hr_eq : (∫ r : ℝ, Complex.exp (↑(r * s) * Complex.I) ∂gaussianReal 0 1) =
              charFun (gaussianReal 0 1) s := by
            rw [charFun_apply_real]
            refine integral_congr_ae (.of_forall fun r ↦ ?_)
            dsimp only; push_cast; ring_nf
          rw [hr_eq, ← charFun_apply]
    _ = charFun (stdGaussian E) t := by
          rw [charFun_gaussianReal, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
          simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
          congr 1
          have hnormC : (‖t‖ : ℂ) ^ 2 = (s : ℂ) ^ 2 + (‖tperp‖ : ℂ) ^ 2 := by
            exact_mod_cast hnorm
          rw [hnormC]; ring

/-- **Directional Gaussian Scaling Inequality**: for every unit vector $u \in E$, Borel-measurable
convex origin-symmetric set $K \subseteq E$, and $\lambda \in \mathbb{R}$,
$\gamma_E(\mathrm{dirScale}\,u\,\lambda^{-1}(K)) \ge \max(1, |\lambda|)^{-1} \gamma_E(K)$. -/
theorem stdGaussian_dirScale_preimage_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (lam : ℝ) :
    (max 1 |lam|)⁻¹ * (stdGaussian E).real K ≤
      (stdGaussian E).real (dirScale u lam ⁻¹' K) := by
  suffices hnn : ∀ {c : ℝ}, 0 ≤ c →
      (max 1 c)⁻¹ * (stdGaussian E).real K ≤
        (stdGaussian E).real (dirScale u c ⁻¹' K) by
    rcases le_or_gt 0 lam with h0 | hneg
    · rw [abs_of_nonneg h0]; exact hnn h0
    · have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have href_inv : ∀ x : E, dirScale u (-1) (dirScale u (-1) x) = x := fun x ↦ by
        rw [dirScale_apply, dirScale_apply, inner_add_right, inner_smul_right,
          inner_smul_right, huu]
        module
      have href_norm : ∀ x : E, ‖dirScale u (-1) x‖ = ‖x‖ := fun x ↦ by
        have hsq : ‖dirScale u (-1) x‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [dirScale_apply, ← real_inner_self_eq_norm_sq, inner_add_left,
            inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [huu, real_inner_comm x u]; ring
        nlinarith [norm_nonneg (dirScale u (-1) x), norm_nonneg x]
      let href : E ≃ₗᵢ[ℝ] E :=
        LinearIsometryEquiv.ofBounds
          { toFun := dirScale u (-1)
            map_add' := map_add _
            map_smul' := map_smul _
            invFun := dirScale u (-1)
            left_inv := href_inv
            right_inv := href_inv }
          (fun x ↦ (href_norm x).le)
          (fun x ↦ (href_norm x).le)
      have hcomp_eq : dirScale u lam = (dirScale u |lam|).comp href.toContinuousLinearMap := by
        ext x
        change dirScale u lam x = dirScale u |lam| (dirScale u (-1) x)
        rw [abs_of_neg hneg, dirScale_apply, dirScale_apply, dirScale_apply,
          inner_add_right, inner_smul_right, inner_smul_right, huu]
        module
      have hmap_ref := map_linearIsometryEquiv_stdGaussian href
      have hmeas_eq : (stdGaussian E).real (dirScale u lam ⁻¹' K) =
          (stdGaussian E).real (dirScale u |lam| ⁻¹' K) := by
        rw [hcomp_eq]
        change (stdGaussian E).real (href ⁻¹' (dirScale u |lam| ⁻¹' K)) = _
        nth_rw 2 [← hmap_ref]
        simp [measureReal_def, Measure.map_apply href.continuous.measurable
          (hK_meas.preimage (dirScale u |lam|).continuous.measurable)]
      rw [hmeas_eq]
      exact hnn (abs_nonneg lam)
  intro c hc
  let L := ℝ ∙ u
  let ψL : ℝ × Lᗮ →ₗ[ℝ] E :=
    { toFun := fun q ↦ q.1 • u + (q.2 : E)
      map_add' := fun p q ↦ by simp [add_smul, add_add_add_comm]
      map_smul' := fun a q ↦ by simp [mul_smul, smul_add] }
  have hψ_cont : Continuous ψL :=
    (continuous_fst.smul continuous_const).add (continuous_subtypeVal.comp continuous_snd)
  let s : Set (ℝ × Lᗮ) := ψL ⁻¹' K
  have hs_meas : MeasurableSet s := hK_meas.preimage hψ_cont.measurable
  have hs_conv : Convex ℝ s := hK_conv.linear_preimage ψL
  have hs_sym : ∀ q ∈ s, -q ∈ s := fun q hq ↦ by
    change ψL (-q) ∈ K; rw [map_neg]; exact hK_sym _ hq
  let f : ℝ → ℝ≥0∞ := fun t ↦ (stdGaussian Lᗮ) (Prod.mk t ⁻¹' s)
  have hf_meas : Measurable f := measurable_measure_prodMk_left hs_meas
  have hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → (stdGaussian Lᗮ).HasPrekopaLeindler θ :=
    fun _ h0 h1 ↦ hasPrekopaLeindler_stdGaussian Lᗮ h0 h1
  have hf_lc : TauCeti.LogConcave f := hs_conv.logConcave_measure_preimage_prodMk hPL hs_meas
  have hf_zero : ∀ t : ℝ, f t ≤ f 0 := fun t ↦
    hs_conv.measure_preimage_prodMk_le_measure_preimage_prodMk_zero hPL hs_meas hs_sym t
  have hdir_ψ : ∀ q : ℝ × Lᗮ, dirScale u c (ψL q) = ψL (c * q.1, q.2) := fun q ↦ by
    have huy : ⟪u, (q.2 : E)⟫ = 0 :=
      (Submodule.mem_orthogonal' L q.2.val).mp q.2.property u (Submodule.mem_span_singleton_self u)
        |> inner_eq_zero_symm.mp
    simp [ψL, dirScale_apply, inner_add_right, inner_smul_right, hu, huy]
    module
  have hm_raw : Measurable (fun q : ℝ × Lᗮ ↦ q.1 • u + (q.2 : E)) := hψ_cont.measurable
  have hK_eq : (stdGaussian E) K = ∫⁻ t : ℝ, f t ∂gaussianReal 0 1 := by
    rw [← map_unitLine_prod_stdGaussian hu, Measure.map_apply hm_raw hK_meas]
    exact Measure.prod_apply hs_meas
  have hKc_eq : (stdGaussian E) (dirScale u c ⁻¹' K) =
      ∫⁻ t : ℝ, (f ∘ (c * ·)) t ∂gaussianReal 0 1 := by
    have hpre_eq : (fun q : ℝ × Lᗮ ↦ q.1 • u + (q.2 : E)) ⁻¹' (dirScale u c ⁻¹' K) =
        (fun q : ℝ × Lᗮ ↦ (c * q.1, q.2)) ⁻¹' s := by
      ext q
      exact Iff.of_eq (congrArg (· ∈ K) (hdir_ψ q))
    have hm_scale : Measurable (fun q : ℝ × Lᗮ ↦ (c * q.1, q.2)) :=
      ((continuous_const.mul continuous_fst).prodMk continuous_snd).measurable
    rw [← map_unitLine_prod_stdGaussian hu,
      Measure.map_apply hm_raw (hK_meas.preimage (dirScale u c).continuous.measurable),
      hpre_eq, Measure.prod_apply (hs_meas.preimage hm_scale)]
    refine lintegral_congr fun t ↦ ?_
    rfl
  rcases le_or_gt c 1 with hc1 | hc_gt1
  · rw [max_eq_left hc1, inv_one, one_mul]
    have hpt_le : ∀ t : ℝ, f t ≤ f (c * t) := fun t ↦ by
      have hseg := hf_lc.ge_on_segment' (x := (0 : ℝ)) (y := t) (a := 1 - c) (b := c)
        (by linarith) hc (by ring)
      simpa [min_eq_right (hf_zero t)] using hseg
    have hle_enn : (stdGaussian E) K ≤ (stdGaussian E) (dirScale u c ⁻¹' K) := by
      rw [hK_eq, hKc_eq]; exact lintegral_mono fun t ↦ hpt_le t
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
  · rw [max_eq_right hc_gt1.le]
    have hc_pos : 0 < c := zero_le_one.trans_lt hc_gt1
    have hpdf_le : ∀ t : ℝ, gaussianPDF 0 1 (c * t) ≤ gaussianPDF 0 1 t := fun t ↦ by
      simp only [gaussianPDF, gaussianPDFReal]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsq : t ^ 2 ≤ (c * t) ^ 2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg t) (by nlinarith)
      linarith
    have hle_enn : ENNReal.ofReal c⁻¹ * (stdGaussian E) K ≤
        (stdGaussian E) (dirScale u c ⁻¹' K) := by
      rw [hK_eq, hKc_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf_meas,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
          (hf_meas.comp (measurable_const_mul c))]
      have hhaar := Measure.map_addHaar_smul (volume : Measure ℝ) (r := c) hc_pos.ne'
      simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc_pos)] at hhaar
      calc ENNReal.ofReal c⁻¹ * ∫⁻ s_1 : ℝ, (gaussianPDF 0 1 * f) s_1 ∂volume
          = ∫⁻ s_1 : ℝ, (gaussianPDF 0 1 * f) s_1 ∂(volume.map (c • ·)) := by
            rw [hhaar, lintegral_smul_measure, smul_eq_mul]
        _ = ∫⁻ t : ℝ, gaussianPDF 0 1 (c * t) * f (c * t) ∂volume := by
            rw [lintegral_map ((measurable_gaussianPDF 0 1).mul hf_meas)
              (measurable_const_smul c)]
            rfl
        _ ≤ ∫⁻ t : ℝ, gaussianPDF 0 1 t * f (c * t) ∂volume :=
            lintegral_mono fun t ↦ by gcongr; exact hpdf_le t
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le)] at hreal

/-- Single-coordinate scaling continuous linear map on `EuclideanSpace ℝ (Fin n)`. -/
def coordScale {n : ℕ} (i : Fin n) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  dirScale (EuclideanSpace.single i 1) lam

/-- Coordinatewise evaluation of `coordScale i lam x`. -/
@[simp]
theorem coordScale_apply {n : ℕ} (i : Fin n) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (coordScale i lam x).ofLp j = if j = i then lam * x.ofLp i else x.ofLp j := by
  simp only [coordScale, dirScale_apply, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs with hji
  · subst hji; ring
  · ring

/-- **Single-Coordinate Gaussian Scaling Inequality**: for every Borel-measurable convex
origin-symmetric set $K \subseteq \mathbb{R}^n$, coordinate $i$, and $\lambda \in \mathbb{R}$,
$\gamma_n(\mathrm{coordScale}\,i\,\lambda^{-1}(K)) \ge \max(1, |\lambda|)^{-1} \gamma_n(K)$. -/
theorem stdGaussian_coordScale_preimage_ge {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (i : Fin n) (lam : ℝ) :
    (max 1 |lam|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (coordScale i lam ⁻¹' K) :=
  stdGaussian_dirScale_preimage_ge (by simp) hK_meas hK_conv hK_sym lam

/-- Multi-coordinate diagonal scaling continuous linear map
$(x_1, \dots, x_n) \mapsto (\lambda_1 x_1, \dots, \lambda_n x_n)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def diagScale {n : ℕ} (lam : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ lam i * x.ofLp i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Coordinatewise evaluation of `diagScale lam x`. -/
@[simp]
theorem diagScale_apply {n : ℕ} (lam : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (diagScale lam x).ofLp i = lam i * x.ofLp i := by rfl

private lemma stdGaussian_partialDiagScale_ge {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (lam : Fin n → ℝ)
      {K : Set (EuclideanSpace ℝ (Fin n))},
      MeasurableSet K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      (∏ j : Fin k, max 1 |lam ⟨j.val, j.isLt.trans_le hk⟩|)⁻¹ *
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real K ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (diagScale (fun i : Fin n ↦ if (i : ℕ) < k then lam i else 1) ⁻¹' K)
  | 0, _, lam, K, _, _, _ => by
      have hid : diagScale (fun _ : Fin n ↦ (1 : ℝ)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext x i; simp
      simp [hid]
  | k + 1, hk, lam, K, hKm, hKc, hKs => by
      let ik : Fin n := ⟨k, hk⟩
      let lam_prev : Fin n → ℝ := fun i ↦ if (i : ℕ) < k then lam i else 1
      let lam_next : Fin n → ℝ := fun i ↦ if (i : ℕ) < k + 1 then lam i else 1
      have hcomp : diagScale lam_next = (diagScale lam_prev).comp (coordScale ik (lam ik)) := by
        ext x i
        simp only [ContinuousLinearMap.comp_apply, diagScale_apply, coordScale_apply, lam_next,
          lam_prev, ik]
        by_cases hik : i = ⟨k, hk⟩
        · subst hik; simp
        · have hne : (i : ℕ) ≠ k := fun h ↦ hik (Fin.ext h)
          have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simp [hik, hiff]
      let K' : Set (EuclideanSpace ℝ (Fin n)) := diagScale lam_prev ⁻¹' K
      have hK'm : MeasurableSet K' := hKm.preimage (diagScale lam_prev).continuous.measurable
      have hK'c : Convex ℝ K' := hKc.linear_preimage (diagScale lam_prev).toLinearMap
      have hK's : ∀ x ∈ K', -x ∈ K' := fun x hx ↦ by
        change diagScale lam_prev (-x) ∈ K; rw [map_neg]; exact hKs _ hx
      have hih := stdGaussian_partialDiagScale_ge k (Nat.le_of_succ_le hk) lam hKm hKc hKs
      have hstep := stdGaussian_coordScale_preimage_ge hK'm hK'c hK's ik (lam ik)
      have hpre_eq : diagScale lam_next ⁻¹' K = coordScale ik (lam ik) ⁻¹' K' := by
        rw [hcomp]; rfl
      rw [hpre_eq, Fin.prod_univ_castSucc, mul_inv]
      calc (∏ j : Fin k, max 1 |lam ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hk)⟩|)⁻¹ *
              (max 1 |lam ik|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K
          = (max 1 |lam ik|)⁻¹ *
              ((∏ j : Fin k, max 1 |lam ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hk)⟩|)⁻¹ *
                (stdGaussian (EuclideanSpace ℝ (Fin n))).real K) := by ring
        _ ≤ (max 1 |lam ik|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (coordScale ik (lam ik) ⁻¹' K') := hstep

/-- **Multi-Coordinate Gaussian Scaling Inequality**: for every Borel-measurable convex
origin-symmetric set $K \subseteq \mathbb{R}^n$ and $\lambda \in \mathbb{R}^n$,
$\gamma_n(\mathrm{diagScale}\,\lambda^{-1}(K)) \ge
\left(\prod_{i=1}^n \max(1, |\lambda_i|)\right)^{-1} \gamma_n(K)$. -/
theorem stdGaussian_diagScale_preimage_ge {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (lam : Fin n → ℝ) :
    (∏ i : Fin n, max 1 |lam i|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (diagScale lam ⁻¹' K) := by
  have h := stdGaussian_partialDiagScale_ge n le_rfl lam hK_meas hK_conv hK_sym
  have hfun : (fun i : Fin n ↦ if (i : ℕ) < n then lam i else 1) = lam := by
    funext i; simp [i.isLt]
  simpa [hfun] using h

end Scaling

end ProbabilityTheory

end
