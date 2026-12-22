module

public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant

import PaperLib.Analysis.Fourier.SphericalBallFourier
import PaperLib.Analysis.Fourier.SphericalLebesgueUpper
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Babenko's Two-Sided Spherical Polytorus Lebesgue Constant Theorem

This module proves Babenko's lower bound and combines it with the dyadic-shell Parseval upper bound
from `PaperLib.Analysis.Fourier.SphericalLebesgueUpper` to establish Babenko's
two-sided power-law theorem for the spherical Dirichlet kernel on the $n$-dimensional polytorus
$\mathbb{T}^n$ ($n \ge 2$) unconditionally under standard Lean axioms:
there exist constants $0 < C_1 < C_2$ depending only on $n$ such that for every integer $m \ge 1$,
$$C_1 m^{(n - 1) / 2} \le
  \int_{\mathbb{T}^n} \Bigl|\sum_{\substack{\alpha \in \mathbb{Z}^n \\ \|\alpha\|_2 \le m}}
    z^\alpha\Bigr| \, d\mu_{\mathbb{T}^n}(z) \le
  C_2 m^{(n - 1) / 2}.$$

## Main results

- `PaperLib.Fourier.exists_pos_le_integral_norm_sphericalDirichlet`: Babenko's
  lower bound via the sinc-smoothed lattice-cube approximation, Plancherel's theorem on
  $\mathbb{R}^n$, and the radial $L^1$ lower bound for the Euclidean ball Fourier kernel from
  `PaperLib.Analysis.Fourier.SphericalBallFourier`.
- `PaperLib.Fourier.babenko_spherical_lebesgue_bounds`: combined two-sided
  $\Theta_n(m^{(n - 1) / 2})$ spherical Lebesgue-constant theorem for all $n \ge 2$.

## References

- K. I. Babenko, *On summability and convergence of eigenfunction expansions of a differential
  operator*, Mat. Sb. (N.S.) **91(133)** (1973), 147–201; English transl., Math. USSR-Sb. **20**
  (1973), no. 2, 157–211. DOI: `10.1070/sm1973v020n02abeh001868`.
- H. S. Shapiro, *Lebesgue constants for spherical partial sums*, J. Approx. Theory **13** (1975),
  no. 1, 40–44. DOI: `10.1016/0021-9045(75)90012-x`.
- R. M. Trigub and E. S. Belinsky, *Fourier Analysis and Approximation of Functions*, Kluwer /
  Springer, 2004, Theorem 4.1.5. DOI: `10.1007/978-1-4020-2876-2`, ISBN: `9789048166411`.
- E. R. Liflyand, *Lebesgue constants of multiple Fourier series*, Online J. Anal. Comb. **1**
  (2006), 1–112. DOI: `10.61091/ojac-105`.

## Tags

spherical Dirichlet kernel, Lebesgue constant, polytorus, Babenko theorem, Plancherel, sinc
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology FourierTransform
open scoped ENNReal Real RealInnerProductSpace Pointwise

namespace PaperLib.Fourier

/-! ### 1. Local Helpers and Sinc-Smoothed Lattice-Cube Approximation -/

private abbrev unitCubePi (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

private abbrev circleExpTwoPi (x : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * x)

private lemma continuous_circleExpTwoPi : Continuous circleExpTwoPi :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private def dirichletSum {n : ℕ} (S : Finset (Fin n → ℤ)) (z : Fin n → Circle) : ℂ :=
  ∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j) := by
  classical
  have hterm : ∀ j : Fin n, Continuous fun z : Fin n → Circle ↦ (z j : ℂ) ^ (α j) := fun j ↦ by
    have hpow : Continuous fun w : Circle ↦ w ^ (α j) := continuous_zpow (G := Circle) (α j)
    have h : (fun z : Fin n → Circle ↦ (z j : ℂ) ^ (α j)) =
        (fun w : Circle ↦ (w : ℂ)) ∘ (fun w : Circle ↦ w ^ (α j)) ∘ fun z ↦ z j :=
      funext fun z ↦ by simp [Circle.coe_zpow]
    rw [h]
    exact (continuous_subtypeVal.comp hpow).comp (continuous_apply j)
  suffices ∀ t : Finset (Fin n), Continuous fun z : Fin n → Circle ↦ ∏ j ∈ t, (z j : ℂ) ^ (α j)
    from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hj iht =>
    simp_rw [Finset.prod_insert hj]
    exact (hterm j).mul iht

private lemma continuous_dirichletSum {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Continuous (dirichletSum S) := by
  classical
  unfold dirichletSum
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_pi_zpow a).add ih

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
      clear ih hfa hf ha
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        have hfb := hft b (Finset.mem_insert_self b u)
        have hfu := ihu fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)
        simp_rw [Finset.sum_insert hb]
        exact hfb.add hfu
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hsum_int, ih hft]

private def latticeUnitCube {n : ℕ} (α : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j : Fin n, y.ofLp j ∈ Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)}

private lemma measurableSet_latticeUnitCube {n : ℕ} (α : Fin n → ℤ) :
    MeasurableSet (latticeUnitCube α) := by
  have h : latticeUnitCube α =
      ⋂ j : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) ⁻¹'
        Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2) := by
    ext y; simp [latticeUnitCube]
  rw [h]
  exact MeasurableSet.iInter fun j ↦
    (EuclideanSpace.proj j).continuous.measurable measurableSet_Ico

private lemma volume_latticeUnitCube {n : ℕ} (α : Fin n → ℤ) :
    volume (latticeUnitCube α) = 1 := by
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hpre : e ⁻¹' latticeUnitCube α =
      Set.univ.pi fun j : Fin n ↦ Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2) := by
    ext x; simp [latticeUnitCube, e]
  rw [← he.measure_preimage (measurableSet_latticeUnitCube α).nullMeasurableSet, hpre,
    volume_pi_pi]
  have hfac : ∀ j : Fin n,
      volume (Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)) = (1 : ℝ≥0∞) := fun j ↦ by
    rw [Real.volume_Ico]
    norm_num
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const_one]

private lemma latticeUnitCube_eq_of_mem {n : ℕ} {α β : Fin n → ℤ}
    {y : EuclideanSpace ℝ (Fin n)} (hα : y ∈ latticeUnitCube α) (hβ : y ∈ latticeUnitCube β) :
    α = β := by
  ext j
  have h1 := hα j
  have h2 := hβ j
  have hlt1 : (α j : ℝ) < (β j : ℝ) + 1 := by linarith [h1.1, h2.2]
  have hlt2 : (β j : ℝ) < (α j : ℝ) + 1 := by linarith [h2.1, h1.2]
  have h1z : α j < β j + 1 := by exact_mod_cast hlt1
  have h2z : β j < α j + 1 := by exact_mod_cast hlt2
  omega

private def latticeUnion {n : ℕ} (S : Finset (Fin n → ℤ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ α ∈ S, latticeUnitCube α

private lemma measurableSet_latticeUnion {n : ℕ} (S : Finset (Fin n → ℤ)) :
    MeasurableSet (latticeUnion S) :=
  Finset.measurableSet_biUnion S fun α _ ↦ measurableSet_latticeUnitCube α

private lemma volume_latticeUnion_lt_top {n : ℕ} (S : Finset (Fin n → ℤ)) :
    volume (latticeUnion S) < ⊤ := by
  refine lt_of_le_of_lt (measure_biUnion_finset_le S latticeUnitCube) ?_
  simp only [volume_latticeUnitCube, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.natCast_lt_top S.card

private lemma integral_Ico_exp_eq_sinc (k : ℤ) (x : ℝ) :
    ∫ t in Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
        Complex.exp (↑(-2 * π * t * x) * Complex.I) =
      Complex.exp (↑(-2 * π * (k : ℝ) * x) * Complex.I) * ((Real.sinc (π * x) : ℝ) : ℂ) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) - 1 / 2 ≤ (k : ℝ) + 1 / 2)]
  by_cases hx : x = 0
  · subst hx
    simp [Real.sinc_zero]
    norm_num
  · set c : ℂ := ↑(-2 * π * x) * Complex.I
    have hc : c ≠ 0 := by
      have hre : (-2 * π * x : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hx
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hre) Complex.I_ne_zero
    have hfun : (fun t : ℝ ↦ Complex.exp (↑(-2 * π * t * x) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (c * ↑t) := by
      ext t
      congr 1
      dsimp only [c]
      push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : c * ↑((k : ℝ) + 1 / 2) =
        ↑(-2 * π * (k : ℝ) * x) * Complex.I + ↑(-(π * x)) * Complex.I := by
      dsimp only [c]; push_cast; ring
    have h2 : c * ↑((k : ℝ) - 1 / 2) =
        ↑(-2 * π * (k : ℝ) * x) * Complex.I + ↑(π * x) * Complex.I := by
      dsimp only [c]; push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, mul_div_assoc]
    congr 1
    have hpix_ne : π * x ≠ 0 := mul_ne_zero Real.pi_pos.ne' hx
    rw [Real.sinc_of_ne_zero hpix_ne, Complex.ofReal_div]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hc_eq : c = -2 * (↑π * ↑x) * Complex.I := by dsimp only [c]; push_cast; ring
    have hpi_c : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hx_c : (↑x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [hc_eq]
    field_simp [hpi_c, hx_c, Complex.I_ne_zero]
    ring

private lemma fourier_indicator_latticeUnitCube {n : ℕ} (α : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((latticeUnitCube α).indicator fun _ ↦ (1 : ℂ)) x =
      (∏ j : Fin n, (circleExpTwoPi (-x.ofLp j) : ℂ) ^ (α j)) *
        ((∏ j : Fin n, Real.sinc (π * x.ofLp j) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  rw [← he.integral_comp']
  have hprod_fn : (fun t : Fin n → ℝ ↦
      Complex.exp (↑(-2 * π * ⟪e t, x⟫) * Complex.I) •
        (latticeUnitCube α).indicator (fun _ ↦ (1 : ℂ)) (e t)) =
      fun t : Fin n → ℝ ↦ ∏ j : Fin n,
        (Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)).indicator
          (fun s : ℝ ↦ Complex.exp (↑(-2 * π * s * x.ofLp j) * Complex.I)) (t j) := by
    ext t
    have hexp : Complex.exp (↑(-2 * π * ⟪e t, x⟫) * Complex.I) =
        ∏ j : Fin n, Complex.exp (↑(-2 * π * t j * x.ofLp j) * Complex.I) := by
      rw [← Complex.exp_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      congr 1
      simp only [star_trivial, WithLp.ofLp_toLp, e, MeasurableEquiv.coe_toLp]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    by_cases ht : e t ∈ latticeUnitCube α
    · have hmem : ∀ j : Fin n, t j ∈ Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2) := fun j ↦ ht j
      simp only [Set.indicator_of_mem ht, smul_eq_mul, mul_one, hexp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hmem j)]
    · have hex : ∃ j : Fin n, t j ∉ Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2) := by
        by_contra hall
        push Not at hall
        exact ht fun j ↦ hall j
      obtain ⟨j₀, hj₀⟩ := hex
      simp only [Set.indicator_of_notMem ht, smul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  rw [hprod_fn, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hfac : ∀ j : Fin n,
      (∫ s : ℝ, (Ico ((α j : ℝ) - 1 / 2) ((α j : ℝ) + 1 / 2)).indicator
          (fun s : ℝ ↦ Complex.exp (↑(-2 * π * s * x.ofLp j) * Complex.I)) s) =
        (circleExpTwoPi (-x.ofLp j) : ℂ) ^ (α j) * ((Real.sinc (π * x.ofLp j) : ℝ) : ℂ) := by
    intro j
    rw [integral_indicator measurableSet_Ico, integral_Ico_exp_eq_sinc]
    congr 1
    dsimp only [circleExpTwoPi]
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul]
    congr 1
    push_cast; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Complex.ofReal_prod]

private lemma fourier_indicator_latticeUnion {n : ℕ} (S : Finset (Fin n → ℤ))
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((latticeUnion S).indicator fun _ ↦ (1 : ℂ)) x =
      dirichletSum S (fun j ↦ circleExpTwoPi (-x.ofLp j)) *
        ((∏ j : Fin n, Real.sinc (π * x.ofLp j) : ℝ) : ℂ) := by
  have hind : (latticeUnion S).indicator (fun _ ↦ (1 : ℂ)) =
      fun v ↦ ∑ α ∈ S, (latticeUnitCube α).indicator (fun _ ↦ (1 : ℂ)) v := by
    ext v
    by_cases hv : v ∈ latticeUnion S
    · rw [Set.indicator_of_mem hv]
      simp only [latticeUnion, Set.mem_iUnion] at hv
      obtain ⟨α₀, hα₀S, hvα₀⟩ := hv
      rw [Finset.sum_eq_single α₀]
      · rw [Set.indicator_of_mem hvα₀]
      · intro β _ hβα₀
        exact Set.indicator_of_notMem (fun hvβ ↦ hβα₀ (latticeUnitCube_eq_of_mem hvβ hvα₀)) _
      · intro h; exact absurd hα₀S h
    · rw [Set.indicator_of_notMem hv]
      symm
      refine Finset.sum_eq_zero fun α hα ↦ Set.indicator_of_notMem ?_ _
      intro hvα
      exact hv (Set.mem_biUnion hα hvα)
  rw [hind, Real.fourier_eq']
  have hsmul : (fun v : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) •
        ∑ α ∈ S, (latticeUnitCube α).indicator (fun _ ↦ (1 : ℂ)) v) =
      fun v ↦ ∑ α ∈ S, Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) •
        (latticeUnitCube α).indicator (fun _ ↦ (1 : ℂ)) v := by
    ext v; rw [Finset.smul_sum]
  rw [hsmul, integral_finset_sum_complex S]
  · simp_rw [← Real.fourier_eq', fourier_indicator_latticeUnitCube]
    rw [← Finset.sum_mul]
    rfl
  · intro α _
    have hmeas : AEStronglyMeasurable
        (fun v : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) •
            (latticeUnitCube α).indicator (fun _ ↦ (1 : ℂ)) v) volume := by
      have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul
        (aestronglyMeasurable_const.indicator (measurableSet_latticeUnitCube α))
    have hdom : Integrable
        ((latticeUnitCube α).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff (measurableSet_latticeUnitCube α)).mpr
        (integrableOn_const (by rw [volume_latticeUnitCube]; exact ENNReal.one_ne_top))
    refine hdom.mono' hmeas (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ latticeUnitCube α
    · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one,
        Complex.norm_exp_ofReal_mul_I, le_refl]
    · simp [hv]

private lemma norm_fourier_indicator_latticeUnion_le {n : ℕ} (S : Finset (Fin n → ℤ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 ((latticeUnion S).indicator fun _ ↦ (1 : ℂ)) x‖ ≤
      ‖dirichletSum S (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ := by
  rw [fourier_indicator_latticeUnion, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Finset.abs_prod]
  have hprod_le : ∏ j : Fin n, |Real.sinc (π * x.ofLp j)| ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ Real.abs_sinc_le_one _)
  calc ‖dirichletSum S (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ *
        ∏ j : Fin n, |Real.sinc (π * x.ofLp j)|
      ≤ ‖dirichletSum S (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = ‖dirichletSum S (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ := mul_one _

/-! ### 2. Symmetric-Difference Volume Bound and Plancherel $L^1$ Error Estimate -/

private lemma volume_symmDiff_closedBall_latticeUnion_le {n m : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ α : Fin n → ℤ, α ∈ S ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2)
    (hm : Real.sqrt (n : ℝ) ≤ (m : ℝ)) :
    volume.real (symmDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ))
        (latticeUnion S)) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (m : ℝ) ^ (n - 1) := by
  set δ : ℝ := Real.sqrt (n : ℝ) / 2
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h2δ_le : 2 * δ ≤ (m : ℝ) := by dsimp only [δ]; linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsub : symmDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ))
      (latticeUnion S) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) - δ) := by
    intro y hy
    let α : Fin n → ℤ := fun j ↦ Int.floor (y.ofLp j + 1 / 2)
    have hy_cube : y ∈ latticeUnitCube α := fun j ↦ by
      have hlo : (α j : ℝ) ≤ y.ofLp j + 1 / 2 := Int.floor_le _
      have hhi : y.ofLp j + 1 / 2 < (α j : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ (α j : ℝ))
    have hdist : ‖y - a‖ ≤ δ := by
      have hsq : ‖y - a‖ ^ 2 ≤ δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ j : Fin n, ‖(y - a).ofLp j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun j ↦ by
          have hj := hy_cube j
          have habs : |y.ofLp j - (α j : ℝ)| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
          have hsub_j : (y - a).ofLp j = y.ofLp j - (α j : ℝ) := rfl
          rw [hsub_j, Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (y.ofLp j - (α j : ℝ))]) habs
        calc ∑ j : Fin n, ‖(y - a).ofLp j‖ ^ 2
            ≤ ∑ _j : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (n : ℝ) * (1 / 4 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = δ ^ 2 := by
              dsimp only [δ]
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      exact le_of_sq_le_sq hsq hδ_pos.le
    have ha_norm_sq : ‖a‖ ^ 2 = ∑ j : Fin n, (α j : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖(α j : ℝ)‖ ^ 2 = (α j : ℝ) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hmem_iff : y ∈ latticeUnion S ↔ α ∈ S := by
      constructor
      · intro h
        simp only [latticeUnion, Set.mem_iUnion] at h
        obtain ⟨β, hβS, hyβ⟩ := h
        rwa [latticeUnitCube_eq_of_mem hy_cube hyβ]
      · intro hαS
        exact Set.mem_biUnion hαS hy_cube
    have ha_mem_iff : α ∈ S ↔ ‖a‖ ≤ (m : ℝ) := by
      rw [hS α, ← ha_norm_sq]
      exact ⟨fun h ↦ le_of_sq_le_sq h hm_nn, fun h ↦ pow_le_pow_left₀ (norm_nonneg a) h 2⟩
    rcases hy with ⟨hyB, hyU⟩ | ⟨hyU, hyB⟩
    · simp only [Metric.mem_closedBall, dist_zero_right] at hyB
      have hα_not : α ∉ S := fun h ↦ hyU (hmem_iff.mpr h)
      have ha_gt : (m : ℝ) < ‖a‖ := not_le.mp (fun h ↦ hα_not (ha_mem_iff.mpr h))
      have htri : ‖a‖ ≤ ‖y‖ + ‖y - a‖ := by
        have : a = y - (y - a) := by abel
        calc ‖a‖ = ‖y - (y - a)‖ := by rw [← this]
          _ ≤ ‖y‖ + ‖y - a‖ := norm_sub_le y (y - a)
      exact ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; linarith,
        by simp only [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hyB
      have hα_in : α ∈ S := hmem_iff.mp hyU
      have ha_le : ‖a‖ ≤ (m : ℝ) := ha_mem_iff.mp hα_in
      have htri : ‖y‖ ≤ ‖a‖ + ‖y - a‖ := by
        have : y = a + (y - a) := by abel
        calc ‖y‖ = ‖a + (y - a)‖ := by rw [← this]
          _ ≤ ‖a‖ + ‖y - a‖ := norm_add_le a (y - a)
      exact ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; linarith,
        by simp only [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
  have hvol_le : volume.real (symmDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ))
        (latticeUnion S)) ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) - δ)) :=
    measureReal_mono hsub
      (lt_of_le_of_lt (measure_mono sdiff_subset)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ)).measure_lt_top).ne
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) - δ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hdiff_vol :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) - δ)) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (((m : ℝ) + δ) ^ n - ((m : ℝ) - δ) ^ n) := by
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ)) ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + δ)).measure_lt_top.ne
    rw [measureReal_sdiff hball_sub measurableSet_ball hfin]
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) h
        simp at h0⟩⟩
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume,
      Measure.addHaar_real_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) (by linarith),
      Measure.addHaar_real_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) (by linarith),
      finrank_euclideanSpace_fin]
    ring
  have hpow_diff : ((m : ℝ) + δ) ^ n - ((m : ℝ) - δ) ^ n ≤
      Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (m : ℝ) ^ (n - 1) := by
    have hgeom := geom_sum₂_mul ((m : ℝ) + δ) ((m : ℝ) - δ) n
    have hstep : ((m : ℝ) + δ) ^ n - ((m : ℝ) - δ) ^ n =
        (∑ i ∈ Finset.range n, ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i)) * (2 * δ) := by
      have : ((m : ℝ) + δ) - ((m : ℝ) - δ) = 2 * δ := by ring
      rw [← this, hgeom]
    rw [hstep]
    have hterm_le : ∀ i ∈ Finset.range n,
        ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i) ≤ (2 * (m : ℝ)) ^ (n - 1) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have h1 : ((m : ℝ) + δ) ^ i ≤ (2 * (m : ℝ)) ^ i :=
        pow_le_pow_left₀ (by linarith) (by linarith) i
      have h2 : ((m : ℝ) - δ) ^ (n - 1 - i) ≤ (2 * (m : ℝ)) ^ (n - 1 - i) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (n - 1 - i)
      calc ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i)
          ≤ (2 * (m : ℝ)) ^ i * (2 * (m : ℝ)) ^ (n - 1 - i) :=
            mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
        _ = (2 * (m : ℝ)) ^ (i + (n - 1 - i)) := (pow_add _ _ _).symm
        _ = (2 * (m : ℝ)) ^ (n - 1) := by rw [Nat.add_sub_cancel' (by omega : i ≤ n - 1)]
    have hsum_le : ∑ i ∈ Finset.range n, ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i) ≤
        (n : ℝ) * (2 * (m : ℝ)) ^ (n - 1) := by
      calc ∑ i ∈ Finset.range n, ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i)
          ≤ ∑ _i ∈ Finset.range n, (2 * (m : ℝ)) ^ (n - 1) := Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * (2 * (m : ℝ)) ^ (n - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2δ_eq : 2 * δ = Real.sqrt (n : ℝ) := by dsimp only [δ]; ring
    rw [h2δ_eq]
    calc (∑ i ∈ Finset.range n, ((m : ℝ) + δ) ^ i * ((m : ℝ) - δ) ^ (n - 1 - i)) *
          Real.sqrt (n : ℝ)
        ≤ (n : ℝ) * (2 * (m : ℝ)) ^ (n - 1) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (m : ℝ) ^ (n - 1) := by
          rw [mul_pow]; ring
  calc volume.real (symmDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ))
          (latticeUnion S))
      ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (((m : ℝ) + δ) ^ n - ((m : ℝ) - δ) ^ n) := hvol_le.trans_eq hdiff_vol
    _ ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (m : ℝ) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hpow_diff ENNReal.toReal_nonneg
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (m : ℝ) ^ (n - 1) := by ring

private lemma integral_norm_sq_eq_eLpNorm_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f 2 volume) :
    ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2 volume ^ (2 : ℝ)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hf.aestronglyMeasurable.norm.pow 2)]
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖f x‖ ^ 2)) =
      fun x ↦ ‖f x‖ₑ ^ (2 : ℝ) := by
    ext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [hfn]
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hl := MeasureTheory.lintegral_rpow_enorm_eq_eLpNorm_rpow h20 h2t hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat] at hl
  rw [hl]

private lemma setIntegral_norm_ballFourierKernel_sub_latticeUnion_le {n m : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ α : Fin n → ℤ, α ∈ S ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2)
    (hm : Real.sqrt (n : ℝ) ≤ (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
        ‖ballFourierKernel n (m : ℝ) x - 𝓕 ((latticeUnion S).indicator fun _ ↦ (1 : ℂ)) x‖ ≤
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        Real.sqrt (Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1))) *
        ε ^ ((n : ℝ) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (m : ℝ)
  let U : Set (EuclideanSpace ℝ (Fin n)) := latticeUnion S
  let fB : EuclideanSpace ℝ (Fin n) → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  let fU : EuclideanSpace ℝ (Fin n) → ℂ := U.indicator fun _ ↦ (1 : ℂ)
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ fB y - fU y
  have hfB_int : Integrable fB volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).measure_lt_top.ne)
  have hfU_int : Integrable fU volume :=
    (integrable_indicator_iff (measurableSet_latticeUnion S)).mpr
      (integrableOn_const (volume_latticeUnion_lt_top S).ne)
  have hg_int : Integrable g volume := hfB_int.sub hfU_int
  have hnorm_g : ∀ y, ‖g y‖ = (symmDiff B U).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    by_cases h1 : y ∈ B <;> by_cases h2 : y ∈ U <;>
      simp [g, fB, fU, h1, h2, Set.mem_symmDiff]
  have hsymm_meas : MeasurableSet (symmDiff B U) :=
    (measurableSet_closedBall.diff (measurableSet_latticeUnion S)).union
      ((measurableSet_latticeUnion S).diff measurableSet_closedBall)
  have hsymm_fin : volume (symmDiff B U) < ⊤ :=
    lt_of_le_of_lt (measure_union_le _ _)
      (ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (measure_mono sdiff_subset)
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).measure_lt_top,
         lt_of_le_of_lt (measure_mono sdiff_subset) (volume_latticeUnion_lt_top S)⟩)
  have hg_memLp : MemLp g 2 volume := by
    refine memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable |>.mpr ?_
    have hsq : (fun y ↦ ‖g y‖ ^ 2) = (symmDiff B U).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; rw [hnorm_g y]; by_cases hy : y ∈ symmDiff B U <;> simp [hy]
    rw [hsq]
    exact (integrable_indicator_iff hsymm_meas).mpr (integrableOn_const hsymm_fin.ne)
  have hFg_memLp : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_memLp
  have hFg_eq : ∀ x, ballFourierKernel n (m : ℝ) x - 𝓕 fU x = 𝓕 g x := fun x ↦ by
    rw [ballFourierKernel_def]
    change 𝓕 fB x - 𝓕 fU x = 𝓕 g x
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    have hsub_fn : (fun v : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) • g v) =
        fun v ↦ Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) • fB v -
          Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) • fU v := by
      ext v; dsimp only [g]; rw [smul_sub]
    have hint_B : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) • fB v) volume := by
      refine hfB_int.norm.mono' ?_ (ae_of_all _ fun v ↦ ?_)
      · have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
        exact hc.aestronglyMeasurable.smul hfB_int.aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hint_U : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) • fU v) volume := by
      refine hfU_int.norm.mono' ?_ (ae_of_all _ fun v ↦ ?_)
      · have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
        exact hc.aestronglyMeasurable.smul hfU_int.aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hsub_fn, integral_sub hint_B hint_U]
  have hplanch : ∫ x, ‖𝓕 g x‖ ^ 2 = volume.real (symmDiff B U) := by
    rw [integral_norm_sq_eq_eLpNorm_sq hFg_memLp, hg_int.eLpNorm_fourier_two_eq hg_memLp,
      ← integral_norm_sq_eq_eLpNorm_sq hg_memLp]
    have hsq : (fun y ↦ ‖g y‖ ^ 2) = (symmDiff B U).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; rw [hnorm_g y]; by_cases hy : y ∈ symmDiff B U <;> simp [hy]
    rw [hsq, integral_indicator hsymm_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hcont_Fg : Continuous (𝓕 g) := hg_int.continuous_fourier
  have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq (μ := volume)
    (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).measure_lt_top).ne
    (hcont_Fg.norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) |>.mono_set
      Metric.ball_subset_closedBall)
    ((hcont_Fg.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) |>.mono_set
      Metric.ball_subset_closedBall)
  have hL2_ball : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖𝓕 g x‖ ^ 2 ≤
      volume.real (symmDiff B U) := by
    rw [← hplanch]
    exact setIntegral_le_integral (memLp_two_iff_integrable_sq_norm
      hFg_memLp.aestronglyMeasurable |>.mp hFg_memLp) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hvol_eps : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) =
      ε ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) h
        simp at h0⟩⟩
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume,
      Measure.addHaar_real_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) hε.le,
      finrank_euclideanSpace_fin]
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set K : ℝ := Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1)
  have hω_nn : 0 ≤ ω := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ K := by positivity
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hvol_symm : volume.real (symmDiff B U) ≤ ω * K * (m : ℝ) ^ (n - 1) := by
    have hraw := volume_symmDiff_closedBall_latticeUnion_le hn S hS hm
    dsimp only [B, U, ω, K]
    linarith
  have hsq_le : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖𝓕 g x‖) ^ 2 ≤
      (ω * Real.sqrt K * ε ^ ((n : ℝ) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 := by
    have hε_sq : (ε ^ ((n : ℝ) / 2)) ^ 2 = ε ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]
      simp [Real.rpow_natCast]
    have hm_sq : ((m : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 = (m : ℝ) ^ (n - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_nn]
      have hexp : (((n : ℝ) - 1) / 2) * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      rw [hexp, Real.rpow_natCast]
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖𝓕 g x‖) ^ 2
        ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖𝓕 g x‖ ^ 2 := hcs
      _ ≤ (ε ^ n * ω) * (ω * K * (m : ℝ) ^ (n - 1)) := by
          rw [hvol_eps]
          exact mul_le_mul_of_nonneg_left (hL2_ball.trans hvol_symm) (by positivity)
      _ = (ω * Real.sqrt K * ε ^ ((n : ℝ) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK_nn, hε_sq, hm_sq]; ring
  have hrew : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
        ‖ballFourierKernel n (m : ℝ) x - 𝓕 fU x‖) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖𝓕 g x‖ := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [hFg_eq x]
  rw [hrew]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-! ### 3. Babenko Lower Bound and Combined Two-Sided Theorem -/

private lemma one_le_integral_norm_dirichletSum_of_zero_mem {n : ℕ}
    (S : Finset (Fin n → ℤ)) (h0 : (0 : Fin n → ℤ) ∈ S) :
    1 ≤ ∫ z : Fin n → Circle, ‖dirichletSum S z‖ ∂TauCeti.haarProb (Fin n → Circle) := by
  have hint_eq : ∫ z : Fin n → Circle, dirichletSum S z
      ∂TauCeti.haarProb (Fin n → Circle) = 1 := by
    unfold dirichletSum
    rw [integral_finset_sum_complex S]
    · simp_rw [Circle.integral_pi_zpow_haarProb]
      rw [Finset.sum_eq_single (0 : Fin n → ℤ)]
      · simp
      · intro α _ hα; simp [hα]
      · intro h; exact absurd h0 h
    · intro α _
      exact (continuous_pi_zpow α).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∫ z : Fin n → Circle, dirichletSum S z ∂TauCeti.haarProb (Fin n → Circle)‖ := by
        rw [hint_eq]
    _ ≤ ∫ z : Fin n → Circle, ‖dirichletSum S z‖ ∂TauCeti.haarProb (Fin n → Circle) :=
        norm_integral_le_integral_norm _

/-- **Babenko's Lower Bound for Spherical Polytorus Lebesgue Constants**: for every dimension
$n \ge 2$, there exists a constant $C_1 > 0$ depending only on $n$ such that for every integer
$m \ge 1$, the $L^1(\mathbb{T}^n)$ norm of the spherical Dirichlet kernel of radius $m$ satisfies
$$C_1 m^{(n - 1) / 2} \le
  \int_{\mathbb{T}^n} \Bigl|\sum_{\alpha \in S_m} z^\alpha\Bigr| \, d\mu_{\mathbb{T}^n}(z).$$ -/
theorem exists_pos_le_integral_norm_sphericalDirichlet {n : ℕ} (hn : 2 ≤ n)
    (S : ℕ → Finset (Fin n → ℤ))
    (hS : ∀ m : ℕ, ∀ α : Fin n → ℤ, α ∈ S m ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ, 1 ≤ m →
      C₁ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
        ∫ z : Fin n → Circle, ‖∑ α ∈ S m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin n → Circle) := by
  obtain ⟨c_ker, R₀, hc_ker_pos, hR₀_pos, hker_low⟩ :=
    exists_pos_le_setIntegral_norm_ballFourierKernel hn
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
      (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top).ne
  set C_err : ℝ := ω * Real.sqrt (Real.sqrt (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1))
  have hC_err_pos : 0 < C_err := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  set ε : ℝ := min (1 / 2) ((c_ker / (2 * C_err)) ^ 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_err : C_err * Real.sqrt ε ≤ c_ker / 2 := by
    have hsqrt_le : Real.sqrt ε ≤ c_ker / (2 * C_err) := by
      calc Real.sqrt ε ≤ Real.sqrt ((c_ker / (2 * C_err)) ^ 2) :=
            Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c_ker / (2 * C_err) := Real.sqrt_sq (by positivity)
    calc C_err * Real.sqrt ε ≤ C_err * (c_ker / (2 * C_err)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC_err_pos.le
      _ = c_ker / 2 := by field_simp [hC_err_pos.ne']
  set M₀ : ℝ := max (Real.sqrt (n : ℝ)) (R₀ / ε)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set C_big : ℝ := (c_ker / 2) * ε ^ (((n : ℝ) - 1) / 2)
  set C_small : ℝ := (M₀ ^ (((n : ℝ) - 1) / 2))⁻¹
  refine ⟨min C_big C_small, lt_min (by positivity) (by positivity), fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hm_large : M₀ ≤ (m : ℝ)
  · have hm_sqrt : Real.sqrt (n : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm_large
    have hm_R₀ : R₀ ≤ ε * (m : ℝ) := by
      have h1 : R₀ / ε ≤ (m : ℝ) := (le_max_right _ _).trans hm_large
      rwa [div_le_iff₀ hε_pos, mul_comm] at h1
    -- Step 1: Torus integral ≥ integral over B(0, ε) of ‖D_m(-x)‖
    have hcontD : Continuous (dirichletSum (S m)) := continuous_dirichletSum (S m)
    have hcont_neg : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ := by
      refine hcontD.norm.comp (continuous_pi fun j ↦ continuous_circleExpTwoPi.comp ?_)
      exact (EuclideanSpace.proj j).continuous.neg
    have htorus_ge :
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
          ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ ≤
        ∫ z : Fin n → Circle, ‖dirichletSum (S m) z‖ ∂TauCeti.haarProb (Fin n → Circle) := by
      rw [integral_haarProb_torus_eq_setIntegral_cube hcontD.norm]
      let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
      have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
      have hsub_cube : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε ⊆ e '' unitCubePi n := by
        intro x hx
        refine ⟨x.ofLp, fun j _ ↦ ?_, rfl⟩
        have hlt : ‖x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hj_le : |x.ofLp j| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        have habs : |x.ofLp j| ≤ 1 / 2 := le_trans hj_le (le_trans hlt.le hε_le_half)
        have hlr := abs_le.mp habs
        exact ⟨by linarith [hlr.1], by linarith [hlr.2]⟩
      have hcube_compact : IsCompact (e '' unitCubePi n) :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
      have hmono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
            ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ ≤
          ∫ x in e '' unitCubePi n,
            ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ :=
        setIntegral_mono_set
          (hcont_neg.continuousOn.integrableOn_compact hcube_compact)
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hsub_cube)
      have heq_cube : ∫ x in e '' unitCubePi n,
            ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ =
          ∫ t in unitCubePi n, ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (t j))‖ := by
        have h1 : ∫ x in e '' unitCubePi n,
              ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖ =
            ∫ t in unitCubePi n, ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-t j))‖ := by
          rw [← he.setIntegral_preimage_emb e.measurableEmbedding]
          have hpre : e ⁻¹' (e '' unitCubePi n) = unitCubePi n :=
            Set.preimage_image_eq _ e.injective
          rw [hpre]
          rfl
        rw [h1]
        have hneg_mp : MeasurePreserving (fun t : Fin n → ℝ ↦ -t) volume volume :=
          Measure.measurePreserving_neg volume
        have hneg_pre : (fun t : Fin n → ℝ ↦ -t) ⁻¹' unitCubePi n = unitCubePi n := by
          ext t
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply,
            true_implies]
          exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        have h2 := hneg_mp.setIntegral_preimage_emb
          (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
          (fun t : Fin n → ℝ ↦ ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (t j))‖) (unitCubePi n)
        rw [hneg_pre] at h2
        exact h2
      exact hmono.trans_eq heq_cube
    -- Step 2: Scaling of the Euclidean ball Fourier kernel
    have hmain_scale :
        c_ker * ε ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
            ‖ballFourierKernel n (m : ℝ) x‖ := by
      have hball_smul : (m : ℝ) • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε =
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε * (m : ℝ)) := by
        ext y
        simp only [Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hm_pos.le]
          nlinarith
        · intro hy
          refine ⟨(m : ℝ)⁻¹ • y, ?_, smul_inv_smul₀ hm_pos.ne' y⟩
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
            inv_mul_lt_iff₀ hm_pos]
          linarith
      have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume) hm_pos
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)
        (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖ballFourierKernel n 1 y‖)
      rw [finrank_euclideanSpace_fin, hball_smul, smul_eq_mul] at hscale
      have hrew : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
            ‖ballFourierKernel n (m : ℝ) x‖ =
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε * (m : ℝ)),
            ‖ballFourierKernel n 1 y‖ := by
        have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
            ‖ballFourierKernel n (m : ℝ) x‖ =
              (m : ℝ) ^ n * ‖ballFourierKernel n 1 ((m : ℝ) • x)‖ := fun x ↦ by
          rw [ballFourierKernel_eq_scale hm_pos x, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg hm_pos.le n)]
        simp_rw [hpt]
        rw [integral_const_mul, hscale, ← mul_assoc, mul_inv_cancel₀ (pow_pos hm_pos n).ne',
          one_mul]
      rw [hrew]
      calc c_ker * ε ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2)
          = c_ker * (ε * (m : ℝ)) ^ (((n : ℝ) - 1) / 2) := by
            rw [Real.mul_rpow hε_pos.le hm_pos.le]; ring
        _ ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε * (m : ℝ)),
              ‖ballFourierKernel n 1 y‖ := hker_low (ε * (m : ℝ)) hm_R₀
    -- Step 3: Reverse triangle inequality + Plancherel L¹ error bound
    have herr :=
      setIntegral_norm_ballFourierKernel_sub_latticeUnion_le hn (S m) (hS m) hm_sqrt hε_pos
    have hε_split : ε ^ ((n : ℝ) / 2) = Real.sqrt ε * ε ^ (((n : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε_pos]
      congr 1; ring
    have herr_half :
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
            ‖ballFourierKernel n (m : ℝ) x -
              𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖ ≤
          (c_ker / 2) * ε ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
      calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
              ‖ballFourierKernel n (m : ℝ) x -
                𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖
          ≤ C_err * ε ^ ((n : ℝ) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := herr
        _ = (C_err * Real.sqrt ε) * ε ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
            rw [hε_split]; ring
        _ ≤ (c_ker / 2) * ε ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
            gcongr
    have hfB_int : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).indicator
          fun _ ↦ (1 : ℂ)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).measure_lt_top.ne)
    have hfU_int : Integrable ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) volume :=
      (integrable_indicator_iff (measurableSet_latticeUnion (S m))).mpr
        (integrableOn_const (volume_latticeUnion_lt_top (S m)).ne)
    have hcont_ker : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖ballFourierKernel n (m : ℝ) x‖ := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖ballFourierKernel n (m : ℝ) x‖) =
          fun x ↦ ‖𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).indicator
            fun _ ↦ (1 : ℂ)) x‖ := funext fun x ↦ by rw [ballFourierKernel_def]
      rw [heq]
      exact hfB_int.continuous_fourier.norm
    have hcont_diff : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖ballFourierKernel n (m : ℝ) x -
          𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖ := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
            ‖ballFourierKernel n (m : ℝ) x -
              𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖) =
          fun x ↦ ‖𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).indicator
              fun _ ↦ (1 : ℂ)) x -
            𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖ :=
        funext fun x ↦ by rw [ballFourierKernel_def]
      rw [heq]
      exact (hfB_int.continuous_fourier.sub hfU_int.continuous_fourier).norm
    have htri_int :
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
            ‖ballFourierKernel n (m : ℝ) x‖ ≤
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
              ‖ballFourierKernel n (m : ℝ) x -
                𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖) +
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε,
              ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖) := by
      have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖ballFourierKernel n (m : ℝ) x -
            𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖)
          (Metric.ball 0 ε) :=
        hcont_diff.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ε) |>.mono_set Metric.ball_subset_closedBall
      have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖dirichletSum (S m) (fun j ↦ circleExpTwoPi (-x.ofLp j))‖)
          (Metric.ball 0 ε) :=
        hcont_neg.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ε) |>.mono_set Metric.ball_subset_closedBall
      have hint0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖ballFourierKernel n (m : ℝ) x‖) (Metric.ball 0 ε) :=
        hcont_ker.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ε) |>.mono_set Metric.ball_subset_closedBall
      rw [← integral_add hint1 hint2]
      refine setIntegral_mono_on hint0 (hint1.add hint2) measurableSet_ball fun x _ ↦ ?_
      have h1 : ‖ballFourierKernel n (m : ℝ) x‖ ≤
          ‖ballFourierKernel n (m : ℝ) x -
            𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖ +
          ‖𝓕 ((latticeUnion (S m)).indicator fun _ ↦ (1 : ℂ)) x‖ :=
        norm_le_norm_sub_add _ _
      have h2 := norm_fourier_indicator_latticeUnion_le (S m) x
      linarith
    have hbig : C_big * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
        ∫ z : Fin n → Circle, ‖dirichletSum (S m) z‖ ∂TauCeti.haarProb (Fin n → Circle) := by
      dsimp only [C_big]
      linarith
    have hmin : min C_big C_small ≤ C_big := min_le_left _ _
    exact le_trans (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hm_pos.le _)) hbig
  · push Not at hm_large
    have h0_mem : (0 : Fin n → ℤ) ∈ S m := by
      rw [hS m 0]
      simp
    have hge1 := one_le_integral_norm_dirichletSum_of_zero_mem (S m) h0_mem
    have hm_pow_le : (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ M₀ ^ (((n : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow hm_pos.le hm_large.le hexp_nn
    have hsmall : C_small * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ 1 := by
      dsimp only [C_small]
      calc (M₀ ^ (((n : ℝ) - 1) / 2))⁻¹ * (m : ℝ) ^ (((n : ℝ) - 1) / 2)
          ≤ (M₀ ^ (((n : ℝ) - 1) / 2))⁻¹ * M₀ ^ (((n : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_left hm_pow_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hM₀_pos _).ne'
    have hmin : min C_big C_small ≤ C_small := min_le_right _ _
    exact le_trans (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hm_pos.le _))
      (hsmall.trans hge1)

/-- **Babenko's Two-Sided Spherical Polytorus Lebesgue Constant Theorem**: for every dimension
$n \ge 2$, there exist constants $0 < C_1 < C_2$ depending only on $n$ such that for all integers
$m \ge 1$,
$$C_1 m^{(n - 1) / 2} \le
  \int_{\mathbb{T}^n} \Bigl|\sum_{\alpha \in S_m} z^\alpha\Bigr| \, d\mu_{\mathbb{T}^n}(z) \le
  C_2 m^{(n - 1) / 2}.$$ -/
theorem babenko_spherical_lebesgue_bounds {n : ℕ} (hn : 2 ≤ n)
    (S : ℕ → Finset (Fin n → ℤ))
    (hS : ∀ m : ℕ, ∀ α : Fin n → ℤ, α ∈ S m ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
      ∀ m : ℕ, 1 ≤ m →
        C₁ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
          (∫ z : Fin n → Circle, ‖∑ α ∈ S m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
            ∂TauCeti.haarProb (Fin n → Circle)) ∧
        (∫ z : Fin n → Circle, ‖∑ α ∈ S m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin n → Circle)) ≤
          C₂ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  obtain ⟨C₁, hC₁_pos, hlow⟩ := exists_pos_le_integral_norm_sphericalDirichlet hn S hS
  set C_up : ℝ := 1 + 4 * Real.sqrt (n : ℝ) * (3 : ℝ) ^ (((n : ℝ) - 1) / 2)
  set C₂ : ℝ := max C_up (C₁ + 1)
  refine ⟨C₁, C₂, hC₁_pos, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun m hm ↦ ?_⟩
  refine ⟨hlow m hm, ?_⟩
  have hup := integral_norm_sphericalDirichlet_le hn hm (S m) (hS m)
  have hC_le : C_up ≤ C₂ := le_max_left _ _
  have hm_pow_nn : 0 ≤ (m : ℝ) ^ (((n : ℝ) - 1) / 2) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  exact hup.trans (mul_le_mul_of_nonneg_right hC_le hm_pow_nn)

end PaperLib.Fourier
