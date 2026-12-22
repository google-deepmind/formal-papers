module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Transformations, Analytic ODE Uniqueness, and Contiguous Relations

This module establishes analytic and algebraic transformation laws, local ODE uniqueness, and
contiguous relations for Gauss's ordinary hypergeometric function `₂F₁(a, b; c; z)`:

1. **Unit-value bridge and Euler integral variants**:
   - algebraic `tsum` formula `Hypergeometric.ordinaryHypergeometric_one_eq_tsum` at `1`;
   - complex interval-integral form `Complex.ordinaryHypergeometric_eq_euler_intervalIntegral`;
   - swapped-parameter real Euler integral `Real.ordinaryHypergeometric_eq_euler_integral_right`.
2. **Complex open rectangles, tube lemma, and analytic ODE uniqueness at `0`**:
   - open rectangle domain `Complex.complexRect` with openness, convexity, and preconnectedness;
   - tube lemma `Complex.exists_complexRect_subset_of_isOpen` and norm-bound specialization
     `Complex.exists_complexRect_norm_lt_one`;
   - regular-singular analytic ODE uniqueness `Complex.eq_zero_of_analytic_ode_zero` under the
     non-resonance condition `∀ n : ℕ, n * deriv P 0 + Q 0 ≠ 0`.
3. **Euler and Pfaff transformations**:
   - complex Euler transformation `Complex.ordinaryHypergeometric_euler_ball` on `‖z‖ < 1`;
   - complex and real Pfaff transformations `Complex.ordinaryHypergeometric_pfaff_ball` and
     `Real.ordinaryHypergeometric_pfaff_Ioo`.
4. **Quadratic and cubic transformations**:
   - Gauss/Kummer quadratic transformation `Complex.ordinaryHypergeometric_quad_two_mul` on
     `‖z‖ < 1` and `Real.ordinaryHypergeometric_quad_two_mul` on `|x| < 1`;
   - quadratic transformations `Complex.ordinaryHypergeometric_quad_half_add`,
     `Real.ordinaryHypergeometric_quad_half_add`,
     `Complex.ordinaryHypergeometric_quad_four_mul`, and
     `Real.ordinaryHypergeometric_quad_four_mul`;
   - Goursat's cubic transformation `Complex.ordinaryHypergeometric_cubic_four_add_five` and
     `Real.ordinaryHypergeometric_cubic_four_add_five`.
5. **Gauss contiguous relation for `(c - 1, c, c + 1)` and concrete witnesses**:
   - `Hypergeometric.ordinaryHypergeometric_contiguous_lower` over `[RCLike 𝕂]`;
   - concrete witnesses `Real.ordinaryHypergeometric_pfaff_Ioo_witness`,
     `Hypergeometric.ordinaryHypergeometric_contiguous_lower_witness_real`, and
     `Hypergeometric.ordinaryHypergeometric_contiguous_lower_witness_complex`.

## Main declarations

* `Hypergeometric.ordinaryHypergeometric_one_eq_tsum`,
  `Complex.ordinaryHypergeometric_eq_euler_intervalIntegral`,
  `Real.ordinaryHypergeometric_eq_euler_integral_right`.
* `Complex.complexRect`, `Complex.complexRect_def`, `Complex.mem_complexRect_iff`,
  `Complex.isOpen_complexRect`, `Complex.convex_complexRect`, `Complex.isPreconnected_complexRect`,
  `Complex.exists_complexRect_subset_of_isOpen`, `Complex.exists_complexRect_norm_lt_one`,
  `Complex.eq_zero_of_analytic_ode_zero`.
* `Complex.ordinaryHypergeometric_euler_ball`,
  `Complex.ordinaryHypergeometric_pfaff_ball`, `Real.ordinaryHypergeometric_pfaff_Ioo`.
* `Complex.ordinaryHypergeometric_quad_two_mul`, `Real.ordinaryHypergeometric_quad_two_mul`,
  `Complex.ordinaryHypergeometric_quad_half_add`, `Real.ordinaryHypergeometric_quad_half_add`,
  `Complex.ordinaryHypergeometric_quad_four_mul`, `Real.ordinaryHypergeometric_quad_four_mul`,
  `Complex.ordinaryHypergeometric_cubic_four_add_five`,
  `Real.ordinaryHypergeometric_cubic_four_add_five`.
* `Hypergeometric.ordinaryHypergeometric_contiguous_lower`,
  `Real.ordinaryHypergeometric_pfaff_Ioo_witness`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_lower_witness_real`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_lower_witness_complex`.

## References

* Cetin Hakimoglu-Brown, *On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper*,
  arXiv:2604.04799 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Unit-Value Bridge and Euler Integral Variants -/

namespace Hypergeometric

/-- Series expansion of `₂F₁ a b c 1` over an arbitrary topological `𝕂`-algebra `𝔸`. -/
theorem ordinaryHypergeometric_one_eq_tsum {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸]
    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) :
    ₂F₁ a b c (1 : 𝔸) = ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n • (1 : 𝔸) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [one_pow, ordinaryHypergeometricCoefficient]

end Hypergeometric

namespace Complex

/-- Complex Euler integral representation of `₂F₁(a, b; c; z)` in `intervalIntegral` form for
`‖z‖ < 1`, `0 < b.re`, and `0 < (c - b).re`. -/
theorem ordinaryHypergeometric_eq_euler_intervalIntegral {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    ₂F₁ a b c z =
      Gamma c / (Gamma b * Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  rw [ordinaryHypergeometric_eq_gamma_mul_betaIntegral hz hb hcb,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end Complex

namespace Real

/-- Real Euler integral representation of `₂F₁(a, b; c; x)` using the right parameter `b` for
`0 < b < c` and `|x| < 1`. -/
theorem ordinaryHypergeometric_eq_euler_integral_right {a b c x : ℝ} (hb : 0 < b)
    (hbc : b < c) (hx : |x| < 1) :
    ₂F₁ a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_euler_integral a hb hbc hx]

end Real

/-! ### 2. Complex Open Rectangles, Tube Lemma, and Analytic ODE Uniqueness at `0` -/

namespace Complex

/-- Open complex rectangle `{z : ℂ | x₀ < z.re ∧ z.re < x₁ ∧ -δ < z.im ∧ z.im < δ}`. -/
def complexRect (x₀ x₁ δ : ℝ) : Set ℂ :=
  {z : ℂ | x₀ < z.re ∧ z.re < x₁ ∧ -δ < z.im ∧ z.im < δ}

/-- Definitional expansion of `Complex.complexRect`. -/
theorem complexRect_def (x₀ x₁ δ : ℝ) :
    complexRect x₀ x₁ δ = {z : ℂ | x₀ < z.re ∧ z.re < x₁ ∧ -δ < z.im ∧ z.im < δ} := by
  rfl

/-- Membership characterization for `Complex.complexRect`. -/
@[simp, grind =]
theorem mem_complexRect_iff {x₀ x₁ δ : ℝ} {z : ℂ} :
    z ∈ complexRect x₀ x₁ δ ↔ x₀ < z.re ∧ z.re < x₁ ∧ -δ < z.im ∧ z.im < δ := by
  rfl

private lemma complexRect_eq_inter (x₀ x₁ δ : ℝ) :
    complexRect x₀ x₁ δ =
      ({z : ℂ | x₀ < z.re} ∩ {z : ℂ | z.re < x₁}) ∩
        ({z : ℂ | -δ < z.im} ∩ {z : ℂ | z.im < δ}) := by
  ext z; simp [complexRect_def, and_assoc]

/-- Every `Complex.complexRect` is open in `ℂ`. -/
theorem isOpen_complexRect (x₀ x₁ δ : ℝ) : IsOpen (complexRect x₀ x₁ δ) := by
  rw [complexRect_eq_inter]
  exact ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

/-- Every `Complex.complexRect` is convex over `ℝ`. -/
theorem convex_complexRect (x₀ x₁ δ : ℝ) : Convex ℝ (complexRect x₀ x₁ δ) := by
  rw [complexRect_eq_inter]
  exact ((convex_halfSpace_re_gt x₀).inter (convex_halfSpace_re_lt x₁)).inter
    ((convex_halfSpace_im_gt (-δ)).inter (convex_halfSpace_im_lt δ))

/-- Every `Complex.complexRect` is preconnected. -/
theorem isPreconnected_complexRect (x₀ x₁ δ : ℝ) : IsPreconnected (complexRect x₀ x₁ δ) :=
  (convex_complexRect x₀ x₁ δ).isPreconnected

/-- Tube lemma for open sets containing a compact real segment: if `a ≤ b` and an open set
`S ⊆ ℂ` contains `[a, b]` on the real axis, then `complexRect (a - δ) (b + δ) δ ⊆ S` for some
`δ > 0`. -/
theorem exists_complexRect_subset_of_isOpen {a b : ℝ} (hab : a ≤ b) {S : Set ℂ}
    (hS : IsOpen S) (hsub : ∀ t ∈ Icc a b, (t : ℂ) ∈ S) :
    ∃ δ > 0, complexRect (a - δ) (b + δ) δ ⊆ S := by
  have hcomp : IsCompact ((ofReal : ℝ → ℂ) '' Icc a b) := isCompact_Icc.image continuous_ofReal
  obtain ⟨r, hr, hrsub⟩ := hcomp.exists_thickening_subset_open hS (by
    rintro z ⟨t, ht, rfl⟩; exact hsub t ht)
  refine ⟨r / 2, half_pos hr, fun z hz ↦ hrsub (Metric.mem_thickening_iff.mpr ?_)⟩
  rw [mem_complexRect_iff] at hz
  set t₀ : ℝ := max a (min z.re b)
  have ht₀_mem : t₀ ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hre_dist : |z.re - t₀| < r / 2 := by
    rw [abs_lt]
    rcases le_total z.re a with hza | haz
    · have ht₀ : t₀ = a := max_eq_left (min_le_of_left_le hza)
      rw [ht₀]; constructor <;> linarith [hz.1]
    · rcases le_total z.re b with hzb | hbz
      · have ht₀ : t₀ = z.re := by simp [t₀, min_eq_left hzb, max_eq_right haz]
        rw [ht₀, sub_self]; constructor <;> linarith [hr]
      · have ht₀ : t₀ = b := by simp [t₀, min_eq_right hbz, max_eq_right hab]
        rw [ht₀]; constructor <;> linarith [hz.2.1]
  have him_dist : |z.im| < r / 2 := abs_lt.mpr ⟨hz.2.2.1, hz.2.2.2⟩
  refine ⟨(t₀ : ℂ), ⟨t₀, ht₀_mem, rfl⟩, ?_⟩
  calc dist z (t₀ : ℂ) = ‖z - (t₀ : ℂ)‖ := dist_eq_norm z (t₀ : ℂ)
    _ ≤ |(z - (t₀ : ℂ)).re| + |(z - (t₀ : ℂ)).im| := norm_le_abs_re_add_abs_im _
    _ = |z.re - t₀| + |z.im| := by simp
    _ < r / 2 + r / 2 := add_lt_add hre_dist him_dist
    _ = r := add_halves r

/-- Tube lemma specialization for strict unit-norm bounds: if `a ≤ b` and `f : ℂ → ℂ` is
continuous at every point of `[a, b]` with `‖f t‖ < 1` on `[a, b]`, then `‖f z‖ < 1` on some
open rectangle `complexRect (a - δ) (b + δ) δ` with `δ > 0`. -/
theorem exists_complexRect_norm_lt_one {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ}
    (hf : ∀ t ∈ Icc a b, ContinuousAt f (t : ℂ)) (hnorm : ∀ t ∈ Icc a b, ‖f t‖ < 1) :
    ∃ δ > 0, ∀ z ∈ complexRect (a - δ) (b + δ) δ, ‖f z‖ < 1 := by
  obtain ⟨δ, hδ, hsub⟩ := exists_complexRect_subset_of_isOpen hab
    (isOpen_interior (s := {z : ℂ | ‖f z‖ < 1})) fun t ht ↦
      mem_interior_iff_mem_nhds.mpr ((hf t ht).norm.eventually_lt continuousAt_const (hnorm t ht))
  exact ⟨δ, hδ, fun z hz ↦ interior_subset (hsub hz)⟩

/-- **Analytic ODE uniqueness at `0`**: if `P, Q, R, y : ℂ → ℂ` are analytic at `0` with
`P 0 = 0`, `∀ n : ℕ, n * deriv P 0 + Q 0 ≠ 0`, `y 0 = 0`, and
`P z * y''(z) + Q z * y'(z) + R z * y(z) = 0` near `0`, then `y` vanishes identically near `0`. -/
theorem eq_zero_of_analytic_ode_zero {P Q R y : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0)
    (hy : AnalyticAt ℂ y 0) (hP0 : P 0 = 0)
    (hind : ∀ n : ℕ, (n : ℂ) * deriv P 0 + Q 0 ≠ 0) (hy0 : y 0 = 0)
    (hode : ∀ᶠ z in 𝓝 0, P z * deriv (deriv y) z + Q z * deriv y z + R z * y z = 0) :
    ∀ᶠ z in 𝓝 0, y z = 0 := by
  by_contra hny
  obtain ⟨n, g, hg_an, hg0, hy_eq⟩ := hy.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hny
  have hn_ne : n ≠ 0 := by
    rintro rfl
    have hval : y 0 = g 0 := by simpa using hy_eq.self_of_nhds
    exact hg0 (hval.symm.trans hy0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  simp only [sub_zero, smul_eq_mul] at hy_eq
  let P₁ : ℂ → ℂ := dslope P 0
  have hP₁_eq : ∀ z, z * P₁ z = P z := fun z ↦ by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hP0 z
  have hP₁_cont : ContinuousAt P₁ 0 := continuousAt_dslope_same.mpr hP.differentiableAt
  have hP₁0 : P₁ 0 = deriv P 0 := dslope_same P 0
  have hg_ev : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ g z := hg_an.eventually_analyticAt
  have hy_d1 : deriv y =ᶠ[𝓝 0] fun z ↦
      ((m : ℂ) + 1) * z ^ m * g z + z ^ (m + 1) * deriv g z := by
    filter_upwards [eventually_eventually_nhds.mpr hy_eq, hg_ev] with z hz hgz
    have hdz : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) * g w)
        (((m : ℂ) + 1) * z ^ m * g z + z ^ (m + 1) * deriv g z) z := by
      simpa using (hasDerivAt_pow (m + 1) z).fun_mul hgz.differentiableAt.hasDerivAt
    rw [EventuallyEq.deriv_eq hz, hdz.deriv]
  have hy_d2 : deriv (deriv y) =ᶠ[𝓝 0] fun z ↦
      ((m : ℂ) + 1) * ((m : ℂ) * z ^ (m - 1) * g z + z ^ m * deriv g z) +
        (((m : ℂ) + 1) * z ^ m * deriv g z + z ^ (m + 1) * deriv (deriv g) z) := by
    filter_upwards [eventually_eventually_nhds.mpr hy_d1, hg_ev] with z hz hgz
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ m * g w)
        ((m : ℂ) * z ^ (m - 1) * g z + z ^ m * deriv g z) z :=
      (hasDerivAt_pow m z).fun_mul hgz.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) * deriv g w)
        (((m : ℂ) + 1) * z ^ m * deriv g z + z ^ (m + 1) * deriv (deriv g) z) z := by
      simpa using (hasDerivAt_pow (m + 1) z).fun_mul hgz.deriv.differentiableAt.hasDerivAt
    have hfn : (fun i : ℂ ↦ ((m : ℂ) + 1) * (i ^ m * g i) + i ^ (m + 1) * deriv g i) =
        fun x ↦ ((m : ℂ) + 1) * x ^ m * g x + x ^ (m + 1) * deriv g x := funext fun _ ↦ by ring
    rw [EventuallyEq.deriv_eq hz, ← hfn, ((h1.const_mul ((m : ℂ) + 1)).fun_add h2).deriv]
  let F : ℂ → ℂ := fun z ↦
    P₁ z * (((m : ℂ) + 1) * (m : ℂ) * g z + 2 * ((m : ℂ) + 1) * z * deriv g z +
        z ^ 2 * deriv (deriv g) z) +
      Q z * (((m : ℂ) + 1) * g z + z * deriv g z) + z * R z * g z
  have hF_zero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hode.and (hy_eq.and (hy_d1.and hy_d2))),
      self_mem_nhdsWithin] with z ⟨hodez, hyz, hy1z, hy2z⟩ hz0
    have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
    have hm_pow : (m : ℂ) * z * z ^ (m - 1) = (m : ℂ) * z ^ m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ']
    have hfac : P z * deriv (deriv y) z + Q z * deriv y z + R z * y z = z ^ m * F z := by
      rw [← hP₁_eq z, hyz, hy1z, hy2z, Nat.succ_eq_add_one, pow_succ']
      dsimp only [F]
      linear_combination P₁ z * ((m : ℂ) + 1) * g z * hm_pow
    rw [hodez] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left hzm_ne
  have hF_cont : ContinuousAt F 0 := by
    refine ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_
    · refine hP₁_cont.mul (((continuousAt_const.mul hg_an.continuousAt).add
        ((continuousAt_const.mul continuousAt_id).mul hg_an.deriv.continuousAt)).add
        ((continuousAt_id.pow 2).mul hg_an.deriv.deriv.continuousAt))
    · refine hQ.continuousAt.mul ((continuousAt_const.mul hg_an.continuousAt).add
        (continuousAt_id.mul hg_an.deriv.continuousAt))
    · exact (continuousAt_id.mul hR.continuousAt).mul hg_an.continuousAt
  have hF0 : F 0 = 0 :=
    tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hF_zero.mono fun z hz ↦ hz.symm))
  have hF0_val : F 0 = ((m : ℂ) * deriv P 0 + Q 0) * (((m : ℂ) + 1) * g 0) := by
    simp only [F, hP₁0, zero_mul, zero_pow two_ne_zero, add_zero, mul_zero]; ring
  rw [hF0_val] at hF0
  have hm1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rcases mul_eq_zero.mp hF0 with hind_m | hmg
  · exact hind m hind_m
  · exact hg0 ((mul_eq_zero.mp hmg).resolve_left hm1_ne)

end Complex

/-! ### 3. Internal ODE-Pullback and Real-Embedding Helpers -/

section PullbackHelpers

open Complex

private lemma mem_slitPlane_one_sub {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using hw)

private lemma analyticOnNhd_one_sub_cpow {U : Set ℂ} (p : ℂ)
    (h : ∀ z ∈ U, 1 - z ∈ slitPlane) :
    AnalyticOnNhd ℂ (fun z ↦ (1 - z) ^ p) U := fun z hz ↦
  (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (h z hz)

private lemma analyticOnNhd_one_sub_mul_cpow {U : Set ℂ} (α p : ℂ)
    (h : ∀ z ∈ U, 1 - α * z ∈ slitPlane) :
    AnalyticOnNhd ℂ (fun z ↦ (1 - α * z) ^ p) U := fun z hz ↦
  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (h z hz)

private lemma hasDerivAt_one_sub_mul_cpow {α p z : ℂ} (hz : 1 - α * z ∈ slitPlane) :
    HasDerivAt (fun w ↦ (1 - α * w) ^ p) (-α * p / (1 - α * z) * (1 - α * z) ^ p) z := by
  have hne : 1 - α * z ≠ 0 := slitPlane_ne_zero hz
  have hcpow : (1 - α * z) ^ (p - 1) = (1 - α * z) ^ p / (1 - α * z) := by
    rw [cpow_sub _ _ hne, cpow_one]
  refine ((((hasDerivAt_id z).const_mul α).const_sub 1).cpow_const (c := p) hz).congr_deriv ?_
  simp only [id_eq, mul_one]; rw [hcpow]; field_simp [hne]

private lemma deriv_one_sub_mul_cpow_eq {α p z : ℂ} (hz : 1 - α * z ∈ slitPlane) :
    deriv (fun w ↦ (1 - α * w) ^ p) z = -α * p / (1 - α * z) * (1 - α * z) ^ p :=
  (hasDerivAt_one_sub_mul_cpow hz).deriv

private lemma deriv_deriv_one_sub_mul_cpow_eq {α p z : ℂ} (hz : 1 - α * z ∈ slitPlane) :
    deriv (deriv (fun w ↦ (1 - α * w) ^ p)) z =
      α ^ 2 * p * (p - 1) / (1 - α * z) ^ 2 * (1 - α * z) ^ p := by
  have hopen : IsOpen {w : ℂ | 1 - α * w ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hev : deriv (fun w ↦ (1 - α * w) ^ p) =ᶠ[𝓝 z]
      fun w ↦ -α * p / (1 - α * w) * (1 - α * w) ^ p :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦ deriv_one_sub_mul_cpow_eq hw
  have hne : 1 - α * z ≠ 0 := slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w ↦ -α * p / (1 - α * w))
      (-α ^ 2 * p / (1 - α * z) ^ 2) z := by
    refine ((hasDerivAt_const z (-α * p)).fun_div
      (((hasDerivAt_id z).const_mul α).const_sub 1) hne).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_sub, mul_neg, neg_neg, mul_one]; ring
  rw [hev.deriv_eq, (h1.fun_mul (hasDerivAt_one_sub_mul_cpow hz)).deriv]
  field_simp [hne]; ring

private lemma deriv_deriv_eq_of_hasDerivAt {U : Set ℂ} (hUo : IsOpen U) {f f₁ : ℂ → ℂ}
    (hf₁ : ∀ w ∈ U, HasDerivAt f (f₁ w) w) {z f₂ : ℂ} (hz : z ∈ U)
    (hf₂ : HasDerivAt f₁ f₂ z) :
    deriv f z = f₁ z ∧ deriv (deriv f) z = f₂ := by
  have hev : deriv f =ᶠ[𝓝 z] f₁ :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hf₁ w hw).deriv
  exact ⟨(hf₁ z hz).deriv, by rw [hev.deriv_eq, hf₂.deriv]⟩

private lemma ordinaryHypergeometric_eq_mul_comp_of_ode {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {a b c A B C : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (hC : ∀ n : ℕ, C + n ≠ 0)
    {M phi : ℂ → ℂ} (hM : AnalyticOnNhd ℂ M U) (hphi : AnalyticOnNhd ℂ phi U)
    (hM0 : M 0 = 1) (hphi0 : phi 0 = 0)
    (hzU : ∀ z ∈ U, ‖z‖ < 1) (hphiU : ∀ z ∈ U, ‖phi z‖ < 1)
    (hode : ∀ z ∈ U, ∃ κ : ℂ,
      z * (1 - z) * M z * (deriv phi z) ^ 2 = κ * (phi z * (1 - phi z)) ∧
      z * (1 - z) * (2 * deriv M z * deriv phi z + M z * deriv (deriv phi) z) +
        (c - (a + b + 1) * z) * M z * deriv phi z = κ * (C - (A + B + 1) * phi z) ∧
      z * (1 - z) * deriv (deriv M) z + (c - (a + b + 1) * z) * deriv M z - a * b * M z =
        κ * -(A * B)) :
    ∀ z ∈ U, ₂F₁ a b c z = M z * ₂F₁ A B C (phi z) := by
  let y₁ : ℂ → ℂ := ₂F₁ a b c
  let g : ℂ → ℂ := ₂F₁ A B C
  let y₂ : ℂ → ℂ := fun z ↦ M z * g (phi z)
  let y : ℂ → ℂ := fun z ↦ y₁ z - y₂ z
  have hy₁_an : AnalyticOnNhd ℂ y₁ U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).mono fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hzU z hz
  have hg_ball : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ A B C
  have hgphi_an : AnalyticOnNhd ℂ (fun z ↦ g (phi z)) U := fun z hz ↦
    (hg_ball (phi z) (by simpa [Metric.mem_ball, dist_zero_right] using hphiU z hz)).comp
      (hphi z hz)
  have hy₂_an : AnalyticOnNhd ℂ y₂ U := hM.mul hgphi_an
  have hy_an : AnalyticOnNhd ℂ y U := hy₁_an.sub hy₂_an
  have hy₂_d1 : ∀ z ∈ U, HasDerivAt y₂
      (deriv M z * g (phi z) + M z * (deriv g (phi z) * deriv phi z)) z := fun z hz ↦ by
    have hgphi_d : HasDerivAt (fun w ↦ g (phi w)) (deriv g (phi z) * deriv phi z) z :=
      (hg_ball (phi z) (by simpa [Metric.mem_ball, dist_zero_right] using hphiU z hz)
        ).differentiableAt.hasDerivAt.comp z (hphi z hz).differentiableAt.hasDerivAt
    exact (hM z hz).differentiableAt.hasDerivAt.fun_mul hgphi_d
  have hy₂_ode : ∀ z ∈ U,
      z * (1 - z) * deriv (deriv y₂) z + (c - (a + b + 1) * z) * deriv y₂ z - a * b * y₂ z = 0 := by
    intro z hz
    have hM_d1 : AnalyticAt ℂ (deriv M) z := (hM z hz).deriv
    have hphi_d1 : AnalyticAt ℂ (deriv phi) z := (hphi z hz).deriv
    have hg_at : AnalyticAt ℂ g (phi z) :=
      hg_ball (phi z) (by simpa [Metric.mem_ball, dist_zero_right] using hphiU z hz)
    have hg1_d : HasDerivAt (fun w ↦ deriv g (phi w))
        (deriv (deriv g) (phi z) * deriv phi z) z :=
      hg_at.deriv.differentiableAt.hasDerivAt.comp z (hphi z hz).differentiableAt.hasDerivAt
    have hg0_d : HasDerivAt (fun w ↦ g (phi w)) (deriv g (phi z) * deriv phi z) z :=
      hg_at.differentiableAt.hasDerivAt.comp z (hphi z hz).differentiableAt.hasDerivAt
    have hd1_ev : deriv y₂ =ᶠ[𝓝 z]
        fun w ↦ deriv M w * g (phi w) + M w * (deriv g (phi w) * deriv phi w) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ (hy₂_d1 w hw).deriv
    have hd2_at : HasDerivAt (fun w ↦ deriv M w * g (phi w) + M w * (deriv g (phi w) * deriv phi w))
        ((deriv (deriv M) z * g (phi z) + deriv M z * (deriv g (phi z) * deriv phi z)) +
          (deriv M z * (deriv g (phi z) * deriv phi z) +
            M z * (deriv (deriv g) (phi z) * deriv phi z * deriv phi z +
              deriv g (phi z) * deriv (deriv phi) z))) z :=
      (hM_d1.differentiableAt.hasDerivAt.fun_mul hg0_d).add
        ((hM z hz).differentiableAt.hasDerivAt.fun_mul
          (hg1_d.fun_mul hphi_d1.differentiableAt.hasDerivAt))
    have hy₂_d2 : deriv (deriv y₂) z =
        deriv (deriv M) z * g (phi z) +
          (2 * deriv M z * deriv phi z + M z * deriv (deriv phi) z) * deriv g (phi z) +
          M z * (deriv phi z) ^ 2 * deriv (deriv g) (phi z) := by
      rw [hd1_ev.deriv_eq, hd2_at.deriv]; ring
    rw [hy₂_d2, (hy₂_d1 z hz).deriv]
    obtain ⟨κ, hκ₁, hκ₂, hκ₃⟩ := hode z hz
    have hg_ode := ordinaryHypergeometric_ode A B hC (hphiU z hz)
    change phi z * (1 - phi z) * deriv (deriv g) (phi z) +
        (C - (A + B + 1) * phi z) * deriv g (phi z) - A * B * g (phi z) = 0 at hg_ode
    dsimp only [y₂]
    linear_combination deriv (deriv g) (phi z) * hκ₁ + deriv g (phi z) * hκ₂ + g (phi z) * hκ₃ +
      κ * hg_ode
  have hy_ode : ∀ᶠ z in 𝓝 (0 : ℂ),
      z * (1 - z) * deriv (deriv y) z + (c - (a + b + 1) * z) * deriv y z - a * b * y z = 0 := by
    filter_upwards [hUo.mem_nhds h0] with z hz
    have hev1 : deriv y =ᶠ[𝓝 z] fun w ↦ deriv y₁ w - deriv y₂ w := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      exact ((hy₁_an w hw).differentiableAt.hasDerivAt.sub
        (hy₂_an w hw).differentiableAt.hasDerivAt).deriv
    have hy_d2 : deriv (deriv y) z = deriv (deriv y₁) z - deriv (deriv y₂) z := by
      rw [hev1.deriv_eq]
      exact ((hy₁_an z hz).deriv.differentiableAt.hasDerivAt.sub
        (hy₂_an z hz).deriv.differentiableAt.hasDerivAt).deriv
    have hy_d1 : deriv y z = deriv y₁ z - deriv y₂ z :=
      ((hy₁_an z hz).differentiableAt.hasDerivAt.sub
        (hy₂_an z hz).differentiableAt.hasDerivAt).deriv
    rw [hy_d2, hy_d1]
    have h1 := ordinaryHypergeometric_ode a b hc (hzU z hz)
    have h2 := hy₂_ode z hz
    dsimp only [y, y₁] at h1 ⊢
    linear_combination h1 - h2
  have hP0' : deriv (fun z : ℂ ↦ z * (1 - z)) 0 = 1 := by
    have h := (hasDerivAt_id (0 : ℂ)).fun_mul ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    simpa using h.deriv
  have hy_ev0 : ∀ᶠ z in 𝓝 (0 : ℂ), y z = 0 := by
    refine eq_zero_of_analytic_ode_zero (P := fun z ↦ z * (1 - z))
      (Q := fun z ↦ c - (a + b + 1) * z) (R := fun _ ↦ -(a * b))
      (by fun_prop) (by fun_prop) (by fun_prop) (hy_an 0 h0) (by simp)
      (fun n ↦ by simpa [hP0', add_comm] using hc n)
      (by simp [y, y₁, y₂, g, hM0, hphi0]) ?_
    filter_upwards [hy_ode] with z hz
    linear_combination hz
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), y₁ z = y₂ z :=
    (hy_ev0.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ sub_eq_zero.mp hz
  exact hy₁_an.eqOn_of_preconnected_of_frequently_eq hy₂_an hUc h0 hfreq

private lemma ordinaryHypergeometric_eq_one_sub_mul_cpow_comp_of_ode {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {a b c A B C α p : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) (hC : ∀ n : ℕ, C + n ≠ 0)
    (hM_slit : ∀ z ∈ U, 1 - α * z ∈ slitPlane)
    {phi : ℂ → ℂ} (hphi : AnalyticOnNhd ℂ phi U) (hphi0 : phi 0 = 0)
    (hzU : ∀ z ∈ U, ‖z‖ < 1) (hphiU : ∀ z ∈ U, ‖phi z‖ < 1)
    (hode : ∀ z ∈ U, ∃ κ₀ : ℂ,
      z * (1 - z) * (deriv phi z) ^ 2 = κ₀ * (phi z * (1 - phi z)) ∧
      z * (1 - z) * (2 * (-α * p / (1 - α * z)) * deriv phi z + deriv (deriv phi) z) +
        (c - (a + b + 1) * z) * deriv phi z = κ₀ * (C - (A + B + 1) * phi z) ∧
      z * (1 - z) * (α ^ 2 * p * (p - 1) / (1 - α * z) ^ 2) +
        (c - (a + b + 1) * z) * (-α * p / (1 - α * z)) - a * b = κ₀ * -(A * B)) :
    ∀ z ∈ U, ₂F₁ a b c z = (1 - α * z) ^ p * ₂F₁ A B C (phi z) := by
  refine ordinaryHypergeometric_eq_mul_comp_of_ode hUo hUc h0 hc hC
    (analyticOnNhd_one_sub_mul_cpow α p hM_slit) hphi (by simp) hphi0 hzU hphiU fun z hz ↦ ?_
  obtain ⟨κ₀, h1, h2, h3⟩ := hode z hz
  have hM1 : deriv (fun w ↦ (1 - α * w) ^ p) z = -α * p / (1 - α * z) * (1 - α * z) ^ p :=
    deriv_one_sub_mul_cpow_eq (hM_slit z hz)
  have hM2 : deriv (deriv (fun w ↦ (1 - α * w) ^ p)) z =
      α ^ 2 * p * (p - 1) / (1 - α * z) ^ 2 * (1 - α * z) ^ p :=
    deriv_deriv_one_sub_mul_cpow_eq (hM_slit z hz)
  refine ⟨κ₀ * (1 - α * z) ^ p, ?_, ?_, ?_⟩
  · linear_combination (1 - α * z) ^ p * h1
  · rw [hM1]; linear_combination (1 - α * z) ^ p * h2
  · rw [hM1, hM2]; linear_combination (1 - α * z) ^ p * h3

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, ofReal_ascPochhammer_eval]

private lemma ofReal_add_natCast_ne_zero {r : ℝ} (hr : ∀ n : ℕ, r + n ≠ 0) :
    ∀ n : ℕ, (r : ℂ) + n ≠ 0 := fun n h ↦
  hr n (Complex.ofReal_inj.mp (by push_cast; exact h))

private lemma isOpen_norm_slitPlane_quot (α : ℝ) {num den : ℂ → ℂ}
    (hnum : Continuous num) (hden : Continuous den)
    (hden_ne : ∀ w : ℂ, 1 - (α : ℂ) * w ∈ slitPlane → den w ≠ 0) :
    IsOpen {w : ℂ | ‖w‖ < 1 ∧ 1 - (α : ℂ) * w ∈ slitPlane ∧ ‖num w / den w‖ < 1} := by
  have h1 : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {w : ℂ | 1 - (α : ℂ) * w ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hcont : ContinuousOn (fun w ↦ num w / den w) {w : ℂ | 1 - (α : ℂ) * w ∈ slitPlane} :=
    hnum.continuousOn.div hden.continuousOn hden_ne
  have heq : {w : ℂ | ‖w‖ < 1 ∧ 1 - (α : ℂ) * w ∈ slitPlane ∧ ‖num w / den w‖ < 1} =
      ({w : ℂ | ‖w‖ < 1} ∩ {w : ℂ | 1 - (α : ℂ) * w ∈ slitPlane}) ∩
        ({w : ℂ | 1 - (α : ℂ) * w ∈ slitPlane} ∩
          (fun w ↦ num w / den w) ⁻¹' {z : ℂ | ‖z‖ < 1}) := by
    ext w; simp [and_assoc]
  rw [heq]
  exact (h1.inter h2).inter
    (hcont.isOpen_inter_preimage h2 (isOpen_lt continuous_norm continuous_const))

private lemma exists_open_preconnected_mem_zero_ofReal {x : ℝ} {S : Set ℂ} (hS : IsOpen S)
    (hsub : ∀ t ∈ Icc (min 0 x) (max 0 x), (t : ℂ) ∈ S) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧ (x : ℂ) ∈ U ∧ U ⊆ S := by
  obtain ⟨δ, hδ, hrect⟩ :=
    exists_complexRect_subset_of_isOpen (min_le_max : min 0 x ≤ max 0 x) hS hsub
  refine ⟨complexRect (min 0 x - δ) (max 0 x + δ) δ, isOpen_complexRect _ _ _,
    isPreconnected_complexRect _ _ _, ?_, ?_, hrect⟩ <;>
    simp only [mem_complexRect_iff, zero_re, zero_im, ofReal_re, ofReal_im] <;>
    refine ⟨?_, ?_, by linarith, by linarith⟩ <;>
    linarith [min_le_left (0 : ℝ) x, min_le_right (0 : ℝ) x, le_max_left (0 : ℝ) x,
      le_max_right (0 : ℝ) x]

end PullbackHelpers

/-! ### 4. Euler, Pfaff, Quadratic, and Cubic Hypergeometric Transformations -/

namespace Complex

/-- **Complex Euler transformation**: for `‖z‖ < 1` and `c + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; c; z) = (1 - z) ^ (c - a - b) * ₂F₁(c - a, c - b; c; z)`. -/
theorem ordinaryHypergeometric_euler_ball (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c z := by
  have h := ordinaryHypergeometric_eq_one_sub_mul_cpow_comp_of_ode
    (a := a) (b := b) (c := c) (A := c - a) (B := c - b) (C := c) (α := 1) (p := c - a - b)
    Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    hc hc (fun w hw ↦ by
      simpa using mem_slitPlane_one_sub (by simpa [Metric.mem_ball, dist_zero_right] using hw))
    analyticOnNhd_id rfl (fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw)
    (fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw)
    (fun w hw ↦ by
      have h1w : 1 - w ≠ 0 := slitPlane_ne_zero
        (mem_slitPlane_one_sub (by simpa [Metric.mem_ball, dist_zero_right] using hw))
      refine ⟨1, by simp [deriv_id''], ?_, ?_⟩
      · simp only [deriv_id'', deriv_const']; field_simp [h1w]; ring
      · field_simp [h1w]; ring)
    z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  simpa only [one_mul] using h

private lemma pfaff_norm_lt_one_iff {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z / (z - 1)‖ < 1 ↔ z.re < 1 / 2 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz
  have hsq : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, sub_re, sub_im,
      one_re, one_im, sub_zero]
    ring
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg z) (norm_nonneg _),
    hsq]
  constructor <;> intro h <;> linarith

/-- **Complex Pfaff transformation**: for `‖z‖ < 1`, `‖z / (z - 1)‖ < 1`, and `c + n ≠ 0`
(`∀ n : ℕ`), `₂F₁(a, b; c; z) = (1 - z) ^ (-a) * ₂F₁(a, c - b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_pfaff_ball (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1 / 2}
  have hUo : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt (1 / 2))).isPreconnected
  have h0 : (0 : ℂ) ∈ U := ⟨Metric.mem_ball_self zero_lt_one, by norm_num⟩
  have hzU : z ∈ U := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
    (pfaff_norm_lt_one_iff hz).mp hz'⟩
  have hw_ball : ∀ w ∈ U, ‖w‖ < 1 := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hw.1
  have hphi_ne : ∀ w ∈ U, w - 1 ≠ 0 := fun w hw ↦ sub_ne_zero.mpr fun h ↦ by
    have := hw_ball w hw; simp [h] at this
  have hphi_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ w / (w - 1)) U := fun w hw ↦
    analyticAt_id.div (analyticAt_id.sub analyticAt_const) (hphi_ne w hw)
  have h := ordinaryHypergeometric_eq_one_sub_mul_cpow_comp_of_ode
    (a := a) (b := b) (c := c) (A := a) (B := c - b) (C := c) (α := 1) (p := -a)
    hUo hUc h0 hc hc (fun w hw ↦ by simpa using mem_slitPlane_one_sub (hw_ball w hw))
    hphi_an (by simp) hw_ball (fun w hw ↦ (pfaff_norm_lt_one_iff (hw_ball w hw)).mpr hw.2)
    (fun w hw ↦ by
      have h1w_ne : 1 - w ≠ 0 := slitPlane_ne_zero (mem_slitPlane_one_sub (hw_ball w hw))
      have hphi_d1 : ∀ u ∈ U, HasDerivAt (fun t : ℂ ↦ t / (t - 1)) (-1 / (1 - u) ^ 2) u :=
          fun u hu ↦ by
        refine ((hasDerivAt_id u).fun_div ((hasDerivAt_id u).sub_const 1)
          (hphi_ne u hu)).congr_deriv ?_
        have h1u : 1 - u ≠ 0 := slitPlane_ne_zero (mem_slitPlane_one_sub (hw_ball u hu))
        simp only [id_eq]; rw [show u - 1 = -(1 - u) by ring]; field_simp [h1u]; ring
      have hphi_d2 : HasDerivAt (fun u : ℂ ↦ -1 / (1 - u) ^ 2) (-2 / (1 - w) ^ 3) w := by
        refine ((hasDerivAt_const w (-1 : ℂ)).fun_div
          (((hasDerivAt_id' w).const_sub 1).fun_pow 2) (pow_ne_zero 2 h1w_ne)).congr_deriv ?_
        simp only [zero_mul, zero_sub]; field_simp [h1w_ne]; ring
      obtain ⟨hphi1, hphi2⟩ := deriv_deriv_eq_of_hasDerivAt hUo hphi_d1 hw hphi_d2
      refine ⟨-(1 - w)⁻¹, ?_, ?_, ?_⟩
      · rw [hphi1, show w - 1 = -(1 - w) by ring]; field_simp [h1w_ne]; ring
      · rw [hphi1, hphi2, show w - 1 = -(1 - w) by ring]; field_simp [h1w_ne]; ring
      · field_simp [h1w_ne]; ring)
    z hzU
  simpa only [one_mul] using h

end Complex

namespace Real

/-- **Real Pfaff transformation**: for `-1 < x < 1 / 2` and `c + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; c; x) = (1 - x) ^ (-a) * ₂F₁(a, c - b; c; x / (x - 1))`. -/
theorem ordinaryHypergeometric_pfaff_Ioo (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx0 : -1 < x) (hx1 : x < 1 / 2) :
    ₂F₁ a b c x = (1 - x) ^ (-a) * ₂F₁ a (c - b) c (x / (x - 1)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hx'_norm : ‖(x : ℂ) / ((x : ℂ) - 1)‖ < 1 := by
    have hcast : (x : ℂ) / ((x : ℂ) - 1) = (((x / (x - 1) : ℝ) : ℂ)) := by push_cast; rfl
    have h1x : 0 < 1 - x := by linarith
    have habs1 : |x - 1| = 1 - x := by rw [abs_of_neg (by linarith)]; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, habs1, div_lt_one h1x, abs_lt]
    constructor <;> linarith
  have hC := Complex.ordinaryHypergeometric_pfaff_ball (a : ℂ) (b : ℂ)
    (ofReal_add_natCast_ne_zero hc) hx_norm hx'_norm
  rw [← Complex.ofReal_inj]
  push_cast [ofReal_ordinaryHypergeometric, Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x)]
  exact hC

end Real

namespace Complex

/-- **Complex quadratic transformation (`c = 2 * b`)**: for `‖z‖ < 1`, `2 * b + n ≠ 0`, and
`b + 1 / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; 2b; z) = (1 - z)^(b - a) * (1 - z/2)^(a - 2b) *`
`₂F₁(b - a/2, b + (1 - a)/2; b + 1/2; z^2 / (2 - z)^2)`. -/
theorem ordinaryHypergeometric_quad_two_mul {a b z : ℂ}
    (hb : ∀ n : ℕ, 2 * b + n ≠ 0) (hb' : ∀ n : ℕ, b + 1 / 2 + n ≠ 0) (hz : ‖z‖ < 1) :
    ₂F₁ a b (2 * b) z =
      (1 - z) ^ (b - a) * (1 - z / 2) ^ (a - 2 * b) *
        ₂F₁ (b - a / 2) (b + (1 - a) / 2) (b + 1 / 2) (z ^ 2 / (2 - z) ^ 2) := by
  have hw_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖w‖ < 1 := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw_half : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - (1 / 2 : ℂ) * w ∈ slitPlane := fun w hw ↦ by
    refine mem_slitPlane_one_sub ?_
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [hw_ball w hw]
  have h2w_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 2 - w ≠ 0 := fun w hw h ↦ by
    have hw2 : w = 2 := by linear_combination -h
    have : ‖w‖ < 1 := hw_ball w hw
    rw [hw2] at this; norm_num at this
  have hphi_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖w ^ 2 / (2 - w) ^ 2‖ < 1 := fun w hw ↦ by
    have hwn := hw_ball w hw
    have htri := norm_sub_norm_le (2 : ℂ) w
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    have hlt : ‖w‖ < ‖2 - w‖ := by linarith
    have hquot : ‖w / (2 - w)‖ < 1 := by
      rw [norm_div]; exact (div_lt_one ((norm_nonneg w).trans_lt hlt)).mpr hlt
    simpa [div_pow, norm_pow] using pow_lt_one₀ (norm_nonneg _) hquot two_ne_zero
  let M₁ : ℂ → ℂ := fun w ↦ (1 - w) ^ (b - a)
  let M₂ : ℂ → ℂ := fun w ↦ (1 - (1 / 2 : ℂ) * w) ^ (a - 2 * b)
  let M : ℂ → ℂ := fun w ↦ M₁ w * M₂ w
  let psi : ℂ → ℂ := fun w ↦ w ^ 2 / (2 - w) ^ 2
  have hM_an : AnalyticOnNhd ℂ M (Metric.ball 0 1) :=
    (analyticOnNhd_one_sub_cpow (b - a) fun w hw ↦ mem_slitPlane_one_sub (hw_ball w hw)).mul
      (analyticOnNhd_one_sub_mul_cpow (1 / 2) (a - 2 * b) hw_half)
  have hphi_an : AnalyticOnNhd ℂ psi (Metric.ball 0 1) := fun w hw ↦
    (analyticAt_id.pow 2).div ((analyticAt_const.sub analyticAt_id).pow 2)
      (pow_ne_zero 2 (h2w_ne w hw))
  have hM_z : (1 - z) ^ (b - a) * (1 - z / 2) ^ (a - 2 * b) = M z := by
    simp [M, M₁, M₂, div_eq_mul_inv, mul_comm]
  rw [hM_z]
  refine ordinaryHypergeometric_eq_mul_comp_of_ode (a := a) (b := b) (c := 2 * b)
    (A := b - a / 2) (B := b + (1 - a) / 2) (C := b + 1 / 2) Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hb hb'
    hM_an hphi_an (by simp [M, M₁, M₂]) (by simp [psi]) hw_ball hphi_norm
    (fun w hw ↦ ?_) z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have h1w_slit : 1 - 1 * w ∈ slitPlane := by simpa using mem_slitPlane_one_sub (hw_ball w hw)
  have h1w_ne : 1 - w ≠ 0 := slitPlane_ne_zero (by simpa using h1w_slit)
  have h2w_slit : 1 - (1 / 2 : ℂ) * w ∈ slitPlane := hw_half w hw
  have h2w : 2 - w ≠ 0 := h2w_ne w hw
  have hM₁_an : AnalyticAt ℂ M₁ w :=
    analyticOnNhd_one_sub_cpow (b - a) (fun u hu ↦ mem_slitPlane_one_sub (hw_ball u hu)) w hw
  have hM₂_an : AnalyticAt ℂ M₂ w :=
    analyticOnNhd_one_sub_mul_cpow (1 / 2) (a - 2 * b) hw_half w hw
  have hM₁_d1 : deriv M₁ w = -(b - a) / (1 - w) * M₁ w := by
    simpa [M₁] using deriv_one_sub_mul_cpow_eq (α := 1) (p := b - a) h1w_slit
  have hM₁_d2 : deriv (deriv M₁) w = (b - a) * (b - a - 1) / (1 - w) ^ 2 * M₁ w := by
    simpa [M₁] using deriv_deriv_one_sub_mul_cpow_eq (α := 1) (p := b - a) h1w_slit
  have hM₂_d1 : deriv M₂ w = -(a - 2 * b) / (2 - w) * M₂ w := by
    have h := deriv_one_sub_mul_cpow_eq (α := 1 / 2) (p := a - 2 * b) h2w_slit
    dsimp only [M₂]; rw [h]; field_simp [h2w]
  have hM₂_d2 : deriv (deriv M₂) w = (a - 2 * b) * (a - 2 * b - 1) / (2 - w) ^ 2 * M₂ w := by
    have h := deriv_deriv_one_sub_mul_cpow_eq (α := 1 / 2) (p := a - 2 * b) h2w_slit
    dsimp only [M₂]; rw [h]; field_simp [h2w]
  have hM1 : deriv M w = deriv M₁ w * M₂ w + M₁ w * deriv M₂ w :=
    (hM₁_an.differentiableAt.hasDerivAt.fun_mul hM₂_an.differentiableAt.hasDerivAt).deriv
  have hM_ev : deriv M =ᶠ[𝓝 w] fun u ↦ deriv M₁ u * M₂ u + M₁ u * deriv M₂ u :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦
      ((analyticOnNhd_one_sub_cpow (b - a) (fun t ht ↦ mem_slitPlane_one_sub (hw_ball t ht)) u hu
          ).differentiableAt.hasDerivAt.fun_mul
        (analyticOnNhd_one_sub_mul_cpow (1 / 2) (a - 2 * b) hw_half u hu
          ).differentiableAt.hasDerivAt).deriv
  have hM2 : deriv (deriv M) w =
      deriv (deriv M₁) w * M₂ w + 2 * deriv M₁ w * deriv M₂ w + M₁ w * deriv (deriv M₂) w := by
    rw [hM_ev.deriv_eq,
      ((hM₁_an.deriv.differentiableAt.hasDerivAt.fun_mul hM₂_an.differentiableAt.hasDerivAt).fun_add
        (hM₁_an.differentiableAt.hasDerivAt.fun_mul
          hM₂_an.deriv.differentiableAt.hasDerivAt)).deriv]
    ring
  have hphi_d1 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt psi (4 * u / (2 - u) ^ 3) u := fun u hu ↦ by
    refine (((hasDerivAt_id u).fun_pow 2).fun_div
      (((hasDerivAt_id u).const_sub 2).fun_pow 2) (pow_ne_zero 2 (h2w_ne u hu))).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [h2w_ne u hu]; ring
  have hphi_d2 : HasDerivAt (fun u : ℂ ↦ 4 * u / (2 - u) ^ 3) (8 * (1 + w) / (2 - w) ^ 4) w := by
    refine (((hasDerivAt_id w).const_mul 4).fun_div
      (((hasDerivAt_id w).const_sub 2).fun_pow 3) (pow_ne_zero 3 h2w)).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [h2w]; ring
  obtain ⟨hphi1, hphi2⟩ := deriv_deriv_eq_of_hasDerivAt Metric.isOpen_ball hphi_d1 hw hphi_d2
  have hphi_val : psi w = w ^ 2 / (2 - w) ^ 2 := rfl
  refine ⟨M w * (4 * w / (2 - w) ^ 2), ?_, ?_, ?_⟩
  · rw [hphi1, hphi_val]; field_simp [h2w]; ring
  · rw [hM1, hM₁_d1, hM₂_d1, hphi1, hphi2, hphi_val]
    change _ = (M₁ w * M₂ w * (4 * w / (2 - w) ^ 2)) * _
    field_simp [h1w_ne, h2w]; ring
  · rw [hM1, hM2, hM₁_d1, hM₁_d2, hM₂_d1, hM₂_d2, show M w = M₁ w * M₂ w from rfl]
    field_simp [h1w_ne, h2w]; ring

end Complex

namespace Real

/-- **Real quadratic transformation (`c = 2 * b`)**: for `|x| < 1`, `2 * b + n ≠ 0`, and
`b + 1 / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; 2b; x) = (1 - x)^(b - a) * (1 - x/2)^(a - 2b) *`
`₂F₁(b - a/2, b + (1 - a)/2; b + 1/2; x^2 / (2 - x)^2)`. -/
theorem ordinaryHypergeometric_quad_two_mul {a b x : ℝ}
    (hb : ∀ n : ℕ, 2 * b + n ≠ 0) (hb' : ∀ n : ℕ, b + 1 / 2 + n ≠ 0) (hx : |x| < 1) :
    ₂F₁ a b (2 * b) x =
      (1 - x) ^ (b - a) * (1 - x / 2) ^ (a - 2 * b) *
        ₂F₁ (b - a / 2) (b + (1 - a) / 2) (b + 1 / 2) (x ^ 2 / (2 - x) ^ 2) := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hbC : ∀ n : ℕ, 2 * (b : ℂ) + n ≠ 0 := fun n ↦ by
    simpa using ofReal_add_natCast_ne_zero hb n
  have hb'C : ∀ n : ℕ, (b : ℂ) + 1 / 2 + n ≠ 0 := fun n ↦ by
    simpa using ofReal_add_natCast_ne_zero hb' n
  have hC := Complex.ordinaryHypergeometric_quad_two_mul (a := (a : ℂ)) hbC hb'C hxC
  rw [← Complex.ofReal_inj]
  have h1x : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1x2 : 0 ≤ 1 - x / 2 := by linarith [(abs_lt.mp hx).2]
  push_cast [ofReal_ordinaryHypergeometric, Complex.ofReal_cpow h1x, Complex.ofReal_cpow h1x2]
  exact hC

end Real

namespace Complex

/-- **Complex quadratic transformation (`c = (a + b + 1) / 2`, Pfaff-type argument)**: on any open
preconnected `U ⊆ ℂ` with `0 ∈ U` on which `‖w‖ < 1`, `1 - 2 * w ∈ slitPlane`, and
`‖4 * w * (w - 1) / (2 * w - 1) ^ 2‖ < 1`, assuming `(a + b + 1) / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; (a + b + 1) / 2; z) =`
`(1 - 2 * z) ^ (-a) * ₂F₁(a / 2, (a + 1) / 2; (a + b + 1) / 2; 4 * z * (z - 1) / (2 * z - 1) ^ 2)`.
-/
theorem ordinaryHypergeometric_quad_half_add {U : Set ℂ} {a b z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U,
      ‖w‖ < 1 ∧ 1 - 2 * w ∈ slitPlane ∧ ‖4 * w * (w - 1) / (2 * w - 1) ^ 2‖ < 1)
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) (hz : z ∈ U) :
    ₂F₁ a b ((a + b + 1) / 2) z =
      (1 - 2 * z) ^ (-a) *
        ₂F₁ (a / 2) ((a + 1) / 2) ((a + b + 1) / 2) (4 * z * (z - 1) / (2 * z - 1) ^ 2) := by
  have h2w_ne : ∀ w ∈ U, 2 * w - 1 ≠ 0 := fun w hw h ↦
    slitPlane_ne_zero (hdom w hw).2.1 (by linear_combination -h)
  have hphi_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 4 * w * (w - 1) / (2 * w - 1) ^ 2) U :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul (analyticOnNhd_id.sub analyticOnNhd_const)).div
      (((analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const).pow 2)
      fun w hw ↦ pow_ne_zero 2 (h2w_ne w hw)
  refine ordinaryHypergeometric_eq_one_sub_mul_cpow_comp_of_ode (a := a) (b := b)
    (c := (a + b + 1) / 2) (A := a / 2) (B := (a + 1) / 2) (C := (a + b + 1) / 2)
    (α := 2) (p := -a) hUo hUc h0 hc hc (fun w hw ↦ (hdom w hw).2.1)
    hphi_an (by simp) (fun w hw ↦ (hdom w hw).1) (fun w hw ↦ (hdom w hw).2.2)
    (fun w hw ↦ ?_) z hz
  have h12w_ne : 1 - 2 * w ≠ 0 := slitPlane_ne_zero (hdom w hw).2.1
  have hphi_d1 : ∀ u ∈ U, HasDerivAt (fun t : ℂ ↦ 4 * t * (t - 1) / (2 * t - 1) ^ 2)
      (-4 / (1 - 2 * u) ^ 3) u := fun u hu ↦ by
    have h12u : 1 - 2 * u ≠ 0 := slitPlane_ne_zero (hdom u hu).2.1
    refine ((((hasDerivAt_id u).const_mul 4).fun_mul ((hasDerivAt_id u).sub_const 1)).fun_div
      ((((hasDerivAt_id u).const_mul 2).sub_const 1).fun_pow 2)
      (pow_ne_zero 2 (h2w_ne u hu))).congr_deriv ?_
    simp only [id_eq, mul_one]
    set s : ℂ := 1 - 2 * u
    have hs : s ≠ 0 := h12u
    rw [show 2 * u - 1 = -s by dsimp only [s]; ring]
    field_simp [hs]; dsimp only [s]; ring
  have hphi_d2 : HasDerivAt (fun u : ℂ ↦ -4 / (1 - 2 * u) ^ 3) (-24 / (1 - 2 * w) ^ 4) w := by
    refine ((hasDerivAt_const w (-4 : ℂ)).fun_div
      ((((hasDerivAt_id w).const_mul 2).const_sub 1).fun_pow 3)
      (pow_ne_zero 3 h12w_ne)).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_sub, mul_one]
    set s : ℂ := 1 - 2 * w
    have hs : s ≠ 0 := h12w_ne
    field_simp [hs]; ring
  obtain ⟨hphi1, hphi2⟩ := deriv_deriv_eq_of_hasDerivAt hUo hphi_d1 hw hphi_d2
  set s : ℂ := 1 - 2 * w
  have hs : s ≠ 0 := h12w_ne
  have hs_eq : 2 * w - 1 = -s := by dsimp only [s]; ring
  refine ⟨-4 / s ^ 2, ?_, ?_, ?_⟩
  · rw [hphi1, hs_eq]; field_simp [hs]; ring
  · rw [hphi1, hphi2, hs_eq]; field_simp [hs]; dsimp only [s]; ring
  · field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real quadratic transformation (`c = (a + b + 1) / 2`, Pfaff-type argument)** on
`(-1 / 3, (2 - √2) / 4)`. -/
theorem ordinaryHypergeometric_quad_half_add {a b x : ℝ}
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0)
    (hx : x ∈ Ioo (-1 / 3 : ℝ) ((2 - Real.sqrt 2) / 4)) :
    ₂F₁ a b ((a + b + 1) / 2) x =
      (1 - 2 * x) ^ (-a) *
        ₂F₁ (a / 2) ((a + 1) / 2) ((a + b + 1) / 2) (4 * x * (x - 1) / (2 * x - 1) ^ 2) := by
  have hS_open : IsOpen {w : ℂ | ‖w‖ < 1 ∧ 1 - (2 : ℂ) * w ∈ Complex.slitPlane ∧
      ‖4 * w * (w - 1) / (2 * w - 1) ^ 2‖ < 1} :=
    isOpen_norm_slitPlane_quot 2
      ((continuous_const.mul continuous_id).mul (continuous_id.sub continuous_const))
      (((continuous_const.mul continuous_id).sub continuous_const).pow 2)
      fun w hw ↦ pow_ne_zero 2 fun h ↦
        Complex.slitPlane_ne_zero hw (by norm_num at hw ⊢; linear_combination -h)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsub : ∀ t ∈ Icc (min 0 x) (max 0 x),
      ‖(t : ℂ)‖ < 1 ∧ 1 - (2 : ℂ) * (t : ℂ) ∈ Complex.slitPlane ∧
        ‖4 * (t : ℂ) * ((t : ℂ) - 1) / (2 * (t : ℂ) - 1) ^ 2‖ < 1 := fun t ht ↦ by
    have ht_lo : -1 / 3 < t := lt_of_lt_of_le (lt_min (by norm_num) hx.1) ht.1
    have ht_hi : t < (2 - Real.sqrt 2) / 4 :=
      lt_of_le_of_lt ht.2 (max_lt (by linarith) hx.2)
    have h12t : 0 < 1 - 2 * t := by nlinarith
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    have hslit : 1 - (2 : ℂ) * (t : ℂ) ∈ Complex.slitPlane := by
      have hcast : 1 - (2 : ℂ) * (t : ℂ) = ((1 - 2 * t : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact Complex.ofReal_mem_slitPlane.mpr h12t
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos_poly : 0 < (2 * t - 1) ^ 2 + 4 * t * (t - 1) := by
      have hlin : Real.sqrt 2 / 2 < 1 - 2 * t := by linarith
      nlinarith [sq_nonneg (1 - 2 * t - Real.sqrt 2 / 2)]
    have h2t1_sq : 0 < (2 * t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hcast : 4 * (t : ℂ) * ((t : ℂ) - 1) / (2 * (t : ℂ) - 1) ^ 2 =
        (((4 * t * (t - 1) / (2 * t - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    have hrat : ‖4 * (t : ℂ) * ((t : ℂ) - 1) / (2 * (t : ℂ) - 1) ^ 2‖ < 1 := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2t1_sq,
        div_lt_one h2t1_sq, abs_lt]
      constructor <;> linarith
    exact ⟨hnorm, hslit, hrat⟩
  obtain ⟨U, hUo, hUc, h0U, hxU, hUS⟩ := exists_open_preconnected_mem_zero_ofReal hS_open hsub
  have hcC : ∀ n : ℕ, ((a : ℂ) + b + 1) / 2 + n ≠ 0 := fun n ↦ by
    simpa using ofReal_add_natCast_ne_zero hc n
  have hC := Complex.ordinaryHypergeometric_quad_half_add hUo hUc h0U hUS hcC hxU
  rw [← Complex.ofReal_inj]
  push_cast [ofReal_ordinaryHypergeometric,
    Complex.ofReal_cpow (by linarith [hx.2] : 0 ≤ 1 - 2 * x)]
  exact hC

end Real

namespace Complex

/-- **Complex quadratic transformation (`c = (a + b + 1) / 2`, `4 * z * (1 - z)` argument)**:
on any open preconnected `U ⊆ ℂ` with `0 ∈ U` on which `‖w‖ < 1` and `‖4 * w * (1 - w)‖ < 1`,
assuming `(a + b + 1) / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; (a + b + 1) / 2; z) = ₂F₁(a / 2, b / 2; (a + b + 1) / 2; 4 * z * (1 - z))`. -/
theorem ordinaryHypergeometric_quad_four_mul {U : Set ℂ} {a b z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U, ‖w‖ < 1 ∧ ‖4 * w * (1 - w)‖ < 1)
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) (hz : z ∈ U) :
    ₂F₁ a b ((a + b + 1) / 2) z = ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) (4 * z * (1 - z)) := by
  have hphi_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 4 * w * (1 - w)) U :=
    (analyticOnNhd_const.mul analyticOnNhd_id).mul (analyticOnNhd_const.sub analyticOnNhd_id)
  simpa using ordinaryHypergeometric_eq_mul_comp_of_ode hUo hUc h0 hc hc
    analyticOnNhd_const hphi_an rfl (by simp) (fun w hw ↦ (hdom w hw).1)
    (fun w hw ↦ (hdom w hw).2) (fun w hw ↦ by
      have hphi_d1 : ∀ u ∈ U, HasDerivAt (fun t : ℂ ↦ 4 * t * (1 - t)) (4 * (1 - 2 * u)) u :=
        fun u _ ↦ (((hasDerivAt_id u).const_mul 4).fun_mul
          ((hasDerivAt_id u).const_sub 1)).congr_deriv (by simp; ring)
      have hphi_d2 : HasDerivAt (fun u : ℂ ↦ 4 * (1 - 2 * u)) (-8) w :=
        (((hasDerivAt_id w).const_mul 2).const_sub 1).const_mul 4 |>.congr_deriv (by simp; ring)
      obtain ⟨hphi1, hphi2⟩ := deriv_deriv_eq_of_hasDerivAt hUo hphi_d1 hw hphi_d2
      refine ⟨4, ?_, ?_, ?_⟩
      · rw [hphi1]; ring
      · rw [hphi1, hphi2]; simp only [deriv_const', mul_one]; ring
      · simp; ring) z hz

end Complex

namespace Real

/-- **Real quadratic transformation (`c = (a + b + 1) / 2`, `4 * x * (1 - x)` argument)** on
`((1 - √2) / 2, 1 / 2)`. -/
theorem ordinaryHypergeometric_quad_four_mul {a b x : ℝ}
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0)
    (hx : x ∈ Ioo ((1 - Real.sqrt 2) / 2) (1 / 2)) :
    ₂F₁ a b ((a + b + 1) / 2) x = ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) (4 * x * (1 - x)) := by
  have hS_open : IsOpen {w : ℂ | ‖w‖ < 1 ∧ ‖4 * w * (1 - w)‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt (continuous_norm.comp
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)))
      continuous_const)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub : ∀ t ∈ Icc (min 0 x) (max 0 x),
      ‖(t : ℂ)‖ < 1 ∧ ‖4 * (t : ℂ) * (1 - (t : ℂ))‖ < 1 := fun t ht ↦ by
    have ht_lo : (1 - Real.sqrt 2) / 2 < t := lt_of_lt_of_le (lt_min (by linarith) hx.1) ht.1
    have ht_hi : t < 1 / 2 := lt_of_le_of_lt ht.2 (max_lt (by norm_num) hx.2)
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    have h12t_pos : 0 < 1 - 2 * t := by linarith
    have h12t_lt : 1 - 2 * t < Real.sqrt 2 := by linarith
    have hsq_lt : (1 - 2 * t) ^ 2 < 2 := by nlinarith
    have hcast : 4 * (t : ℂ) * (1 - (t : ℂ)) = (((4 * t * (1 - t) : ℝ) : ℂ)) := by
      push_cast; rfl
    have hrat : ‖4 * (t : ℂ) * (1 - (t : ℂ))‖ < 1 := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith [sq_pos_of_pos h12t_pos]
    exact ⟨hnorm, hrat⟩
  obtain ⟨U, hUo, hUc, h0U, hxU, hUS⟩ := exists_open_preconnected_mem_zero_ofReal hS_open hsub
  have hcC : ∀ n : ℕ, ((a : ℂ) + b + 1) / 2 + n ≠ 0 := fun n ↦ by
    simpa using ofReal_add_natCast_ne_zero hc n
  have hC := Complex.ordinaryHypergeometric_quad_four_mul hUo hUc h0U hUS hcC hxU
  rw [← Complex.ofReal_inj]
  push_cast [ofReal_ordinaryHypergeometric]
  exact hC

end Real

namespace Complex

/-- **Complex Goursat cubic transformation**: on any open preconnected `U ⊆ ℂ` with `0 ∈ U` on
which `‖w‖ < 1`, `1 - 9 * w ∈ slitPlane`, and `‖-27 * w * (1 - w) ^ 2 / (1 - 9 * w) ^ 2‖ < 1`,
assuming `(4 * a + 5) / 6 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, a + 1/2; (4a + 5)/6; z) =`
`(1 - 9z)^(-2a/3) * ₂F₁(a/3, a/3 + 1/2; (4a + 5)/6; -27 z (1 - z)^2 / (1 - 9z)^2)`. -/
theorem ordinaryHypergeometric_cubic_four_add_five {U : Set ℂ} {a z : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hdom : ∀ w ∈ U,
      ‖w‖ < 1 ∧ 1 - 9 * w ∈ slitPlane ∧ ‖-27 * w * (1 - w) ^ 2 / (1 - 9 * w) ^ 2‖ < 1)
    (hc : ∀ n : ℕ, (4 * a + 5) / 6 + n ≠ 0) (hz : z ∈ U) :
    ₂F₁ a (a + 1 / 2) ((4 * a + 5) / 6) z =
      (1 - 9 * z) ^ (-2 * a / 3) *
        ₂F₁ (a / 3) (a / 3 + 1 / 2) ((4 * a + 5) / 6)
          (-27 * z * (1 - z) ^ 2 / (1 - 9 * z) ^ 2) := by
  have h19_ne : ∀ w ∈ U, 1 - 9 * w ≠ 0 := fun w hw ↦ slitPlane_ne_zero (hdom w hw).2.1
  have hphi_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ -27 * w * (1 - w) ^ 2 / (1 - 9 * w) ^ 2) U :=
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul
      ((analyticOnNhd_const.sub analyticOnNhd_id).pow 2)).div
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).pow 2)
      fun w hw ↦ pow_ne_zero 2 (h19_ne w hw)
  refine ordinaryHypergeometric_eq_one_sub_mul_cpow_comp_of_ode (a := a) (b := a + 1 / 2)
    (c := (4 * a + 5) / 6) (A := a / 3) (B := a / 3 + 1 / 2) (C := (4 * a + 5) / 6)
    (α := 9) (p := -2 * a / 3) hUo hUc h0 hc hc (fun w hw ↦ (hdom w hw).2.1)
    hphi_an (by simp) (fun w hw ↦ (hdom w hw).1) (fun w hw ↦ (hdom w hw).2.2)
    (fun w hw ↦ ?_) z hz
  have h19 : 1 - 9 * w ≠ 0 := h19_ne w hw
  have hphi_d1 : ∀ u ∈ U, HasDerivAt (fun t : ℂ ↦ -27 * t * (1 - t) ^ 2 / (1 - 9 * t) ^ 2)
      (-27 * (1 - u) * (1 + 3 * u) ^ 2 / (1 - 9 * u) ^ 3) u := fun u hu ↦ by
    have h19u : 1 - 9 * u ≠ 0 := h19_ne u hu
    refine ((((hasDerivAt_id u).const_mul (-27 : ℂ)).fun_mul
      (((hasDerivAt_id u).const_sub 1).fun_pow 2)).fun_div
      ((((hasDerivAt_id u).const_mul 9).const_sub 1).fun_pow 2)
      (pow_ne_zero 2 h19u)).congr_deriv ?_
    simp only [id_eq, mul_one]
    set s : ℂ := 1 - 9 * u
    have hs : s ≠ 0 := h19u
    field_simp [hs]; dsimp only [s]; ring
  have hphi_d2 : HasDerivAt (fun u : ℂ ↦ -27 * (1 - u) * (1 + 3 * u) ^ 2 / (1 - 9 * u) ^ 3)
      (-864 * (1 + 3 * w) / (1 - 9 * w) ^ 4) w := by
    have hnum : HasDerivAt (fun u : ℂ ↦ -27 * (1 - u) * (1 + 3 * u) ^ 2)
        ((-27 * (-1)) * (1 + 3 * w) ^ 2 + (-27 * (1 - w)) * (2 * (1 + 3 * w) * 3)) w := by
      simpa using (((hasDerivAt_id w).const_sub 1).const_mul (-27 : ℂ)).fun_mul
        ((((hasDerivAt_id w).const_mul 3).const_add 1).fun_pow 2)
    refine (hnum.fun_div ((((hasDerivAt_id w).const_mul 9).const_sub 1).fun_pow 3)
      (pow_ne_zero 3 h19)).congr_deriv ?_
    simp only [id_eq]
    set s : ℂ := 1 - 9 * w
    have hs : s ≠ 0 := h19
    field_simp [hs]; dsimp only [s]; ring
  obtain ⟨hphi1, hphi2⟩ := deriv_deriv_eq_of_hasDerivAt hUo hphi_d1 hw hphi_d2
  set s : ℂ := 1 - 9 * w
  have hs : s ≠ 0 := h19
  refine ⟨-27 * (1 - w) * (1 + 3 * w) / s ^ 2, ?_, ?_, ?_⟩
  · rw [hphi1]; field_simp [hs]; dsimp only [s]; ring
  · rw [hphi1, hphi2]; field_simp [hs]; dsimp only [s]; ring
  · field_simp [hs]; dsimp only [s]; ring

end Complex

namespace Real

/-- **Real Goursat cubic transformation** on `[-19 / 200, 1 / 200]`. -/
theorem ordinaryHypergeometric_cubic_four_add_five {a x : ℝ}
    (hc : ∀ n : ℕ, (4 * a + 5) / 6 + n ≠ 0) (hx : x ∈ Icc (-19 / 200 : ℝ) (1 / 200)) :
    ₂F₁ a (a + 1 / 2) ((4 * a + 5) / 6) x =
      (1 - 9 * x) ^ (-2 * a / 3) *
        ₂F₁ (a / 3) (a / 3 + 1 / 2) ((4 * a + 5) / 6)
          (-27 * x * (1 - x) ^ 2 / (1 - 9 * x) ^ 2) := by
  have hS_open : IsOpen {w : ℂ | ‖w‖ < 1 ∧ 1 - (9 : ℂ) * w ∈ Complex.slitPlane ∧
      ‖-27 * w * (1 - w) ^ 2 / (1 - 9 * w) ^ 2‖ < 1} :=
    isOpen_norm_slitPlane_quot 9
      ((continuous_const.mul continuous_id).mul ((continuous_const.sub continuous_id).pow 2))
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)
      fun w hw ↦ pow_ne_zero 2 (Complex.slitPlane_ne_zero hw)
  have hsub : ∀ t ∈ Icc (min 0 x) (max 0 x),
      ‖(t : ℂ)‖ < 1 ∧ 1 - (9 : ℂ) * (t : ℂ) ∈ Complex.slitPlane ∧
        ‖-27 * (t : ℂ) * (1 - (t : ℂ)) ^ 2 / (1 - 9 * (t : ℂ)) ^ 2‖ < 1 := fun t ht ↦ by
    have ht_lo : -19 / 200 ≤ t := le_trans (le_min (by norm_num) hx.1) ht.1
    have ht_hi : t ≤ 1 / 200 := le_trans ht.2 (max_le (by norm_num) hx.2)
    have h19t : 0 < 1 - 9 * t := by linarith
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    have hslit : 1 - (9 : ℂ) * (t : ℂ) ∈ Complex.slitPlane := by
      have hcast : 1 - (9 : ℂ) * (t : ℂ) = ((1 - 9 * t : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact Complex.ofReal_mem_slitPlane.mpr h19t
    have h19t_sq : 0 < (1 - 9 * t) ^ 2 := sq_pos_of_pos h19t
    have hpos1 : 0 < (1 - 9 * t) ^ 2 + 27 * t * (1 - t) ^ 2 := by
      have h13t : 0 < 1 + 3 * t := by linarith
      have hfac : (1 - 9 * t) ^ 2 + 27 * t * (1 - t) ^ 2 = (1 + 3 * t) ^ 3 := by ring
      rw [hfac]; positivity
    have hpos2 : 0 < (1 - 9 * t) ^ 2 - 27 * t * (1 - t) ^ 2 := by
      have hfac : (1 - 9 * t) ^ 2 - 27 * t * (1 - t) ^ 2 =
          1 - 45 * t + 135 * t ^ 2 - 27 * t ^ 3 := by ring
      rw [hfac]
      rcases le_or_gt t 0 with ht0 | ht0
      · have : 0 ≤ -27 * t ^ 3 := by nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg t]
      · have : t ^ 3 ≤ (1 / 200 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le ht_hi 3
        nlinarith [sq_nonneg t]
    have hcast : -27 * (t : ℂ) * (1 - (t : ℂ)) ^ 2 / (1 - 9 * (t : ℂ)) ^ 2 =
        (((-27 * t * (1 - t) ^ 2 / (1 - 9 * t) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    have hrat : ‖-27 * (t : ℂ) * (1 - (t : ℂ)) ^ 2 / (1 - 9 * (t : ℂ)) ^ 2‖ < 1 := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h19t_sq,
        div_lt_one h19t_sq, abs_lt]
      constructor <;> linarith
    exact ⟨hnorm, hslit, hrat⟩
  obtain ⟨U, hUo, hUc, h0U, hxU, hUS⟩ := exists_open_preconnected_mem_zero_ofReal hS_open hsub
  have hcC : ∀ n : ℕ, (4 * (a : ℂ) + 5) / 6 + n ≠ 0 := fun n ↦ by
    simpa using ofReal_add_natCast_ne_zero hc n
  have hC := Complex.ordinaryHypergeometric_cubic_four_add_five hUo hUc h0U hUS hcC hxU
  rw [← Complex.ofReal_inj]
  push_cast [ofReal_ordinaryHypergeometric,
    Complex.ofReal_cpow (by linarith [hx.2] : 0 ≤ 1 - 9 * x)]
  exact hC

end Real

/-! ### 5. Gauss Contiguous Relation for `(c - 1, c, c + 1)` and Witnesses -/

namespace Hypergeometric

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k : ℕ, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma ordinaryHypergeometricCoefficient_succ {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ k : ℕ, c + k ≠ 0) (m : ℕ) :
    ordinaryHypergeometricCoefficient a b c (m + 1) =
      ((m : 𝕂) + 1)⁻¹ * (a + m) * (b + m) / (c + m) *
        ordinaryHypergeometricCoefficient a b c m := by
  have hm1 : (m : 𝕂) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfac : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hpc : (ascPochhammer 𝕂 m).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc
  have hcm : c + (m : 𝕂) ≠ 0 := hc m
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv, mul_inv]; field_simp [hm1, hfac, hpc, hcm]

private lemma ordinaryHypergeometricCoefficient_shift_lower {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0) (m : ℕ) :
    (γ + m) * ordinaryHypergeometricCoefficient a b (γ + 1) m =
      γ * ordinaryHypergeometricCoefficient a b γ m := by
  have hfac : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hp1 : (ascPochhammer 𝕂 m).eval (γ + 1) ≠ 0 := ascPochhammer_eval_ne_zero hγ1
  have hp0 : (ascPochhammer 𝕂 m).eval γ ≠ 0 := ascPochhammer_eval_ne_zero hγ
  have hshift : γ * (ascPochhammer 𝕂 m).eval (γ + 1) = (ascPochhammer 𝕂 m).eval γ * (γ + m) := by
    rw [← eval_ascPochhammer_succ_left (R := 𝕂) m γ, ascPochhammer_succ_eval]
  simp only [ordinaryHypergeometricCoefficient]
  field_simp [hfac, hp1, hp0]
  linear_combination -((ascPochhammer 𝕂 m).eval a * (ascPochhammer 𝕂 m).eval b) * hshift

/-- **Gauss's contiguous relation for `(c - 1, c, c + 1)`**: over `[RCLike 𝕂]`, whenever
`c - 1 + n ≠ 0` (`∀ n : ℕ`) and `‖z‖ < 1`,
`c * (c - 1) * (z - 1) * ₂F₁ a b (c - 1) z + c * (c - 1 - (2 * c - a - b - 1) * z) * ₂F₁ a b c z`
`+ (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0`. -/
theorem ordinaryHypergeometric_contiguous_lower {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂}
    (hc : ∀ n : ℕ, c - 1 + n ≠ 0) {z : 𝕂} (hz : ‖z‖ < 1) :
    c * (c - 1) * (z - 1) * ₂F₁ a b (c - 1) z +
        c * (c - 1 - (2 * c - a - b - 1) * z) * ₂F₁ a b c z +
        (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have hc0 : ∀ n : ℕ, c + n ≠ 0 := fun n h0 ↦ by
    have h := hc (n + 1); push_cast at h; exact h (by linear_combination h0)
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n h0 ↦ by
    have h := hc0 (n + 1); push_cast at h; exact h (by linear_combination h0)
  let dm : ℕ → 𝕂 := ordinaryHypergeometricCoefficient a b (c - 1)
  let d : ℕ → 𝕂 := ordinaryHypergeometricCoefficient a b c
  let dp : ℕ → 𝕂 := ordinaryHypergeometricCoefficient a b (c + 1)
  have hsm := hasSum_ordinaryHypergeometric a b (c - 1) hz
  have hs0 := hasSum_ordinaryHypergeometric a b c hz
  have hsp := hasSum_ordinaryHypergeometric a b (c + 1) hz
  have hshift : ∀ (g : ℕ → 𝕂) (S : 𝕂), HasSum (fun m : ℕ ↦ g m * z ^ m) S →
      HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := fun g S hg ↦ by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      Finset.sum_singleton, sub_zero]
    exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring
  have h1 := ((hshift dm _ hsm).sub hsm).mul_left (c * (c - 1))
  have h2 := (hs0.mul_left (c * (c - 1))).sub ((hshift d _ hs0).mul_left (c * (2 * c - a - b - 1)))
  have h3 := (hshift dp _ hsp).mul_left ((c - a) * (c - b))
  have hterm : ∀ n : ℕ,
      c * (c - 1) * ((if n = 0 then 0 else dm (n - 1) * z ^ n) - dm n * z ^ n) +
        (c * (c - 1) * (d n * z ^ n) -
          c * (2 * c - a - b - 1) * (if n = 0 then 0 else d (n - 1) * z ^ n)) +
        (c - a) * (c - b) * (if n = 0 then 0 else dp (n - 1) * z ^ n) = 0 := by
    intro n
    cases n with
    | zero =>
      simp only [↓reduceIte, sub_zero, zero_sub, pow_zero, mul_one, mul_zero, add_zero]
      simp [dm, d, ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hc_sub1 : c - 1 ≠ 0 := by simpa using hc 0
      have hc_ne : c ≠ 0 := by simpa using hc0 0
      have hcm_ne : c + (m : 𝕂) ≠ 0 := hc0 m
      have hcm1_ne : c - 1 + (m : 𝕂) ≠ 0 := hc m
      have hm1_ne : (m : 𝕂) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hdm_succ : dm (m + 1) =
          ((m : 𝕂) + 1)⁻¹ * (a + m) * (b + m) / (c - 1 + m) * dm m :=
        ordinaryHypergeometricCoefficient_succ a b hc m
      have hd_succ : d (m + 1) = ((m : 𝕂) + 1)⁻¹ * (a + m) * (b + m) / (c + m) * d m :=
        ordinaryHypergeometricCoefficient_succ a b hc0 m
      have hdm_eq : (c - 1 + m) * d m = (c - 1) * dm m := by
        simpa [dm, d, sub_add_cancel] using
          ordinaryHypergeometricCoefficient_shift_lower a b hc
            (by simpa [sub_add_cancel] using hc0) m
      have hdp_eq : (c + m) * dp m = c * d m :=
        ordinaryHypergeometricCoefficient_shift_lower a b hc0 hc1 m
      have hdp_rel : dp m = c / (c + m) * d m := by
        rw [div_mul_eq_mul_div, eq_div_iff hcm_ne, mul_comm]; exact hdp_eq
      have hdm_d : dm m = (c - 1 + m) / (c - 1) * d m := by
        rw [div_mul_eq_mul_div, eq_div_iff hc_sub1, mul_comm]; exact hdm_eq.symm
      rw [hdm_succ, hd_succ, hdp_rel, hdm_d]
      field_simp [hc_sub1, hc_ne, hcm_ne, hcm1_ne, hm1_ne]
      ring
  have hgoal := (((h1.add h2).add h3).congr_fun fun n ↦ (hterm n).symm).unique
    (hasSum_zero (α := 𝕂))
  linear_combination hgoal

/-- Non-vacuity witness for `Hypergeometric.ordinaryHypergeometric_contiguous_lower` over `ℝ` at
`(a, b, c, z) = (-1, -1, 2, 1 / 2)`: all non-pole and disk conditions hold and the contiguous sum
evaluates to `0`. -/
theorem ordinaryHypergeometric_contiguous_lower_witness_real :
    (∀ n : ℕ, (2 : ℝ) - 1 + n ≠ 0) ∧ ‖(1 / 2 : ℝ)‖ < 1 ∧
      (2 : ℝ) * ((2 : ℝ) - 1) * ((1 / 2 : ℝ) - 1) * ₂F₁ (-1 : ℝ) (-1) ((2 : ℝ) - 1) (1 / 2) +
        (2 : ℝ) * ((2 : ℝ) - 1 - (2 * (2 : ℝ) - (-1) - (-1) - 1) * (1 / 2)) *
          ₂F₁ (-1 : ℝ) (-1) 2 (1 / 2) +
        ((2 : ℝ) - (-1)) * ((2 : ℝ) - (-1)) * (1 / 2) *
          ₂F₁ (-1 : ℝ) (-1) ((2 : ℝ) + 1) (1 / 2) = 0 := by
  have hc : ∀ n : ℕ, (2 : ℝ) - 1 + n ≠ 0 := fun n ↦ by positivity
  have hz : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  exact ⟨hc, hz, ordinaryHypergeometric_contiguous_lower (-1 : ℝ) (-1) hc hz⟩

/-- Non-real complex witness for `Hypergeometric.ordinaryHypergeometric_contiguous_lower` at
`(a, b, c, z) = (-1, -1, 2, I / 2)`. -/
theorem ordinaryHypergeometric_contiguous_lower_witness_complex :
    (∀ n : ℕ, (2 : ℂ) - 1 + n ≠ 0) ∧ ‖Complex.I / 2‖ < 1 ∧
      (2 : ℂ) * ((2 : ℂ) - 1) * (Complex.I / 2 - 1) *
          ₂F₁ (-1 : ℂ) (-1) ((2 : ℂ) - 1) (Complex.I / 2) +
        (2 : ℂ) * ((2 : ℂ) - 1 - (2 * (2 : ℂ) - (-1) - (-1) - 1) * (Complex.I / 2)) *
          ₂F₁ (-1 : ℂ) (-1) 2 (Complex.I / 2) +
        ((2 : ℂ) - (-1)) * ((2 : ℂ) - (-1)) * (Complex.I / 2) *
          ₂F₁ (-1 : ℂ) (-1) ((2 : ℂ) + 1) (Complex.I / 2) = 0 := by
  have hc : ∀ n : ℕ, (2 : ℂ) - 1 + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : ‖Complex.I / 2‖ < 1 := by simp; norm_num
  exact ⟨hc, hz, ordinaryHypergeometric_contiguous_lower (-1 : ℂ) (-1) hc hz⟩

end Hypergeometric

namespace Real

/-- Concrete witness verifying `Real.ordinaryHypergeometric_pfaff_Ioo` at
`(a, b, c, x) = (-2, 3, 5, 1 / 4)`, where both sides independently evaluate to `29 / 40`. -/
theorem ordinaryHypergeometric_pfaff_Ioo_witness :
    (∀ n : ℕ, (5 : ℝ) + n ≠ 0) ∧ (-1 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      ₂F₁ (-2 : ℝ) (3 : ℝ) (5 : ℝ) (1 / 4 : ℝ) = (29 / 40 : ℝ) ∧
      (1 - (1 / 4 : ℝ)) ^ (-(-2 : ℝ)) *
        ₂F₁ (-2 : ℝ) ((5 : ℝ) - 3) 5 ((1 / 4 : ℝ) / ((1 / 4 : ℝ) - 1)) = (29 / 40 : ℝ) := by
  have heval : ∀ (b x : ℝ),
      ₂F₁ (-2 : ℝ) b 5 x =
        1 + (-2 * b / 5) * x + (2 * (b * (b + 1)) / 60) * x ^ 2 := fun b x ↦ by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := range 3)]
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, smul_eq_mul, ascPochhammer_zero,
        ascPochhammer_one, ascPochhammer_succ_eval, eval_one, eval_X, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two]
      norm_num; ring
    · intro n hn
      have hgt : 2 < n := by rw [Finset.mem_range, not_lt] at hn; omega
      have h0 : (ascPochhammer ℝ n).eval (-((2 : ℕ) : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt hgt
      norm_num at h0
      simp [h0]
  refine ⟨fun n ↦ by positivity, by norm_num, by norm_num, ?_, ?_⟩
  · rw [heval (3 : ℝ) (1 / 4 : ℝ)]; norm_num
  · rw [heval ((5 : ℝ) - 3) ((1 / 4 : ℝ) / ((1 / 4 : ℝ) - 1))]; norm_num

end Real

end
