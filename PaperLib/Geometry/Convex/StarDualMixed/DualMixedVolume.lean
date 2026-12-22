module

public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.StarDualMixed.Dilation

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extended Lutwak Dual Mixed Volumes, Hölder Inequalities, Power Limits, and Dominated Convergence

This module develops the extended gauge-based Lutwak dual mixed volume `Convex.starDualMixedVolume`
for bounded and possibly-unbounded star bodies in finite-dimensional real normed spaces:

- **Extended gauge-based Lutwak dual mixed volume (`Convex.starDualMixedVolume`)**:
  for $q \in \mathbb{R}$ and subsets $K, L \subseteq E$ with $n = \dim_{\mathbb{R}} E$,
  $$\widetilde{V}_q(K, L) = \frac{1}{n} \int_{\mathbb{S}_E}
    \|u\|_K^{-n + q} \|u\|_L^{-q} \, d\sigma(u),$$
  matching Lutwak's `(n - q, q)` radial-exponent convention while avoiding `⊤.toReal = 0`
  truncation when $K$ is an unbounded `Convex.IsStarSetBody` in the supercritical regime $q > n$.
- **Spherical continuity, integrability, radial representation, and classical bridge**:
  continuity and `volume.toSphere`-integrability both for possibly-unbounded $K$ with $q > n$ and
  for bounded $K, L$ with arbitrary $q \in \mathbb{R}$; radial integral representation via
  `Convex.erayRadial`; and exact translation to `Convex.dualMixedVolume` on compact star bodies.
- **Volume recovery, positivity, scaling, symmetries, and closed balls**:
  index-swap symmetry $\widetilde{V}_q(K, L) = \widetilde{V}_{n - q}(L, K)$, diagonal and endpoint
  volume identities ($K = L$, $q = 0$, $q = n$), strict positivity for bounded star bodies and
  sharp characterization $0 < \widetilde{V}_q(K, L) \iff K \ne E$ when $q > n$, positive left/right
  scaling, orthogonal and central-reflection invariance, dilate evaluation, and closed-ball
  evaluation.
- **Lutwak's dual mixed volume inequalities and dilate characterization**:
  upper bound $\widetilde{V}_q(K, L) \le \mathrm{vol}(K)^{(n - q) / n} \mathrm{vol}(L)^{q / n}$ for
  $0 < q < n$, reverse inequalities for $q < 0$ and $q > n$, and characterization of equality for
  $q < 0$ if and only if $L$ is a positive spherical dilate of $K$.
- **Spherical $L^p \to L^\infty$ power limit and filter-generic dominated convergence**:
  $\widetilde{V}_{-s p}(K, L)^{1 / p} \to \delta_s(K, L)$ as $p \to \infty$ ($s > 0$), and
  dominated convergence along any countably generated filter for star-body volume and dual mixed
  volumes across all exponent regimes ($q > n$, $0 < q < n$, $q < 0$, and $q < n$).
- **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  strict inequality at $q = -1$ for an anisotropic ellipse against the unit disk, and exact
  positive integral formula at $q = 3$ for the unbounded horizontal slab $\{x \mid |x_1| \le 1\}$.

## Main declarations

- `Convex.starDualMixedVolume`, `Convex.starDualMixedVolume_def`,
  `Convex.starDualMixedVolume_nonneg`, `Convex.starDualMixedVolume_symm`,
  `Convex.starDualMixedVolume_smul_left`, `Convex.starDualMixedVolume_smul_right`.
- `Convex.continuous_starDualMixedIntegrand_of_gt_finrank`,
  `Convex.continuous_starDualMixedIntegrand`,
  `Convex.integrable_starDualMixedIntegrand_of_gt_finrank`,
  `Convex.integrable_starDualMixedIntegrand`,
  `Convex.starDualMixedVolume_eq_integral_erayRadial`,
  `Convex.starDualMixedVolume_eq_dualMixedVolume`,
  `Convex.starDualMixedVolume_eq_dualMixedVolume_swap`.
- `Convex.starDualMixedVolume_self`, `Convex.starDualMixedVolume_zero`,
  `Convex.starDualMixedVolume_finrank`, `Convex.starDualMixedVolume_pos`,
  `Convex.starDualMixedVolume_pos_iff_ne_univ_of_gt_finrank`,
  `Convex.starDualMixedVolume_image_linearIsometryEquiv`,
  `Convex.starDualMixedVolume_neg_neg`, `Convex.starDualMixedVolume_eq_of_dilate`,
  `Convex.starDualMixedVolume_closedBall`.
- `Convex.starDualMixedVolume_le_volume_rpow_of_pos_lt_finrank`,
  `Convex.starDualMixedVolume_ge_volume_rpow_of_neg`,
  `Convex.starDualMixedVolume_eq_volume_rpow_iff_dilate`,
  `Convex.starDualMixedVolume_ge_volume_rpow_of_gt_finrank`.
- `Convex.tendsto_starDualMixedVolume_neg_mul_rpow_one_div_atTop`.
- `Convex.tendsto_volume_real_of_tendsto_erayGauge`,
  `Convex.tendsto_starDualMixedVolume_of_gt_finrank`,
  `Convex.tendsto_starDualMixedVolume_of_pos_lt_finrank`,
  `Convex.tendsto_starDualMixedVolume_of_neg`,
  `Convex.tendsto_starDualMixedVolume_of_lt_finrank`.
- `Convex.isBoundedStarBody_anisotropicEllipse_finTwo`,
  `Convex.starDualMixedVolume_anisotropicEllipse_gt_volume_rpow_finTwo`,
  `Convex.starDualMixedVolume_slab_closedBall_finTwo`,
  `Convex.starDualMixedVolume_slab_closedBall_pos_finTwo`.

## References

* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private lemma sphere_nonempty_of_nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (univ : Set (sphere (0 : E) 1)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  exact ⟨⟨‖x‖⁻¹ • x, hu⟩, trivial⟩

private lemma toReal_erayGauge_smul_set_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    (erayGauge (c • K) x).toReal = c⁻¹ * (erayGauge K x).toReal := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc' : 0 < c' := hc
  change (erayGauge ((c' : ℝ) • K) x).toReal = (c' : ℝ)⁻¹ * (erayGauge K x).toReal
  rw [erayGauge_smul_set_pos K hc' x, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]

private lemma toReal_erayGauge_smul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (x : E) :
    (erayGauge K (c • x)).toReal = c * (erayGauge K x).toReal := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc' : 0 < c' := hc
  change (erayGauge K ((c' : ℝ) • x)).toReal = (c' : ℝ) * (erayGauge K x).toReal
  rw [erayGauge_smul_pos K hc' x, ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma integrable_of_continuous_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma eq_zero_of_continuous_nonneg_integral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {f : sphere (0 : E) 1 → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hint_zero : ∫ u, f u ∂(volume : Measure E).toSphere = 0) (u : sphere (0 : E) 1) :
    f u = 0 := by
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hae : f =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun v ↦ hf_nonneg v)
      (integrable_of_continuous_sphere hf_cont)).mp hint_zero
  by_contra hne
  have hpos : 0 < f u := lt_of_le_of_ne (hf_nonneg u) (Ne.symm hne)
  have hopen : IsOpen {v : sphere (0 : E) 1 | 0 < f v} := isOpen_lt continuous_const hf_cont
  have hmeas_pos : σ {v : sphere (0 : E) 1 | 0 < f v} ≠ 0 :=
    (hopen.measure_pos σ ⟨u, hpos⟩).ne'
  have hsub : {v : sphere (0 : E) 1 | 0 < f v} ⊆ {v : sphere (0 : E) 1 | f v ≠ 0} :=
    fun _ hv ↦ hv.ne'
  exact hmeas_pos (measure_mono_null hsub (ae_iff.mp hae))

private lemma integral_pos_of_continuous_nonneg_exists_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {f : sphere (0 : E) 1 → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ u, 0 ≤ f u)
    (hpos : ∃ u : sphere (0 : E) 1, 0 < f u) :
    0 < ∫ u, f u ∂(volume : Measure E).toSphere := by
  obtain ⟨u₀, hu₀⟩ := hpos
  refine lt_of_le_of_ne (integral_nonneg hf_nonneg) fun hzero ↦ ?_
  exact hu₀.ne' (eq_zero_of_continuous_nonneg_integral_eq_zero hf_cont hf_nonneg hzero.symm u₀)

private lemma continuous_toReal_erayRadial_rpow_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L)
    (a b : ℝ) :
    Continuous (fun u : sphere (0 : E) 1 ↦
      (erayRadial K u.val).toReal ^ a * (erayRadial L u.val).toReal ^ b) :=
  (hK.continuous_toReal_erayRadial.rpow_const fun u ↦
    Or.inl (ENNReal.toReal_pos (hK.erayRadial_pos u.val).ne'
      (hK.erayRadial_ne_top (ne_zero_of_mem_sphere u.property))).ne').mul
  (hL.continuous_toReal_erayRadial.rpow_const fun u ↦
    Or.inl (ENNReal.toReal_pos (hL.erayRadial_pos u.val).ne'
      (hL.erayRadial_ne_top (ne_zero_of_mem_sphere u.property))).ne')

private lemma toReal_erayGauge_rpow_eq_erayRadial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsBoundedStarBody K) (u : sphere (0 : E) 1) (p : ℝ) :
    (erayGauge K u.val).toReal ^ (-p) = (erayRadial K u.val).toReal ^ p := by
  have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
  have hmul : erayGauge K u.val * erayRadial K u.val = 1 := by
    rw [erayRadial_def]
    exact ENNReal.mul_inv_cancel (hK.erayGauge_pos hu).ne' (hK.erayGauge_ne_top u.val)
  have hreal : (erayGauge K u.val).toReal * (erayRadial K u.val).toReal = 1 := by
    have h := congrArg ENNReal.toReal hmul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_one] at h
  have hinv : (erayGauge K u.val).toReal = ((erayRadial K u.val).toReal)⁻¹ :=
    eq_inv_of_mul_eq_one_left hreal
  rw [hinv, Real.inv_rpow ENNReal.toReal_nonneg, Real.rpow_neg ENNReal.toReal_nonneg, inv_inv]

private lemma exists_erayGauge_rpow_le_of_lt_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsBoundedStarBody K)
    {q : ℝ} (hqn : q < (Module.finrank ℝ E : ℝ)) :
    ∃ C ≥ 0, ∀ u : sphere (0 : E) 1,
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) ≤ C := by
  obtain ⟨R, hR_pos, hR_sub⟩ := hK.exists_subset_closedBall
  refine ⟨(1 / R) ^ (-(Module.finrank ℝ E : ℝ) + q),
    Real.rpow_nonneg (div_nonneg zero_le_one hR_pos.le) _, fun u ↦ ?_⟩
  have hge : ENNReal.ofReal (1 / R) ≤ erayGauge K u.val := by
    simpa [mem_sphere_zero_iff_norm.mp u.property] using
      (erayGauge_closedBall hR_pos u.val).symm.trans_le (erayGauge_anti hR_sub u.val)
  have hge_real : 1 / R ≤ (erayGauge K u.val).toReal :=
    (ENNReal.toReal_ofReal (div_nonneg zero_le_one hR_pos.le)).symm.trans_le
      (ENNReal.toReal_mono (hK.erayGauge_ne_top u.val) hge)
  exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hR_pos) hge_real (by linarith)

end Convex

public section

namespace Convex

/-! ### Section 1: Definition, symmetry, scaling, and spherical continuity -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of the extended dual mixed volume integrand
`u ↦ (erayGauge K u.val).toReal ^ (-finrank + q) * (erayGauge L u.val).toReal ^ (-q)` on the unit
sphere when `K` is a possibly-unbounded star body, `L` is a bounded star body, and
`finrank ℝ E < q`. -/
theorem continuous_starDualMixedIntegrand_of_gt_finrank {K L : Set E}
    (hK : IsStarSetBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) < q) :
    Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) := by
  have h1 : Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q)) :=
    hK.continuous_erayGauge.rpow_const fun _ ↦ Or.inr (by linarith)
  have h2 : Continuous (fun u : sphere (0 : E) 1 ↦ (erayGauge L u.val).toReal ^ (-q)) :=
    hL.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
  exact h1.mul h2

/-- Continuity of the extended dual mixed volume integrand
`u ↦ (erayGauge K u.val).toReal ^ (-finrank + q) * (erayGauge L u.val).toReal ^ (-q)` on the unit
sphere for bounded star bodies `K, L` and any real exponent `q`. -/
theorem continuous_starDualMixedIntegrand (q : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) := by
  have h1 : Continuous (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q)) :=
    hK.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
  have h2 : Continuous (fun u : sphere (0 : E) 1 ↦ (erayGauge L u.val).toReal ^ (-q)) :=
    hL.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
  exact h1.mul h2

section Measure

variable [MeasureSpace E]

/-- Extended gauge-based Lutwak $q$-th dual mixed volume $\widetilde{V}_q(K, L)$ of subsets
$K, L \subseteq E$:
$$\widetilde{V}_q(K, L) = \frac{1}{\dim E} \int_{\mathbb{S}_E}
  \|u\|_K^{-\dim E + q} \|u\|_L^{-q} \, d\sigma(u).$$ -/
@[expose] def starDualMixedVolume (q : ℝ) (K L : Set E) : ℝ :=
  (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
    (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
      (erayGauge L u.val).toReal ^ (-q)
    ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `Convex.starDualMixedVolume`. -/
theorem starDualMixedVolume_def (q : ℝ) (K L : Set E) :
    starDualMixedVolume q K L =
      (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
        (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
          (erayGauge L u.val).toReal ^ (-q)
        ∂(volume : Measure E).toSphere :=
  rfl

/-- `Convex.starDualMixedVolume` is always nonnegative. -/
theorem starDualMixedVolume_nonneg (q : ℝ) (K L : Set E) :
    0 ≤ starDualMixedVolume q K L :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- Index-swap symmetry of `Convex.starDualMixedVolume`:
`starDualMixedVolume q K L = starDualMixedVolume ((Module.finrank ℝ E : ℝ) - q) L K`. -/
theorem starDualMixedVolume_symm (q : ℝ) (K L : Set E) :
    starDualMixedVolume q K L =
      starDualMixedVolume ((Module.finrank ℝ E : ℝ) - q) L K := by
  rw [starDualMixedVolume_def, starDualMixedVolume_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have h1 : -(Module.finrank ℝ E : ℝ) + ((Module.finrank ℝ E : ℝ) - q) = -q := by ring
  have h2 : -((Module.finrank ℝ E : ℝ) - q) = -(Module.finrank ℝ E : ℝ) + q := by ring
  rw [h1, h2, mul_comm]

/-- Positive scaling in the first argument: for `0 < c`,
`starDualMixedVolume q (c • K) L = c ^ ((Module.finrank ℝ E : ℝ) - q) * starDualMixedVolume q K L`.
-/
theorem starDualMixedVolume_smul_left (q : ℝ) {c : ℝ} (hc : 0 < c) (K L : Set E) :
    starDualMixedVolume q (c • K) L =
      c ^ ((Module.finrank ℝ E : ℝ) - q) * starDualMixedVolume q K L := by
  rw [starDualMixedVolume_def, starDualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      (erayGauge (c • K) u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) =
    fun u ↦ c ^ ((Module.finrank ℝ E : ℝ) - q) *
      ((erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) := by
    funext u
    have hexp : -(-(Module.finrank ℝ E : ℝ) + q) = (Module.finrank ℝ E : ℝ) - q := by ring
    rw [toReal_erayGauge_smul_set_pos K hc u.val,
      Real.mul_rpow (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, hexp, mul_assoc]
  rw [heq, integral_const_mul]
  ring

/-- Positive scaling in the second argument: for `0 < c`,
`starDualMixedVolume q K (c • L) = c ^ q * starDualMixedVolume q K L`. -/
theorem starDualMixedVolume_smul_right (q : ℝ) {c : ℝ} (hc : 0 < c) (K L : Set E) :
    starDualMixedVolume q K (c • L) = c ^ q * starDualMixedVolume q K L := by
  rw [starDualMixedVolume_def, starDualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge (c • L) u.val).toReal ^ (-q)) =
    fun u ↦ c ^ q *
      ((erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) := by
    funext u
    rw [toReal_erayGauge_smul_set_pos L hc u.val,
      Real.mul_rpow (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg,
      Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
    ring
  rw [heq, integral_const_mul]
  ring

/-- Radial-function integral representation of `Convex.starDualMixedVolume` for bounded star bodies
`K, L`:
`starDualMixedVolume q K L = n⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ (n - q) *
  (erayRadial L u.val).toReal ^ q`. -/
theorem starDualMixedVolume_eq_integral_erayRadial (q : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    starDualMixedVolume q K L =
      (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
        (erayRadial K u.val).toReal ^ ((Module.finrank ℝ E : ℝ) - q) *
          (erayRadial L u.val).toReal ^ q
        ∂(volume : Measure E).toSphere := by
  rw [starDualMixedVolume_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hexp : -(Module.finrank ℝ E : ℝ) + q = -((Module.finrank ℝ E : ℝ) - q) := by ring
  rw [hexp, toReal_erayGauge_rpow_eq_erayRadial hK u _,
    toReal_erayGauge_rpow_eq_erayRadial hL u q]

/-- Bridge from `Convex.starDualMixedVolume` to `Convex.dualMixedVolume` on compact star bodies:
`starDualMixedVolume q K L = dualMixedVolume ((Module.finrank ℝ E : ℝ) - q) K L`. -/
theorem starDualMixedVolume_eq_dualMixedVolume (q : ℝ) {K L : Set E}
    (hK : IsStarBody K) (hL : IsStarBody L) :
    starDualMixedVolume q K L =
      dualMixedVolume ((Module.finrank ℝ E : ℝ) - q) K L := by
  rw [starDualMixedVolume_eq_integral_erayRadial q hK.toIsBoundedStarBody hL.toIsBoundedStarBody,
    dualMixedVolume_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
  rw [toReal_erayRadial_eq_radialFun hK.isCompact hK.zero_mem hu,
    toReal_erayRadial_eq_radialFun hL.isCompact hL.zero_mem hu, sub_sub_cancel]

/-- Swapped bridge from `Convex.starDualMixedVolume` to `Convex.dualMixedVolume` on compact star
bodies: `starDualMixedVolume q K L = dualMixedVolume q L K`. -/
theorem starDualMixedVolume_eq_dualMixedVolume_swap (q : ℝ) {K L : Set E}
    (hK : IsStarBody K) (hL : IsStarBody L) :
    starDualMixedVolume q K L = dualMixedVolume q L K := by
  rw [starDualMixedVolume_symm, starDualMixedVolume_eq_dualMixedVolume _ hL hK, sub_sub_cancel]

end Measure

end Basic

/-! ### Section 2: Integrability, volume recovery, positivity, and invariance -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Integrability of the extended dual mixed volume integrand on `sphere 0 1` against
`volume.toSphere` when `K` is a possibly-unbounded star body, `L` is a bounded star body, and
`finrank ℝ E < q`. -/
theorem integrable_starDualMixedIntegrand_of_gt_finrank {K L : Set E}
    (hK : IsStarSetBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) < q) :
    Integrable (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q))
      (volume : Measure E).toSphere :=
  integrable_of_continuous_sphere (continuous_starDualMixedIntegrand_of_gt_finrank hK hL hq)

/-- Integrability of the extended dual mixed volume integrand on `sphere 0 1` against
`volume.toSphere` for bounded star bodies `K, L` and any real exponent `q`. -/
theorem integrable_starDualMixedIntegrand (q : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    Integrable (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q))
      (volume : Measure E).toSphere :=
  integrable_of_continuous_sphere (continuous_starDualMixedIntegrand q hK hL)

/-- Diagonal volume identity: for a bounded star body `K` in a nontrivial finite-dimensional normed
space, `starDualMixedVolume q K K = volume.real K`. -/
theorem starDualMixedVolume_self [Nontrivial E] (q : ℝ) {K : Set E}
    (hK : IsBoundedStarBody K) :
    starDualMixedVolume q K K = (volume : Measure E).real K := by
  rw [starDualMixedVolume_eq_integral_erayRadial q hK hK, hK.volume_real_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
  have hpos : 0 < (erayRadial K u.val).toReal :=
    ENNReal.toReal_pos (hK.erayRadial_pos u.val).ne' (hK.erayRadial_ne_top hu)
  rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_natCast]

/-- Endpoint evaluation at `q = 0`: for a bounded star body `K` and any subset `L ⊆ E` in a
nontrivial finite-dimensional normed space, `starDualMixedVolume 0 K L = volume.real K`. -/
theorem starDualMixedVolume_zero [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) (L : Set E) :
    starDualMixedVolume 0 K L = (volume : Measure E).real K := by
  rw [starDualMixedVolume_def, hK.volume_real_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [add_zero, neg_zero, Real.rpow_zero, mul_one,
    toReal_erayGauge_rpow_eq_erayRadial hK u (Module.finrank ℝ E : ℝ), Real.rpow_natCast]

/-- Endpoint evaluation at `q = finrank ℝ E`: for any subset `K ⊆ E` and a bounded star body `L` in
a nontrivial finite-dimensional normed space,
`starDualMixedVolume (Module.finrank ℝ E) K L = volume.real L`. -/
theorem starDualMixedVolume_finrank [Nontrivial E] (K : Set E) {L : Set E}
    (hL : IsBoundedStarBody L) :
    starDualMixedVolume (Module.finrank ℝ E) K L = (volume : Measure E).real L := by
  rw [starDualMixedVolume_symm, sub_self]
  exact starDualMixedVolume_zero hL K

/-- Strict positivity of `Convex.starDualMixedVolume` for bounded star bodies `K, L` in a
nontrivial finite-dimensional normed space. -/
theorem starDualMixedVolume_pos [Nontrivial E] (q : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    0 < starDualMixedVolume q K L := by
  obtain ⟨u₀, -⟩ := sphere_nonempty_of_nontrivial (E := E)
  have hu₀ : u₀.val ≠ 0 := ne_zero_of_mem_sphere u₀.property
  have hpos_int : 0 < ∫ u : sphere (0 : E) 1,
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q) ∂(volume : Measure E).toSphere :=
    integral_pos_of_continuous_nonneg_exists_pos
      (continuous_starDualMixedIntegrand q hK hL)
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      ⟨u₀, mul_pos (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos hu₀) _)
        (Real.rpow_pos_of_pos (hL.toReal_erayGauge_pos hu₀) _)⟩
  rw [starDualMixedVolume_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)) hpos_int

/-- In the supercritical regime `finrank ℝ E < q`, for a possibly-unbounded star body `K` and a
bounded star body `L` in a nontrivial finite-dimensional normed space,
`0 < starDualMixedVolume q K L` holds if and only if `K ≠ univ`. -/
theorem starDualMixedVolume_pos_iff_ne_univ_of_gt_finrank [Nontrivial E] {K L : Set E}
    (hK : IsStarSetBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) < q) :
    0 < starDualMixedVolume q K L ↔ K ≠ univ := by
  constructor
  · intro hpos hKuniv
    subst hKuniv
    have hg0 : ∀ u : sphere (0 : E) 1, erayGauge (univ : Set E) u.val = 0 := fun u ↦ by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add, erayGauge_def]
      exact iInf₂_le ε ⟨hε, (ε : ℝ)⁻¹ • u.val, trivial,
        smul_inv_smul₀ (NNReal.coe_ne_zero.mpr hε.ne') u.val⟩
    have hexp_ne : -(Module.finrank ℝ E : ℝ) + q ≠ 0 := by linarith
    have hfun : (fun u : sphere (0 : E) 1 ↦
        (erayGauge (univ : Set E) u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
          (erayGauge L u.val).toReal ^ (-q)) = fun _ ↦ 0 := by
      funext u
      rw [hg0 u, ENNReal.toReal_zero, Real.zero_rpow hexp_ne, zero_mul]
    rw [starDualMixedVolume_def, hfun, integral_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hex_notMem : ∃ x : E, x ∉ K := by
      by_contra hall
      push Not at hall
      exact hne (eq_univ_of_forall hall)
    obtain ⟨x, hx⟩ := hex_notMem
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ hK.zero_mem)
    have hge1 : 1 ≤ erayGauge K x := le_of_not_gt fun hlt ↦ hx (hK.mem_of_erayGauge_lt_one hlt)
    have hge1_real : 1 ≤ (erayGauge K x).toReal := by
      have h := ENNReal.toReal_mono (hK.erayGauge_ne_top x) hge1
      rwa [ENNReal.toReal_one] at h
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_mem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    let u₀ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, hu_mem⟩
    have hx_eq : ‖x‖ • u₀.val = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have hgu_pos : 0 < (erayGauge K u₀.val).toReal := by
      have hsmul : (erayGauge K x).toReal = ‖x‖ * (erayGauge K u₀.val).toReal := by
        conv_lhs => rw [← hx_eq]
        exact toReal_erayGauge_smul_pos K hnorm_pos u₀.val
      nlinarith
    have hpos_int : 0 < ∫ u : sphere (0 : E) 1,
        (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
          (erayGauge L u.val).toReal ^ (-q) ∂(volume : Measure E).toSphere :=
      integral_pos_of_continuous_nonneg_exists_pos
        (continuous_starDualMixedIntegrand_of_gt_finrank hK hL hq)
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        ⟨u₀, mul_pos (Real.rpow_pos_of_pos hgu_pos _)
          (Real.rpow_pos_of_pos (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u₀.property)) _)⟩
    rw [starDualMixedVolume_def]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)) hpos_int

/-- Orthogonal invariance of `Convex.starDualMixedVolume` under any linear isometric equivalence
`φ : E ≃ₗᵢ[ℝ] E`. -/
@[simp]
theorem starDualMixedVolume_image_linearIsometryEquiv (φ : E ≃ₗᵢ[ℝ] E) (q : ℝ) (K L : Set E) :
    starDualMixedVolume q (φ '' K) (φ '' L) = starDualMixedVolume q K L := by
  rw [starDualMixedVolume_def, starDualMixedVolume_def]
  congr 1
  have hinv := (toSphere_addHaar_isGroupInvariantMeasure (volume : Measure E) ⊤)
    |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top φ)
    (fun u : sphere (0 : E) 1 ↦
      (erayGauge (φ '' K) u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge (φ '' L) u.val).toReal ^ (-q))
  refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [toHomeomorphSphere_apply]
  have himgK : φ '' K = φ.toLinearEquiv '' K := rfl
  have himgL : φ '' L = φ.toLinearEquiv '' L := rfl
  rw [himgK, himgL, erayGauge_image_linearEquiv, erayGauge_image_linearEquiv]
  change (erayGauge K (φ.symm (φ u.val))).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
    (erayGauge L (φ.symm (φ u.val))).toReal ^ (-q) = _
  rw [φ.symm_apply_apply]

/-- Central-reflection invariance: `starDualMixedVolume q (-K) (-L) = starDualMixedVolume q K L`. -/
@[simp]
theorem starDualMixedVolume_neg_neg (q : ℝ) (K L : Set E) :
    starDualMixedVolume q (-K) (-L) = starDualMixedVolume q K L := by
  have hnegSet (S : Set E) : -S = (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' S := by
    ext x
    simp only [Set.mem_neg, mem_image]
    have hneg_apply (z : E) : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) z = -z := rfl
    simp_rw [hneg_apply]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, neg_neg]⟩
  rw [hnegSet K, hnegSet L, starDualMixedVolume_image_linearIsometryEquiv]

/-- Evaluation of `Convex.starDualMixedVolume` when `L` is a positive spherical dilate of `K`:
if `0 < c` and `(erayGauge L u.val).toReal = c * (erayGauge K u.val).toReal` on `sphere 0 1`, then
`starDualMixedVolume q K L = c ^ (-q) * volume.real K`. -/
theorem starDualMixedVolume_eq_of_dilate [Nontrivial E] (q : ℝ) {K L : Set E}
    (hK : IsBoundedStarBody K) {c : ℝ} (hc : 0 < c)
    (hL : ∀ u : sphere (0 : E) 1, (erayGauge L u.val).toReal = c * (erayGauge K u.val).toReal) :
    starDualMixedVolume q K L = c ^ (-q) * (volume : Measure E).real K := by
  rw [starDualMixedVolume_def, ← starDualMixedVolume_self q hK, starDualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      (erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge L u.val).toReal ^ (-q)) =
    fun u ↦ c ^ (-q) *
      ((erayGauge K u.val).toReal ^ (-(Module.finrank ℝ E : ℝ) + q) *
        (erayGauge K u.val).toReal ^ (-q)) := by
    funext u
    rw [hL u, Real.mul_rpow hc.le ENNReal.toReal_nonneg]
    ring
  rw [heq, integral_const_mul]
  ring

/-- Exact evaluation of `Convex.starDualMixedVolume` on centered closed balls of positive radii. -/
theorem starDualMixedVolume_closedBall [Nontrivial E] (q : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    starDualMixedVolume q (closedBall (0 : E) r₁) (closedBall (0 : E) r₂) =
      r₁ ^ ((Module.finrank ℝ E : ℝ) - q) * r₂ ^ q *
        (volume : Measure E).real (closedBall (0 : E) 1) := by
  have heq1 : closedBall (0 : E) r₁ = r₁ • closedBall (0 : E) 1 := by
    rw [smul_unitClosedBall_of_nonneg hr₁.le]
  have heq2 : closedBall (0 : E) r₂ = r₂ • closedBall (0 : E) 1 := by
    rw [smul_unitClosedBall_of_nonneg hr₂.le]
  rw [heq1, heq2, starDualMixedVolume_smul_left q hr₁, starDualMixedVolume_smul_right q hr₂,
    starDualMixedVolume_self q (isBoundedStarBody_closedBall zero_lt_one), ← mul_assoc]

end FiniteDim

/-! ### Section 3: Lutwak's dual mixed volume inequalities and dilate characterization -/

section HolderInequalities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma integral_normalized_erayRadial_pow [Nontrivial E] {K : Set E}
    (hK : IsBoundedStarBody K) :
    ∫ u : sphere (0 : E) 1,
      (((Module.finrank ℝ E : ℝ) * (volume : Measure E).real K)⁻¹ *
        (erayRadial K u.val).toReal ^ Module.finrank ℝ E)
      ∂(volume : Measure E).toSphere = 1 := by
  have hVK_pos : 0 < (volume : Measure E).real K :=
    ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  rw [integral_const_mul]
  have hVK_eq := hK.volume_real_eq
  rw [show ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real K)⁻¹ *
      ∫ u : sphere (0 : E) 1, (erayRadial K u.val).toReal ^ Module.finrank ℝ E
        ∂(volume : Measure E).toSphere =
    ((volume : Measure E).real K)⁻¹ * ((Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, (erayRadial K u.val).toReal ^ Module.finrank ℝ E
        ∂(volume : Measure E).toSphere) by ring, ← hVK_eq, inv_mul_cancel₀ hVK_pos.ne']

/-- Lutwak's dual mixed volume upper bound in the intermediate regime `0 < q < finrank ℝ E`:
`starDualMixedVolume q K L ≤ volume.real K ^ ((n - q) / n) * volume.real L ^ (q / n)`. -/
theorem starDualMixedVolume_le_volume_rpow_of_pos_lt_finrank [Nontrivial E] {q : ℝ}
    (hq0 : 0 < q) (hqn : q < (Module.finrank ℝ E : ℝ)) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    starDualMixedVolume q K L ≤
      (volume : Measure E).real K ^
          (((Module.finrank ℝ E : ℝ) - q) / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real L ^ (q / (Module.finrank ℝ E : ℝ)) := by
  set n : ℕ := Module.finrank ℝ E
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set θ : ℝ := ((n : ℝ) - q) / (n : ℝ)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hqn) hn_pos
  have h1θ_eq : 1 - θ = q / (n : ℝ) := by dsimp [θ]; field_simp; ring
  have h1θ_pos : 0 < 1 - θ := h1θ_eq ▸ div_pos hq0 hn_pos
  set VK : ℝ := (volume : Measure E).real K
  set VL : ℝ := (volume : Measure E).real L
  have hVK_pos : 0 < VK := ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hVL_pos : 0 < VL := ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  set b : sphere (0 : E) 1 → ℝ := fun u ↦ ((n : ℝ) * VK)⁻¹ * (erayRadial K u.val).toReal ^ n
  set c : sphere (0 : E) 1 → ℝ := fun u ↦ ((n : ℝ) * VL)⁻¹ * (erayRadial L u.val).toReal ^ n
  have hpt : ∀ u : sphere (0 : E) 1,
      ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
          ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q) ≤
        θ * b u + (1 - θ) * c u := by
    intro u
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hrK : 0 < (erayRadial K u.val).toReal :=
      ENNReal.toReal_pos (hK.erayRadial_pos u.val).ne' (hK.erayRadial_ne_top hu)
    have hrL : 0 < (erayRadial L u.val).toReal :=
      ENNReal.toReal_pos (hL.erayRadial_pos u.val).ne' (hL.erayRadial_ne_top hu)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_pos.le
      (mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hVK_pos).le) (pow_nonneg hrK.le n))
      (mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hVL_pos).le) (pow_nonneg hrL.le n))
      (add_sub_cancel θ 1)
    have hpowK : ((erayRadial K u.val).toReal ^ n) ^ θ =
        (erayRadial K u.val).toReal ^ ((n : ℝ) - q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrK.le, show (n : ℝ) * θ = (n : ℝ) - q from
        mul_div_cancel₀ _ hn_pos.ne']
    have hpowL : ((erayRadial L u.val).toReal ^ n) ^ (1 - θ) = (erayRadial L u.val).toReal ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrL.le, h1θ_eq, mul_div_cancel₀ _ hn_pos.ne']
    have hn_theta : ((n : ℝ) * VK) ^ θ * ((n : ℝ) * VL) ^ (1 - θ) =
        (n : ℝ) * VK ^ θ * VL ^ (1 - θ) := by
      rw [Real.mul_rpow hn_pos.le hVK_pos.le, Real.mul_rpow hn_pos.le hVL_pos.le]
      calc ((n : ℝ) ^ θ * VK ^ θ) * ((n : ℝ) ^ (1 - θ) * VL ^ (1 - θ))
          = ((n : ℝ) ^ θ * (n : ℝ) ^ (1 - θ)) * VK ^ θ * VL ^ (1 - θ) := by ring
        _ = (n : ℝ) * VK ^ θ * VL ^ (1 - θ) := by
          rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    have hlhs : b u ^ θ * c u ^ (1 - θ) = ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
        ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q) := by
      dsimp [b, c]
      rw [Real.mul_rpow (inv_nonneg.mpr (mul_pos hn_pos hVK_pos).le) (pow_nonneg hrK.le n),
        Real.mul_rpow (inv_nonneg.mpr (mul_pos hn_pos hVL_pos).le) (pow_nonneg hrL.le n),
        Real.inv_rpow (mul_pos hn_pos hVK_pos).le, Real.inv_rpow (mul_pos hn_pos hVL_pos).le,
        hpowK, hpowL]
      calc (((n : ℝ) * VK) ^ θ)⁻¹ * (erayRadial K u.val).toReal ^ ((n : ℝ) - q) *
            ((((n : ℝ) * VL) ^ (1 - θ))⁻¹ * (erayRadial L u.val).toReal ^ q)
          = ((((n : ℝ) * VK) ^ θ)⁻¹ * (((n : ℝ) * VL) ^ (1 - θ))⁻¹) *
            ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q) := by
            ring
        _ = ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
            ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q) := by
          rw [← mul_inv, hn_theta]
    rwa [hlhs] at hamgm
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦
      ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
        ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q)) σ :=
    integrable_of_continuous_sphere
      (continuous_const.mul (continuous_toReal_erayRadial_rpow_mul hK hL ((n : ℝ) - q) q))
  have hint_b : Integrable b σ :=
    integrable_of_continuous_sphere (continuous_const.mul (hK.continuous_toReal_erayRadial.pow n))
  have hint_c : Integrable c σ :=
    integrable_of_continuous_sphere (continuous_const.mul (hL.continuous_toReal_erayRadial.pow n))
  have hint_le : ∫ u, ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
      ((erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q) ∂σ ≤
        ∫ u, (θ * b u + (1 - θ) * c u) ∂σ :=
    integral_mono hint_lhs ((hint_b.const_mul θ).add (hint_c.const_mul (1 - θ))) hpt
  have hrhs_int : ∫ u, (θ * b u + (1 - θ) * c u) ∂σ = 1 := by
    rw [integral_add (hint_b.const_mul θ) (hint_c.const_mul (1 - θ)),
      integral_const_mul θ b, integral_const_mul (1 - θ) c,
      integral_normalized_erayRadial_pow hK, integral_normalized_erayRadial_pow hL]
    ring
  rw [integral_const_mul, hrhs_int, show ((n : ℝ) * VK ^ θ * VL ^ (1 - θ))⁻¹ *
      ∫ u, (erayRadial K u.val).toReal ^ ((n : ℝ) - q) * (erayRadial L u.val).toReal ^ q ∂σ =
        starDualMixedVolume q K L / (VK ^ θ * VL ^ (1 - θ)) by
    rw [starDualMixedVolume_eq_integral_erayRadial q hK hL]; dsimp [n, σ]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hVK_pos θ).ne',
      (Real.rpow_pos_of_pos hVL_pos (1 - θ)).ne']] at hint_le
  have hres := (div_le_one (mul_pos (Real.rpow_pos_of_pos hVK_pos θ)
    (Real.rpow_pos_of_pos hVL_pos (1 - θ)))).mp hint_le
  rwa [h1θ_eq] at hres

/-- Private weighted-AM-GM core for `q < 0`: returns both the nonnegativity of the spherical
discrepancy `D` and the integral identity `∫ D = 1 - VK / (V ^ θ * VL ^ (1 - θ))`. -/
private lemma neg_amgm_discrepancy [Nontrivial E] {q : ℝ} (hq : q < 0) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let θ : ℝ := n / (n - q)
    let V : ℝ := starDualMixedVolume q K L
    let VK : ℝ := (volume : Measure E).real K
    let VL : ℝ := (volume : Measure E).real L
    let b : sphere (0 : E) 1 → ℝ := fun u ↦
      (n * V)⁻¹ * ((erayRadial K u.val).toReal ^ (n - q) * (erayRadial L u.val).toReal ^ q)
    let c : sphere (0 : E) 1 → ℝ := fun u ↦
      (n * VL)⁻¹ * (erayRadial L u.val).toReal ^ Module.finrank ℝ E
    (∀ u, b u ^ θ * c u ^ (1 - θ) ≤ θ * b u + (1 - θ) * c u) ∧
    (∫ u, (θ * b u + (1 - θ) * c u - b u ^ θ * c u ^ (1 - θ))
        ∂(volume : Measure E).toSphere = 1 - VK / (V ^ θ * VL ^ (1 - θ))) := by
  intro n θ V VK VL b c
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hnq_pos : 0 < n - q := by linarith
  have hθ_pos : 0 < θ := div_pos hn_pos hnq_pos
  have h1θ_eq : 1 - θ = (-q) / (n - q) := by dsimp [θ]; field_simp; ring
  have h1θ_pos : 0 < 1 - θ := h1θ_eq ▸ div_pos (neg_pos.mpr hq) hnq_pos
  have hV_pos : 0 < V := starDualMixedVolume_pos q hK hL
  have hVL_pos : 0 < VL := ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  have hb_nn : ∀ u, 0 ≤ b u := fun u ↦
    mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hV_pos).le)
      (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hc_nn : ∀ u, 0 ≤ c u := fun u ↦
    mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hVL_pos).le)
      (pow_nonneg ENNReal.toReal_nonneg _)
  have hpt : ∀ u, b u ^ θ * c u ^ (1 - θ) ≤ θ * b u + (1 - θ) * c u := fun u ↦
    Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_pos.le (hb_nn u) (hc_nn u)
      (add_sub_cancel θ 1)
  refine ⟨hpt, ?_⟩
  have hprod_eq : ∀ u : sphere (0 : E) 1,
      b u ^ θ * c u ^ (1 - θ) =
        (n * V ^ θ * VL ^ (1 - θ))⁻¹ * (erayRadial K u.val).toReal ^ Module.finrank ℝ E := by
    intro u
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hrK : 0 < (erayRadial K u.val).toReal :=
      ENNReal.toReal_pos (hK.erayRadial_pos u.val).ne' (hK.erayRadial_ne_top hu)
    have hrL : 0 < (erayRadial L u.val).toReal :=
      ENNReal.toReal_pos (hL.erayRadial_pos u.val).ne' (hL.erayRadial_ne_top hu)
    have hFG : ((erayRadial K u.val).toReal ^ (n - q) * (erayRadial L u.val).toReal ^ q) ^ θ *
        ((erayRadial L u.val).toReal ^ Module.finrank ℝ E) ^ (1 - θ) =
          (erayRadial K u.val).toReal ^ Module.finrank ℝ E := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hrK _).le (Real.rpow_pos_of_pos hrL _).le,
        ← Real.rpow_mul hrK.le, ← Real.rpow_mul hrL.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hrL.le]
      have hexpK : (n - q) * θ = n := by dsimp [θ]; exact mul_div_cancel₀ _ hnq_pos.ne'
      have hexpL : q * θ + n * (1 - θ) = 0 := by
        rw [h1θ_eq]
        dsimp [θ]
        field_simp
        ring
      rw [hexpK, mul_assoc, ← Real.rpow_add hrL, hexpL, Real.rpow_zero, mul_one,
        Real.rpow_natCast]
    have hden : (n * V) ^ θ * (n * VL) ^ (1 - θ) = n * V ^ θ * VL ^ (1 - θ) := by
      rw [Real.mul_rpow hn_pos.le hV_pos.le, Real.mul_rpow hn_pos.le hVL_pos.le]
      calc (n ^ θ * V ^ θ) * (n ^ (1 - θ) * VL ^ (1 - θ))
          = (n ^ θ * n ^ (1 - θ)) * V ^ θ * VL ^ (1 - θ) := by ring
        _ = n * V ^ θ * VL ^ (1 - θ) := by
          rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    dsimp [b, c]
    rw [Real.mul_rpow (inv_nonneg.mpr (mul_pos hn_pos hV_pos).le)
        (mul_nonneg (Real.rpow_nonneg hrK.le _) (Real.rpow_nonneg hrL.le _)),
      Real.mul_rpow (inv_nonneg.mpr (mul_pos hn_pos hVL_pos).le) (pow_nonneg hrL.le _),
      Real.inv_rpow (mul_pos hn_pos hV_pos).le, Real.inv_rpow (mul_pos hn_pos hVL_pos).le]
    calc ((n * V) ^ θ)⁻¹ *
          ((erayRadial K u.val).toReal ^ (n - q) * (erayRadial L u.val).toReal ^ q) ^ θ *
          (((n * VL) ^ (1 - θ))⁻¹ * ((erayRadial L u.val).toReal ^ Module.finrank ℝ E) ^ (1 - θ))
        = (((n * V) ^ θ)⁻¹ * ((n * VL) ^ (1 - θ))⁻¹) *
          (((erayRadial K u.val).toReal ^ (n - q) * (erayRadial L u.val).toReal ^ q) ^ θ *
            ((erayRadial L u.val).toReal ^ Module.finrank ℝ E) ^ (1 - θ)) := by ring
      _ = (n * V ^ θ * VL ^ (1 - θ))⁻¹ * (erayRadial K u.val).toReal ^ Module.finrank ℝ E := by
        rw [← mul_inv, hden, hFG]
  have hb_cont : Continuous b :=
    continuous_const.mul (continuous_toReal_erayRadial_rpow_mul hK hL (n - q) q)
  have hc_cont : Continuous c :=
    continuous_const.mul (hL.continuous_toReal_erayRadial.pow _)
  have hint_b : Integrable b σ := integrable_of_continuous_sphere hb_cont
  have hint_c : Integrable c σ := integrable_of_continuous_sphere hc_cont
  have hint_prod : Integrable (fun u ↦ b u ^ θ * c u ^ (1 - θ)) σ := by
    rw [funext hprod_eq]
    exact integrable_of_continuous_sphere
      (continuous_const.mul (hK.continuous_toReal_erayRadial.pow _))
  have hb_int : ∫ u, b u ∂σ = 1 := by
    dsimp [b]
    rw [integral_const_mul]
    have hV_rad : V = n⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ (n - q) *
        (erayRadial L u.val).toReal ^ q ∂σ :=
      starDualMixedVolume_eq_integral_erayRadial q hK hL
    rw [show (n * V)⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ (n - q) *
        (erayRadial L u.val).toReal ^ q ∂σ =
      V⁻¹ * (n⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ (n - q) *
        (erayRadial L u.val).toReal ^ q ∂σ) by ring, ← hV_rad, inv_mul_cancel₀ hV_pos.ne']
  have hc_int : ∫ u, c u ∂σ = 1 := integral_normalized_erayRadial_pow hL
  have hprod_int : ∫ u, b u ^ θ * c u ^ (1 - θ) ∂σ = VK / (V ^ θ * VL ^ (1 - θ)) := by
    rw [funext hprod_eq, integral_const_mul]
    have hVK_rad : VK = n⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ Module.finrank ℝ E ∂σ :=
      hK.volume_real_eq
    rw [show (n * V ^ θ * VL ^ (1 - θ))⁻¹ *
        ∫ u, (erayRadial K u.val).toReal ^ Module.finrank ℝ E ∂σ =
      (V ^ θ * VL ^ (1 - θ))⁻¹ *
        (n⁻¹ * ∫ u, (erayRadial K u.val).toReal ^ Module.finrank ℝ E ∂σ) by ring,
      ← hVK_rad, inv_mul_eq_div]
  have hint_lin : Integrable (fun u ↦ θ * b u + (1 - θ) * c u) σ :=
    (hint_b.const_mul θ).add (hint_c.const_mul (1 - θ))
  rw [integral_sub hint_lin hint_prod,
    integral_add (hint_b.const_mul θ) (hint_c.const_mul (1 - θ)),
    integral_const_mul θ b, integral_const_mul (1 - θ) c, hb_int, hc_int, hprod_int]
  ring

/-- Lutwak's dual mixed volume inequality in the negative regime `q < 0`:
`volume.real K ^ ((n - q) / n) * volume.real L ^ (q / n) ≤ starDualMixedVolume q K L`. -/
theorem starDualMixedVolume_ge_volume_rpow_of_neg [Nontrivial E] {q : ℝ} (hq : q < 0)
    {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    (volume : Measure E).real K ^
        (((Module.finrank ℝ E : ℝ) - q) / (Module.finrank ℝ E : ℝ)) *
      (volume : Measure E).real L ^ (q / (Module.finrank ℝ E : ℝ)) ≤
        starDualMixedVolume q K L := by
  obtain ⟨hpt, hint⟩ := neg_amgm_discrepancy hq hK hL
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set θ : ℝ := n / (n - q)
  set V : ℝ := starDualMixedVolume q K L
  set VK : ℝ := (volume : Measure E).real K
  set VL : ℝ := (volume : Measure E).real L
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hnq_pos : 0 < n - q := by linarith
  have hV_pos : 0 < V := starDualMixedVolume_pos q hK hL
  have hVK_pos : 0 < VK := ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hVL_pos : 0 < VL := ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  have hint_nn : 0 ≤ 1 - VK / (V ^ θ * VL ^ (1 - θ)) := by
    rw [← hint]
    exact integral_nonneg fun u ↦ sub_nonneg.mpr (hpt u)
  have hden_pos : 0 < V ^ θ * VL ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hV_pos θ) (Real.rpow_pos_of_pos hVL_pos (1 - θ))
  have hVK_le : VK ≤ V ^ θ * VL ^ (1 - θ) := (div_le_one hden_pos).mp (sub_nonneg.mp hint_nn)
  have hexp_pos : 0 < (n - q) / n := div_pos hnq_pos hn_pos
  have hrpow := Real.rpow_le_rpow hVK_pos.le hVK_le hexp_pos.le
  have hθ_inv : θ * ((n - q) / n) = 1 := by
    dsimp [θ]
    field_simp
  have h1θ_mul : (1 - θ) * ((n - q) / n) = -q / n := by
    dsimp [θ]
    field_simp
    ring
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hV_pos θ).le (Real.rpow_pos_of_pos hVL_pos (1 - θ)).le,
    ← Real.rpow_mul hV_pos.le, hθ_inv, Real.rpow_one,
    ← Real.rpow_mul hVL_pos.le, h1θ_mul] at hrpow
  have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos hVL_pos (q / n)).le
  have hcancel : VL ^ (-q / n) * VL ^ (q / n) = 1 := by
    rw [← Real.rpow_add hVL_pos, show -q / n + q / n = 0 by ring, Real.rpow_zero]
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

/-- Equality characterization in Lutwak's dual mixed volume inequality for `q < 0`:
`starDualMixedVolume q K L = volume.real K ^ ((n - q) / n) * volume.real L ^ (q / n)` holds if and
only if `L` is a positive dilate of `K` on the unit sphere. -/
theorem starDualMixedVolume_eq_volume_rpow_iff_dilate [Nontrivial E] {q : ℝ} (hq : q < 0)
    {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    starDualMixedVolume q K L =
      (volume : Measure E).real K ^
          (((Module.finrank ℝ E : ℝ) - q) / (Module.finrank ℝ E : ℝ)) *
        (volume : Measure E).real L ^ (q / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ u : sphere (0 : E) 1, (erayGauge L u.val).toReal = c * (erayGauge K u.val).toReal := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hnq_pos : 0 < n - q := by linarith
  set VK : ℝ := (volume : Measure E).real K
  set VL : ℝ := (volume : Measure E).real L
  have hVK_pos : 0 < VK := ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hVL_pos : 0 < VL := ENNReal.toReal_pos hL.volume_pos.ne' hL.volume_lt_top.ne
  constructor
  · intro heq
    obtain ⟨hpt, hint⟩ := neg_amgm_discrepancy hq hK hL
    set θ : ℝ := n / (n - q)
    set V : ℝ := starDualMixedVolume q K L
    have hV_pos : 0 < V := starDualMixedVolume_pos q hK hL
    have hθ_pos : 0 < θ := div_pos hn_pos hnq_pos
    have h1θ_eq : 1 - θ = (-q) / (n - q) := by dsimp [θ]; field_simp; ring
    have h1θ_pos : 0 < 1 - θ := h1θ_eq ▸ div_pos (neg_pos.mpr hq) hnq_pos
    have hVK_eq : VK = V ^ θ * VL ^ (1 - θ) := by
      have hrw : V = VK ^ ((n - q) / n) * VL ^ (q / n) := heq
      rw [hrw, Real.mul_rpow (Real.rpow_pos_of_pos hVK_pos _).le
        (Real.rpow_pos_of_pos hVL_pos _).le, ← Real.rpow_mul hVK_pos.le,
        ← Real.rpow_mul hVL_pos.le]
      have hexpK : (n - q) / n * θ = 1 := by dsimp [θ]; field_simp
      have hexpL : q / n * θ + (1 - θ) = 0 := by
        rw [h1θ_eq]; dsimp [θ]; field_simp; ring
      rw [hexpK, Real.rpow_one, mul_assoc, ← Real.rpow_add hVL_pos, hexpL, Real.rpow_zero, mul_one]
    have hdiv_one : VK / (V ^ θ * VL ^ (1 - θ)) = 1 := by
      rw [hVK_eq, div_self (mul_pos (Real.rpow_pos_of_pos hV_pos θ)
        (Real.rpow_pos_of_pos hVL_pos (1 - θ))).ne']
    set b : sphere (0 : E) 1 → ℝ := fun u ↦
      (n * V)⁻¹ * ((erayRadial K u.val).toReal ^ (n - q) * (erayRadial L u.val).toReal ^ q)
    set c : sphere (0 : E) 1 → ℝ := fun u ↦
      (n * VL)⁻¹ * (erayRadial L u.val).toReal ^ Module.finrank ℝ E
    have hb_cont : Continuous b :=
      continuous_const.mul (continuous_toReal_erayRadial_rpow_mul hK hL (n - q) q)
    have hc_cont : Continuous c :=
      continuous_const.mul (hL.continuous_toReal_erayRadial.pow _)
    have hD_cont : Continuous (fun u ↦ θ * b u + (1 - θ) * c u - b u ^ θ * c u ^ (1 - θ)) := by
      refine ((continuous_const.mul hb_cont).add (continuous_const.mul hc_cont)).sub ?_
      exact (hb_cont.rpow_const fun _ ↦ Or.inr hθ_pos.le).mul
        (hc_cont.rpow_const fun _ ↦ Or.inr h1θ_pos.le)
    have hint_zero : ∫ u, (θ * b u + (1 - θ) * c u - b u ^ θ * c u ^ (1 - θ))
        ∂(volume : Measure E).toSphere = 0 := by
      rw [hint, hdiv_one, sub_self]
    refine ⟨(V / VL) ^ (1 / (n - q)), Real.rpow_pos_of_pos (div_pos hV_pos hVL_pos) _, fun u ↦ ?_⟩
    have hDu0 := eq_zero_of_continuous_nonneg_integral_eq_zero hD_cont
      (fun v ↦ sub_nonneg.mpr (hpt v)) hint_zero u
    have hamgm_eq : b u ^ θ * c u ^ (1 - θ) = θ * b u + (1 - θ) * c u :=
      (sub_eq_zero.mp hDu0).symm
    have hb_nn : 0 ≤ b u :=
      mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hV_pos).le)
        (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hc_nn : 0 ≤ c u :=
      mul_nonneg (inv_nonneg.mpr (mul_pos hn_pos hVL_pos).le)
        (pow_nonneg ENNReal.toReal_nonneg _)
    have hbc : b u = c u :=
      (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hθ_pos h1θ_pos hb_nn hc_nn
        (add_sub_cancel θ 1)).mp hamgm_eq
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hgK_pos : 0 < (erayGauge K u.val).toReal := hK.toReal_erayGauge_pos hu
    have hgL_pos : 0 < (erayGauge L u.val).toReal := hL.toReal_erayGauge_pos hu
    have hrK_inv : (erayRadial K u.val).toReal = ((erayGauge K u.val).toReal)⁻¹ := by
      rw [erayRadial_def, ENNReal.toReal_inv]
    have hrL_inv : (erayRadial L u.val).toReal = ((erayGauge L u.val).toReal)⁻¹ := by
      rw [erayRadial_def, ENNReal.toReal_inv]
    have hpow_eq : (erayGauge L u.val).toReal ^ (n - q) =
        (V / VL) * (erayGauge K u.val).toReal ^ (n - q) := by
      dsimp [b, c] at hbc
      rw [hrK_inv, hrL_inv, ← Real.rpow_natCast,
        Real.inv_rpow hgK_pos.le, Real.inv_rpow hgL_pos.le, Real.inv_rpow hgL_pos.le] at hbc
      have hnV_ne : n * V ≠ 0 := (mul_pos hn_pos hV_pos).ne'
      have hnVL_ne : n * VL ≠ 0 := (mul_pos hn_pos hVL_pos).ne'
      have hK_ne : (erayGauge K u.val).toReal ^ (n - q) ≠ 0 :=
        (Real.rpow_pos_of_pos hgK_pos _).ne'
      have hL_q_ne : (erayGauge L u.val).toReal ^ q ≠ 0 := (Real.rpow_pos_of_pos hgL_pos _).ne'
      have hL_n_eq : (erayGauge L u.val).toReal ^ n =
          (erayGauge L u.val).toReal ^ (n - q) * (erayGauge L u.val).toReal ^ q := by
        rw [← Real.rpow_add hgL_pos, sub_add_cancel]
      rw [show ((Module.finrank ℝ E : ℕ) : ℝ) = n from rfl, hL_n_eq] at hbc
      field_simp [hn_pos.ne', hV_pos.ne', hVL_pos.ne', hK_ne, hL_q_ne] at hbc ⊢
      linarith
    have hroot : ((erayGauge L u.val).toReal ^ (n - q)) ^ (1 / (n - q)) =
        ((V / VL) * (erayGauge K u.val).toReal ^ (n - q)) ^ (1 / (n - q)) :=
      congrArg (fun x : ℝ ↦ x ^ (1 / (n - q))) hpow_eq
    rw [← Real.rpow_mul hgL_pos.le, mul_one_div_cancel hnq_pos.ne', Real.rpow_one,
      Real.mul_rpow (div_pos hV_pos hVL_pos).le (Real.rpow_pos_of_pos hgK_pos _).le,
      ← Real.rpow_mul hgK_pos.le, mul_one_div_cancel hnq_pos.ne', Real.rpow_one] at hroot
    exact hroot
  · rintro ⟨c, hc_pos, hgauge⟩
    have hV_dil := starDualMixedVolume_eq_of_dilate q hK hc_pos hgauge
    have hVL_dil : VL = c ^ (-n) * VK := by
      dsimp [VL]
      rw [← starDualMixedVolume_finrank K hL,
        starDualMixedVolume_eq_of_dilate (Module.finrank ℝ E) hK hc_pos hgauge]
    rw [hV_dil, hVL_dil, Real.mul_rpow (Real.rpow_pos_of_pos hc_pos (-n)).le hVK_pos.le,
      ← Real.rpow_mul hc_pos.le]
    have hexp_c : -n * (q / n) = -q := by field_simp
    have hexp_VK : (n - q) / n + q / n = 1 := by field_simp; ring
    rw [hexp_c]
    calc c ^ (-q) * VK
        = c ^ (-q) * (VK ^ ((n - q) / n) * VK ^ (q / n)) := by
          rw [← Real.rpow_add hVK_pos, hexp_VK, Real.rpow_one]
      _ = VK ^ ((n - q) / n) * (c ^ (-q) * VK ^ (q / n)) := by ring

/-- Lutwak's dual mixed volume inequality in the supercritical regime `finrank ℝ E < q` for bounded
star bodies `K, L`:
`volume.real K ^ ((n - q) / n) * volume.real L ^ (q / n) ≤ starDualMixedVolume q K L`. -/
theorem starDualMixedVolume_ge_volume_rpow_of_gt_finrank [Nontrivial E] {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) < q) {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    (volume : Measure E).real K ^
        (((Module.finrank ℝ E : ℝ) - q) / (Module.finrank ℝ E : ℝ)) *
      (volume : Measure E).real L ^ (q / (Module.finrank ℝ E : ℝ)) ≤
        starDualMixedVolume q K L := by
  have hneg : (Module.finrank ℝ E : ℝ) - q < 0 := sub_neg.mpr hq
  have h := starDualMixedVolume_ge_volume_rpow_of_neg hneg hL hK
  rw [sub_sub_cancel, mul_comm] at h
  rwa [starDualMixedVolume_symm]

end HolderInequalities

/-! ### Section 4: Spherical $L^p \to L^\infty$ power limit -/

section PowerLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Spherical $L^p \to L^\infty$ power limit connecting `Convex.starDualMixedVolume` to
`Convex.starDilationFactor`: for bounded star bodies `K, L` in a nontrivial finite-dimensional
normed space and `0 < s`,
`starDualMixedVolume (-s * p) K L ^ (1 / p) → starDilationFactor s K L` as `p → ∞`. -/
theorem tendsto_starDualMixedVolume_neg_mul_rpow_one_div_atTop [Nontrivial E] {s : ℝ} (hs : 0 < s)
    {K L : Set E} (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) :
    Tendsto (fun p : ℝ ↦ starDualMixedVolume (-s * p) K L ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K L)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  set φ : sphere (0 : E) 1 → ℝ := fun u ↦
    (erayGauge K u.val).toReal ^ (-s) * (erayGauge L u.val).toReal ^ s
  have hφ_cont : Continuous φ := continuous_erayGauge_rpow_mul hs.le hK hL.toIsStarSetBody
  have hφ_nn : ∀ u, 0 ≤ φ u := fun _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  set w : sphere (0 : E) 1 → ℝ := fun u ↦ n⁻¹ * (erayGauge K u.val).toReal ^ (-n)
  have hw_cont : Continuous w :=
    continuous_const.mul (hK.continuous_erayGauge.rpow_const fun u ↦
      Or.inl (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne')
  have hw_pos : ∀ u, 0 < w u := fun u ↦
    mul_pos (inv_pos.mpr hn_pos)
      (Real.rpow_pos_of_pos (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)) _)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨u_min, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn sphere_nonempty_of_nontrivial hw_cont.continuousOn
  obtain ⟨u_max, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn sphere_nonempty_of_nontrivial hw_cont.continuousOn
  set m : ℝ := w u_min
  set M : ℝ := w u_max
  have hm_pos : 0 < m := hw_pos u_min
  have hM_pos : 0 < M := hw_pos u_max
  have hId_eq : ∀ p : ℝ, starDualMixedVolume (-s * p) K L =
      ∫ u, w u * φ u ^ p ∂σ := by
    intro p
    rw [starDualMixedVolume_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hgK : 0 < (erayGauge K u.val).toReal := hK.toReal_erayGauge_pos hu
    have hgL : 0 < (erayGauge L u.val).toReal := hL.toReal_erayGauge_pos hu
    dsimp [w, φ, n]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hgK (-s)).le (Real.rpow_pos_of_pos hgL s).le,
      ← Real.rpow_mul hgK.le, ← Real.rpow_mul hgL.le,
      show -n + -s * p = -n + (-s) * p by ring, Real.rpow_add hgK,
      show -(-s * p) = s * p by ring]
    ring
  have hlim_int : Tendsto (fun p : ℝ ↦ (∫ u, φ u ^ p ∂σ) ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K L)) := by
    rw [starDilationFactor_def]
    exact tendsto_integral_sphere_rpow_one_div_atTop hφ_cont hφ_nn
  have hlim_one_div : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_m : Tendsto (fun p : ℝ ↦ m ^ (1 / p)) atTop (𝓝 1) := by
    have h := (continuousAt_const_rpow (a := m) (b := 0) hm_pos.ne').tendsto.comp hlim_one_div
    simpa [Function.comp_def] using h
  have hlim_M : Tendsto (fun p : ℝ ↦ M ^ (1 / p)) atTop (𝓝 1) := by
    have h := (continuousAt_const_rpow (a := M) (b := 0) hM_pos.ne').tendsto.comp hlim_one_div
    simpa [Function.comp_def] using h
  have hlow : Tendsto (fun p : ℝ ↦ m ^ (1 / p) * (∫ u, φ u ^ p ∂σ) ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K L)) := by
    simpa using hlim_m.mul hlim_int
  have hhigh : Tendsto (fun p : ℝ ↦ M ^ (1 / p) * (∫ u, φ u ^ p ∂σ) ^ (1 / p))
      atTop (𝓝 (starDilationFactor s K L)) := by
    simpa using hlim_M.mul hlim_int
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hint_φ : Integrable (fun u ↦ φ u ^ p) σ :=
      integrable_of_continuous_sphere (hφ_cont.rpow_const fun _ ↦ Or.inr hp.le)
    have hint_wφ : Integrable (fun u ↦ w u * φ u ^ p) σ :=
      integrable_of_continuous_sphere (hw_cont.mul (hφ_cont.rpow_const fun _ ↦ Or.inr hp.le))
    have hint_le : m * ∫ u, φ u ^ p ∂σ ≤ starDualMixedVolume (-s * p) K L := by
      rw [hId_eq p, ← integral_const_mul]
      exact integral_mono (hint_φ.const_mul m) hint_wφ fun u ↦
        mul_le_mul_of_nonneg_right (hmin (mem_univ u)) (Real.rpow_nonneg (hφ_nn u) p)
    have hint_nn : 0 ≤ ∫ u, φ u ^ p ∂σ := integral_nonneg fun u ↦ Real.rpow_nonneg (hφ_nn u) p
    calc m ^ (1 / p) * (∫ u, φ u ^ p ∂σ) ^ (1 / p)
        = (m * ∫ u, φ u ^ p ∂σ) ^ (1 / p) :=
          (Real.mul_rpow hm_pos.le hint_nn (z := 1 / p)).symm
      _ ≤ starDualMixedVolume (-s * p) K L ^ (1 / p) :=
        Real.rpow_le_rpow (mul_nonneg hm_pos.le hint_nn) hint_le (one_div_pos.mpr hp).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hint_φ : Integrable (fun u ↦ φ u ^ p) σ :=
      integrable_of_continuous_sphere (hφ_cont.rpow_const fun _ ↦ Or.inr hp.le)
    have hint_wφ : Integrable (fun u ↦ w u * φ u ^ p) σ :=
      integrable_of_continuous_sphere (hw_cont.mul (hφ_cont.rpow_const fun _ ↦ Or.inr hp.le))
    have hint_le : starDualMixedVolume (-s * p) K L ≤ M * ∫ u, φ u ^ p ∂σ := by
      rw [hId_eq p, ← integral_const_mul]
      exact integral_mono hint_wφ (hint_φ.const_mul M) fun u ↦
        mul_le_mul_of_nonneg_right (hmax (mem_univ u)) (Real.rpow_nonneg (hφ_nn u) p)
    have hint_nn : 0 ≤ ∫ u, φ u ^ p ∂σ := integral_nonneg fun u ↦ Real.rpow_nonneg (hφ_nn u) p
    calc starDualMixedVolume (-s * p) K L ^ (1 / p)
        ≤ (M * ∫ u, φ u ^ p ∂σ) ^ (1 / p) :=
          Real.rpow_le_rpow (starDualMixedVolume_nonneg _ K L) hint_le (one_div_pos.mpr hp).le
      _ = M ^ (1 / p) * (∫ u, φ u ^ p ∂σ) ^ (1 / p) :=
          Real.mul_rpow hM_pos.le hint_nn (z := 1 / p)

end PowerLimit

/-! ### Section 5: Filter-generic dominated convergence theorems -/

section DominatedConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Filter-generic dominated convergence for star-body volume: if `Lfam i` is eventually a bounded
star body with gauges eventually bounded below by `c > 0` almost everywhere on `sphere 0 1` and
converging almost everywhere to `(erayGauge L ·).toReal`, then `volume.real (Lfam i)` converges to
`volume.real L`. -/
theorem tendsto_volume_real_of_tendsto_erayGauge [Nontrivial E] {L : Set E}
    (hL : IsBoundedStarBody L) {Lfam : ι → Set E}
    (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hbdd : ∃ c > 0, ∀ᶠ i in l, ∀ᵐ u ∂(volume : Measure E).toSphere,
      c ≤ (erayGauge (Lfam i) u.val).toReal)
    (hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun i ↦ (erayGauge (Lfam i) u.val).toReal) l (𝓝 (erayGauge L u.val).toReal)) :
    Tendsto (fun i ↦ (volume : Measure E).real (Lfam i)) l (𝓝 ((volume : Measure E).real L)) := by
  set n : ℕ := Module.finrank ℝ E
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  obtain ⟨c, hc_pos, hbc⟩ := hbdd
  have hlim_int :
      Tendsto (fun i ↦ ∫ u : sphere (0 : E) 1, (erayRadial (Lfam i) u.val).toReal ^ n ∂σ)
        l (𝓝 (∫ u : sphere (0 : E) 1, (erayRadial L u.val).toReal ^ n ∂σ)) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨(c⁻¹) ^ n, ?_⟩ ?_
    · filter_upwards [hLfam] with i hi
      exact (hi.continuous_toReal_erayRadial.pow n).aestronglyMeasurable
    · filter_upwards [hbc] with i hi
      filter_upwards [hi] with u hu_le
      rw [Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg n), erayRadial_def,
        ENNReal.toReal_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (inv_anti₀ hc_pos hu_le) n
    · filter_upwards [hlim] with u hu_lim
      have hgL_ne : (erayGauge L u.val).toReal ≠ 0 :=
        (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
      have hrad_lim : Tendsto (fun i ↦ (erayRadial (Lfam i) u.val).toReal) l
          (𝓝 (erayRadial L u.val).toReal) := by
        simp_rw [erayRadial_def, ENNReal.toReal_inv]
        exact hu_lim.inv₀ hgL_ne
      exact hrad_lim.pow n
  have hmul := tendsto_const_nhds (x := (n : ℝ)⁻¹).mul hlim_int
  rw [← hL.volume_real_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [hLfam] with i hi
  exact hi.volume_real_eq.symm

/-- Filter-generic dominated convergence for `Convex.starDualMixedVolume` in the supercritical
regime `finrank ℝ E < q`, allowing `K` to be a possibly-unbounded `Convex.IsStarSetBody`. -/
theorem tendsto_starDualMixedVolume_of_gt_finrank {K L : Set E}
    (hK : IsStarSetBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) < q) {Lfam : ι → Set E}
    (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hbdd : ∃ c > 0, ∀ᶠ i in l, ∀ᵐ u ∂(volume : Measure E).toSphere,
      c ≤ (erayGauge (Lfam i) u.val).toReal)
    (hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun i ↦ (erayGauge (Lfam i) u.val).toReal) l (𝓝 (erayGauge L u.val).toReal)) :
    Tendsto (fun i ↦ starDualMixedVolume q K (Lfam i)) l (𝓝 (starDualMixedVolume q K L)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_closedBall_subset
  obtain ⟨c, hc_pos, hbc⟩ := hbdd
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg _) hq
  have hK_le : ∀ u : sphere (0 : E) 1,
      (erayGauge K u.val).toReal ^ (-n + q) ≤ (1 / r) ^ (-n + q) := by
    intro u
    have hle : erayGauge K u.val ≤ ENNReal.ofReal (1 / r) := by
      simpa [mem_sphere_zero_iff_norm.mp u.property] using
        (erayGauge_anti hr_sub u.val).trans_eq (erayGauge_closedBall hr_pos u.val)
    have hle_real : (erayGauge K u.val).toReal ≤ 1 / r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg zero_le_one hr_pos.le))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hle_real (by linarith)
  refine tendsto_const_nhds.mul (tendsto_integral_filter_of_norm_le_const ?_
    ⟨(1 / r) ^ (-n + q) * c ^ (-q), ?_⟩ ?_)
  · filter_upwards [hLfam] with i hi
    exact (continuous_starDualMixedIntegrand_of_gt_finrank hK hi hq).aestronglyMeasurable
  · filter_upwards [hbc] with i hi
    filter_upwards [hi] with u hu_le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    exact mul_le_mul (hK_le u)
      (Real.rpow_le_rpow_of_nonpos hc_pos hu_le (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (div_nonneg zero_le_one hr_pos.le) _)
  · filter_upwards [hlim] with u hu_lim
    have hgL_ne : (erayGauge L u.val).toReal ≠ 0 :=
      (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'
    exact tendsto_const_nhds.mul (hu_lim.rpow_const (Or.inl hgL_ne))

/-- Filter-generic dominated convergence for `Convex.starDualMixedVolume` in the intermediate
regime `0 < q < finrank ℝ E` under an eventual almost-everywhere positive lower gauge bound. -/
theorem tendsto_starDualMixedVolume_of_pos_lt_finrank {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq0 : 0 < q) (hqn : q < (Module.finrank ℝ E : ℝ)) {Lfam : ι → Set E}
    (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hbdd : ∃ c > 0, ∀ᶠ i in l, ∀ᵐ u ∂(volume : Measure E).toSphere,
      c ≤ (erayGauge (Lfam i) u.val).toReal)
    (hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun i ↦ (erayGauge (Lfam i) u.val).toReal) l (𝓝 (erayGauge L u.val).toReal)) :
    Tendsto (fun i ↦ starDualMixedVolume q K (Lfam i)) l (𝓝 (starDualMixedVolume q K L)) := by
  obtain ⟨CK, hCK_nn, hK_le⟩ := exists_erayGauge_rpow_le_of_lt_finrank hK hqn
  obtain ⟨c, hc_pos, hbc⟩ := hbdd
  refine tendsto_const_nhds.mul (tendsto_integral_filter_of_norm_le_const ?_
    ⟨CK * c ^ (-q), ?_⟩ ?_)
  · filter_upwards [hLfam] with i hi
    exact (continuous_starDualMixedIntegrand q hK hi).aestronglyMeasurable
  · filter_upwards [hbc] with i hi
    filter_upwards [hi] with u hu_le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    exact mul_le_mul (hK_le u) (Real.rpow_le_rpow_of_nonpos hc_pos hu_le (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) hCK_nn
  · filter_upwards [hlim] with u hu_lim
    exact tendsto_const_nhds.mul
      (hu_lim.rpow_const (Or.inl (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'))

/-- Filter-generic dominated convergence for `Convex.starDualMixedVolume` in the negative regime
`q < 0` under an eventual almost-everywhere finite upper gauge bound. -/
theorem tendsto_starDualMixedVolume_of_neg {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) {q : ℝ} (hq : q < 0)
    {Lfam : ι → Set E} (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hbdd : ∃ M > 0, ∀ᶠ i in l, ∀ᵐ u ∂(volume : Measure E).toSphere,
      (erayGauge (Lfam i) u.val).toReal ≤ M)
    (hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun i ↦ (erayGauge (Lfam i) u.val).toReal) l (𝓝 (erayGauge L u.val).toReal)) :
    Tendsto (fun i ↦ starDualMixedVolume q K (Lfam i)) l (𝓝 (starDualMixedVolume q K L)) := by
  obtain ⟨CK, hCK_nn, hK_le⟩ :=
    exists_erayGauge_rpow_le_of_lt_finrank hK (hq.trans_le (Nat.cast_nonneg _))
  obtain ⟨M, _, hbM⟩ := hbdd
  refine tendsto_const_nhds.mul (tendsto_integral_filter_of_norm_le_const ?_
    ⟨CK * M ^ (-q), ?_⟩ ?_)
  · filter_upwards [hLfam] with i hi
    exact (continuous_starDualMixedIntegrand q hK hi).aestronglyMeasurable
  · filter_upwards [hbM] with i hi
    filter_upwards [hi] with u hu_le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    exact mul_le_mul (hK_le u) (Real.rpow_le_rpow ENNReal.toReal_nonneg hu_le (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) hCK_nn
  · filter_upwards [hlim] with u hu_lim
    exact tendsto_const_nhds.mul
      (hu_lim.rpow_const (Or.inl (hL.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'))

/-- Combined filter-generic dominated convergence for `Convex.starDualMixedVolume` in the entire
subcritical regime `q < finrank ℝ E` under eventual two-sided positive gauge bounds. -/
theorem tendsto_starDualMixedVolume_of_lt_finrank {K L : Set E}
    (hK : IsBoundedStarBody K) (hL : IsBoundedStarBody L) {q : ℝ}
    (hq : q < (Module.finrank ℝ E : ℝ)) {Lfam : ι → Set E}
    (hLfam : ∀ᶠ i in l, IsBoundedStarBody (Lfam i))
    (hbdd : ∃ c > 0, ∃ M > 0, ∀ᶠ i in l, ∀ᵐ u ∂(volume : Measure E).toSphere,
      c ≤ (erayGauge (Lfam i) u.val).toReal ∧ (erayGauge (Lfam i) u.val).toReal ≤ M)
    (hlim : ∀ᵐ u ∂(volume : Measure E).toSphere,
      Tendsto (fun i ↦ (erayGauge (Lfam i) u.val).toReal) l (𝓝 (erayGauge L u.val).toReal)) :
    Tendsto (fun i ↦ starDualMixedVolume q K (Lfam i)) l (𝓝 (starDualMixedVolume q K L)) := by
  obtain ⟨c, hc_pos, M, hM_pos, hcm⟩ := hbdd
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · exact tendsto_starDualMixedVolume_of_neg hK hL hneg hLfam
      ⟨M, hM_pos, hcm.mono fun _ hi ↦ hi.mono fun _ hu ↦ hu.2⟩ hlim
  · have hconst : (fun i : ι ↦ starDualMixedVolume 0 K (Lfam i)) =
        fun _ ↦ starDualMixedVolume 0 K L := by
      funext i
      simp [starDualMixedVolume_def]
    rw [hconst]
    exact tendsto_const_nhds
  · exact tendsto_starDualMixedVolume_of_pos_lt_finrank hK hL hpos hq hLfam
      ⟨c, hc_pos, hcm.mono fun _ hi ↦ hi.mono fun _ hu ↦ hu.1⟩ hlim

end DominatedConvergence

/-! ### Section 6: Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The anisotropic planar ellipse `{x | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)` is a bounded star body. -/
theorem isBoundedStarBody_anisotropicEllipse_finTwo :
    IsBoundedStarBody {x : EuclideanSpace ℝ (Fin 2) | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1} := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 / 2) ^ 2 + (2 * x 1) ^ 2
  have hg_cont : Continuous g := by
    refine (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).div_const 2).pow 2).add ?_
    exact ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).pow 2)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_hom : ∀ c : ℝ, 0 < c → ∀ x, g (c • x) = c ^ (2 : ℝ) * g x := by
    intro c _ x
    rw [Real.rpow_two]
    change (c * x 0 / 2) ^ 2 + (2 * (c * x 1)) ^ 2 = c ^ 2 * ((x 0 / 2) ^ 2 + (2 * x 1) ^ 2)
    ring
  have hg_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < g u.val := by
    intro u
    by_contra hle
    push Not at hle
    have h0 : (u.val 0 / 2) ^ 2 + (2 * u.val 1) ^ 2 = 0 := le_antisymm hle (hg_nn u.val)
    have hx0 : u.val 0 = 0 := by
      have hsq : (u.val 0 / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.val 0 / 2), sq_nonneg (2 * u.val 1)]
      have hd := sq_eq_zero_iff.mp hsq
      linarith
    have hx1 : u.val 1 = 0 := by
      have hsq : (2 * u.val 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.val 0 / 2), sq_nonneg (2 * u.val 1)]
      have hm := sq_eq_zero_iff.mp hsq
      linarith
    have hu_zero : u.val = 0 := by
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
    exact ne_zero_of_mem_sphere u.property hu_zero
  exact IsBoundedStarBody.of_rpow_gauge two_pos hg_cont hg_nn hg_hom hg_pos

/-- Strict inequality witness in Lutwak's `q < 0` dual mixed volume inequality on
`EuclideanSpace ℝ (Fin 2)` at `q = -1` for the anisotropic ellipse
`K = {x | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1}` against `closedBall 0 1`. -/
theorem starDualMixedVolume_anisotropicEllipse_gt_volume_rpow_finTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | (x 0 / 2) ^ 2 + (2 * x 1) ^ 2 ≤ 1}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real K ^ (3 / 2 : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real B ^ (-1 / 2 : ℝ) <
        starDualMixedVolume (-1) K B := by
  intro K B
  have hK : IsBoundedStarBody K := isBoundedStarBody_anisotropicEllipse_finTwo
  have hB : IsBoundedStarBody B := isBoundedStarBody_closedBall_finTwo
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hle := starDualMixedVolume_ge_volume_rpow_of_neg (by norm_num : (-1 : ℝ) < 0) hK hB
  have hexp1 : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - (-1)) /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 3 / 2 := by rw [hdim]; norm_num
  have hexp2 : (-1 : ℝ) / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = -1 / 2 := by
    rw [hdim]
  refine lt_of_le_of_ne (by simpa only [hexp1, hexp2] using hle) fun heq ↦ ?_
  have heq' : starDualMixedVolume (-1) K B =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real K ^
          (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - (-1)) /
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real B ^
          ((-1 : ℝ) / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) := by
    rw [hexp1, hexp2, heq]
  obtain ⟨c, _, hc_eq⟩ :=
    (starDualMixedVolume_eq_volume_rpow_iff_dilate (by norm_num : (-1 : ℝ) < 0) hK hB).mp heq'
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 / 2) ^ 2 + (2 * x 1) ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_hom : ∀ t : ℝ, 0 < t → ∀ x, g (t • x) = t ^ (2 : ℝ) * g x := by
    intro t _ x
    rw [Real.rpow_two]
    change (t * x 0 / 2) ^ 2 + (2 * (t * x 1)) ^ 2 = t ^ 2 * ((x 0 / 2) ^ 2 + (2 * x 1) ^ 2)
    ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_mem : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [e₀]
  have he₁_mem : e₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [e₁]
  have hB₀ : (erayGauge B e₀).toReal = 1 := by
    dsimp [B]
    rw [erayGauge_closedBall zero_lt_one, mem_sphere_zero_iff_norm.mp he₀_mem, div_one,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have hB₁ : (erayGauge B e₁).toReal = 1 := by
    dsimp [B]
    rw [erayGauge_closedBall zero_lt_one, mem_sphere_zero_iff_norm.mp he₁_mem, div_one,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have hK₀ : (erayGauge K e₀).toReal = 1 / 2 := by
    have h := toReal_erayGauge_setOf_le_one_of_rpow two_pos hg_nn hg_hom e₀
    have hg0 : g e₀ = (1 / 2 : ℝ) ^ (2 : ℝ) := by
      dsimp [g, e₀]
      rw [Real.rpow_two]
      simp
    rw [hg0, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ two_ne_zero, Real.rpow_one] at h
    exact h
  have hK₁ : (erayGauge K e₁).toReal = 2 := by
    have h := toReal_erayGauge_setOf_le_one_of_rpow two_pos hg_nn hg_hom e₁
    have hg1 : g e₁ = (2 : ℝ) ^ (2 : ℝ) := by
      dsimp [g, e₁]
      rw [Real.rpow_two]
      simp
    rw [hg1, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ two_ne_zero, Real.rpow_one] at h
    exact h
  have hc0 := hc_eq ⟨e₀, he₀_mem⟩
  have hc1 := hc_eq ⟨e₁, he₁_mem⟩
  rw [hB₀, hK₀] at hc0
  rw [hB₁, hK₁] at hc1
  linarith

/-- Explicit supercritical evaluation on `EuclideanSpace ℝ (Fin 2)` at `q = 3` for the unbounded
horizontal slab `S = {x | |x 1| ≤ 1}` against `closedBall 0 1`:
`starDualMixedVolume 3 S (closedBall 0 1) = (1 / 2) * ∫ u : sphere 0 1, |u.val 1|`. -/
theorem starDualMixedVolume_slab_closedBall_finTwo :
    starDualMixedVolume 3 {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1}
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        (1 / 2 : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |u.val 1|
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  rw [starDualMixedVolume_def]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hdim, one_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have h_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ |x 1| := fun x ↦ abs_nonneg (x 1)
  have h_hom : ∀ c : ℝ, 0 < c → ∀ x : EuclideanSpace ℝ (Fin 2), |((c • x) 1)| = c * |x 1| := by
    intro c hc x
    change |c * x 1| = c * |x 1|
    rw [abs_mul, abs_of_pos hc]
  have hgS : (erayGauge {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1} u.val).toReal = |u.val 1| :=
    toReal_erayGauge_setOf_le_one (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) h_nn h_hom u.val
  have hgB : (erayGauge (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u.val).toReal = 1 := by
    rw [erayGauge_closedBall zero_lt_one, mem_sphere_zero_iff_norm.mp u.property, div_one,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [hgS, hgB, show -(2 : ℝ) + 3 = 1 by ring, Real.rpow_one, Real.one_rpow, mul_one]

/-- Strict positivity (and hence nonnegativity and non-degeneracy) of
`starDualMixedVolume 3 {x | |x 1| ≤ 1} (closedBall 0 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem starDualMixedVolume_slab_closedBall_pos_finTwo :
    0 < starDualMixedVolume 3 {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1}
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < 3 := by rw [hdim]; norm_num
  rw [starDualMixedVolume_pos_iff_ne_univ_of_gt_finrank isStarSetBody_slab_finTwo
    isBoundedStarBody_closedBall_finTwo hlt]
  intro heq
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  have hmem : v ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1} := heq.symm ▸ trivial
  have hv1 : v 1 = 2 := by simp [v]
  have habs : |v 1| ≤ 1 := hmem
  rw [hv1] at habs
  norm_num at habs

end Witnesses

end Convex
