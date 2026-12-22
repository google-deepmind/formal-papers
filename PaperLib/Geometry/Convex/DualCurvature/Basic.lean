module

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.StarBody

import PaperLib.Geometry.Convex.RadialArea
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Dual Mixed Volumes, Dual Mixed Entropy, and Wulff Shapes

This module develops the foundational objects of dual Brunn–Minkowski theory in finite-dimensional
real normed and inner product spaces $E$:

- **Dual mixed volumes (`Convex.dualMixedVolume`)**: Lutwak's $q$-th dual mixed volume
  $\widetilde{V}_q(K, Q) = \frac{1}{n} \int_{S_E} \rho_K(u)^q \rho_Q(u)^{n - q} \, d\sigma(u)$,
  with nonnegativity, empty-set vanishing, strict positivity for star bodies when $E$ is
  nontrivial, diagonal recovery $\widetilde{V}_q(K, K) = \mathrm{vol}(K)$, endpoint recovery at
  $q = 0$ and $q = n$, left and right positive homogeneity, orthogonal invariance, and exact
  evaluation on centered closed balls.
- **Dual mixed entropy (`Convex.dualMixedEntropy`)**:
  $\widetilde{E}(K, Q) = \frac{1}{n} \int_{S_E} \log(\rho_K(u) / \rho_Q(u)) \rho_Q(u)^n \,
  d\sigma(u)$, with self-vanishing, left scaling $\widetilde{E}(c K, Q) = \widetilde{E}(K, Q) +
  \log c \cdot \mathrm{vol}(Q)$, orthogonal invariance, and closed-ball evaluation.
- **Wulff shapes (`Convex.wulffShape`, `Convex.wulffShapeBody`)**: Aleksandrov–Wulff bodies
  $[f] = \{x \in E \mid \forall u \in S_E,\, \langle x, u \rangle \le f(u)\}$ for spherical
  functions $f : S_E \to \mathbb{R}$, monotonicity, convexity, closedness, compactness for
  continuous $f$, origin-interiority for positive continuous $f$, positive scaling, orthogonal
  equivariance, and the support-Wulff identities $[h_K] = K$ and $[h_{[f]}] = [f]$.
- **Witnesses**: explicit positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.radialFun_smul_set_pos`
- `Convex.dualMixedVolume`, `Convex.dualMixedVolume_def`, `Convex.dualMixedVolume_nonneg`,
  `Convex.dualMixedVolume_empty_left`, `Convex.dualMixedVolume_empty_right`,
  `Convex.dualMixedVolume_pos`, `Convex.dualMixedVolume_self_eq_volumeReal`,
  `Convex.dualMixedVolume_zero_eq_volumeReal`, `Convex.dualMixedVolume_finrank_eq_volumeReal`,
  `Convex.dualMixedVolume_smul_left`, `Convex.dualMixedVolume_smul_right`,
  `Convex.dualMixedVolume_map_linearIsometryEquiv`, `Convex.dualMixedVolume_closedBall`
- `Convex.dualMixedEntropy`, `Convex.dualMixedEntropy_def`, `Convex.dualMixedEntropy_self`,
  `Convex.dualMixedEntropy_smul_left`, `Convex.dualMixedEntropy_map_linearIsometryEquiv`,
  `Convex.dualMixedEntropy_closedBall`
- `Convex.wulffShape`, `Convex.wulffShape_def`, `Convex.mem_wulffShape_iff`,
  `Convex.wulffShape_le_of_le`, `Convex.convex_wulffShape`, `Convex.isClosed_wulffShape`,
  `Convex.isCompact_wulffShape`, `Convex.zero_mem_interior_wulffShape`, `Convex.wulffShape_smul`,
  `Convex.wulffShape_comp_toHomeomorphSphere`, `Convex.supportFun_wulffShape_le`,
  `Convex.wulffShape_supportFun_eq`, `Convex.wulffShape_supportFun_wulffShape`,
  `Convex.wulffShape_innerSupportFun_eq`, `Convex.continuous_innerSupportFun_sphere`,
  `Convex.wulffShapeBody`, `Convex.wulffShapeBody_def`, `Convex.coe_wulffShapeBody`,
  `Convex.mem_wulffShapeBody_iff`, `Convex.zero_mem_interior_wulffShapeBody`,
  `Convex.innerSupportFun_wulffShapeBody_le`, `Convex.wulffShapeBody_innerSupportFun_eq`,
  `Convex.wulffShapeBody_wulffShapeBody`
- `Convex.dualMixedVolume_closedBall_finTwo_pos`, `Convex.dualMixedVolume_empty_finTwo`,
  `Convex.dualMixedEntropy_closedBall_finTwo_pos`,
  `Convex.dualMixedEntropy_closedBall_finTwo_neg`, `Convex.wulffShape_const_one_finTwo`,
  `Convex.wulffShape_const_neg_one_empty_finTwo`
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 :=
  norm_eq_of_mem_sphere u

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Positive set scaling for `Convex.radialFun`: $\rho_{c L}(u) = c \rho_L(u)$ for $c > 0$. -/
theorem radialFun_smul_set_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set E) {c : ℝ} (hc : 0 < c) (u : E) :
    radialFun (c • L) u = c * radialFun L u := by
  have himg : {t : ℝ | 0 ≤ t ∧ t • u ∈ c • L} =
      (fun s ↦ c * s) '' {s : ℝ | 0 ≤ s ∧ s • u ∈ L} := by
    ext t
    simp only [mem_ofPred_eq, mem_image, mem_smul_set]
    refine ⟨?_, fun ⟨s, ⟨hs, hsL⟩, hst⟩ ↦
      ⟨hst ▸ mul_nonneg hc.le hs, s • u, hsL, by rw [← hst, smul_smul]⟩⟩
    rintro ⟨ht, x, hx, hx_eq⟩
    refine ⟨t / c, ⟨div_nonneg ht hc.le, ?_⟩, mul_div_cancel₀ t hc.ne'⟩
    have hxu : (t / c) • u = x := smul_right_injective E hc.ne'
      (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc.ne', hx_eq])
    rwa [hxu]
  rw [radialFun_def, radialFun_def, himg, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc.le]
  rfl

private lemma integral_Ioi_indicator_starConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {L : Set E} (hL : IsCompact L)
    (hstar : StarConvex ℝ (0 : E) L) (u : sphere (0 : E) 1) :
    ∫ r in Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) • L.indicator (fun _ ↦ (1 : ℝ)) (r • u.val) =
      (Module.finrank ℝ E : ℝ)⁻¹ * radialFun L u.val ^ Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  by_cases h0 : (0 : E) ∈ L
  · have hfun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
        r ^ (d - 1) • L.indicator (fun _ ↦ (1 : ℝ)) (r • u.val) =
          (Iic (radialFun L u.val)).indicator (fun t : ℝ ↦ t ^ (d - 1)) r := by
      have hiff := smul_mem_iff_le_radialFun hL hstar h0 (ne_zero_of_sphere u) hr.out.le
      rw [smul_eq_mul]
      by_cases hm : r • u.val ∈ L
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic _), mul_one]
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le (radialFun_nonneg L u.val), integral_pow,
      hd_sub, show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast hd_sub,
      zero_pow hd.ne', sub_zero, div_eq_inv_mul]
  · have hE : L = ∅ :=
      Set.ext fun y ↦ ⟨fun hy ↦ (h0 (hstar.mem ⟨y, hy⟩)).elim, False.elim⟩
    subst hE
    simp [zero_pow hd.ne']

private lemma volumeReal_eq_inv_finrank_mul_integral_radialFun_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E]
    {Q : Set E} (hQ : IsStarBody Q) :
    volume.real Q = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, radialFun Q u.val ^ Module.finrank ℝ E
        ∂(volume : Measure E).toSphere := by
  have hint : Integrable (Q.indicator (fun _ ↦ (1 : ℝ))) (volume : Measure E) :=
    (integrableOn_const hQ.isCompact.measure_lt_top.ne).integrable_indicator
      hQ.isClosed.measurableSet
  rw [← integral_indicator_one hQ.isClosed.measurableSet]
  change ∫ x, Q.indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure E) = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint,
    integral_congr_ae (ae_of_all _ fun u ↦
      integral_Ioi_indicator_starConvex hQ.isCompact hQ.starConvex u),
    integral_const_mul]

private lemma volumeReal_closedBall_eq_inv_finrank_mul_toSphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] :
    (Module.finrank ℝ E : ℝ)⁻¹ * (volume : Measure E).toSphere.real univ =
      volume.real (closedBall (0 : E) 1) := by
  have hvol := volumeReal_eq_inv_finrank_mul_integral_radialFun_pow
    (isStarBody_closedBall (E := E) zero_lt_one)
  have hconst : (fun u : sphere (0 : E) 1 ↦
      radialFun (closedBall (0 : E) 1) u.val ^ Module.finrank ℝ E) = fun _ ↦ 1 := by
    ext u
    rw [radialFun_closedBall zero_le_one (norm_sphere_one u), one_pow]
  rw [hconst, integral_const, smul_eq_mul, mul_one] at hvol
  exact hvol.symm

private lemma toSphere_real_univ_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ]
  have hlt : (volume : Measure E) (ball (0 : E) 1) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hball : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne' hlt.ne
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hball

/-- Continuity of $u \mapsto \rho_K(u)^q$ on the unit sphere for any star body $K$. -/
theorem continuous_radialFun_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsStarBody K) (q : ℝ) :
    Continuous (fun u : sphere (0 : E) 1 ↦ radialFun K u.val ^ q) :=
  hK.continuous_radialFun.rpow_const fun u ↦ Or.inl (hK.radialFun_pos (ne_zero_of_sphere u)).ne'

/-- Integrability of $u \mapsto \rho_K(u)^q \rho_Q(u)^{\dim E - q}$ on the unit sphere against
`volume.toSphere` for star bodies $K, Q$. -/
theorem integrable_radialFun_rpow_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {K Q : Set E}
    (hK : IsStarBody K) (hQ : IsStarBody Q) (q : ℝ) :
    Integrable (fun u : sphere (0 : E) 1 ↦
      radialFun K u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
      (volume : Measure E).toSphere :=
  integrable_of_continuous_compact
    ((continuous_radialFun_rpow hK q).mul
      (continuous_radialFun_rpow hQ ((Module.finrank ℝ E : ℝ) - q)))

/-! ### Section 1: Dual mixed volumes -/

section DualMixedVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Lutwak's $q$-th dual mixed volume $\widetilde{V}_q(K, Q)$ of sets $K, Q \subseteq E$:
$\widetilde{V}_q(K, Q) = \frac{1}{\dim E} \int_{S_E} \rho_K(u)^q \rho_Q(u)^{\dim E - q} \,
d\sigma(u)$. -/
def dualMixedVolume (q : ℝ) (K Q : Set E) : ℝ :=
  (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
    radialFun K u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
      ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `Convex.dualMixedVolume`. -/
theorem dualMixedVolume_def (q : ℝ) (K Q : Set E) :
    dualMixedVolume q K Q = (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
      radialFun K u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
        ∂(volume : Measure E).toSphere := rfl

/-- The dual mixed volume `dualMixedVolume q K Q` is always nonnegative. -/
theorem dualMixedVolume_nonneg (q : ℝ) (K Q : Set E) :
    0 ≤ dualMixedVolume q K Q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun u ↦
    mul_nonneg (rpow_nonneg (radialFun_nonneg K u.val) q) (rpow_nonneg
        (radialFun_nonneg Q u.val) _))

/-- For `q ≠ 0`, `dualMixedVolume q ∅ Q = 0`. -/
theorem dualMixedVolume_empty_left {q : ℝ} (hq : q ≠ 0) (Q : Set E) :
    dualMixedVolume q ∅ Q = 0 := by
  rw [dualMixedVolume_def]
  have hzero : (fun u : sphere (0 : E) 1 ↦
      radialFun (∅ : Set E) u.val ^ q *
        radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)) = fun _ ↦ 0 := by
    ext u
    rw [radialFun_empty, zero_rpow hq, zero_mul]
  rw [hzero, integral_zero, mul_zero]

/-- For `(Module.finrank ℝ E : ℝ) - q ≠ 0`, `dualMixedVolume q K ∅ = 0`. -/
theorem dualMixedVolume_empty_right (K : Set E) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) - q ≠ 0) :
    dualMixedVolume q K ∅ = 0 := by
  rw [dualMixedVolume_def]
  have hzero : (fun u : sphere (0 : E) 1 ↦
      radialFun K u.val ^ q *
        radialFun (∅ : Set E) u.val ^ ((Module.finrank ℝ E : ℝ) - q)) = fun _ ↦ 0 := by
    ext u
    rw [radialFun_empty, zero_rpow hq, mul_zero]
  rw [hzero, integral_zero, mul_zero]

/-- Positive scaling in the first argument:
$\widetilde{V}_q(c K, Q) = c^q \widetilde{V}_q(K, Q)$ for $c > 0$. -/
theorem dualMixedVolume_smul_left (q : ℝ) (K Q : Set E) {c : ℝ} (hc : 0 < c) :
    dualMixedVolume q (c • K) Q = c ^ q * dualMixedVolume q K Q := by
  rw [dualMixedVolume_def, dualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      radialFun (c • K) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)) =
    fun u ↦ c ^ q * (radialFun K u.val ^ q *
      radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)) := by
    ext u
    rw [radialFun_smul_set_pos K hc u.val, mul_rpow hc.le (radialFun_nonneg K u.val), mul_assoc]
  rw [heq, integral_const_mul, ← mul_assoc,
    mul_comm (Module.finrank ℝ E : ℝ)⁻¹ (c ^ q), mul_assoc]

/-- Positive scaling in the second argument:
$\widetilde{V}_q(K, c Q) = c^{\dim E - q} \widetilde{V}_q(K, Q)$ for $c > 0$. -/
theorem dualMixedVolume_smul_right (q : ℝ) (K Q : Set E) {c : ℝ} (hc : 0 < c) :
    dualMixedVolume q K (c • Q) =
      c ^ ((Module.finrank ℝ E : ℝ) - q) * dualMixedVolume q K Q := by
  rw [dualMixedVolume_def, dualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      radialFun K u.val ^ q * radialFun (c • Q) u.val ^ ((Module.finrank ℝ E : ℝ) - q)) =
    fun u ↦ c ^ ((Module.finrank ℝ E : ℝ) - q) *
      (radialFun K u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)) := by
    ext u
    rw [radialFun_smul_set_pos Q hc u.val, mul_rpow hc.le (radialFun_nonneg Q u.val)]
    ring
  rw [heq, integral_const_mul, ← mul_assoc,
    mul_comm (Module.finrank ℝ E : ℝ)⁻¹ _, mul_assoc]

section FiniteDim

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Strict positivity of `dualMixedVolume q K Q` for star bodies in nontrivial finite-dimensional
spaces. -/
theorem dualMixedVolume_pos [Nontrivial E] (q : ℝ) {K Q : Set E}
    (hK : IsStarBody K) (hQ : IsStarBody Q) :
    0 < dualMixedVolume q K Q := by
  have : Nonempty (sphere (0 : E) 1) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩⟩
  let f : sphere (0 : E) 1 → ℝ := fun u ↦
    radialFun K u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
  have hf_cont : Continuous f :=
    (continuous_radialFun_rpow hK q).mul
      (continuous_radialFun_rpow hQ ((Module.finrank ℝ E : ℝ) - q))
  have hf_pos : ∀ u, 0 < f u := fun u ↦ mul_pos
    (rpow_pos_of_pos (hK.radialFun_pos (ne_zero_of_sphere u)) q)
    (rpow_pos_of_pos (hQ.radialFun_pos (ne_zero_of_sphere u)) _)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf_cont.continuousOn
  have hle : (volume : Measure E).toSphere.real univ * f u₀ ≤
      ∫ u, f u ∂(volume : Measure E).toSphere := by
    calc (volume : Measure E).toSphere.real univ * f u₀
        = ∫ _, f u₀ ∂(volume : Measure E).toSphere := by rw [integral_const, smul_eq_mul]
      _ ≤ ∫ u, f u ∂(volume : Measure E).toSphere :=
          integral_mono (integrable_const _) (integrable_radialFun_rpow_mul hK hQ q)
            fun u ↦ hu₀ (mem_univ u)
  rw [dualMixedVolume_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    ((mul_pos toSphere_real_univ_pos (hf_pos u₀)).trans_le hle)

/-- Diagonal identity: $\widetilde{V}_q(K, K) = \mathrm{vol}(K)$ for every star body $K$ in a
nontrivial finite-dimensional space. -/
theorem dualMixedVolume_self_eq_volumeReal [Nontrivial E] (q : ℝ) {K : Set E}
    (hK : IsStarBody K) : dualMixedVolume q K K = volume.real K := by
  rw [dualMixedVolume_def, volumeReal_eq_inv_finrank_mul_integral_radialFun_pow hK]
  congr 2
  ext u
  have hpos := hK.radialFun_pos (ne_zero_of_sphere u)
  rw [← rpow_add hpos, add_sub_cancel, rpow_natCast]

/-- At $q = 0$, $\widetilde{V}_0(K, Q) = \mathrm{vol}(Q)$ for every star body $Q$ in a nontrivial
finite-dimensional space. -/
theorem dualMixedVolume_zero_eq_volumeReal [Nontrivial E] (K : Set E) {Q : Set E}
    (hQ : IsStarBody Q) : dualMixedVolume 0 K Q = volume.real Q := by
  rw [dualMixedVolume_def, volumeReal_eq_inv_finrank_mul_integral_radialFun_pow hQ]
  congr 2
  ext u
  simp [rpow_natCast]

/-- At $q = \dim E$, $\widetilde{V}_{\dim E}(K, Q) = \mathrm{vol}(K)$ for every star body $K$ in a
nontrivial finite-dimensional space. -/
theorem dualMixedVolume_finrank_eq_volumeReal [Nontrivial E] {K : Set E} (hK : IsStarBody K)
    (Q : Set E) : dualMixedVolume (Module.finrank ℝ E) K Q = volume.real K := by
  rw [dualMixedVolume_def, volumeReal_eq_inv_finrank_mul_integral_radialFun_pow hK]
  congr 2
  ext u
  simp [rpow_natCast]

/-- Orthogonal invariance of `Convex.dualMixedVolume`:
$\widetilde{V}_q(g K, g Q) = \widetilde{V}_q(K, Q)$ for every $g \in O(E)$. -/
theorem dualMixedVolume_map_linearIsometryEquiv (g : E ≃ₗᵢ[ℝ] E) (q : ℝ) (K Q : Set E) :
    dualMixedVolume q (g '' K) (g '' Q) = dualMixedVolume q K Q := by
  rw [dualMixedVolume_def, dualMixedVolume_def]
  congr 1
  have hinv := (toSphere_addHaar_isGroupInvariantMeasure (volume : Measure E) ⊤)
    |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top g)
    (fun u : sphere (0 : E) 1 ↦
      radialFun (g '' K) u.val ^ q * radialFun (g '' Q) u.val ^ ((Module.finrank ℝ E : ℝ) - q))
  refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [toHomeomorphSphere_apply]
  have hK : radialFun (g '' K) (g u.val) = radialFun K u.val := by
    have h := radialFun_image_linearIsometryEquiv K g (g u.val)
    rwa [g.symm_apply_apply] at h
  have hQ : radialFun (g '' Q) (g u.val) = radialFun Q u.val := by
    have h := radialFun_image_linearIsometryEquiv Q g (g u.val)
    rwa [g.symm_apply_apply] at h
  rw [hK, hQ]

/-- Exact evaluation of `Convex.dualMixedVolume` on centered closed balls in nontrivial spaces. -/
theorem dualMixedVolume_closedBall [Nontrivial E] (q : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dualMixedVolume q (closedBall (0 : E) r₁) (closedBall (0 : E) r₂) =
      r₁ ^ q * r₂ ^ ((Module.finrank ℝ E : ℝ) - q) *
        volume.real (closedBall (0 : E) 1) := by
  rw [dualMixedVolume_def]
  have heq : (fun u : sphere (0 : E) 1 ↦
      radialFun (closedBall (0 : E) r₁) u.val ^ q *
        radialFun (closedBall (0 : E) r₂) u.val ^ ((Module.finrank ℝ E : ℝ) - q)) =
    fun _ ↦ r₁ ^ q * r₂ ^ ((Module.finrank ℝ E : ℝ) - q) := by
    ext u
    rw [radialFun_closedBall hr₁ (norm_sphere_one u),
      radialFun_closedBall hr₂ (norm_sphere_one u)]
  rw [heq, integral_const, smul_eq_mul, ← mul_assoc,
    ← volumeReal_closedBall_eq_inv_finrank_mul_toSphere]
  ring

end FiniteDim

end DualMixedVolume

/-! ### Section 2: Dual mixed entropy -/

section DualMixedEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Lutwak–Yang–Zhang dual mixed entropy $\widetilde{E}(K, Q)$:
$\widetilde{E}(K, Q) = \frac{1}{\dim E} \int_{S_E}
\log(\rho_K(u) / \rho_Q(u)) \, \rho_Q(u)^{\dim E} \, d\sigma(u)$. -/
def dualMixedEntropy (K Q : Set E) : ℝ :=
  (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
    Real.log (radialFun K u.val / radialFun Q u.val) * radialFun Q u.val ^ Module.finrank ℝ E
      ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `Convex.dualMixedEntropy`. -/
theorem dualMixedEntropy_def (K Q : Set E) :
    dualMixedEntropy K Q = (Module.finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
      Real.log (radialFun K u.val / radialFun Q u.val) * radialFun Q u.val ^ Module.finrank ℝ E
        ∂(volume : Measure E).toSphere := rfl

@[simp, grind =]
theorem dualMixedEntropy_self (K : Set E) : dualMixedEntropy K K = 0 := by
  rw [dualMixedEntropy_def]
  have hzero : (fun u : sphere (0 : E) 1 ↦
      Real.log (radialFun K u.val / radialFun K u.val) * radialFun K u.val ^ Module.finrank ℝ E) =
    fun _ ↦ 0 := by
    ext u
    by_cases h : radialFun K u.val = 0 <;> simp [h]
  rw [hzero, integral_zero, mul_zero]

section FiniteDim

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Left scaling formula for `Convex.dualMixedEntropy`:
$\widetilde{E}(c K, Q) = \widetilde{E}(K, Q) + \log c \cdot \mathrm{vol}(Q)$ for $c > 0$. -/
theorem dualMixedEntropy_smul_left [Nontrivial E] {K Q : Set E} (hK : IsStarBody K)
    (hQ : IsStarBody Q) {c : ℝ} (hc : 0 < c) :
    dualMixedEntropy (c • K) Q = dualMixedEntropy K Q + Real.log c * volume.real Q := by
  have hint_Q : Integrable (fun u : sphere (0 : E) 1 ↦
      Real.log c * radialFun Q u.val ^ Module.finrank ℝ E) (volume : Measure E).toSphere :=
    integrable_of_continuous_compact (continuous_const.mul (hQ.continuous_radialFun.pow _))
  have hcont_log : Continuous (fun u : sphere (0 : E) 1 ↦
      Real.log (radialFun K u.val / radialFun Q u.val)) :=
    ((hK.continuous_radialFun.div hQ.continuous_radialFun fun u ↦
      (hQ.radialFun_pos (ne_zero_of_sphere u)).ne').log fun u ↦
      (div_pos (hK.radialFun_pos (ne_zero_of_sphere u))
        (hQ.radialFun_pos (ne_zero_of_sphere u))).ne')
  have hint_E : Integrable (fun u : sphere (0 : E) 1 ↦
      Real.log (radialFun K u.val / radialFun Q u.val) * radialFun Q u.val ^ Module.finrank ℝ E)
      (volume : Measure E).toSphere :=
    integrable_of_continuous_compact (hcont_log.mul (hQ.continuous_radialFun.pow _))
  have hfun : (fun u : sphere (0 : E) 1 ↦
      Real.log (radialFun (c • K) u.val / radialFun Q u.val) *
        radialFun Q u.val ^ Module.finrank ℝ E) =
    fun u ↦ Real.log c * radialFun Q u.val ^ Module.finrank ℝ E +
      Real.log (radialFun K u.val / radialFun Q u.val) *
        radialFun Q u.val ^ Module.finrank ℝ E := by
    ext u
    have hKpos := hK.radialFun_pos (ne_zero_of_sphere u)
    have hQpos := hQ.radialFun_pos (ne_zero_of_sphere u)
    rw [radialFun_smul_set_pos K hc u.val, mul_div_assoc,
      Real.log_mul hc.ne' (div_pos hKpos hQpos).ne', add_mul]
  rw [dualMixedEntropy_def, hfun, integral_add hint_Q hint_E, mul_add, integral_const_mul,
    ← dualMixedEntropy_def, ← mul_assoc,
    mul_comm (Module.finrank ℝ E : ℝ)⁻¹ (Real.log c), mul_assoc,
    ← volumeReal_eq_inv_finrank_mul_integral_radialFun_pow hQ, add_comm]

/-- Orthogonal invariance of `Convex.dualMixedEntropy`:
$\widetilde{E}(g K, g Q) = \widetilde{E}(K, Q)$ for every $g \in O(E)$. -/
theorem dualMixedEntropy_map_linearIsometryEquiv (g : E ≃ₗᵢ[ℝ] E) (K Q : Set E) :
    dualMixedEntropy (g '' K) (g '' Q) = dualMixedEntropy K Q := by
  rw [dualMixedEntropy_def, dualMixedEntropy_def]
  congr 1
  have hinv := (toSphere_addHaar_isGroupInvariantMeasure (volume : Measure E) ⊤)
    |>.integral_comp_toHomeomorphSphere (Subgroup.mem_top g)
    (fun u : sphere (0 : E) 1 ↦
      Real.log (radialFun (g '' K) u.val / radialFun (g '' Q) u.val) *
        radialFun (g '' Q) u.val ^ Module.finrank ℝ E)
  refine hinv.symm.trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [toHomeomorphSphere_apply]
  have hK : radialFun (g '' K) (g u.val) = radialFun K u.val := by
    have h := radialFun_image_linearIsometryEquiv K g (g u.val)
    rwa [g.symm_apply_apply] at h
  have hQ : radialFun (g '' Q) (g u.val) = radialFun Q u.val := by
    have h := radialFun_image_linearIsometryEquiv Q g (g u.val)
    rwa [g.symm_apply_apply] at h
  rw [hK, hQ]

/-- Exact evaluation of `Convex.dualMixedEntropy` on centered closed balls in nontrivial spaces. -/
theorem dualMixedEntropy_closedBall [Nontrivial E] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dualMixedEntropy (closedBall (0 : E) r₁) (closedBall (0 : E) r₂) =
      Real.log (r₁ / r₂) * volume.real (closedBall (0 : E) r₂) := by
  rcases hr₂.eq_or_lt with rfl | hr₂_pos
  · have hzero : closedBall (0 : E) 0 = ({0} : Set E) := by ext x; simp
    rw [dualMixedEntropy_def, hzero]
    have heq : (fun u : sphere (0 : E) 1 ↦
        Real.log (radialFun (closedBall (0 : E) r₁) u.val / radialFun ({0} : Set E) u.val) *
          radialFun ({0} : Set E) u.val ^ Module.finrank ℝ E) = fun _ ↦ 0 := by
      ext u
      rw [← hzero, radialFun_closedBall le_rfl (norm_sphere_one u),
        zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne', mul_zero]
    rw [heq, integral_zero, mul_zero, Measure.real, measure_singleton, ENNReal.toReal_zero,
      mul_zero]
  · rw [dualMixedEntropy_def]
    have heq : (fun u : sphere (0 : E) 1 ↦
        Real.log (radialFun (closedBall (0 : E) r₁) u.val /
          radialFun (closedBall (0 : E) r₂) u.val) *
          radialFun (closedBall (0 : E) r₂) u.val ^ Module.finrank ℝ E) =
      fun _ ↦ Real.log (r₁ / r₂) * r₂ ^ Module.finrank ℝ E := by
      ext u
      rw [radialFun_closedBall hr₁ (norm_sphere_one u),
        radialFun_closedBall hr₂_pos.le (norm_sphere_one u)]
    rw [heq, integral_const, smul_eq_mul,
      volumeReal_eq_inv_finrank_mul_integral_radialFun_pow (isStarBody_closedBall hr₂_pos)]
    have heq₂ : (fun u : sphere (0 : E) 1 ↦
        radialFun (closedBall (0 : E) r₂) u.val ^ Module.finrank ℝ E) =
      fun _ ↦ r₂ ^ Module.finrank ℝ E := by
      ext u
      rw [radialFun_closedBall hr₂_pos.le (norm_sphere_one u)]
    rw [heq₂, integral_const, smul_eq_mul]
    ring

end FiniteDim

end DualMixedEntropy

/-! ### Section 3: Wulff shapes and Wulff convex bodies -/

section WulffShape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Wulff shape generated by $f : S_E \to \mathbb{R}$:
$[f] = \{x \in E \mid \forall u \in S_E,\, \langle x, u \rangle \le f(u)\}$. -/
def wulffShape (f : sphere (0 : E) 1 → ℝ) : Set E :=
  {x : E | ∀ u : sphere (0 : E) 1, ⟪x, u.val⟫ ≤ f u}

/-- Definitional unfolding of `Convex.wulffShape`. -/
theorem wulffShape_def (f : sphere (0 : E) 1 → ℝ) :
    wulffShape f = {x : E | ∀ u : sphere (0 : E) 1, ⟪x, u.val⟫ ≤ f u} := rfl

@[simp, grind =]
theorem mem_wulffShape_iff {f : sphere (0 : E) 1 → ℝ} {x : E} :
    x ∈ wulffShape f ↔ ∀ u : sphere (0 : E) 1, ⟪x, u.val⟫ ≤ f u := Iff.rfl

/-- Inclusion monotonicity of the Wulff shape: `f ≤ g` implies `[f] ⊆ [g]`. -/
theorem wulffShape_le_of_le {f g : sphere (0 : E) 1 → ℝ} (hfg : f ≤ g) :
    wulffShape f ⊆ wulffShape g :=
  fun _ hx u ↦ (hx u).trans (hfg u)

/-- Every Wulff shape `wulffShape f` is convex. -/
theorem convex_wulffShape (f : sphere (0 : E) 1 → ℝ) : Convex ℝ (wulffShape f) :=
  fun x hx y hy a b ha hb hab u ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx u) ha)
      (mul_le_mul_of_nonneg_left (hy u) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Every Wulff shape `wulffShape f` is closed. -/
theorem isClosed_wulffShape (f : sphere (0 : E) 1 → ℝ) : IsClosed (wulffShape f) := by
  have heq : wulffShape f = ⋂ u : sphere (0 : E) 1, {x : E | ⟪x, u.val⟫ ≤ f u} := by
    ext x
    simp [mem_wulffShape_iff]
  rw [heq]
  exact isClosed_iInter fun u ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

private theorem closedBall_subset_wulffShape {f : sphere (0 : E) 1 → ℝ} {r : ℝ}
    (hf : ∀ u, r ≤ f u) : closedBall (0 : E) r ⊆ wulffShape f :=
  fun x hx u ↦ (real_inner_le_norm x u.val).trans <|
    (by simpa [norm_sphere_one u] using hx : ‖x‖ * ‖u.val‖ ≤ r).trans (hf u)

private theorem wulffShape_subset_closedBall {f : sphere (0 : E) 1 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ u, f u ≤ R) : wulffShape f ⊆ closedBall (0 : E) R := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp [hR]
  · let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]⟩
    have hinner : ⟪x, u.val⟫ = ‖x‖ := by
      change ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀), one_mul]
    exact mem_closedBall_zero_iff.mpr (hinner ▸ (hx u).trans (hf u))

/-- In a proper space, the Wulff shape of a continuous function `f : sphere (0 : E) 1 → ℝ` is
compact. -/
theorem isCompact_wulffShape [ProperSpace E] {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    IsCompact (wulffShape f) := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hemp | hne
  · exact (isCompact_closedBall (0 : E) 0).of_isClosed_subset (isClosed_wulffShape f)
      (wulffShape_subset_closedBall le_rfl fun u ↦ hemp.elim u)
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨u₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    exact (isCompact_closedBall (0 : E) (max (f u₀) 0)).of_isClosed_subset (isClosed_wulffShape f)
      (wulffShape_subset_closedBall (le_max_right _ _) fun u ↦
        (hv₀ (mem_univ u)).trans (le_max_left _ _))

/-- If `f` is continuous and strictly positive on the unit sphere of a proper space, then `0` lies
in the interior of `wulffShape f`. -/
theorem zero_mem_interior_wulffShape [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ u, 0 < f u) :
    (0 : E) ∈ interior (wulffShape f) := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hemp | hne
  · have huniv : wulffShape f = univ := by
      ext x
      simp only [mem_wulffShape_iff, mem_univ, iff_true]
      exact fun u ↦ hemp.elim u
    rw [huniv, interior_univ]
    trivial
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf_cont.continuousOn
    have hsub : closedBall (0 : E) (f u₀) ⊆ wulffShape f :=
      closedBall_subset_wulffShape fun u ↦ hu₀ (mem_univ u)
    exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (hf_pos u₀)))

/-- Positive scalar homogeneity of the Wulff shape: `[c • f] = c • [f]` for `c > 0`. -/
theorem wulffShape_smul {f : sphere (0 : E) 1 → ℝ} {c : ℝ} (hc : 0 < c) :
    wulffShape (c • f) = c • wulffShape f := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_wulffShape_iff, mem_wulffShape_iff]
  refine ⟨fun hx u ↦ ?_, fun hx u ↦ ?_⟩
  · rw [real_inner_smul_left, inv_mul_le_iff₀ hc]
    exact hx u
  · have h := hx u
    rwa [real_inner_smul_left, inv_mul_le_iff₀ hc] at h

/-- Orthogonal transformation law for Wulff shapes:
`wulffShape (fun u ↦ f (toHomeomorphSphere g u)) = g.symm '' wulffShape f`. -/
theorem wulffShape_comp_toHomeomorphSphere (g : E ≃ₗᵢ[ℝ] E) (f : sphere (0 : E) 1 → ℝ) :
    wulffShape (fun u ↦ f (toHomeomorphSphere g u)) = g.symm '' wulffShape f := by
  ext x
  simp only [mem_wulffShape_iff, mem_image]
  refine ⟨fun hx ↦ ⟨g x, fun v ↦ ?_, g.symm_apply_apply x⟩, ?_⟩
  · have h := hx (toHomeomorphSphere g.symm v)
    have hgv : toHomeomorphSphere g (toHomeomorphSphere g.symm v) = v := by
      ext
      simp
    rw [hgv, toHomeomorphSphere_apply] at h
    calc ⟪g x, v.val⟫ = ⟪g x, g (g.symm v.val)⟫ := by rw [g.apply_symm_apply]
      _ = ⟪x, g.symm v.val⟫ := g.inner_map_map x (g.symm v.val)
      _ ≤ f v := h
  · rintro ⟨y, hy, rfl⟩ u
    have hinner : ⟪g.symm y, u.val⟫ = ⟪y, (toHomeomorphSphere g u).val⟫ := by
      rw [toHomeomorphSphere_apply]
      calc ⟪g.symm y, u.val⟫ = ⟪g (g.symm y), g u.val⟫ := (g.inner_map_map _ _).symm
        _ = ⟪y, g u.val⟫ := by rw [g.apply_symm_apply]
    exact hinner ▸ hy (toHomeomorphSphere g u)

/-- The set-level support function of a nonempty Wulff shape `[f]` is bounded above by `f`:
$h_{[f]}(u) \le f(u)$. -/
theorem supportFun_wulffShape_le {f : sphere (0 : E) 1 → ℝ} (hne : (wulffShape f).Nonempty)
    (u : sphere (0 : E) 1) : supportFun (wulffShape f) u.val ≤ f u := by
  rw [supportFun_def]
  exact csSup_le (hne.image _) fun _ ⟨_, hx, h⟩ ↦ h ▸ hx u

/-- Every nonempty compact convex set is recovered as the Wulff shape of its support function:
`[h_K] = K`. -/
@[simp]
theorem wulffShape_supportFun_eq [CompleteSpace E] {K : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) :
    wulffShape (fun u : sphere (0 : E) 1 ↦ supportFun K u.val) = K := by
  ext x
  rw [mem_wulffShape_iff,
    mem_iff_forall_inner_le_supportFun hK.isClosed hconv hne hK.isBounded]
  refine ⟨fun h y ↦ ?_, fun h u ↦ h u.val⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp [supportFun_zero_right hne]
  · let u : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    have hy_eq : y = ‖y‖ • u.val := by
      change y = ‖y‖ • (‖y‖⁻¹ • y)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    rw [hy_eq, real_inner_smul_right,
      supportFun_smul_of_nonneg hne hK.isBounded u.val (norm_nonneg y)]
    exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg y)

/-- Idempotency of the Wulff shape at the set level: `[h_{[f]}] = [f]` for continuous `f` with
nonempty Wulff shape. -/
theorem wulffShape_supportFun_wulffShape [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hne : (wulffShape f).Nonempty) :
    wulffShape (fun u : sphere (0 : E) 1 ↦ supportFun (wulffShape f) u.val) = wulffShape f :=
  wulffShape_supportFun_eq (isCompact_wulffShape hf) (convex_wulffShape f) hne

/-- Spherical half-space characterization of a convex body `K : ConvexBody E`:
`x ∈ K ↔ ∀ u : sphere (0 : E) 1, ⟪x, u.1⟫ ≤ K.innerSupportFun u.1`. -/
private lemma mem_convexBody_iff_forall_sphere_inner_le [CompleteSpace E] (K : ConvexBody E)
    {x : E} : x ∈ K ↔ ∀ u : sphere (0 : E) 1, ⟪x, u.val⟫ ≤ K.innerSupportFun u.val := by
  have h := congrArg (x ∈ ·) (wulffShape_supportFun_eq K.isCompact K.convex K.nonempty)
  simpa [supportFun_eq_innerSupportFun] using h.symm

/-- A convex body is recovered as the Wulff shape of its support function: `[h_K] = K`. -/
@[simp]
theorem wulffShape_innerSupportFun_eq [CompleteSpace E] (K : ConvexBody E) :
    wulffShape (fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.val) = (K : Set E) := by
  ext x
  exact (mem_convexBody_iff_forall_sphere_inner_le K).symm

/-- Continuity of `u ↦ K.innerSupportFun u.1` on the unit sphere. -/
theorem continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.val) := by
  have hlip : ∃ C : ℝ, ∀ u v : E,
      |K.innerSupportFun u - K.innerSupportFun v| ≤ C * ‖u - v‖ := by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 0, fun u v ↦ ?_⟩
    rw [abs_sub_le_iff]
    constructor
    · obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
      have hxv := K.inner_le_innerSupportFun v hx
      calc K.innerSupportFun u - K.innerSupportFun v
          ≤ ⟪x, u⟫ - ⟪x, v⟫ := by linarith
        _ = ⟪x, u - v⟫ := (inner_sub_right x u v).symm
        _ ≤ ‖x‖ * ‖u - v‖ := real_inner_le_norm x (u - v)
        _ ≤ max R 0 * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right
              ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)) (norm_nonneg _)
    · obtain ⟨x, hx, hxv⟩ := K.exists_mem_inner_eq_innerSupportFun v
      have hxu := K.inner_le_innerSupportFun u hx
      calc K.innerSupportFun v - K.innerSupportFun u
          ≤ ⟪x, v⟫ - ⟪x, u⟫ := by linarith
        _ = ⟪x, v - u⟫ := (inner_sub_right x v u).symm
        _ ≤ ‖x‖ * ‖v - u‖ := real_inner_le_norm x (v - u)
        _ ≤ max R 0 * ‖u - v‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right
              ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)) (norm_nonneg _)
  obtain ⟨C, hC⟩ := hlip
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨ε / max C 1, div_pos hε hCpos, fun {u} hu ↦ ?_⟩
  rw [Real.dist_eq]
  have hle := hC u.val u₀.val
  have hdist : ‖u.val - u₀.val‖ < ε / max C 1 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hu
  calc |K.innerSupportFun u.val - K.innerSupportFun u₀.val|
      ≤ C * ‖u.val - u₀.val‖ := hle
    _ ≤ max C 1 * ‖u.val - u₀.val‖ :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left hdist hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- Bundled Wulff shape `[f]` as a `ConvexBody E` for a strictly positive continuous spherical
function `f : C(sphere (0 : E) 1, ℝ)`. -/
def wulffShapeBody [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ)) (hf : ∀ u, 0 < f u) :
    ConvexBody E where
  carrier := wulffShape f
  convex' := convex_wulffShape f
  isCompact' := isCompact_wulffShape f.continuous
  nonempty' := ⟨0, fun u ↦ by simpa using (hf u).le⟩

/-- Definitional unfolding of `Convex.wulffShapeBody`. -/
theorem wulffShapeBody_def [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ)) (hf : ∀ u, 0 < f u) :
    (wulffShapeBody f hf : Set E) = wulffShape f := rfl

@[simp, grind =]
theorem coe_wulffShapeBody [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ)) (hf : ∀ u, 0 < f u) :
    (wulffShapeBody f hf : Set E) = wulffShape f := rfl

@[simp, grind =]
theorem mem_wulffShapeBody_iff [ProperSpace E] {f : C(sphere (0 : E) 1, ℝ)}
    {hf : ∀ u, 0 < f u} {x : E} :
    x ∈ wulffShapeBody f hf ↔ ∀ u : sphere (0 : E) 1, ⟪x, u.val⟫ ≤ f u := Iff.rfl

/-- The origin lies in the interior of every `wulffShapeBody f hf`. -/
theorem zero_mem_interior_wulffShapeBody [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ))
    (hf : ∀ u, 0 < f u) : (0 : E) ∈ interior (wulffShapeBody f hf : Set E) := by
  rw [coe_wulffShapeBody]
  exact zero_mem_interior_wulffShape f.continuous hf

/-- The support function of `[f]` is bounded above by `f`: $h_{[f]}(u) \le f(u)$. -/
theorem innerSupportFun_wulffShapeBody_le [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ))
    (hf : ∀ u, 0 < f u) (u : sphere (0 : E) 1) :
    (wulffShapeBody f hf).innerSupportFun u.val ≤ f u :=
  ConvexBody.innerSupportFun_le_iff.mpr fun _ hx ↦ hx u

/-- Every convex body containing `0` in its interior satisfies `wulffShapeBody h_K = K`. -/
theorem wulffShapeBody_innerSupportFun_eq [ProperSpace E] (K : ConvexBody E)
    (hf : ∀ u : sphere (0 : E) 1, 0 < K.innerSupportFun u.val) :
    wulffShapeBody ⟨fun u : sphere (0 : E) 1 ↦ K.innerSupportFun u.val,
      continuous_innerSupportFun_sphere K⟩ hf = K := by
  ext x
  exact (mem_convexBody_iff_forall_sphere_inner_le K).symm

/-- Idempotency of the Wulff shape: `[h_{[f]}] = [f]`. -/
theorem wulffShapeBody_wulffShapeBody [ProperSpace E] (f : C(sphere (0 : E) 1, ℝ))
    (hf : ∀ u, 0 < f u)
    (hf' : ∀ u : sphere (0 : E) 1, 0 < (wulffShapeBody f hf).innerSupportFun u.val) :
    wulffShapeBody ⟨fun u : sphere (0 : E) 1 ↦ (wulffShapeBody f hf).innerSupportFun u.val,
      continuous_innerSupportFun_sphere (wulffShapeBody f hf)⟩ hf' = wulffShapeBody f hf :=
  wulffShapeBody_innerSupportFun_eq (wulffShapeBody f hf) hf'

end WulffShape

/-! ### Section 4: Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)`, the dual mixed volume of two positive
centered balls is strictly positive. -/
theorem dualMixedVolume_closedBall_finTwo_pos (q : ℝ) :
    0 < dualMixedVolume q (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
  dualMixedVolume_pos q (isStarBody_closedBall zero_lt_one) (isStarBody_closedBall two_pos)

/-- Negative witness: `dualMixedVolume` vanishes on `∅` (showing `IsStarBody` is needed for
strict positivity). -/
theorem dualMixedVolume_empty_finTwo :
    dualMixedVolume 1 (∅ : Set (EuclideanSpace ℝ (Fin 2)))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  rw [dualMixedVolume_def]
  have hzero : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      radialFun (∅ : Set (EuclideanSpace ℝ (Fin 2))) u.val ^ (1 : ℝ) *
        radialFun (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) u.val ^
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1)) = fun _ ↦ 0 := by
    ext u
    simp [radialFun_empty]
  rw [hzero, integral_zero, mul_zero]

private lemma volumeReal_closedBall_one_pos_finTwo :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ENNReal.toReal_pos
    ((isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne

/-- Positive witness: `dualMixedEntropy (closedBall 0 2) (closedBall 0 1) > 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dualMixedEntropy_closedBall_finTwo_pos :
    0 < dualMixedEntropy (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [dualMixedEntropy_closedBall zero_le_two zero_le_one, div_one]
  exact mul_pos (Real.log_pos one_lt_two) volumeReal_closedBall_one_pos_finTwo

/-- Negative witness: `dualMixedEntropy (closedBall 0 (1 / 2)) (closedBall 0 1) < 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dualMixedEntropy_closedBall_finTwo_neg :
    dualMixedEntropy (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) < 0 := by
  rw [dualMixedEntropy_closedBall (by norm_num) zero_le_one, div_one]
  exact mul_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num))
    volumeReal_closedBall_one_pos_finTwo

/-- Positive witness: the Wulff shape of the constant function `1` on the unit circle in
`EuclideanSpace ℝ (Fin 2)` is the closed unit ball, with `0` in its interior. -/
theorem wulffShape_const_one_finTwo :
    let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) := ContinuousMap.const _ 1
    (wulffShape f = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (wulffShape f) := by
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) := ContinuousMap.const _ 1
  refine ⟨Subset.antisymm (wulffShape_subset_closedBall zero_le_one fun _ ↦ le_rfl)
    (closedBall_subset_wulffShape fun _ ↦ le_rfl),
    zero_mem_interior_wulffShape f.continuous fun _ ↦ zero_lt_one⟩

/-- Negative witness: the Wulff shape of the constant function `-1` on the unit circle in
`EuclideanSpace ℝ (Fin 2)` is empty (showing `0 < f u` is sharp for `wulffShapeBody`). -/
theorem wulffShape_const_neg_one_empty_finTwo :
    wulffShape (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (-1 : ℝ)) = ∅ := by
  ext x
  simp only [mem_wulffShape_iff, mem_empty_iff_false, iff_false, not_forall, not_le]
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
  · refine ⟨⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩, ?_⟩
    change (-1 : ℝ) < ⟪x, ‖x‖⁻¹ • x⟫
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    linarith [norm_nonneg x]

end Witnesses

end Convex
