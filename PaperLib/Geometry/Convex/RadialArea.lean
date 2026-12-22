module

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Radial Surface Area Formula and Radial Angle Comparison for Convex Bodies

This module develops the radial boundary parametrization, radial angle function, exact Euclidean
radial surface area formula, and Euclidean radial angle comparison for compact convex bodies
containing the origin in their interior:

- **Lipschitz radial functions & boundary parametrization**: every compact convex set
  $K \subseteq E$ with $0 \in \mathrm{int}(K)$ is a star body
  (`Convex.isStarBody_of_isCompact_convex`) with a Lipschitz radial function on the unit sphere
  (`Convex.lipschitzWith_radialFun_on_sphere`) and an injective Lipschitz radial boundary
  parametrization `Convex.radialBoundaryMap` mapping the unit sphere onto `frontier K`
  (`Convex.range_radialBoundaryMap`).
- **Radial extension, gradient, and radial angle $\cos\phi_K(\omega)$**: the $0$-homogeneous radial
  extension `Convex.radialExt` is locally Lipschitz on $E \setminus \{0\}$, differentiable
  almost everywhere on the unit sphere with respect to the spherical surface measure
  (`Convex.ae_differentiableAt_radialExt`), with radial gradient orthogonal to the ray direction,
  defining the radial cosine `Convex.radialCosAngle` satisfying $0 < \cos\phi_K(u) \le 1$ and the
  supporting-hyperplane identity $\cos\phi_K(u) = \langle u, \nu \rangle$ for every outer unit
  normal $\nu$ at $\rho_K(u) u$ (`Convex.radialCosAngle_eq_inner_of_support`).
- **Exact Euclidean radial surface area formula**: for $n \ge 2$ and any compact convex body
  $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, the $(n-1)$-dimensional Euclidean
  Hausdorff measure of $\partial K$ equals
  $$\int_{S^{n-1}} \frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)} \, d\sigma(u)$$
  in both `ENNReal` (`Convex.euclideanHausdorffMeasure_frontier_eq_lintegral_radial`) and Bochner
  (`Convex.euclideanHausdorffMeasure_frontier_eq_integral_radial`) forms, established via the
  Lipschitz area formula on stereographic charts.
- **Euclidean radial angle comparison**: if $\overline{B}(0, r) \subseteq K \subseteq
  \overline{B}(z, 1/\lambda)$ with $\rho_K(u) u \in \partial B(z, 1/\lambda)$ at a
  differentiability point $u$ of `radialExt K`, then $\|z\| \le 1/\lambda - r$ and
  $$\cos\phi_K(u) \ge \frac{\lambda^2 \rho_K(u)^2 + 1 - (1 - \lambda r)^2}{2 \lambda \rho_K(u)}$$
  (`Convex.radialCosAngle_ge_of_subset_closedBall`).
- **Non-vacuity witnesses**: for the closed disk $\overline{B}(0, R) \subset \mathbb{R}^2$
  ($R > 0$), `Convex.radialCosAngle_closedBall_fin_two` verifies $\cos\phi_K(u) = 1$ everywhere and
  `Convex.euclideanHausdorffMeasure_frontier_closedBall_fin_two` evaluates the boundary length as
  $2 \pi R$.

## Main declarations

- `Convex.lipschitzWith_radialFun_on_sphere`, `Convex.isStarBody_of_isCompact_convex`.
- `Convex.radialBoundaryMap`, `Convex.radialBoundaryMap_def`,
  `Convex.lipschitzWith_radialBoundaryMap`, `Convex.injective_radialBoundaryMap`,
  `Convex.range_radialBoundaryMap`.
- `Convex.radialExt`, `Convex.radialExt_def`, `Convex.radialExt_smul_pos`,
  `Convex.radialExt_of_mem_sphere`, `Convex.inner_fderiv_radialExt_self`,
  `Convex.ae_differentiableAt_radialExt`.
- `Convex.radialCosAngle`, `Convex.radialCosAngle_def`, `Convex.radialCosAngle_pos`,
  `Convex.radialCosAngle_le_one`, `Convex.radialCosAngle_eq_inner_of_support`.
- `Convex.integrable_radial_surface_density`,
  `Convex.euclideanHausdorffMeasure_frontier_eq_lintegral_radial`,
  `Convex.euclideanHausdorffMeasure_frontier_eq_integral_radial`.
- `Convex.radialCosAngle_ge_of_subset_closedBall`.
- `Convex.radialCosAngle_closedBall_fin_two`,
  `Convex.euclideanHausdorffMeasure_frontier_closedBall_fin_two`.

## References

* Christian Kuehn, Sara-Viola Kuntz, Tobias Wöhrer, *Universal Approximation Constraints of
  Narrow ResNets: The Tunnel Effect*, arXiv:2603.28591 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function TauCeti
open scoped Topology ENNReal NNReal RealInnerProductSpace Pointwise

namespace Convex

/-! ### Section 1: Lipschitz radial function and boundary parametrization -/

section LipschitzRadial

private lemma ne_zero_of_mem_unit_sphere {E : Type*} [NormedAddCommGroup E]
    (u : sphere (0 : E) 1) : (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma exists_inner_outer_ball {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) (h0 : (0 : E) ∈ interior K) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      closedBall (0 : E) r ⊆ K ∧ K ⊆ closedBall (0 : E) R := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨r, max r R₀, hr_pos, le_max_left _ _, hr_sub, fun x hx ↦ ?_⟩
  exact mem_closedBall_zero_iff.mpr ((hR₀ x hx).trans (le_max_right _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma radialFun_le_of_subset_closedBall {K : Set E} (hK : IsCompact K)
    (h0 : (0 : E) ∈ K) {R : ℝ} (hKR : K ⊆ closedBall (0 : E) R) (u : sphere (0 : E) 1) :
    radialFun K (u : E) ≤ R := by
  have hmem := hKR (radialFun_smul_mem hK h0 (ne_zero_of_mem_unit_sphere u))
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (radialFun_nonneg K _),
    norm_eq_of_mem_sphere u, mul_one] at hmem

private lemma radialFun_sub_le_of_convex {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {r R : ℝ} (hr : 0 < r) (hrK : closedBall (0 : E) r ⊆ K) (hKR : K ⊆ closedBall (0 : E) R)
    (u v : sphere (0 : E) 1) :
    radialFun K (u : E) - radialFun K (v : E) ≤ (R ^ 2 / r) * dist u v := by
  have h0K : (0 : E) ∈ K := hrK (mem_closedBall_self hr.le)
  have hru_nonneg : 0 ≤ radialFun K (u : E) := radialFun_nonneg K _
  have hru_le : radialFun K (u : E) ≤ R := radialFun_le_of_subset_closedBall hK h0K hKR u
  have hR_nonneg : 0 ≤ R := hru_nonneg.trans hru_le
  by_cases huv : u = v
  · subst huv
    simp
  · set d : ℝ := ‖(v : E) - (u : E)‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ huv (Subtype.ext h.symm)))
    have hdist : dist u v = d := by rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    set ρu : ℝ := radialFun K (u : E)
    set denom : ℝ := r + ρu * d
    have hdenom_pos : 0 < denom := by positivity
    set α : ℝ := ρu * d / denom
    have hα_nonneg : 0 ≤ α := by positivity
    have hα_le_one : α ≤ 1 := by
      rw [div_le_one hdenom_pos]
      linarith
    have h1_sub_α : 1 - α = r / denom := by
      dsimp only [α, denom]
      field_simp [hdenom_pos.ne']
      ring
    set y : E := (r / d) • ((v : E) - (u : E))
    have hy_mem : y ∈ K := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hd_pos.le),
        div_mul_cancel₀ r hd_pos.ne']
    have hxu_mem : ρu • (u : E) ∈ K := radialFun_smul_mem hK h0K (ne_zero_of_mem_unit_sphere u)
    have hcomb : (1 - α) • (ρu • (u : E)) + α • y ∈ K :=
      hconv hxu_mem hy_mem (sub_nonneg.mpr hα_le_one) hα_nonneg (sub_add_cancel 1 α)
    have hcomb_eq : (1 - α) • (ρu • (u : E)) + α • y = ((1 - α) * ρu) • (v : E) := by
      have hαy : α • y = ((1 - α) * ρu) • ((v : E) - (u : E)) := by
        rw [smul_smul, h1_sub_α]
        congr 1
        dsimp only [α, denom]
        field_simp [hd_pos.ne', hdenom_pos.ne']
      rw [hαy, smul_smul, smul_sub, add_sub_cancel]
    rw [hcomb_eq] at hcomb
    have hρv_ge : (1 - α) * ρu ≤ radialFun K (v : E) :=
      le_csSup (bddAbove_radialSet hK (ne_zero_of_mem_unit_sphere v))
        ⟨mul_nonneg (sub_nonneg.mpr hα_le_one) hru_nonneg, hcomb⟩
    have hdiff : ρu - radialFun K (v : E) ≤ α * ρu := by linarith
    have hα_le : α ≤ ρu * d / r :=
      div_le_div_of_nonneg_left (by positivity) hr
        (by dsimp only [denom]; linarith [mul_nonneg hru_nonneg hd_pos.le])
    have hsq : ρu ^ 2 ≤ R ^ 2 := by nlinarith
    calc ρu - radialFun K (v : E)
        ≤ α * ρu := hdiff
      _ ≤ (ρu * d / r) * ρu := mul_le_mul_of_nonneg_right hα_le hru_nonneg
      _ = (ρu ^ 2 / r) * d := by ring
      _ ≤ (R ^ 2 / r) * d := by gcongr
      _ = (R ^ 2 / r) * dist u v := by rw [hdist]

/-- For a compact convex set $K \subseteq E$ with $0 \in \mathrm{int}(K)$, the radial function
$u \mapsto \rho_K(u)$ is Lipschitz on the unit sphere $\mathbb{S}_E$. -/
theorem lipschitzWith_radialFun_on_sphere {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) :
    ∃ C : ℝ≥0, LipschitzWith C (fun u : sphere (0 : E) 1 ↦ radialFun K (u : E)) := by
  obtain ⟨r, R, hr, _, hrK, hKR⟩ := exists_inner_outer_ball hK h0
  have hC_nonneg : 0 ≤ R ^ 2 / r := by positivity
  refine ⟨⟨R ^ 2 / r, hC_nonneg⟩, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨radialFun_sub_le_of_convex hK hconv hr hrK hKR u v, ?_⟩
  have hvu := radialFun_sub_le_of_convex hK hconv hr hrK hKR v u
  rw [dist_comm] at hvu
  exact hvu

/-- Every compact convex set $K \subseteq E$ containing $0$ in its interior is a star body
(`Convex.IsStarBody`). -/
theorem isStarBody_of_isCompact_convex {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) : IsStarBody K where
  isCompact := hK
  starConvex := hconv.starConvex (interior_subset h0)
  zero_mem_interior := h0
  continuous_radialFun := by
    obtain ⟨C, hC⟩ := lipschitzWith_radialFun_on_sphere hK hconv h0
    exact hC.continuous

/-- The radial boundary parametrization $u \mapsto \rho_K(u) \cdot u$ from the unit sphere
$\mathbb{S}_E$ into $E$. -/
def radialBoundaryMap (K : Set E) (u : sphere (0 : E) 1) : E :=
  radialFun K (u : E) • (u : E)

/-- Definitional unfolding of `Convex.radialBoundaryMap`. -/
theorem radialBoundaryMap_def (K : Set E) (u : sphere (0 : E) 1) :
    radialBoundaryMap K u = radialFun K (u : E) • (u : E) := rfl

@[simp, grind =]
theorem norm_radialBoundaryMap (K : Set E) (u : sphere (0 : E) 1) :
    ‖radialBoundaryMap K u‖ = radialFun K (u : E) := by
  rw [radialBoundaryMap_def, norm_smul, Real.norm_of_nonneg (radialFun_nonneg K _),
    norm_eq_of_mem_sphere u, mul_one]

/-- The radial boundary map of a compact convex body with $0 \in \mathrm{int}(K)$ is Lipschitz on
the unit sphere. -/
theorem lipschitzWith_radialBoundaryMap {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) :
    ∃ C : ℝ≥0, LipschitzWith C (radialBoundaryMap K) := by
  obtain ⟨C₀, hC₀⟩ := lipschitzWith_radialFun_on_sphere hK hconv h0
  obtain ⟨_, R, _, _, _, hKR⟩ := exists_inner_outer_ball hK h0
  have h0K : (0 : E) ∈ K := interior_subset h0
  have hR_nonneg : 0 ≤ R := by
    have := mem_closedBall_zero_iff.mp (hKR h0K)
    simpa using this
  let Rnn : ℝ≥0 := ⟨R, hR_nonneg⟩
  refine ⟨C₀ + Rnn, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, radialBoundaryMap_def, radialBoundaryMap_def]
  have hsplit : radialFun K (u : E) • (u : E) - radialFun K (v : E) • (v : E) =
      (radialFun K (u : E) - radialFun K (v : E)) • (u : E) +
        radialFun K (v : E) • ((u : E) - (v : E)) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have h1 :
      ‖(radialFun K (u : E) - radialFun K (v : E)) • (u : E)‖ ≤
        (C₀ : ℝ) * dist u v := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
    exact hC₀.dist_le_mul u v
  have h2 : ‖radialFun K (v : E) • ((u : E) - (v : E))‖ ≤ R * dist u v := by
    rw [norm_smul, Real.norm_of_nonneg (radialFun_nonneg K _),
      ← dist_eq_norm, ← Subtype.dist_eq]
    exact mul_le_mul_of_nonneg_right (radialFun_le_of_subset_closedBall hK h0K hKR v) dist_nonneg
  calc ‖(radialFun K (u : E) - radialFun K (v : E)) • (u : E) +
          radialFun K (v : E) • ((u : E) - (v : E))‖
      ≤ ‖(radialFun K (u : E) - radialFun K (v : E)) • (u : E)‖ +
          ‖radialFun K (v : E) • ((u : E) - (v : E))‖ := norm_add_le _ _
    _ ≤ (C₀ : ℝ) * dist u v + R * dist u v := add_le_add h1 h2
    _ = ((C₀ + Rnn : ℝ≥0) : ℝ) * dist u v := by
        rw [NNReal.coe_add]
        change (C₀ : ℝ) * dist u v + R * dist u v = ((C₀ : ℝ) + R) * dist u v
        ring

/-- The radial boundary map of a compact set with $0 \in \mathrm{int}(K)$ is injective on the
unit sphere. -/
theorem injective_radialBoundaryMap {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∈ interior K) :
    Injective (radialBoundaryMap K) := by
  intro u v huv
  have hρu_pos : 0 < radialFun K (u : E) :=
    radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
  have hρeq : radialFun K (u : E) = radialFun K (v : E) := by
    have := congrArg norm huv
    simpa only [norm_radialBoundaryMap] using this
  apply Subtype.ext
  exact smul_right_injective E hρu_pos.ne' (by simpa only [radialBoundaryMap_def, hρeq] using huv)

/-- For any star body $K \subseteq E$, the range of `radialBoundaryMap K` is `frontier K`. -/
theorem range_radialBoundaryMap_of_isStarBody {K : Set E} (hK : IsStarBody K) :
    range (radialBoundaryMap K) = frontier K := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [hK.isClosed.frontier_eq]
    refine ⟨radialFun_smul_mem hK.isCompact hK.zero_mem (ne_zero_of_mem_unit_sphere u),
      fun hint ↦ ?_⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (radialBoundaryMap K u) hint
    set t : ℝ := radialFun K (u : E) + ε / 2
    have ht_mem : t • (u : E) ∈ ball (radialBoundaryMap K u) ε := by
      have hdiff_nonneg : 0 ≤ t - radialFun K (u : E) := by dsimp only [t]; linarith
      rw [mem_ball, dist_eq_norm, radialBoundaryMap_def, ← sub_smul, norm_smul,
        norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hdiff_nonneg]
      dsimp only [t]
      linarith
    have ht_in_K : t • (u : E) ∈ K := interior_subset (hε_sub ht_mem)
    have ht_le : t ≤ radialFun K (u : E) :=
      le_csSup (bddAbove_radialSet hK.isCompact (ne_zero_of_mem_unit_sphere u))
        ⟨by dsimp only [t]; linarith [radialFun_nonneg K (u : E)], ht_in_K⟩
    dsimp only [t] at ht_le
    linarith
  · intro hx
    rw [hK.isClosed.frontier_eq] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx.2 hK.zero_mem_interior
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']⟩
    have hle : ‖x‖ ≤ radialFun K (u : E) :=
      (mem_iff_norm_le_radialFun hK.isCompact hK.starConvex hx0).mp hx.1
    have hge : radialFun K (u : E) ≤ ‖x‖ := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {y : E | y ≠ 0 ∧ ‖y‖ < radialFun K (‖y‖⁻¹ • y)} := by
        have hcont : ContinuousOn
            (fun y : E ↦ radialFun K (‖y‖⁻¹ • y) - ‖y‖) ({0}ᶜ : Set E) := by
          have hsph : ContinuousOn (radialFun K) (sphere (0 : E) 1) :=
            continuousOn_iff_continuous_domRestrict.mpr hK.continuous_radialFun
          have hnorm_cont : ContinuousOn (fun y : E ↦ ‖y‖⁻¹ • y) ({0}ᶜ : Set E) :=
            (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul
              continuousOn_id
          exact (hsph.comp hnorm_cont fun _ hy ↦ by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]).sub continuousOn_id.norm
        have hpre := hcont.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := (0 : ℝ)))
        convert hpre using 1
        ext y
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage,
          mem_Ioi, sub_pos]
      have hsub : {y : E | y ≠ 0 ∧ ‖y‖ < radialFun K (‖y‖⁻¹ • y)} ⊆ K :=
        fun y hy ↦ (mem_iff_norm_le_radialFun hK.isCompact hK.starConvex hy.1).mpr hy.2.le
      exact hx.2 (interior_maximal hsub hopen ⟨hx0, hlt⟩)
    refine ⟨u, ?_⟩
    rw [radialBoundaryMap_def, le_antisymm hge hle]
    exact smul_inv_smul₀ hnorm_pos.ne' x

/-- For a compact convex set $K \subseteq E$ with $0 \in \mathrm{int}(K)$, the range of
`radialBoundaryMap K` equals `frontier K`. -/
theorem range_radialBoundaryMap {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) : range (radialBoundaryMap K) = frontier K :=
  range_radialBoundaryMap_of_isStarBody (isStarBody_of_isCompact_convex hK hconv h0)

end LipschitzRadial

/-! ### Section 2: Radial extension, radial gradient, and radial angle -/

section RadialExtAndAngle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $0$-homogeneous radial extension of $\rho_K$ to $E$:
`radialExt K x = radialFun K (‖x‖⁻¹ • x)`. -/
def radialExt (K : Set E) (x : E) : ℝ :=
  radialFun K (‖x‖⁻¹ • x)

/-- Definitional unfolding of `Convex.radialExt`. -/
theorem radialExt_def (K : Set E) (x : E) :
    radialExt K x = radialFun K (‖x‖⁻¹ • x) := rfl

/-- On the unit sphere, `radialExt K` agrees with `radialFun K`. -/
@[simp, grind =]
theorem radialExt_of_mem_sphere (K : Set E) {u : E} (hu : ‖u‖ = 1) :
    radialExt K u = radialFun K u := by
  rw [radialExt_def, hu, inv_one, one_smul]

/-- Positive $0$-homogeneity of `radialExt`: for $t > 0$,
`radialExt K (t • x) = radialExt K x`. -/
theorem radialExt_smul_pos (K : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    radialExt K (t • x) = radialExt K x := by
  rw [radialExt_def, radialExt_def, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
    mul_comm t⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- By $0$-homogeneity, the derivative of `radialExt K` at $u \in \mathbb{S}_E$ annihilates $u$. -/
theorem fderiv_radialExt_apply_self (K : Set E) (u : sphere (0 : E) 1) :
    fderiv ℝ (radialExt K) (u : E) (u : E) = 0 := by
  by_cases hd : DifferentiableAt ℝ (radialExt K) (u : E)
  · have hline : HasDerivAt (fun t : ℝ ↦ t • (u : E)) (u : E) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (u : E)
    have hd1 :
        HasFDerivAt (radialExt K) (fderiv ℝ (radialExt K) (u : E)) ((1 : ℝ) • (u : E)) := by
      simpa only [one_smul] using hd.hasFDerivAt
    have hcomp : HasDerivAt (radialExt K ∘ fun t : ℝ ↦ t • (u : E))
        (fderiv ℝ (radialExt K) (u : E) (u : E)) 1 :=
      HasFDerivAt.comp_hasDerivAt 1 hd1 hline
    have hconst : HasDerivAt (radialExt K ∘ fun t : ℝ ↦ t • (u : E)) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (radialExt K (u : E))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact radialExt_smul_pos K ht (u : E)
    exact hcomp.unique hconst
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- The radial cosine angle $\cos\phi_K(u)$ at $u \in \mathbb{S}_E$: at any differentiability point
$u$ of `radialExt K`,
$$\cos\phi_K(u) = \frac{\rho_K(u)}{\sqrt{\rho_K(u)^2 + \|D(\mathrm{radialExt}\,K)(u)\|^2}},$$
and $1$ elsewhere. -/
def radialCosAngle (K : Set E) (u : sphere (0 : E) 1) : ℝ :=
  by
    classical
    exact if DifferentiableAt ℝ (radialExt K) (u : E) then
      radialFun K (u : E) /
        Real.sqrt (radialFun K (u : E) ^ 2 + ‖fderiv ℝ (radialExt K) (u : E)‖ ^ 2)
    else 1

/-- Definitional unfolding of `Convex.radialCosAngle`. -/
theorem radialCosAngle_def (K : Set E) (u : sphere (0 : E) 1) :
    radialCosAngle K u =
      @ite _ (DifferentiableAt ℝ (radialExt K) (u : E)) (Classical.propDecidable _)
        (radialFun K (u : E) /
          Real.sqrt (radialFun K (u : E) ^ 2 + ‖fderiv ℝ (radialExt K) (u : E)‖ ^ 2))
        1 := rfl

/-- At a differentiability point of `radialExt K`, `radialCosAngle K u` is given by the explicit
gradient ratio. -/
theorem radialCosAngle_of_differentiableAt {K : Set E} {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt K) (u : E)) :
    radialCosAngle K u =
      radialFun K (u : E) /
        Real.sqrt (radialFun K (u : E) ^ 2 + ‖fderiv ℝ (radialExt K) (u : E)‖ ^ 2) := by
  rw [radialCosAngle_def]
  simp only [hd, ↓reduceIte]

/-- For a compact set $K \subseteq E$ with $0 \in \mathrm{int}(K)$, `radialCosAngle K u` is
strictly positive for every $u \in \mathbb{S}_E$. -/
theorem radialCosAngle_pos {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∈ interior K)
    (u : sphere (0 : E) 1) : 0 < radialCosAngle K u := by
  rw [radialCosAngle_def]
  split_ifs with hd
  · have hρ : 0 < radialFun K (u : E) :=
      radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
    exact div_pos hρ (Real.sqrt_pos.mpr (by positivity))
  · exact zero_lt_one

/-- For every subset $K \subseteq E$ and $u \in \mathbb{S}_E$, `radialCosAngle K u ≤ 1`. -/
theorem radialCosAngle_le_one (K : Set E) (u : sphere (0 : E) 1) :
    radialCosAngle K u ≤ 1 := by
  rw [radialCosAngle_def]
  split_ifs with hd
  · have hρ : 0 ≤ radialFun K (u : E) := radialFun_nonneg K _
    by_cases hρ0 : radialFun K (u : E) = 0
    · simp [hρ0]
    · have hden_pos : 0 < Real.sqrt (radialFun K (u : E) ^ 2 +
          ‖fderiv ℝ (radialExt K) (u : E)‖ ^ 2) :=
        Real.sqrt_pos.mpr (by
          have : 0 < radialFun K (u : E) ^ 2 := sq_pos_of_ne_zero hρ0
          positivity)
      rw [div_le_one hden_pos]
      calc radialFun K (u : E)
          = Real.sqrt (radialFun K (u : E) ^ 2) := (Real.sqrt_sq hρ).symm
        _ ≤ Real.sqrt (radialFun K (u : E) ^ 2 + ‖fderiv ℝ (radialExt K) (u : E)‖ ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_rfl

end RadialExtAndAngle

section RadialInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At a differentiability point of `radialExt K`, the radial gradient vector `g` (Riesz dual of
`fderiv ℝ (radialExt K) u`) satisfies `‖g‖ = ‖fderiv ℝ (radialExt K) u‖`, giving the
gradient-norm form of `radialCosAngle`. -/
theorem radialCosAngle_eq_of_toDual {K : Set E} {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt K) (u : E)) :
    radialCosAngle K u =
      radialFun K (u : E) /
        Real.sqrt (radialFun K (u : E) ^ 2 +
          ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialExt K) (u : E))‖ ^ 2) := by
  rw [radialCosAngle_of_differentiableAt hd, LinearIsometryEquiv.norm_map]

/-- In a complete real inner product space, the radial gradient of `radialExt K` at
$u \in \mathbb{S}_E$ is orthogonal to $u$. -/
theorem inner_fderiv_radialExt_self (K : Set E) (u : sphere (0 : E) 1) :
    ⟪(InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (radialExt K) (u : E)), (u : E)⟫ = 0 := by
  rw [InnerProductSpace.toDual_symm_apply, fderiv_radialExt_apply_self]

/-- **Supporting-hyperplane normal identity**: at any differentiability point $u \in \mathbb{S}_E$
of `radialExt K` for a compact set $K$ with $0 \in \mathrm{int}(K)$, if $\nu \in E$ is a unit
vector supporting $K$ at $x = \rho_K(u) u$ (meaning $\langle y - x, \nu \rangle \le 0$ for all
$y \in K$), then $\cos\phi_K(u) = \langle u, \nu \rangle$. -/
theorem radialCosAngle_eq_inner_of_support {K : Set E} (hK : IsCompact K)
    (h0 : (0 : E) ∈ interior K) {u : sphere (0 : E) 1}
    (hd : DifferentiableAt ℝ (radialExt K) (u : E)) {ν : E} (hν : ‖ν‖ = 1)
    (hsupp : ∀ y ∈ K, ⟪y - radialBoundaryMap K u, ν⟫ ≤ 0) :
    radialCosAngle K u = ⟪(u : E), ν⟫ := by
  set ρ : ℝ := radialFun K (u : E)
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialExt K) (u : E))
  have hg_inner : ∀ w : E, fderiv ℝ (radialExt K) (u : E) w = ⟪g, w⟫ := fun w ↦ by
    rw [← InnerProductSpace.toDual_symm_apply]
  have hgu : ⟪g, (u : E)⟫ = 0 := inner_fderiv_radialExt_self K u
  have huν_pos : 0 < ⟪(u : E), ν⟫ := by
    obtain ⟨r, hr_pos, hrK⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hrν_mem : r • ν ∈ K := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hν, mul_one]
    have hle := hsupp (r • ν) hrν_mem
    rw [radialBoundaryMap_def, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one] at hle
    simp only [RCLike.conj_to_real] at hle
    nlinarith
  have h0K : (0 : E) ∈ K := interior_subset h0
  have horth_eq : ∀ w : E, ⟪(u : E), w⟫ = 0 →
      ⟪g, w⟫ * ⟪(u : E), ν⟫ + ρ * ⟪w, ν⟫ = 0 := by
    intro w hwu
    let γ : ℝ → E := fun t ↦ (u : E) + t • w
    let ψ : ℝ → E := fun t ↦ ‖γ t‖⁻¹ • γ t
    let φ : ℝ → ℝ := fun t ↦ ⟪radialExt K (γ t) • ψ t, ν⟫
    have hγ0 : γ 0 = (u : E) := by simp [γ]
    have hγ_norm0 : ‖γ 0‖ = 1 := by rw [hγ0]; exact norm_eq_of_mem_sphere u
    have hγ_deriv : HasDerivAt γ w 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (u : E)
      simpa only [id_eq, one_smul] using h
    have hnorm_sq : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) 0 0 := by
      have h := hγ_deriv.norm_sq
      simpa [hγ0, hwu] using h
    have hnorm_deriv : HasDerivAt (fun t ↦ ‖γ t‖) 0 0 := by
      have h := hnorm_sq.sqrt (by rw [hγ_norm0]; norm_num)
      have h' : HasDerivAt (fun t ↦ ‖γ t‖) (0 / (2 * √(‖γ 0‖ ^ 2))) 0 :=
        h.congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (Real.sqrt_sq (norm_nonneg (γ t))).symm)
      simpa only [zero_div] using h'
    have hinv_norm : HasDerivAt (fun t ↦ ‖γ t‖⁻¹) 0 0 := by
      have h := hnorm_deriv.inv (by rw [hγ_norm0]; norm_num)
      change HasDerivAt (fun t ↦ ‖γ t‖⁻¹) (-0 / ‖γ 0‖ ^ 2) 0 at h
      simpa only [neg_zero, zero_div] using h
    have hψ_deriv : HasDerivAt ψ w 0 := by
      have h := hinv_norm.smul hγ_deriv
      change HasDerivAt ψ (‖γ 0‖⁻¹ • w + 0 • γ 0) 0 at h
      simpa only [hγ_norm0, inv_one, one_smul, zero_smul, add_zero] using h
    have hρ_deriv : HasDerivAt (fun t ↦ radialExt K (γ t)) ⟪g, w⟫ 0 := by
      have hd' : HasFDerivAt (radialExt K) (fderiv ℝ (radialExt K) (u : E)) (γ 0) := by
        rw [hγ0]; exact hd.hasFDerivAt
      have h := HasFDerivAt.comp_hasDerivAt 0 hd' hγ_deriv
      simpa only [Function.comp_def, hg_inner] using h
    have hφ_deriv : HasDerivAt φ (⟪g, w⟫ * ⟪(u : E), ν⟫ + ρ * ⟪w, ν⟫) 0 := by
      have hsmul : HasDerivAt (fun t ↦ radialExt K (γ t) • ψ t)
          (⟪g, w⟫ • (u : E) + ρ • w) 0 := by
        have h := hρ_deriv.smul hψ_deriv
        change HasDerivAt (fun t ↦ radialExt K (γ t) • ψ t)
          (radialExt K (γ 0) • w + ⟪g, w⟫ • ψ 0) 0 at h
        have h0' : ψ 0 = (u : E) := by simp [ψ, hγ0]
        have h1' : radialExt K (γ 0) = ρ := by
          rw [hγ0, radialExt_of_mem_sphere K (norm_eq_of_mem_sphere u)]
        simpa only [h0', h1', add_comm] using h
      have hlin := (innerSL ℝ ν).hasFDerivAt.comp_hasDerivAt 0 hsmul
      have hφ_eq :
          ((innerSL ℝ ν : E → ℝ) ∘ fun t ↦ radialExt K (γ t) • ψ t) = φ := by
        ext t
        simp only [Function.comp_apply, innerSL_apply_apply, φ, real_inner_comm]
      rw [hφ_eq] at hlin
      convert hlin using 1
      simp only [innerSL_apply_apply, inner_add_right, inner_smul_right, real_inner_comm]
    have hmax : IsLocalMax φ 0 := by
      have hγ_ne : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
        hγ_deriv.continuousAt.eventually (isOpen_ne.mem_nhds (by
          rw [hγ0]; exact ne_zero_of_mem_unit_sphere u))
      filter_upwards [hγ_ne] with t ht
      have hψt_ne : ψ t ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr ht)) ht
      have hmem : radialExt K (γ t) • ψ t ∈ K := by
        rw [radialExt_def]
        exact radialFun_smul_mem hK h0K hψt_ne
      have hle := hsupp _ hmem
      have hφ0 : φ 0 = ⟪radialBoundaryMap K u, ν⟫ := by
        simp [φ, ψ, hγ0, radialBoundaryMap_def]
      rw [inner_sub_left, sub_nonpos] at hle
      rwa [hφ0]
    exact hmax.hasDerivAt_eq_zero hφ_deriv
  set v : E := ν - ⟪(u : E), ν⟫ • (u : E)
  have hvu : ⟪(u : E), v⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      one_pow, mul_one, sub_self]
  have hvec : ρ • v + ⟪(u : E), ν⟫ • g = 0 := by
    have htest : ∀ w : E, ⟪w, ρ • v + ⟪(u : E), ν⟫ • g⟫ = 0 := by
      intro w
      set w₀ : E := w - ⟪(u : E), w⟫ • (u : E)
      have hw₀u : ⟪(u : E), w₀⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
          one_pow, mul_one, sub_self]
      have hw_split : w = w₀ + ⟪(u : E), w⟫ • (u : E) := by simp [w₀]
      have hperp_u : ⟪(u : E), ρ • v + ⟪(u : E), ν⟫ • g⟫ = 0 := by
        have hug : ⟪(u : E), g⟫ = 0 := by rw [real_inner_comm]; exact hgu
        rw [inner_add_right, inner_smul_right, inner_smul_right, hvu, hug]
        ring
      have hperp_w₀ : ⟪w₀, ρ • v + ⟪(u : E), ν⟫ • g⟫ = 0 := by
        have hv_inner : ⟪w₀, v⟫ = ⟪w₀, ν⟫ := by
          have hw₀u' : ⟪w₀, (u : E)⟫ = 0 := by rw [real_inner_comm]; exact hw₀u
          rw [inner_sub_right, inner_smul_right, hw₀u', mul_zero, sub_zero]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hv_inner, real_inner_comm g w₀]
        linarith [horth_eq w₀ hw₀u]
      rw [hw_split, inner_add_left, inner_smul_left, hperp_w₀, hperp_u]
      ring
    exact inner_self_eq_zero.mp (htest (ρ • v + ⟪(u : E), ν⟫ • g))
  have hv_eq : v = (-(⟪(u : E), ν⟫ / ρ)) • g := by
    have h1 : ρ • v = (-⟪(u : E), ν⟫) • g := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hvec
    calc v = ρ⁻¹ • (ρ • v) := (inv_smul_smul₀ hρ_pos.ne' v).symm
      _ = ρ⁻¹ • ((-⟪(u : E), ν⟫) • g) := by rw [h1]
      _ = (-(⟪(u : E), ν⟫ / ρ)) • g := by rw [smul_smul]; congr 1; ring
  have hpyth : ‖ν‖ ^ 2 = ⟪(u : E), ν⟫ ^ 2 + ‖v‖ ^ 2 := by
    have hν_split : ν = ⟪(u : E), ν⟫ • (u : E) + v := by simp [v]
    conv_lhs => rw [hν_split]
    rw [@norm_add_sq_real, inner_smul_left, hvu, mul_zero, mul_zero, add_zero, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs]
  have hv_norm : ‖v‖ ^ 2 = (⟪(u : E), ν⟫ / ρ) ^ 2 * ‖g‖ ^ 2 := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hsq : ⟪(u : E), ν⟫ ^ 2 * (ρ ^ 2 + ‖g‖ ^ 2) = ρ ^ 2 := by
    rw [hν, one_pow, hv_norm] at hpyth
    have hmul := congrArg (· * ρ ^ 2) hpyth
    field_simp [hρ_pos.ne'] at hmul
    linarith
  have hden_pos : 0 < Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [radialCosAngle_eq_of_toDual hd]
  change ρ / Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) = ⟪(u : E), ν⟫
  rw [div_eq_iff hden_pos.ne']
  have hsq_eq : ρ ^ 2 = (⟪(u : E), ν⟫ * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + ‖g‖ ^ 2)]
    exact hsq.symm
  exact (sq_eq_sq₀ hρ_pos.le (mul_nonneg huν_pos.le hden_pos.le)).mp hsq_eq

end RadialInnerProduct

/-! ### Section 3: Almost-everywhere differentiability and radial area formula -/

section RadialAreaFormula

/-- On any annulus `{x | δ ≤ ‖x‖}`, the radial projection `x ↦ ‖x‖⁻¹ • x` is
`(2 / δ)`-Lipschitz. -/
private lemma lipschitzOnWith_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith ⟨2 / δ, by positivity⟩
      (fun x : E ↦ ‖x‖⁻¹ • x) {x : E | δ ≤ ‖x‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hδ hy
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ δ⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hx_pos hδ).mpr hx) (norm_nonneg _)
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ δ⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hx_pos hy_pos), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hy_pos.ne']
    calc |‖y‖ - ‖x‖| / ‖x‖
        ≤ ‖y - x‖ / ‖x‖ := div_le_div_of_nonneg_right (abs_norm_sub_norm_le y x) hx_pos.le
      _ = ‖x - y‖ / ‖x‖ := by rw [norm_sub_rev]
      _ ≤ ‖x - y‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ hx
      _ = δ⁻¹ * ‖x - y‖ := by rw [div_eq_inv_mul]
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ :=
        norm_add_le _ _
    _ ≤ δ⁻¹ * ‖x - y‖ + δ⁻¹ * ‖x - y‖ := add_le_add h1 h2
    _ = (2 / δ) * ‖x - y‖ := by ring

/-- `radialExt K` is Lipschitz on `{x | 1 / 2 ≤ ‖x‖}` for any compact convex body $K$ with
$0 \in \mathrm{int}(K)$. -/
private lemma lipschitzOnWith_radialExt_annulus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) :
    ∃ C : ℝ≥0, LipschitzOnWith C (radialExt K) {x : E | (1 / 2 : ℝ) ≤ ‖x‖} := by
  obtain ⟨C₀, hC₀⟩ := lipschitzWith_radialFun_on_sphere hK hconv h0
  have hnorm := lipschitzOnWith_normalize (E := E) (δ := 1 / 2) (by norm_num)
  let Knorm : ℝ≥0 := ⟨2 / (1 / 2 : ℝ), by norm_num⟩
  refine ⟨C₀ * Knorm, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx0 : x ≠ 0 := by
    intro h
    have hx' : (1 / 2 : ℝ) ≤ ‖x‖ := hx
    rw [h, norm_zero] at hx'
    norm_num at hx'
  have hy0 : y ≠ 0 := by
    intro h
    have hy' : (1 / 2 : ℝ) ≤ ‖y‖ := hy
    rw [h, norm_zero] at hy'
    norm_num at hy'
  let ux : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
  let uy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
  calc dist (radialExt K x) (radialExt K y)
      = dist (radialFun K (ux : E)) (radialFun K (uy : E)) := rfl
    _ ≤ (C₀ : ℝ) * dist ux uy := hC₀.dist_le_mul ux uy
    _ = (C₀ : ℝ) * dist (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by rw [Subtype.dist_eq]
    _ ≤ (C₀ : ℝ) * ((Knorm : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hnorm.dist_le_mul x hx y hy) C₀.coe_nonneg
    _ = ((C₀ * Knorm : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_mul]; ring

/-- Differentiability of `radialExt K` at `t • u` ($t > 0$) is equivalent to differentiability at
`u`. -/
private lemma differentiableAt_radialExt_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {t : ℝ} (ht : 0 < t) {x : E} :
    DifferentiableAt ℝ (radialExt K) (t • x) ↔ DifferentiableAt ℝ (radialExt K) x := by
  have h1 : ∀ {s : ℝ} (hs : 0 < s) {y : E},
      DifferentiableAt ℝ (radialExt K) (s • y) → DifferentiableAt ℝ (radialExt K) y := by
    intro s hs y hd
    have hcomp := hd.comp y ((differentiableAt_id).const_smul s)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    exact (radialExt_smul_pos K hs z).symm
  refine ⟨h1 ht, fun hd ↦ h1 (inv_pos.mpr ht) ?_⟩
  rwa [inv_smul_smul₀ ht.ne']

/-- **Almost-everywhere differentiability of the radial extension on the unit sphere**: for any
compact convex body $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, `radialExt K` is
differentiable at $\sigma$-almost every $u \in S^{n-1}$. -/
theorem ae_differentiableAt_radialExt {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      DifferentiableAt ℝ (radialExt K) (u : EuclideanSpace ℝ (Fin n)) := by
  cases n with
  | zero =>
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun u ↦ by
      have h1 := norm_eq_of_mem_sphere u
      rw [Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) 0] at h1
      simp at h1⟩
    exact ae_of_all _ fun u ↦ isEmptyElim u
  | succ m =>
    let E := EuclideanSpace ℝ (Fin (m + 1))
    obtain ⟨C, hC⟩ := lipschitzOnWith_radialExt_annulus hK hconv h0
    set A : Set E := {x : E | (1 / 2 : ℝ) < ‖x‖}
    have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
    have hA_sub : A ⊆ {x : E | (1 / 2 : ℝ) ≤ ‖x‖} :=
      fun _ (hx : (1 / 2 : ℝ) < ‖_‖) ↦ hx.le
    have hae_A :
        ∀ᵐ x ∂(volume : Measure E), x ∈ A → DifferentiableAt ℝ (radialExt K) x := by
      filter_upwards [(hC.mono hA_sub).ae_differentiableWithinAt_of_mem (μ := volume)]
        with x hx hxA
      exact (hx hxA).differentiableAt (hA_open.mem_nhds hxA)
    set N : Set (sphere (0 : E) 1) := {u | ¬ DifferentiableAt ℝ (radialExt K) (u : E)}
    have hN_meas : MeasurableSet N :=
      ((measurableSet_of_differentiableAt ℝ (radialExt K)).preimage measurable_subtypeVal).compl
    rw [ae_iff]
    change (volume : Measure E).toSphere N = 0
    have hcone_null :
        (volume : Measure E)
          (Ioo (1 / 2 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' N)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_A)
      rcases hx with ⟨t, ht, y, ⟨u, huN, rfl⟩, rfl⟩
      have hnorm_tu : ‖t • (u : E)‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), norm_eq_of_mem_sphere u, mul_one]
      have hmemA : t • (u : E) ∈ A := by
        change (1 / 2 : ℝ) < ‖t • (u : E)‖
        rw [hnorm_tu]
        exact ht.1
      refine fun hdiff ↦ huN ?_
      exact (differentiableAt_radialExt_smul_iff (by linarith [ht.1])).mp (hdiff hmemA)
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure E))
    set I_half : Set (Ioi (0 : ℝ)) := {r : Ioi (0 : ℝ) | (1 / 2 : ℝ) < r.val ∧ r.val < 1}
    have hI_meas : MeasurableSet I_half :=
      (measurableSet_lt measurable_const measurable_subtypeVal).inter
        (measurableSet_lt measurable_subtypeVal measurable_const)
    have hpre_eq :
        ((↑) : ({0}ᶜ : Set E) → E) '' ((homeomorphUnitSphereProd E) ⁻¹' (N ×ˢ I_half)) =
          Ioo (1 / 2 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' N) := by
      ext x
      constructor
      · rintro ⟨⟨x', hx'⟩, hmem, rfl⟩
        rcases hmem with ⟨huN, hI⟩
        have hI' : ‖x'‖ ∈ Ioo (1 / 2 : ℝ) 1 := by simpa [I_half] using hI
        refine ⟨‖x'‖, hI', ‖x'‖⁻¹ • x',
          ⟨((homeomorphUnitSphereProd E) ⟨x', hx'⟩).1, huN, ?_⟩, ?_⟩
        · simp [homeomorphUnitSphereProd]
        · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx') x'
      · rintro ⟨t, ht, y, ⟨u, huN, rfl⟩, rfl⟩
        have ht_pos : 0 < t := by linarith [ht.1]
        have htu_ne : t • (u : E) ≠ 0 := smul_ne_zero ht_pos.ne' (ne_zero_of_mem_unit_sphere u)
        refine ⟨⟨t • (u : E), htu_ne⟩, ⟨?_, ?_⟩, rfl⟩
        · have heq : ((homeomorphUnitSphereProd E) ⟨t • (u : E), htu_ne⟩).1 = u := by
            apply Subtype.ext
            simp only [homeomorphUnitSphereProd_apply_fst_coe, norm_smul,
              Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one,
              inv_smul_smul₀ ht_pos.ne']
          rwa [heq]
        · simp only [mem_ofPred_eq, homeomorphUnitSphereProd_apply_snd_coe, norm_smul,
            Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one, I_half]
          exact ht
    have hprod_zero :
        ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1)))
          (N ×ˢ I_half) = 0 := by
      rw [← hmp.measure_preimage (hN_meas.prod hI_meas).nullMeasurableSet,
        (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).comap_apply,
        hpre_eq, hcone_null]
    rw [Measure.prod_prod] at hprod_zero
    have hI_pos : Measure.volumeIoiPow (finrank ℝ E - 1) I_half ≠ 0 := by
      rw [Measure.volumeIoiPow, withDensity_apply _ hI_meas]
      intro h0_int
      have hset : ((↑) : Ioi (0 : ℝ) → ℝ) '' I_half = Ioo (1 / 2 : ℝ) 1 := by
        ext r
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Ioi, I_half]
        exact ⟨fun ⟨a, _, ha, h⟩ ↦ h ▸ ha,
          fun hr ↦ ⟨r, by linarith [hr.1], hr, rfl⟩⟩
      rw [setLIntegral_subtype measurableSet_Ioi _
            (fun r : ℝ ↦ ENNReal.ofReal (r ^ (finrank ℝ E - 1))), hset] at h0_int
      have hpos_int :
          0 < ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) := by
        have hlow :
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (finrank ℝ E - 1)) * volume (Ioo (1 / 2 : ℝ) 1) ≤
            ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono_ae (by fun_prop) ?_
          exact ae_of_all _ fun r hr ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le _)
        refine lt_of_lt_of_le ?_ hlow
        refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      exact hpos_int.ne' h0_int
    exact (mul_eq_zero.mp hprod_zero).resolve_right hI_pos

/-- Linear algebra core for the radial Jacobian: if `T : W →ₗ[ℝ] E` has range orthogonal to
the unit vector `u`, `1 ≤ finrank ℝ W`, `finrank ℝ W + 1 = finrank ℝ E`, `g ⊥ u`, and
`ρ > 0`, then `w ↦ ⟪g, T w⟫ • u + ρ • T w` has `normDet` equal to
`ρ ^ (finrank ℝ W - 1) * √(ρ^2 + ‖g‖^2) * T.normDet`. -/
private lemma normDet_radial_tangent {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u g : E} (hu : ‖u‖ = 1) (hgu : ⟪g, u⟫ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (T : W →ₗ[ℝ] E) (hT_orth : ∀ w, ⟪u, T w⟫ = 0)
    (hW1 : 1 ≤ finrank ℝ W) (hdim : finrank ℝ W + 1 = finrank ℝ E) :
    (LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T).normDet =
      ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) * T.normDet := by
  let U : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hT_mem : ∀ w, T w ∈ U := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hT_orth w)
  let T₀ : W →ₗ[ℝ] U := T.codRestrict U hT_mem
  have hU_dim : finrank ℝ U = finrank ℝ W := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hu), ← hdim] at h
    exact Nat.add_right_cancel (by rw [add_comm] at h; exact h)
  let S : U →ₗ[ℝ] E :=
    LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp U.subtype) u + ρ • U.subtype
  have hcomp :
      LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T = S ∘ₗ T₀ := by
    ext w
    simp [S, T₀]
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq T₀ S hU_dim.symm, LinearMap.normDet_codRestrict]
  congr 1
  let A : U →L[ℝ] ℝ := (ρ⁻¹ • innerSL ℝ g).comp U.subtypeL
  have hS_eq : S = ρ • ((LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
      (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap) := by
    ext v
    have h1 : S v = ⟪g, (v : E)⟫ • u + ρ • (v : E) := rfl
    have h2 : (ρ • ((LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap)) v =
        ρ • (A v • u + (v : E)) := by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        A.coe_normalGraphL, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
        Submodule.coe_subtype]
      have hfst : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).1 = A v :=
        TauCeti.normalGraphEmbedding_fst A v
      have hsnd : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).2 = v :=
        TauCeti.normalGraphEmbedding_snd A v
      rw [hfst, hsnd]
    rw [h1, h2, smul_add, smul_smul]
    congr 1
    have hAv : A v = ρ⁻¹ * ⟪g, (v : E)⟫ := rfl
    rw [hAv, mul_inv_cancel_left₀ hρ.ne']
  let P : WithLp 2 (ℝ × U) →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
      norm_map' := fun p ↦ by
        rcases p with ⟨⟨t, v⟩⟩
        have hvu : ⟪u, (v : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖t • u + (v : E)‖ ^ 2 = ‖WithLp.toLp 2 (t, v)‖ ^ 2
        rw [@norm_add_sq_real, inner_smul_left, hvu, mul_zero, mul_zero, add_zero, norm_smul, hu,
          mul_one, WithLp.prod_norm_sq_eq_of_L2]
        rfl }
  have hS_normDet : S.normDet = ρ ^ finrank ℝ U * Real.sqrt (1 + ‖A‖ ^ 2) := by
    have hP : (P : WithLp 2 (ℝ × U) →ₗ[ℝ] E) ∘ₗ A.normalGraphL.toLinearMap =
        (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
          (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap ∘ₗ A.normalGraphL.toLinearMap := rfl
    have hP_dom : (P.toLinearMap.domRestrict A.normalGraphL.toLinearMap.range).normDet = 1 :=
      (P.comp A.normalGraphL.toLinearMap.range.subtypeₗᵢ).normDet_eq_one
    rw [hS_eq, LinearMap.normDet_smul, Real.norm_of_nonneg hρ.le, ← hP, LinearMap.normDet_comp,
      show ((↑P : WithLp 2 (ℝ × U) →ₗ[ℝ] E).domRestrict
        A.normalGraphL.toLinearMap.range).normDet = 1 from hP_dom,
      one_mul, ContinuousLinearMap.normDet_normalGraphL]
  have hgU : g ∈ U := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hgu
  have hA_norm : ‖A‖ = ρ⁻¹ * ‖g‖ := by
    let gU : U := ⟨g, hgU⟩
    have hA_eq : A = innerSL ℝ (ρ⁻¹ • gU) := by
      ext v
      change ρ⁻¹ * ⟪g, (v : E)⟫ = ⟪ρ⁻¹ • gU, v⟫
      rw [inner_smul_left]
      rfl
    rw [hA_eq, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    rfl
  rw [hS_normDet, hU_dim, hA_norm]
  have hpow : ρ ^ finrank ℝ W = ρ ^ (finrank ℝ W - 1) * ρ := by
    conv_lhs => rw [← Nat.sub_add_cancel hW1, pow_succ]
  rw [hpow, mul_assoc]
  congr 1
  rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg ρ)]
  congr 1
  field_simp [hρ.ne']
  rw [Real.sq_sqrt (sq_nonneg ρ)]

/-- The inverse stereographic parametrization `stereoInvFunAux v` is globally `1`-Lipschitz on
`(ℝ ∙ v)ᗮ`. -/
private lemma lipschitzWith_stereoInvFunAux_comp_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    LipschitzWith 1 (stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ : E := stereoInvFunAux v (w₁ : E)
  set p₂ : E := stereoInvFunAux v (w₂ : E)
  have hnorm₁ : ‖p₁‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₁.property)
  have hnorm₂ : ‖p₂‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₂.property)
  have hw₁v : ⟪(w₁ : E), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₁.property
  have hw₂v : ⟪(w₂ : E), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₂.property
  have hvw₁ : ⟪v, (w₁ : E)⟫ = 0 := by rw [real_inner_comm]; exact hw₁v
  have hvw₂ : ⟪v, (w₂ : E)⟫ = 0 := by rw [real_inner_comm]; exact hw₂v
  set a₁ : ℝ := ‖(w₁ : E)‖ ^ 2 + 4
  set a₂ : ℝ := ‖(w₂ : E)‖ ^ 2 + 4
  have ha₁_pos : 0 < a₁ := by positivity
  have ha₂_pos : 0 < a₂ := by positivity
  have hinner : ⟪p₁, p₂⟫ =
      (a₁ * a₂)⁻¹ * (16 * ⟪(w₁ : E), (w₂ : E)⟫ +
        (‖(w₁ : E)‖ ^ 2 - 4) * (‖(w₂ : E)‖ ^ 2 - 4)) := by
    have hp₁ :
        p₁ = a₁⁻¹ • ((4 : ℝ) • (w₁ : E) + (‖(w₁ : E)‖ ^ 2 - 4) • v) :=
      stereoInvFunAux_apply (v := v) (w₁ : E)
    have hp₂ :
        p₂ = a₂⁻¹ • ((4 : ℝ) • (w₂ : E) + (‖(w₂ : E)‖ ^ 2 - 4) • v) :=
      stereoInvFunAux_apply (v := v) (w₂ : E)
    rw [hp₁, hp₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hw₁v, hvw₂,
      real_inner_self_eq_norm_sq, hv]
    simp only [RCLike.conj_to_real]
    field_simp [ha₁_pos.ne', ha₂_pos.ne']
    ring
  have hdist_sq :
      ‖p₁ - p₂‖ ^ 2 = (16 / (a₁ * a₂)) * ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, hnorm₁, hnorm₂, hinner]
    dsimp only [a₁, a₂]
    field_simp [ha₁_pos.ne', ha₂_pos.ne']
    ring
  have hle_sq : ‖p₁ - p₂‖ ^ 2 ≤ ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [hdist_sq]
    have h16 : 16 / (a₁ * a₂) ≤ 1 := by
      rw [div_le_one (mul_pos ha₁_pos ha₂_pos)]
      have h1 : 4 ≤ a₁ := by dsimp only [a₁]; linarith [sq_nonneg ‖(w₁ : E)‖]
      have h2 : 4 ≤ a₂ := by dsimp only [a₂]; linarith [sq_nonneg ‖(w₂ : E)‖]
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) h16
  exact le_of_sq_le_sq hle_sq (norm_nonneg _)

/-- On a stereographic chart `ψ := stereoInvFunAux v ∘ Subtype.val`, the radial boundary map
`φ := radialBoundaryMap K ∘ stereoInvFun hv` satisfies the weighted area integral identity. -/
private lemma lintegral_radial_chart {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hs : MeasurableSet s)
    (hvs : ∀ u ∈ s, (u : EuclideanSpace ℝ (Fin n)) ≠ v) :
    μHE[n - 1] (radialBoundaryMap K '' s) =
      ∫⁻ u in s, ENNReal.ofReal ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) /
        radialCosAngle K u) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let W := (ℝ ∙ v)ᗮ
  set ψ : W → E := stereoInvFunAux v ∘ ((↑) : W → E)
  set ψS : W → sphere (0 : E) 1 := fun w ↦ ⟨ψ w, stereoInvFunAux_mem hv w.property⟩
  set φ : W → E := fun w ↦ radialBoundaryMap K (ψS w)
  have hW_dim : finrank ℝ W = n - 1 := by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hv), finrank_euclideanSpace_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  have hW_pos : 1 ≤ finrank ℝ W := by omega
  have hdim_sum : finrank ℝ W + 1 = finrank ℝ E := by
    rw [hW_dim, finrank_euclideanSpace_fin]; omega
  have hψ_diff : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hψ_inj : Injective ψ := Function.LeftInverse.injective (stereo_right_inv hv)
  have hψS_inj : Injective ψS := fun w₁ w₂ h ↦ hψ_inj (congrArg Subtype.val h)
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_stereoInvFunAux_comp_coe hv
  obtain ⟨C, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
  have hφ_lip : LipschitzWith (C * 1) φ := by
    refine hC.comp ?_
    exact LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Subtype.dist_eq]
      exact hψ_lip.dist_le_mul w₁ w₂
  have hψ_norm : ∀ w : W, ‖ψ w‖ = 1 := fun w ↦
    mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.property)
  have hψ_orth : ∀ w : W, ∀ ξ : W, ⟪ψ w, fderiv ℝ ψ w ξ⟫ = 0 := fun w ξ ↦
    IsLocalExtr.inner_fderiv_eq_zero
      (Or.inl (Eventually.of_forall fun y ↦ by dsimp only; rw [hψ_norm y, hψ_norm w])) ξ
  set t : Set W := ψS ⁻¹' s
  have hψS_cont : Continuous ψS := hψ_diff.continuous.subtype_mk _
  have ht_meas : MeasurableSet t := hs.preimage hψS_cont.measurable
  have hψS_img : ψS '' t = s := by
    refine image_preimage_eq_of_subset fun u hu ↦ ?_
    refine ⟨stereoToFun v (u : E), Subtype.ext ?_⟩
    exact congrArg Subtype.val (stereo_left_inv hv (hvs u hu))
  have hφ_img : φ '' t = radialBoundaryMap K '' s := by
    rw [show φ = radialBoundaryMap K ∘ ψS from rfl, image_comp, hψS_img]
  have hφ_injOn : InjOn φ t :=
    ((injective_radialBoundaryMap hK h0).comp hψS_inj).injOn
  have harea_φ :=
    hφ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image ht_meas hφ_injOn
  rw [hW_dim, hφ_img] at harea_φ
  let G : E → ℝ≥0∞ := fun x ↦
    if hx : x ∈ sphere (0 : E) 1 then
      ENNReal.ofReal ((radialFun K x) ^ (n - 1) / radialCosAngle K ⟨x, hx⟩)
    else 0
  have hψ_img_coe : ψ '' t = ((↑) : sphere (0 : E) 1 → E) '' s := by
    rw [show ψ = ((↑) : sphere (0 : E) 1 → E) ∘ ψS from rfl, image_comp, hψS_img]
  have harea_ψ := hψ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul ht_meas hψ_inj.injOn G
  rw [hW_dim, hψ_img_coe] at harea_ψ
  have hRHS_eq :
      ∫⁻ y in ((↑) : sphere (0 : E) 1 → E) '' s, G y ∂μHE[n - 1] =
        ∫⁻ u in s, ENNReal.ofReal ((radialFun K (u : E)) ^ (n - 1) / radialCosAngle K u)
          ∂(volume : Measure E).toSphere := by
    have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
    rw [finrank_euclideanSpace_fin] at hrest
    have hs_sub : ((↑) : sphere (0 : E) 1 → E) '' s ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨u, _, rfl⟩; exact u.property
    have hemb : MeasurableEmbedding ((↑) : sphere (0 : E) 1 → E) :=
      MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
    have h1 : (μHE[n - 1] : Measure E).restrict (((↑) : sphere (0 : E) 1 → E) '' s) =
        ((volume : Measure E).toSphere.restrict s).map ((↑) : sphere (0 : E) 1 → E) := by
      rw [← Measure.restrict_restrict_of_subset hs_sub, hrest]
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply hemb.measurable hA,
        Measure.map_apply hemb.measurable (hA.inter (hemb.measurableSet_image.mpr hs)),
        Measure.restrict_apply (hA.preimage hemb.measurable)]
      congr 1
      ext u
      simp
    rw [h1, hemb.lintegral_map]
    refine setLIntegral_congr_fun hs fun u _ ↦ ?_
    simp only [G, u.property, ↓reduceDIte]
    rfl
  rw [← hRHS_eq, harea_ψ, ← harea_φ]
  have hae_diff : ∀ᵐ w ∂(volume.restrict t), DifferentiableAt ℝ (radialExt K) (ψ w) := by
    set N : Set (sphere (0 : E) 1) := {u | ¬ DifferentiableAt ℝ (radialExt K) (u : E)}
    have hN_meas : MeasurableSet N :=
      ((measurableSet_of_differentiableAt ℝ (radialExt K)).preimage measurable_subtypeVal).compl
    have hN_zero : (volume : Measure E).toSphere N = 0 :=
      ae_iff.mp (ae_differentiableAt_radialExt hK hconv h0)
    have hN_haus : μHE[n - 1] (((↑) : sphere (0 : E) 1 → E) '' N) = 0 := by
      have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
      rw [finrank_euclideanSpace_fin] at hrest
      have hsub : ((↑) : sphere (0 : E) 1 → E) '' N ⊆ sphere (0 : E) 1 := by
        rintro _ ⟨u, _, rfl⟩; exact u.property
      have hmeas_img : MeasurableSet (((↑) : sphere (0 : E) 1 → E) '' N) :=
        (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurableSet_image.mpr
          hN_meas
      calc μHE[n - 1] (((↑) : sphere (0 : E) 1 → E) '' N)
          = (μHE[n - 1] : Measure E).restrict (sphere (0 : E) 1)
              (((↑) : sphere (0 : E) 1 → E) '' N) := by
            rw [Measure.restrict_apply hmeas_img, inter_eq_left.mpr hsub]
        _ = (volume : Measure E).toSphere.map ((↑) : sphere (0 : E) 1 → E)
              (((↑) : sphere (0 : E) 1 → E) '' N) := by rw [hrest]
        _ = (volume : Measure E).toSphere N := by
            rw [Measure.map_apply measurable_subtypeVal hmeas_img,
              preimage_image_eq _ Subtype.val_injective]
        _ = 0 := hN_zero
    set B : Set W := ψS ⁻¹' N
    have hB_meas : MeasurableSet B := hN_meas.preimage hψS_cont.measurable
    have hB_area := hψ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hB_meas
      hψ_inj.injOn
    rw [hW_dim] at hB_area
    have hψB_sub : ψ '' B ⊆ ((↑) : sphere (0 : E) 1 → E) '' N := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨ψS w, hw, rfl⟩
    have hB_int_zero : ∫⁻ w in B, ENNReal.ofReal (fderiv ℝ ψ w).normDet = 0 := by
      rw [hB_area]
      exact measure_mono_null hψB_sub hN_haus
    have hB_ae_zero := (setLIntegral_eq_zero_iff' hB_meas
      ((ContinuousLinearMap.continuous_normDet.measurable.comp
        (measurable_fderiv ℝ ψ)).ennreal_ofReal.aemeasurable)).mp hB_int_zero
    have hB_ae : ∀ᵐ w ∂(volume : Measure W), w ∉ B := by
      filter_upwards [hB_ae_zero] with w hw hwB
      have hinj_w : Injective (fderiv ℝ ψ w) := injective_fderiv_stereoInvFunAux_comp_coe hv w
      have hpos_w : 0 < (fderiv ℝ ψ w).normDet := lt_of_le_of_ne
        (fderiv ℝ ψ w).normDet_nonneg (Ne.symm fun h0' ↦
          (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0') (LinearMap.ker_eq_bot.mpr hinj_w))
      exact (ENNReal.ofReal_pos.mpr hpos_w).ne' (hw hwB)
    exact ae_restrict_of_ae (hB_ae.mono fun w hw ↦ not_not.mp hw)
  refine setLIntegral_congr_fun_ae ht_meas ?_
  filter_upwards [(ae_restrict_iff' ht_meas).mp hae_diff] with w hdw hw_mem
  have hd : DifferentiableAt ℝ (radialExt K) (ψ w) := hdw hw_mem
  set u : sphere (0 : E) 1 := ψS w
  set ρ : ℝ := radialFun K (u : E)
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
  set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (radialExt K) (u : E))
  have hgu : ⟪g, (u : E)⟫ = 0 := inner_fderiv_radialExt_self K u
  have hφ_eq_ext : φ = fun y ↦ radialExt K (ψ y) • ψ y := funext fun y ↦ by
    simp only [φ, radialBoundaryMap_def, ψS, radialExt_of_mem_sphere K (hψ_norm y)]
  have hφ_fderiv : fderiv ℝ φ w =
      ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)).smulRight (ψ w) +
        ρ • fderiv ℝ ψ w := by
    have hcomp : HasFDerivAt (fun y ↦ radialExt K (ψ y))
        ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)) w :=
      hd.hasFDerivAt.comp w (hψ_diff w).hasFDerivAt
    have hsmul := hcomp.smul (hψ_diff w).hasFDerivAt
    change HasFDerivAt (fun y ↦ radialExt K (ψ y) • ψ y)
      (radialExt K (ψ w) • fderiv ℝ ψ w +
        ((fderiv ℝ (radialExt K) (ψ w)).comp (fderiv ℝ ψ w)).smulRight (ψ w)) w at hsmul
    rw [hφ_eq_ext, hsmul.fderiv, radialExt_of_mem_sphere K (hψ_norm w), add_comm]
  have hφ_lin : (fderiv ℝ φ w : W →ₗ[ℝ] E) =
      LinearMap.smulRight
          ((innerSL ℝ g).toLinearMap.comp (fderiv ℝ ψ w : W →ₗ[ℝ] E)) (u : E) +
        ρ • (fderiv ℝ ψ w : W →ₗ[ℝ] E) := by
    rw [hφ_fderiv]
    apply LinearMap.ext
    intro ξ
    change
      fderiv ℝ (radialExt K) (ψ w) (fderiv ℝ ψ w ξ) • ψ w + ρ • fderiv ℝ ψ w ξ =
        ⟪g, fderiv ℝ ψ w ξ⟫ • (u : E) + ρ • fderiv ℝ ψ w ξ
    rw [← InnerProductSpace.toDual_symm_apply]
  have hnormDet_φ : (fderiv ℝ φ w).normDet =
      ρ ^ (n - 1) / radialCosAngle K u * (fderiv ℝ ψ w).normDet := by
    have h1 := normDet_radial_tangent (u := (u : E)) (g := g) (hψ_norm w) hgu hρ_pos
      (fderiv ℝ ψ w : W →ₗ[ℝ] E) (hψ_orth w) hW_pos hdim_sum
    have h1' : (fderiv ℝ φ w).normDet =
        ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) *
          (fderiv ℝ ψ w).normDet := by
      simpa only [← hφ_lin] using h1
    rw [h1', radialCosAngle_eq_of_toDual hd, hW_dim]
    have hpow : ρ ^ (n - 1) = ρ ^ (n - 1 - 1) * ρ := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ]
    congr 1
    change ρ ^ (n - 1 - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) =
      ρ ^ (n - 1) / (ρ / Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2))
    rw [hpow]
    have hsq_pos : 0 < Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hρ_pos.ne', hsq_pos.ne']
  have hG_val : G (ψ w) = ENNReal.ofReal (ρ ^ (n - 1) / radialCosAngle K u) := by
    have hmem : ψ w ∈ sphere (0 : E) 1 := stereoInvFunAux_mem hv w.property
    simp only [G, hmem, ↓reduceDIte]
    rfl
  rw [hnormDet_φ, hG_val, mul_comm (ρ ^ (n - 1) / radialCosAngle K u),
    ENNReal.ofReal_mul (fderiv ℝ ψ w).normDet_nonneg]

/-- Measurability of the radial cosine angle $u \mapsto \cos\phi_K(u)$ on the unit sphere of
$\mathbb{R}^n$. -/
theorem measurable_radialCosAngle {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    Measurable (radialCosAngle K) := by
  have hrad_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      radialFun K (u : EuclideanSpace ℝ (Fin n))) :=
    (isStarBody_of_isCompact_convex hK hconv h0).continuous_radialFun
  have hdiff_meas : MeasurableSet
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        DifferentiableAt ℝ (radialExt K) (u : EuclideanSpace ℝ (Fin n))} :=
    (measurableSet_of_differentiableAt ℝ (radialExt K)).preimage measurable_subtypeVal
  have hfderiv_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖fderiv ℝ (radialExt K) (u : EuclideanSpace ℝ (Fin n))‖) :=
    ((measurable_fderiv ℝ (radialExt K)).comp measurable_subtypeVal).norm
  have hfun : radialCosAngle K = fun u ↦
      @ite _ (u ∈ {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        DifferentiableAt ℝ (radialExt K) (v : EuclideanSpace ℝ (Fin n))})
        (Classical.propDecidable _)
        (radialFun K (u : EuclideanSpace ℝ (Fin n)) /
          Real.sqrt (radialFun K (u : EuclideanSpace ℝ (Fin n)) ^ 2 +
            ‖fderiv ℝ (radialExt K) (u : EuclideanSpace ℝ (Fin n))‖ ^ 2))
        1 := funext fun u ↦ radialCosAngle_def K u
  rw [hfun]
  refine Measurable.ite hdiff_meas ?_ measurable_const
  exact hrad_cont.measurable.div
    (((hrad_cont.measurable.pow_const 2).add (hfderiv_meas.pow_const 2)).sqrt)

/-- **Exact Euclidean radial surface area formula (`ENNReal` `lintegral` form)**: for $n \ge 2$ and
any compact convex body $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$,
$$\mu_{\mathrm{HE}}^{n-1}(\partial K) = \int_{S^{n-1}}
  \mathrm{ofReal}\!\left(\frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)}\right) d\sigma(u).$$ -/
theorem euclideanHausdorffMeasure_frontier_eq_lintegral_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    μHE[n - 1] (frontier K) =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal ((radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) /
          radialCosAngle K u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let v : E := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖v‖ = 1 := by
    rw [PiLp.norm_single]
    simp
  have hvneg : v ≠ -v := fun h ↦ by
    have h2 := congrArg (‖· + v‖) h
    simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v, norm_smul, hv] at h2
    norm_num at h2
  let t : Set (sphere (0 : E) 1) := {u | (u : E) = v}
  have ht : MeasurableSet t := measurableSet_eq_fun measurable_subtypeVal measurable_const
  have hinj : Injective (radialBoundaryMap K) := injective_radialBoundaryMap hK h0
  have hrange : range (radialBoundaryMap K) = frontier K := range_radialBoundaryMap hK hconv h0
  have hunion : frontier K = radialBoundaryMap K '' t ∪ radialBoundaryMap K '' tᶜ := by
    rw [← image_union, union_compl_self, image_univ, hrange]
  have hdisj : Disjoint (radialBoundaryMap K '' t) (radialBoundaryMap K '' tᶜ) :=
    disjoint_image_of_injective hinj disjoint_compl_right
  have hchart_t := lintegral_radial_chart hn hK hconv h0 (v := -v) (by simpa using hv) ht
    (fun u hu ↦ hu.symm ▸ hvneg)
  have hchart_tc := lintegral_radial_chart hn hK hconv h0 hv ht.compl (fun u hu ↦ hu)
  have hmeas_tc : MeasurableSet (radialBoundaryMap K '' tᶜ) := by
    have hcont : Continuous (radialBoundaryMap K) := by
      obtain ⟨C, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
      exact hC.continuous
    have hclosed : IsClosed (radialBoundaryMap K '' t) := by
      have ht_cpt : IsCompact t :=
        (isClosed_eq continuous_subtypeVal continuous_const).isCompact
      exact (ht_cpt.image hcont).isClosed
    have hfr_closed : IsClosed (frontier K) := isClosed_frontier
    have hdiff : radialBoundaryMap K '' tᶜ = frontier K \ radialBoundaryMap K '' t := by
      rw [hunion, union_sdiff_left, sdiff_eq_left.mpr hdisj.symm]
    rw [hdiff]
    exact hfr_closed.measurableSet.diff hclosed.measurableSet
  rw [hunion, measure_union hdisj hmeas_tc, hchart_t, hchart_tc]
  exact lintegral_add_compl _ ht

/-- **Integrability of the radial surface area density**: for $n \ge 2$ and any compact convex body
$K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, the function
$u \mapsto \rho_K(u)^{n-1} / \cos\phi_K(u)$ is integrable on $S^{n-1}$ with respect to
`(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere`. -/
theorem integrable_radial_surface_density {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let f : sphere (0 : E) 1 → ℝ := fun u ↦ (radialFun K (u : E)) ^ (n - 1) / radialCosAngle K u
  have hf_meas : Measurable f :=
    ((isStarBody_of_isCompact_convex hK hconv h0).continuous_radialFun.measurable.pow_const
      (n - 1)).div (measurable_radialCosAngle hK hconv h0)
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦
    div_nonneg (pow_nonneg (radialFun_nonneg K _) _) (radialCosAngle_pos hK h0 u).le
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)]
  rw [← euclideanHausdorffMeasure_frontier_eq_lintegral_radial hn hK hconv h0]
  obtain ⟨C, hC⟩ := lipschitzWith_radialBoundaryMap hK hconv h0
  let S : Set E := sphere (0 : E) 1
  have hS_fin : μHE[n - 1] S < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := E)
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    exact ENNReal.ofReal_lt_top
  let F : E → E := fun x ↦ if hx : x ∈ S then radialBoundaryMap K ⟨x, hx⟩ else 0
  have hF_lip : LipschitzOnWith C F S := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simp only [F, hx, hy, ↓reduceDIte]
    exact hC.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hF_img : F '' S = frontier K := by
    rw [← range_radialBoundaryMap hK hconv h0]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp only [F, hx, ↓reduceDIte]⟩
    · rintro ⟨u, rfl⟩
      have hu : (u : E) ∈ S := u.property
      exact ⟨(u : E), hu, by simp only [F, hu, ↓reduceDIte]; rfl⟩
  rw [← hF_img]
  exact lt_of_le_of_lt (hF_lip.euclideanHausdorffMeasure_image_le (n - 1))
    (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hS_fin)

/-- **Exact Euclidean radial surface area formula**: for $n \ge 2$ and any compact convex body
$K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$,
$$(\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal} =
  \int_{S^{n-1}} \frac{\rho_K(u)^{n-1}}{\cos\phi_K(u)} \, d\sigma(u).$$ -/
theorem euclideanHausdorffMeasure_frontier_eq_integral_radial {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) :
    (μHE[n - 1] (frontier K)).toReal =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hint := integrable_radial_surface_density hn hK hconv h0
  have hnonneg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ (radialFun K (u : EuclideanSpace ℝ (Fin n))) ^ (n - 1) / radialCosAngle K u :=
    fun u ↦ div_nonneg (pow_nonneg (radialFun_nonneg K _) _) (radialCosAngle_pos hK h0 u).le
  rw [euclideanHausdorffMeasure_frontier_eq_lintegral_radial hn hK hconv h0,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

end RadialAreaFormula

/-! ### Section 4: Euclidean radial angle comparison -/

section RadialAngleComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Euclidean radial angle comparison**: if $K \subseteq E$ is a compact set containing
$\overline{B}(0, r)$ ($r > 0$) and contained in $\overline{B}(z, 1/\lambda)$ ($\lambda > 0$), and
at a differentiability point $u \in \mathbb{S}_E$ of `radialExt K` the boundary point
$x = \rho_K(u) u$ lies on the bounding sphere $\partial B(z, 1/\lambda)$, then
$\|z\| \le 1/\lambda - r$ and
$$\cos\phi_K(u) \ge \frac{\lambda^2 \rho_K(u)^2 + 1 - (1 - \lambda r)^2}{2 \lambda \rho_K(u)}.$$ -/
theorem radialCosAngle_ge_of_subset_closedBall {K : Set E} (hK : IsCompact K)
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) {z : E}
    (hrK : closedBall (0 : E) r ⊆ K) (hKz : K ⊆ closedBall z (1 / lam))
    {u : sphere (0 : E) 1} (hd : DifferentiableAt ℝ (radialExt K) (u : E))
    (hsph : radialBoundaryMap K u ∈ sphere z (1 / lam)) :
    ‖z‖ ≤ 1 / lam - r ∧
      (lam ^ 2 * radialFun K (u : E) ^ 2 + 1 - (1 - lam * r) ^ 2) /
        (2 * lam * radialFun K (u : E)) ≤ radialCosAngle K u := by
  have h0 : (0 : E) ∈ interior K :=
    interior_mono hrK (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))
  have hz_le : ‖z‖ ≤ 1 / lam - r := by
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]
      have hmem : r • (u : E) ∈ closedBall z (1 / lam) :=
        hKz (hrK (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
            norm_eq_of_mem_sphere u, mul_one]))
      rw [hz0, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere u, mul_one] at hmem
      linarith
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let w : E := (-(r / ‖z‖)) • z
      have hw_mem : w ∈ closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hr hz_pos), div_mul_cancel₀ r hz_pos.ne']
      have hw_dist : ‖w - z‖ ≤ 1 / lam := by
        simpa only [mem_closedBall, dist_eq_norm] using hKz (hrK hw_mem)
      have hw_sub : w - z = (-(r / ‖z‖ + 1)) • z := by
        dsimp only [w]
        module
      rw [hw_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity : 0 < r / ‖z‖ + 1), add_mul, div_mul_cancel₀ r hz_pos.ne',
        one_mul] at hw_dist
      linarith
  set x : E := radialBoundaryMap K u
  set ρ : ℝ := radialFun K (u : E)
  have hρ_pos : 0 < ρ := radialFun_pos_of_zero_mem_interior hK h0 (ne_zero_of_mem_unit_sphere u)
  have hxz_norm : ‖x - z‖ = 1 / lam := by
    simpa only [mem_sphere, dist_eq_norm] using hsph
  set ν : E := lam • (x - z)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le, hxz_norm, mul_one_div_cancel hlam.ne']
  have hsupp : ∀ y ∈ K, ⟪y - x, ν⟫ ≤ 0 := by
    intro y hy
    have hyz : ‖y - z‖ ≤ 1 / lam := by
      simpa only [mem_closedBall, dist_eq_norm] using hKz hy
    have hinner_le : ⟪y - z, x - z⟫ ≤ (1 / lam) ^ 2 := by
      calc ⟪y - z, x - z⟫
          ≤ ‖y - z‖ * ‖x - z‖ := real_inner_le_norm _ _
        _ ≤ (1 / lam) * (1 / lam) := by
            rw [hxz_norm]; exact mul_le_mul_of_nonneg_right hyz (by positivity)
        _ = (1 / lam) ^ 2 := by ring
    have hsplit : y - x = (y - z) - (x - z) := by abel
    rw [hsplit, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hxz_norm]
    exact mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hinner_le)
  have hcos : radialCosAngle K u = ⟪(u : E), ν⟫ :=
    radialCosAngle_eq_inner_of_support hK h0 hd hν_norm hsupp
  have hz_sq : ‖z‖ ^ 2 = ρ ^ 2 - 2 * ρ * (⟪(u : E), ν⟫ / lam) + (1 / lam) ^ 2 := by
    have hz_eq : z = x - (x - z) := by abel
    have hinner_uxz : ⟪x, x - z⟫ = ρ * (⟪(u : E), ν⟫ / lam) := by
      have hν_eq : x - z = lam⁻¹ • ν := by
        dsimp only [ν]
        rw [inv_smul_smul₀ hlam.ne']
      rw [hν_eq]
      change ⟪ρ • (u : E), lam⁻¹ • ν⟫ = ρ * (⟪(u : E), ν⟫ / lam)
      rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have hx_norm : ‖x‖ = ρ := norm_radialBoundaryMap K u
    conv_lhs => rw [hz_eq]
    rw [@norm_sub_sq_real, hx_norm, hxz_norm, hinner_uxz]
    ring
  refine ⟨hz_le, ?_⟩
  rw [hcos]
  have hz_sq_le : ‖z‖ ^ 2 ≤ (1 / lam - r) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz_le 2
  rw [hz_sq] at hz_sq_le
  rw [div_le_iff₀ (by positivity : 0 < 2 * lam * ρ)]
  have hmul := mul_le_mul_of_nonneg_left hz_sq_le (sq_nonneg lam)
  have hleft : lam ^ 2 * (ρ ^ 2 - 2 * ρ * (⟪(u : E), ν⟫ / lam) + (1 / lam) ^ 2) =
      lam ^ 2 * ρ ^ 2 - 2 * lam * ρ * ⟪(u : E), ν⟫ + 1 := by
    field_simp [hlam.ne']
  have hright : lam ^ 2 * (1 / lam - r) ^ 2 = (1 - lam * r) ^ 2 := by
    field_simp [hlam.ne']
  rw [hleft, hright] at hmul
  linarith

end RadialAngleComparison

/-! ### Section 5: Non-vacuity witnesses on $\mathbb{R}^2$ -/

section Witnesses

/-- Non-vacuity witness: for any closed disk $\overline{B}(0, R) \subset \mathbb{R}^2$ ($R > 0$),
the radial cosine angle equals $1$ at every unit direction $u \in S^1$. -/
theorem radialCosAngle_closedBall_fin_two {R : ℝ} (hR : 0 < R)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    radialCosAngle (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) u = 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have heq : radialExt (closedBall (0 : E) R) =ᶠ[𝓝 (u : E)] fun _ ↦ R := by
    filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere u)] with x hx
    rw [radialExt_def, radialFun_closedBall hR.le]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hderiv : HasFDerivAt (radialExt (closedBall (0 : E) R)) (0 : E →L[ℝ] ℝ) (u : E) :=
    (hasFDerivAt_const R (u : E)).congr_of_eventuallyEq heq
  rw [radialCosAngle_of_differentiableAt hderiv.differentiableAt, hderiv.fderiv, norm_zero,
    zero_pow two_ne_zero, add_zero, radialFun_closedBall hR.le (norm_eq_of_mem_sphere u),
    Real.sqrt_sq hR.le, div_self hR.ne']

/-- Non-vacuity witness: for any closed disk $\overline{B}(0, R) \subset \mathbb{R}^2$ ($R > 0$),
the $1$-dimensional Euclidean Hausdorff measure of its boundary equals $2 \pi R$, matching the
radial surface area formula. -/
theorem euclideanHausdorffMeasure_frontier_closedBall_fin_two {R : ℝ} (hR : 0 < R) :
    (μHE[1] (frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R))).toReal =
      2 * Real.pi * R := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hconv : Convex ℝ (closedBall (0 : E) R) := convex_closedBall 0 R
  have h0 : (0 : E) ∈ interior (closedBall (0 : E) R) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hR)
  have harea := euclideanHausdorffMeasure_frontier_eq_integral_radial (n := 2) le_rfl hK hconv h0
  rw [show (2 - 1 : ℕ) = 1 from rfl] at harea
  rw [harea]
  have hfun : (fun u : sphere (0 : E) 1 ↦
      (radialFun (closedBall (0 : E) R) (u : E)) ^ 1 /
        radialCosAngle (closedBall (0 : E) R) u) = fun _ ↦ R := by
    ext u
    rw [pow_one, radialFun_closedBall hR.le (norm_eq_of_mem_sphere u),
      radialCosAngle_closedBall_fin_two hR u, div_one]
  rw [hfun, integral_const, smul_eq_mul]
  have huniv : ((volume : Measure E).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hsimp :
        (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi := by
      norm_num [Real.Gamma_one]
    rw [Nat.cast_ofNat, hsimp, ENNReal.toReal_ofReal (by positivity)]
  change ((volume : Measure E).toSphere univ).toReal * R = 2 * Real.pi * R
  rw [huniv]

end Witnesses

end Convex
