module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import PaperLib.Analysis.Normed.BestApproximation
import TauCeti.Analysis.InnerProductSpace.Contraction.Basic
import TauCeti.Analysis.InnerProductSpace.Contraction.Dilation
import TauCeti.Analysis.InnerProductSpace.Contraction.VonNeumann
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Reich Weak Convergence, Baillon--Bruck--Reich Strong Convergence, and Hilbert Metric Projection

This module develops Hilbert-space fixed-point convergence infrastructure and metric projection
geometry over `Mathlib`, `TauCeti`, `PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`,
`PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive`, and
`PaperLib.Analysis.Normed.BestApproximation`:

- **Reich's weak convergence theorem** (`reich_krasnoselskiiMann_weak`) for nonexpansive
  Krasnosel'skii--Mann iterations under `∀ n, μ n ∈ Set.Icc 0 1` and
  `¬ Summable (fun n ↦ μ n * (1 - μ n))`, combining Fejér monotonicity, Groetsch asymptotic
  regularity, Browder demiclosedness, and Opial's principle.
- **Orthogonal decomposition of linear nonexpansive operators** (`fixedPoints_linearMap_eq_eqLocus`,
  `ContinuousLinearMap.adjoint_apply_eq_self_of_opNorm_le_one`,
  `ContinuousLinearMap.eqLocus_orthogonal_eq_closure_range_one_sub`): in a real Hilbert space,
  every fixed point of a linear contraction `R : E →L[ℝ] E` (`‖R‖ ≤ 1`) is fixed by `R†`, so
  `Fix R` is a closed linear subspace with orthogonal complement `closure (ran (I - R))`.
- **Baillon--Bruck--Reich strong convergence theorem** (`baillon_bruck_reich_tendsto`,
  `baillon_bruck_reich_tendsto_krasnoselskiiAvg`): for any linear contraction `R : E →L[ℝ] E`,
  `λ ∈ (0, 1)`, and `x₀ : E`, the averaged iterates `((1 - λ) • id + λ • R)^[n] x₀` converge
  strongly in `E` to `((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀`.
- **Hilbert metric projection onto closed convex sets** (`convexProjection`, factored onto
  `NormedSpace.chebyshevProj`, with `convexProjection_mem`, `convexProjection_norm_sub_eq_iInf`,
  `convexProjection_inner_le_zero`, `convexProjection_eq_iff_inner_le_zero`,
  `convexProjection_submodule_eq_starProjection`, `convexProjection_vadd`), proving existence,
  uniqueness, variational characterization, agreement with `Submodule.starProjection` on closed
  subspaces, and translation covariance `P_{a + K}(x) = a + P_K(x - a)`.
- **Endpoint sharpness witness** (`not_baillon_bruck_reich_neg_id_one`) demonstrating
  nonconvergence at the endpoint `λ = 1` on any nontrivial real Hilbert space.

## Main declarations

- `krasnoselskiiAvgCLM`, `krasnoselskiiAvgCLM_def`, `krasnoselskiiAvgCLM_apply`,
  `krasnoselskiiAvgCLM_opNorm_le_one`, `krasnoselskiiAvgCLM_eq_krasnoselskiiAvg`
- `reich_krasnoselskiiMann_weak`, `fixedPoints_linearMap_eq_eqLocus`,
  `isClosed_eqLocus_one`, `hasOrthogonalProjection_eqLocus_one`,
  `ContinuousLinearMap.adjoint_apply_eq_self_of_opNorm_le_one`,
  `ContinuousLinearMap.eqLocus_orthogonal_eq_closure_range_one_sub`
- `baillon_bruck_reich_tendsto_zero_of_mem_orthogonal`, `baillon_bruck_reich_tendsto`,
  `baillon_bruck_reich_tendsto_krasnoselskiiAvg`
- `convexProjection`, `convexProjection_def`, `convexProjection_mem`,
  `convexProjection_norm_sub_eq_iInf`, `convexProjection_inner_le_zero`,
  `convexProjection_unique`, `convexProjection_eq_iff_inner_le_zero`,
  `convexProjection_submodule_eq_starProjection`, `convexProjection_vadd`
- `not_baillon_bruck_reich_neg_id_one`

## References

* Heinz H. Bauschke, Yuan Gao, *On a result by Baillon, Bruck, and Reich*, arXiv:2404.04402
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

section ReichAndLinearOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fixed-point set of a continuous linear operator `R : E →L[ℝ] E` coincides as a set with
the submodule `LinearMap.eqLocus (R : E →ₗ[ℝ] E) 1`. -/
theorem fixedPoints_linearMap_eq_eqLocus (R : E →L[ℝ] E) :
    Function.fixedPoints R = ((R : E →ₗ[ℝ] E).eqLocus 1 : Set E) := by
  ext x
  simp [Function.IsFixedPt, LinearMap.mem_eqLocus]

/-- The fixed-point submodule `(R : E →ₗ[ℝ] E).eqLocus 1` of a continuous linear operator
`R : E →L[ℝ] E` is topologically closed. -/
theorem isClosed_eqLocus_one (R : E →L[ℝ] E) :
    IsClosed (((R : E →ₗ[ℝ] E).eqLocus 1 : Submodule ℝ E) : Set E) :=
  ContinuousLinearMap.isClosed_eqLocus R (1 : E →L[ℝ] E)

variable [CompleteSpace E]

/-- In a real Hilbert space, the fixed-point submodule `(R : E →ₗ[ℝ] E).eqLocus 1` of a
continuous linear operator `R : E →L[ℝ] E` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_eqLocus_one (R : E →L[ℝ] E) :
    ((R : E →ₗ[ℝ] E).eqLocus 1).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ E _ _ _ _
    (isClosed_eqLocus_one R).completeSpace_coe

/-- **Reich's weak convergence theorem** for Krasnosel'skii--Mann iterations: if `R : E → E` is
`1`-Lipschitz on a real Hilbert space with `(Function.fixedPoints R).Nonempty`, `μ n ∈ [0, 1]` for
all `n`, and `¬ Summable (fun n ↦ μ n * (1 - μ n))`, then `x := krasnoselskiiMann R μ x₀` is Fejér
monotone with respect to `Function.fixedPoints R`, satisfies `x n - R (x n) → 0`, and converges
weakly to a unique point `x_star ∈ Function.fixedPoints R`. -/
theorem reich_krasnoselskiiMann_weak {R : E → E} (hR : LipschitzWith 1 R)
    (hfix : (Function.fixedPoints R).Nonempty) {μ : ℕ → ℝ} (hμ : ∀ n, μ n ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun n ↦ μ n * (1 - μ n))) (x₀ : E) :
    Metric.IsFejerMonotone (Function.fixedPoints R) (krasnoselskiiMann R μ x₀) ∧
      Tendsto (fun n ↦ krasnoselskiiMann R μ x₀ n - R (krasnoselskiiMann R μ x₀ n))
        atTop (𝓝 0) ∧
      ∃! x_star : E, x_star ∈ Function.fixedPoints R ∧
        Tendsto (fun n ↦ toWeakSpace ℝ E (krasnoselskiiMann R μ x₀ n))
          atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  have hμ0 : ∀ n, 0 ≤ μ n := fun n ↦ (hμ n).1
  have hμ1 : ∀ n, μ n ≤ 1 := fun n ↦ (hμ n).2
  have hfejer := isFejerMonotone_fixedPoints_krasnoselskiiMann hR hμ0 hμ1 x₀
  have hres := tendsto_sub_krasnoselskiiMann_zero hR hμ0 hμ1 hdiv x₀ hfix
  refine ⟨hfejer, hres, hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix fun φ hφ z hz ↦ ?_⟩
  have hnorm : Tendsto (fun k ↦ ‖krasnoselskiiMann R μ x₀ (φ k) -
      R (krasnoselskiiMann R μ x₀ (φ k))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hres.comp hφ.tendsto_atTop)
  exact isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero hR hz hnorm

/-- If `R : E →L[ℝ] E` has `‖R‖ ≤ 1` on a real Hilbert space and `R x = x`, then
`ContinuousLinearMap.adjoint R x = x`. -/
theorem ContinuousLinearMap.adjoint_apply_eq_self_of_opNorm_le_one {R : E →L[ℝ] E} (hR : ‖R‖ ≤ 1)
    {x : E} (hx : R x = x) : ContinuousLinearMap.adjoint R x = x := by
  have hadj_norm : ‖ContinuousLinearMap.adjoint R x‖ ≤ ‖x‖ := by
    calc ‖ContinuousLinearMap.adjoint R x‖
        ≤ ‖ContinuousLinearMap.adjoint R‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ = ‖R‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hinner : ⟪ContinuousLinearMap.adjoint R x, x⟫_ℝ = ‖x‖ ^ 2 := by
    calc ⟪ContinuousLinearMap.adjoint R x, x⟫_ℝ = ⟪x, R x⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left R x x
      _ = ⟪x, x⟫_ℝ := by rw [hx]
      _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hsq : ‖ContinuousLinearMap.adjoint R x - x‖ ^ 2 ≤ 0 := by
    calc ‖ContinuousLinearMap.adjoint R x - x‖ ^ 2
        = ‖ContinuousLinearMap.adjoint R x‖ ^ 2 -
            2 * ⟪ContinuousLinearMap.adjoint R x, x⟫_ℝ + ‖x‖ ^ 2 :=
          norm_sub_sq_real (ContinuousLinearMap.adjoint R x) x
      _ ≤ ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
          have h1 : ‖ContinuousLinearMap.adjoint R x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hadj_norm 2
          linarith
      _ = 0 := by ring
  exact sub_eq_zero.mp
    (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (ContinuousLinearMap.adjoint R x - x)]))

/-- For any continuous linear contraction `R : E →L[ℝ] E` (`‖R‖ ≤ 1`) on a real Hilbert space, the
orthogonal complement of `Fix R` equals the topological closure of `ran (I - R)`. -/
theorem ContinuousLinearMap.eqLocus_orthogonal_eq_closure_range_one_sub {R : E →L[ℝ] E}
    (hR : ‖R‖ ≤ 1) :
    (((R : E →ₗ[ℝ] E).eqLocus 1)ᗮ : Set E) =
      closure ((LinearMap.range ((1 : E →ₗ[ℝ] E) - (R : E →ₗ[ℝ] E)) : Submodule ℝ E) : Set E) := by
  let S : Submodule ℝ E := LinearMap.range ((1 : E →ₗ[ℝ] E) - (R : E →ₗ[ℝ] E))
  have hS_orth : Sᗮ = (R : E →ₗ[ℝ] E).eqLocus 1 := by
    ext x
    constructor
    · intro hx
      have hx' : ∀ y : E, ⟪R y, x⟫_ℝ = ⟪y, x⟫_ℝ := fun y ↦ by
        have hmem : y - R y ∈ S := ⟨y, rfl⟩
        have h0 := hx (y - R y) hmem
        rw [inner_sub_left] at h0
        linarith
      have hRx_norm : ‖R x‖ ≤ ‖x‖ := by
        simpa only [one_mul] using R.le_of_opNorm_le hR x
      have hRx_inner : ⟪R x, x⟫_ℝ = ‖x‖ ^ 2 := by
        rw [hx' x, real_inner_self_eq_norm_sq]
      have hsq : ‖R x - x‖ ^ 2 ≤ 0 := by
        calc ‖R x - x‖ ^ 2 = ‖R x‖ ^ 2 - 2 * ⟪R x, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real (R x) x
          _ ≤ ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
              have h1 : ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRx_norm 2
              linarith
          _ = 0 := by ring
      have hRx_eq : R x = x :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (R x - x)]))
      exact hRx_eq
    · intro hx z hz
      obtain ⟨y, rfl⟩ := hz
      have hRx : R x = x := hx
      have hRdag : ContinuousLinearMap.adjoint R x = x :=
        R.adjoint_apply_eq_self_of_opNorm_le_one hR hRx
      change ⟪y - R y, x⟫_ℝ = 0
      rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right R y x, hRdag, sub_self]
  have hSS : Sᗮᗮ = ((R : E →ₗ[ℝ] E).eqLocus 1)ᗮ := by
    rw [hS_orth]
  rw [S.orthogonal_orthogonal_eq_closure] at hSS
  rw [← hSS, Submodule.topologicalClosure_coe]

end ReichAndLinearOps

section BaillonBruckReich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Krasnosel'skii averaged continuous linear operator `(1 - lam) • 1 + lam • R`. -/
@[expose]
def krasnoselskiiAvgCLM (lam : ℝ) (R : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 - lam) • (1 : E →L[ℝ] E) + lam • R

/-- Definitional equality for `krasnoselskiiAvgCLM`. -/
theorem krasnoselskiiAvgCLM_def (lam : ℝ) (R : E →L[ℝ] E) :
    krasnoselskiiAvgCLM lam R = (1 - lam) • (1 : E →L[ℝ] E) + lam • R := rfl

/-- Pointwise evaluation formula for `krasnoselskiiAvgCLM`. -/
@[simp, grind =]
theorem krasnoselskiiAvgCLM_apply (lam : ℝ) (R : E →L[ℝ] E) (x : E) :
    krasnoselskiiAvgCLM lam R x = (1 - lam) • x + lam • R x := rfl

/-- Agreement of `krasnoselskiiAvgCLM` as a function with `krasnoselskiiAvg`. -/
@[simp]
theorem krasnoselskiiAvgCLM_eq_krasnoselskiiAvg (lam : ℝ) (R : E →L[ℝ] E) :
    (krasnoselskiiAvgCLM lam R : E → E) = krasnoselskiiAvg lam R := rfl

/-- If `‖R‖ ≤ 1` and `lam ∈ [0, 1]`, then `‖krasnoselskiiAvgCLM lam R‖ ≤ 1`. -/
theorem krasnoselskiiAvgCLM_opNorm_le_one {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {R : E →L[ℝ] E} (hR : ‖R‖ ≤ 1) : ‖krasnoselskiiAvgCLM lam R‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h0 : 0 ≤ lam := hlam.1
  calc ‖krasnoselskiiAvgCLM lam R‖
      ≤ ‖(1 - lam) • (1 : E →L[ℝ] E)‖ + ‖lam • R‖ := norm_add_le _ _
    _ = (1 - lam) * ‖(1 : E →L[ℝ] E)‖ + lam * ‖R‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1, norm_smul, Real.norm_of_nonneg h0]
    _ ≤ (1 - lam) * 1 + lam * 1 := by
        gcongr
        simpa only [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
    _ = 1 := by ring

private lemma iterate_krasnoselskiiAvgCLM_comm_sub (lam : ℝ) (R : E →L[ℝ] E) (n : ℕ) (y : E) :
    (krasnoselskiiAvgCLM lam R)^[n] (y - R y) =
      (krasnoselskiiAvgCLM lam R)^[n] y - R ((krasnoselskiiAvgCLM lam R)^[n] y) := by
  have hcomm : ∀ z : E, krasnoselskiiAvgCLM lam R (z - R z) =
      krasnoselskiiAvgCLM lam R z - R (krasnoselskiiAvgCLM lam R z) := fun z ↦ by
    simp only [krasnoselskiiAvgCLM_apply, map_sub, map_add, map_smul]
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih y, Function.iterate_succ_apply']
    exact hcomm ((krasnoselskiiAvgCLM lam R)^[k] y)

private lemma krasnoselskiiAvgCLM_iterate_eq_krasnoselskiiMann (lam : ℝ) (R : E →L[ℝ] E)
    (n : ℕ) (y : E) :
    (krasnoselskiiAvgCLM lam R)^[n] y = krasnoselskiiMann R (fun _ ↦ lam) y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, krasnoselskiiMann_succ, krasnoselskiiAvgCLM_apply]

private lemma krasnoselskiiAvgCLM_iterate_eq_pow (lam : ℝ) (R : E →L[ℝ] E) (n : ℕ) (x : E) :
    (krasnoselskiiAvgCLM lam R)^[n] x = ((krasnoselskiiAvgCLM lam R) ^ n) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]

variable [CompleteSpace E]

/-- On a real Hilbert space, if `R : E →L[ℝ] E` satisfies `‖R‖ ≤ 1`, `lam ∈ (0, 1)`, and
`w ∈ ((R : E →ₗ[ℝ] E).eqLocus 1)ᗮ`, then `(krasnoselskiiAvgCLM lam R)^[n] w → 0` strongly in `E`. -/
theorem baillon_bruck_reich_tendsto_zero_of_mem_orthogonal {R : E →L[ℝ] E} (hR : ‖R‖ ≤ 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {w : E}
    (hw : w ∈ ((R : E →ₗ[ℝ] E).eqLocus 1)ᗮ) :
    Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] w) atTop (𝓝 0) := by
  have hT_norm : ‖krasnoselskiiAvgCLM lam R‖ ≤ 1 :=
    krasnoselskiiAvgCLM_opNorm_le_one ⟨hlam.1.le, hlam.2.le⟩ hR
  have hT_lip : ∀ n : ℕ, ∀ u v : E,
      ‖(krasnoselskiiAvgCLM lam R)^[n] u - (krasnoselskiiAvgCLM lam R)^[n] v‖ ≤ ‖u - v‖ := by
    intro n u v
    rw [krasnoselskiiAvgCLM_iterate_eq_pow, krasnoselskiiAvgCLM_iterate_eq_pow, ← map_sub]
    have hpow_norm : ‖(krasnoselskiiAvgCLM lam R) ^ n‖ ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa only [pow_zero, ContinuousLinearMap.one_def] using
          ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · exact (norm_pow_le' (krasnoselskiiAvgCLM lam R) (Nat.pos_of_ne_zero hn)).trans
          (pow_le_one₀ (norm_nonneg _) hT_norm)
    calc ‖((krasnoselskiiAvgCLM lam R) ^ n) (u - v)‖
        ≤ ‖(krasnoselskiiAvgCLM lam R) ^ n‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hpow_norm (norm_nonneg _)
      _ = ‖u - v‖ := one_mul _
  let Z : Set E := {z : E | Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] z) atTop (𝓝 0)}
  have hZ_closed : IsClosed Z := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hz
    change Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] z) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (half_pos hε)
    have hK_dist : dist (u K) z < ε / 2 := hK K le_rfl
    have hUK : Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] (u K)) atTop (𝓝 0) := hu K
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hUK (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [dist_zero_right] at h1 ⊢
    rw [dist_eq_norm] at hK_dist
    calc ‖(krasnoselskiiAvgCLM lam R)^[n] z‖
        ≤ ‖(krasnoselskiiAvgCLM lam R)^[n] z - (krasnoselskiiAvgCLM lam R)^[n] (u K)‖ +
            ‖(krasnoselskiiAvgCLM lam R)^[n] (u K)‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖z - u K‖ + ‖(krasnoselskiiAvgCLM lam R)^[n] (u K)‖ := by gcongr; exact hT_lip n z (u K)
      _ = ‖u K - z‖ + ‖(krasnoselskiiAvgCLM lam R)^[n] (u K)‖ := by rw [norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add hK_dist h1
      _ = ε := add_halves ε
  have hZ_ran : ((LinearMap.range ((1 : E →ₗ[ℝ] E) - (R : E →ₗ[ℝ] E)) : Submodule ℝ E) : Set E) ⊆
      Z := by
    rintro _ ⟨y, rfl⟩
    change Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] (y - R y)) atTop (𝓝 0)
    have hR_lip : LipschitzWith 1 R := R.lipschitzWith.weaken hR
    have hfix : (Function.fixedPoints R).Nonempty := ⟨0, by simp [Function.IsFixedPt]⟩
    have hdiv : ¬ Summable (fun _ : ℕ ↦ lam * (1 - lam)) := by
      have hpos : lam * (1 - lam) ≠ 0 :=
        mul_ne_zero hlam.1.ne' (sub_pos.mpr hlam.2).ne'
      intro hsum
      exact hpos ((summable_const_iff (a := lam * (1 - lam))).mp hsum)
    have hres := tendsto_sub_krasnoselskiiMann_zero hR_lip (fun _ ↦ hlam.1.le)
      (fun _ ↦ hlam.2.le) hdiv y hfix
    refine hres.congr fun n ↦ ?_
    rw [iterate_krasnoselskiiAvgCLM_comm_sub, krasnoselskiiAvgCLM_iterate_eq_krasnoselskiiMann]
  have hw_cl : w ∈ closure ((LinearMap.range ((1 : E →ₗ[ℝ] E) - (R : E →ₗ[ℝ] E)) :
      Submodule ℝ E) : Set E) := by
    rw [← ContinuousLinearMap.eqLocus_orthogonal_eq_closure_range_one_sub hR]
    exact hw
  exact closure_minimal hZ_ran hZ_closed hw_cl

/-- **Baillon--Bruck--Reich strong convergence theorem** (for `krasnoselskiiAvgCLM`): on a real
Hilbert space, if `R : E →L[ℝ] E` satisfies `‖R‖ ≤ 1` and `lam ∈ (0, 1)`, then for every `x₀ : E`
the iterates `(krasnoselskiiAvgCLM lam R)^[n] x₀` converge strongly to
`((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀`. -/
theorem baillon_bruck_reich_tendsto {R : E →L[ℝ] E} (hR : ‖R‖ ≤ 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x₀ : E) :
    have _ := hasOrthogonalProjection_eqLocus_one R
    Tendsto (fun n ↦ (krasnoselskiiAvgCLM lam R)^[n] x₀) atTop
      (𝓝 (((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀)) := by
  have _ := hasOrthogonalProjection_eqLocus_one R
  let p : E := ((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀
  let w : E := x₀ - p
  have hp_mem : p ∈ (R : E →ₗ[ℝ] E).eqLocus 1 :=
    ((R : E →ₗ[ℝ] E).eqLocus 1).starProjection_apply_mem x₀
  have hw_orth : w ∈ ((R : E →ₗ[ℝ] E).eqLocus 1)ᗮ :=
    ((R : E →ₗ[ℝ] E).eqLocus 1).sub_starProjection_mem_orthogonal x₀
  have hp_fix : ∀ n : ℕ, (krasnoselskiiAvgCLM lam R)^[n] p = p := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, krasnoselskiiAvgCLM_apply]
      have hRp : R p = p := hp_mem
      rw [hRp, ← add_smul, sub_add_cancel, one_smul]
  have hw_lim := baillon_bruck_reich_tendsto_zero_of_mem_orthogonal hR hlam hw_orth
  have hsum : Tendsto (fun n ↦ p + (krasnoselskiiAvgCLM lam R)^[n] w) atTop (𝓝 (p + 0)) :=
    tendsto_const_nhds.add hw_lim
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hlin : (krasnoselskiiAvgCLM lam R)^[n] (p + w) =
      (krasnoselskiiAvgCLM lam R)^[n] p + (krasnoselskiiAvgCLM lam R)^[n] w :=
    iterate_map_add (krasnoselskiiAvgCLM lam R : E →+ E) n p w
  have hpw : p + w = x₀ := add_sub_cancel p x₀
  rw [hpw] at hlin
  rw [hlin, hp_fix n]

/-- **Baillon--Bruck--Reich strong convergence theorem** (for `krasnoselskiiAvg`): on a real
Hilbert space, if `R : E →L[ℝ] E` satisfies `‖R‖ ≤ 1` and `lam ∈ (0, 1)`, then for every `x₀ : E`
the iterates `(krasnoselskiiAvg lam R)^[n] x₀` converge strongly to
`((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀`. -/
theorem baillon_bruck_reich_tendsto_krasnoselskiiAvg {R : E →L[ℝ] E} (hR : ‖R‖ ≤ 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (x₀ : E) :
    have _ := hasOrthogonalProjection_eqLocus_one R
    Tendsto (fun n ↦ (krasnoselskiiAvg lam R)^[n] x₀) atTop
      (𝓝 (((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀)) := by
  simpa only [← krasnoselskiiAvgCLM_eq_krasnoselskiiAvg] using
    baillon_bruck_reich_tendsto hR hlam x₀

end BaillonBruckReich

section ConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of the variational-inequality point on an arbitrary subset `K` of a
real inner product space. -/
theorem convexProjection_unique {K : Set E} {x v₁ v₂ : E}
    (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K)
    (hin₁ : ∀ w ∈ K, ⟪x - v₁, w - v₁⟫_ℝ ≤ 0)
    (hin₂ : ∀ w ∈ K, ⟪x - v₂, w - v₂⟫_ℝ ≤ 0) : v₁ = v₂ := by
  have h1 := hin₁ v₂ hv₂
  have h2 := hin₂ v₁ hv₁
  have hdiff : ⟪(x - v₁) - (x - v₂), v₂ - v₁⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]
    have h2' : ⟪x - v₂, v₂ - v₁⟫_ℝ = -⟪x - v₂, v₁ - v₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hsimp : (x - v₁) - (x - v₂) = v₂ - v₁ := by abel
  rw [hsimp, real_inner_self_eq_norm_sq] at hdiff
  have hzero : v₂ - v₁ = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v₂ - v₁)])
  exact (sub_eq_zero.mp hzero).symm

variable [CompleteSpace E]

/-- Existence and uniqueness of the Hilbert metric projection onto a nonempty, closed, convex subset
`K ⊆ E` of a real Hilbert space. -/
theorem existsUnique_convexProjection {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : E) :
    ∃! v : E, v ∈ K ∧ ‖x - v‖ = ⨅ w : K, ‖x - w‖ := by
  obtain ⟨v, hvK, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv x
  refine ⟨v, ⟨hvK, hvmin⟩, ?_⟩
  rintro u ⟨huK, humin⟩
  have hvin : ∀ w ∈ K, ⟪x - v, w - v⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hvK).mp hvmin
  have huin : ∀ w ∈ K, ⟪x - u, w - u⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv huK).mp humin
  exact (convexProjection_unique hvK huK hvin huin).symm

private theorem isChebyshev_of_convex {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) : NormedSpace.IsChebyshev K := fun x ↦ by
  simpa only [NormedSpace.mem_metricProjSet_iff, Metric.infDist_eq_iInf, dist_eq_norm] using
    existsUnique_convexProjection hKne hKcl hKconv x

/-- The Hilbert metric projection `P_K(x)` of `x` onto a nonempty, closed, convex subset `K ⊆ E`
in a real Hilbert space, factored onto `NormedSpace.chebyshevProj`. Returns `0` when `K` is empty,
not closed, or not convex; all API theorems require `K.Nonempty`, `IsClosed K`, and
`Convex ℝ K`. -/
noncomputable def convexProjection (K : Set E) (x : E) : E := by
  classical
  exact if h : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K then
    NormedSpace.chebyshevProj (isChebyshev_of_convex h.1 h.2.1 h.2.2) x
  else 0

/-- Definitional equality for `convexProjection`. -/
theorem convexProjection_def (K : Set E) (x : E) :
    convexProjection K x = by
      classical
      exact if h : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K then
        (existsUnique_convexProjection h.1 h.2.1 h.2.2 x).choose
      else 0 := by
  classical
  unfold convexProjection
  refine dite_congr rfl (fun h ↦ ?_) (fun _ ↦ rfl)
  refine (existsUnique_convexProjection h.1 h.2.1 h.2.2 x).unique ?_
    (existsUnique_convexProjection h.1 h.2.1 h.2.2 x).choose_spec.1
  refine ⟨NormedSpace.chebyshevProj_mem _ x, ?_⟩
  have hdist := NormedSpace.dist_chebyshevProj_eq_infDist
    (isChebyshev_of_convex h.1 h.2.1 h.2.2) x
  simpa only [dist_eq_norm, Metric.infDist_eq_iInf] using hdist

/-- When `K` is nonempty, closed, and convex, `convexProjection K x ∈ K`. -/
@[simp]
theorem convexProjection_mem {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : E) :
    convexProjection K x ∈ K := by
  classical
  change (if h' : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K then
    NormedSpace.chebyshevProj (isChebyshev_of_convex h'.1 h'.2.1 h'.2.2) x else 0) ∈ K
  rw [dite_eq_left ⟨hKne, hKcl, hKconv⟩]
  exact NormedSpace.chebyshevProj_mem _ x

/-- When `K` is nonempty, closed, and convex, `convexProjection K x` minimizes `‖x - w‖` over
`K`. -/
theorem convexProjection_norm_sub_eq_iInf {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : E) :
    ‖x - convexProjection K x‖ = ⨅ w : K, ‖x - w‖ := by
  classical
  change ‖x - (if h' : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K then
    NormedSpace.chebyshevProj (isChebyshev_of_convex h'.1 h'.2.1 h'.2.2) x else 0)‖ =
      ⨅ w : K, ‖x - w‖
  rw [dite_eq_left ⟨hKne, hKcl, hKconv⟩]
  have hdist := NormedSpace.dist_chebyshevProj_eq_infDist
    (isChebyshev_of_convex hKne hKcl hKconv) x
  simpa only [dist_eq_norm, Metric.infDist_eq_iInf] using hdist

/-- Variational inequality for `convexProjection`:
`⟪x - convexProjection K x, w - convexProjection K x⟫_ℝ ≤ 0` for all `w ∈ K`. -/
theorem convexProjection_inner_le_zero {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : E) {w : E} (hw : w ∈ K) :
    ⟪x - convexProjection K x, w - convexProjection K x⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hKconv (convexProjection_mem hKne hKcl hKconv x)).mp
    (convexProjection_norm_sub_eq_iInf hKne hKcl hKconv x) w hw

/-- Characterization of `convexProjection K x` by membership in `K` and the obtuse-angle
variational inequality. -/
theorem convexProjection_eq_iff_inner_le_zero {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x v : E) :
    convexProjection K x = v ↔ v ∈ K ∧ ∀ w ∈ K, ⟪x - v, w - v⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨convexProjection_mem hKne hKcl hKconv x,
      fun w hw ↦ convexProjection_inner_le_zero hKne hKcl hKconv x hw⟩
  · rintro ⟨hvK, hvin⟩
    exact convexProjection_unique (convexProjection_mem hKne hKcl hKconv x) hvK
      (fun w hw ↦ convexProjection_inner_le_zero hKne hKcl hKconv x hw) hvin

/-- When `K : Submodule ℝ E` admits an orthogonal projection (i.e. is closed), `convexProjection`
coincides with `Submodule.starProjection`. -/
@[simp]
theorem convexProjection_submodule_eq_starProjection (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (x : E) :
    convexProjection (K : Set E) x = K.starProjection x := by
  classical
  have hKne : (K : Set E).Nonempty := ⟨0, K.zero_mem⟩
  have hKcl : IsClosed (K : Set E) := by
    rw [← K.orthogonal_orthogonal]
    exact Kᗮ.isClosed_orthogonal
  change (if h' : (K : Set E).Nonempty ∧ IsClosed (K : Set E) ∧ Convex ℝ (K : Set E) then
    NormedSpace.chebyshevProj (isChebyshev_of_convex h'.1 h'.2.1 h'.2.2) x else 0) =
      K.starProjection x
  rw [dite_eq_left ⟨hKne, hKcl, K.convex⟩]
  exact Submodule.chebyshevProj_eq_starProjection K _ x

/-- Translation covariance of `convexProjection`: `P_{(fun w ↦ a + w) '' K}(x) = a + P_K(x - a)`
for every `a : E` and nonempty closed convex `K ⊆ E`. -/
theorem convexProjection_vadd {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (a x : E) :
    convexProjection ((fun w ↦ a + w) '' K) x = a + convexProjection K (x - a) := by
  have hKne' : ((fun w ↦ a + w) '' K).Nonempty := hKne.image (fun w ↦ a + w)
  have hKcl' : IsClosed ((fun w ↦ a + w) '' K) :=
    (Homeomorph.addLeft a).isClosed_image.mpr hKcl
  have hKconv' : Convex ℝ ((fun w ↦ a + w) '' K) := hKconv.translate a
  refine (convexProjection_eq_iff_inner_le_zero hKne' hKcl' hKconv' x
    (a + convexProjection K (x - a))).mpr ?_
  refine ⟨⟨convexProjection K (x - a), convexProjection_mem hKne hKcl hKconv (x - a), rfl⟩, ?_⟩
  rintro _ ⟨w, hwK, rfl⟩
  have h1 : x - (a + convexProjection K (x - a)) = (x - a) - convexProjection K (x - a) := by
    abel
  have h2 : a + w - (a + convexProjection K (x - a)) = w - convexProjection K (x - a) := by
    abel
  rw [h1, h2]
  exact convexProjection_inner_le_zero hKne hKcl hKconv (x - a) hwK

end ConvexProjection

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Concrete nontrivial witness for Baillon--Bruck--Reich convergence: for `R = -(1 : E →L[ℝ] E)`
on a real Hilbert space and `lam = 1 / 2`, the iterates converge strongly to
`0 = ((R : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀`. -/
private theorem baillon_bruck_reich_neg_id_witness (x₀ : E) :
    have _ := hasOrthogonalProjection_eqLocus_one (-(1 : E →L[ℝ] E))
    Tendsto (fun n ↦ (krasnoselskiiAvgCLM (1 / 2 : ℝ) (-(1 : E →L[ℝ] E)))^[n] x₀) atTop
      (𝓝 (((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1).starProjection x₀)) := by
  have hnorm : ‖-(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [norm_neg]
    simpa only [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  exact baillon_bruck_reich_tendsto hnorm ⟨by norm_num, by norm_num⟩ x₀

/-- Endpoint sharpness counterexample for Baillon--Bruck--Reich convergence: on any nontrivial real
Hilbert space with `R = -(1 : E →L[ℝ] E)` and `lam = 1`, for `v ≠ 0` the iterates
`(krasnoselskiiAvgCLM 1 R)^[n] v = (-1) ^ n • v` do not converge to
`((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1).starProjection v = 0`. -/
theorem not_baillon_bruck_reich_neg_id_one [Nontrivial E] :
    have _ := hasOrthogonalProjection_eqLocus_one (-(1 : E →L[ℝ] E))
    ∃ (v : E), v ≠ 0 ∧
      ¬ Tendsto (fun n ↦ (krasnoselskiiAvgCLM (1 : ℝ) (-(1 : E →L[ℝ] E)))^[n] v) atTop
        (𝓝 (((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1).starProjection v)) := by
  have _ := hasOrthogonalProjection_eqLocus_one (-(1 : E →L[ℝ] E))
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, hv, fun hlim ↦ ?_⟩
  have heq_locus : ((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1) = ⊥ := by
    ext x
    constructor
    · intro hx
      have hneg : -x = x := hx
      have h2 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        calc x + x = x + (-x) := by nth_rw 2 [← hneg]
          _ = 0 := add_neg_cancel x
      have h0 : x = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [h0]
    · intro hx
      rw [Submodule.mem_bot] at hx
      subst hx
      simp
  have hproj0 : (((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1).starProjection v) = 0 := by
    have hmem : (0 : E) ∈ ((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1) := Submodule.zero_mem _
    have horth : v - 0 ∈ ((-(1 : E →L[ℝ] E) : E →ₗ[ℝ] E).eqLocus 1)ᗮ := fun w hw ↦ by
      rw [heq_locus, Submodule.mem_bot] at hw
      subst hw
      simp
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [hproj0] at hlim
  have hnorm_lim := hlim.norm
  rw [norm_zero] at hnorm_lim
  have hconst : ∀ n : ℕ, ‖(krasnoselskiiAvgCLM (1 : ℝ) (-(1 : E →L[ℝ] E)))^[n] v‖ = ‖v‖ := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', krasnoselskiiAvgCLM_apply]
      simpa [sub_self, zero_smul, zero_add, one_smul, norm_neg] using ih
  simp_rw [hconst] at hnorm_lim
  have hv0 : ‖v‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_lim
  exact hv (norm_eq_zero.mp hv0)

end Witnesses
