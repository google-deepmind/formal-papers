module

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov

/-!
# Strong Convergence and Noisy-Data Regularization for Operator Tikhonov Regularization

Strong convergence as `lam → 0⁺` and noisy-data regularization estimates for the operator-level
Tikhonov regularization `T.tikhonovOp hlam = (T^* T + lam • id_H)⁻¹ ∘ T^*` of a bounded linear
operator `T : H →L[𝕜] K` between complete inner product spaces over `𝕜` (`[RCLike 𝕜]`).

Using the exact bias identity `x - T.tikhonovOp hlam (T x) = lam • (T^* T + lam I)⁻¹ x`, we
establish uniform non-expansiveness of both the bias operator and `R_lam ∘ T`, quantitative
`O(√lam)` and `O(lam)` source-condition rates on `range T^*` and `range (T^* T)`, and elementary
strong convergence `T.tikhonovOp hlam (T x) → (ker T)ᗮ.starProjection x` as `lam → 0⁺` via the
density identity `(ker T)ᗮ = closure (range T^*)`. Combining the bias term with the universal
noise-amplification bound `‖T.tikhonovOp hlam‖ ≤ (2 * √lam)⁻¹` yields explicit one-step and
two-step noisy-data error bounds and strong convergence under the classical parameter-choice law
`α → 0⁺`, `δ / √α → 0`.

## Main declarations

- Bias-operator identity and source-condition bounds (`ContinuousLinearMap`):
  `sub_tikhonovOp_apply_eq`, `norm_sub_tikhonovOp_apply_le`,
  `norm_sub_tikhonovOp_apply_le_of_mem_range_adjoint`, `norm_tikhonovOp_apply_self_le`,
  `norm_sub_tikhonovOp_apply_le_of_mem_range_gram`, `tikhonovOp_apply_eq_zero_of_mem_ker`.
- Strong zero-damping convergence (`ContinuousLinearMap`):
  `tendsto_tikhonovOp_apply_of_mem_ker_orthogonal`, `tendsto_tikhonovOp_apply`,
  `tendsto_tikhonovOp_apply_of_injective`, `tendsto_norm_bias_tikhonovOp_of_mem_ker_orthogonal`.
- Noisy-data estimates and regularization convergence (`ContinuousLinearMap`):
  `norm_sub_tikhonovOp_noisy_le`, `norm_sub_tikhonovOp_two_step_le`,
  `norm_sub_tikhonovOp_two_step_le_of_bounds`, `norm_sub_tikhonovOp_two_step_le_two_mul`,
  `tendsto_tikhonovOp_noisy_of_mem_ker_orthogonal`, `tendsto_tikhonovOp_noisy_of_injective`.
- Concrete convergence and sharpness witnesses (`ContinuousLinearMap`):
  `tikhonovOp_id_real`, `tendsto_tikhonovOp_id_real_linear_param`,
  `not_tendsto_tikhonovOp_finTwo_ker`, `norm_sub_tikhonovOp_id_real_one`.

## References

* A. S. Leonov, D. V. Lukyanenko, *What Inverse Problems Can Be Solved Using Neural Networks?*,
  arXiv:2610.19637 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section Convergence

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-! ### Bias-operator identity and source-condition bounds -/

/-- Exact bias-operator identity: for `0 < lam` and `x : H`,
`x - T.tikhonovOp hlam (T x) = (lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x`. -/
theorem sub_tikhonovOp_apply_eq (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    x - T.tikhonovOp hlam (T x) = (lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x := by
  have h := T.tikhonovNormalEquiv_symm_tikhonovNormalOp hlam x
  rw [tikhonovNormalOp_apply, map_add, map_smul, ← tikhonovOp_apply] at h
  exact sub_eq_of_eq_add' h.symm

/-- Uniform non-expansiveness of the Tikhonov bias operator:
`‖x - T.tikhonovOp hlam (T x)‖ ≤ ‖x‖` for every `0 < lam` and `x : H`. -/
theorem norm_sub_tikhonovOp_apply_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ‖x - T.tikhonovOp hlam (T x)‖ ≤ ‖x‖ := by
  rw [T.sub_tikhonovOp_apply_eq hlam x, norm_smul, RCLike.norm_ofReal, abs_of_pos hlam]
  calc lam * ‖(T.tikhonovNormalEquiv hlam).symm x‖
      ≤ lam * (‖(T.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap‖ * ‖x‖) := by
        gcongr
        exact (T.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap.le_opNorm x
    _ ≤ lam * (lam⁻¹ * ‖x‖) := by
        gcongr
        exact T.norm_tikhonovNormalEquiv_symm_le hlam
    _ = ‖x‖ := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

/-- Source-condition bias rate on `range T^*`: if `x = T.adjoint w`, then
`‖x - T.tikhonovOp hlam (T x)‖ ≤ (Real.sqrt lam / 2) * ‖w‖`. -/
theorem norm_sub_tikhonovOp_apply_le_of_mem_range_adjoint (T : H →L[𝕜] K) {lam : ℝ}
    (hlam : 0 < lam) {x : H} {w : K} (hx : x = T.adjoint w) :
    ‖x - T.tikhonovOp hlam (T x)‖ ≤ (Real.sqrt lam / 2) * ‖w‖ := by
  rw [T.sub_tikhonovOp_apply_eq hlam x, hx, ← tikhonovOp_apply, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hlam]
  have hrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hcoeff : lam * (2 * Real.sqrt lam)⁻¹ = Real.sqrt lam / 2 := by
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    field_simp [hrt_pos.ne']
    linarith [hsq]
  calc lam * ‖T.tikhonovOp hlam w‖
      ≤ lam * ((2 * Real.sqrt lam)⁻¹ * ‖w‖) := by
        gcongr
        exact T.norm_tikhonovOp_apply_le hlam w
    _ = (Real.sqrt lam / 2) * ‖w‖ := by rw [← mul_assoc, hcoeff]

/-- Non-expansiveness of the regularized reconstruction map `x ↦ T.tikhonovOp hlam (T x)`:
`‖T.tikhonovOp hlam (T x)‖ ≤ ‖x‖` for every `0 < lam` and `x : H`. -/
theorem norm_tikhonovOp_apply_self_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ‖T.tikhonovOp hlam (T x)‖ ≤ ‖x‖ := by
  have hopt := T.tikhonovQuadObjective_tikhonovOp_le hlam (T x) x
  rw [tikhonovQuadObjective_def, tikhonovQuadObjective_def, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add] at hopt
  have hsq : lam * ‖T.tikhonovOp hlam (T x)‖ ^ 2 ≤ lam * ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖T (T.tikhonovOp hlam (T x)) - T x‖]
  have hle : ‖T.tikhonovOp hlam (T x)‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_mul_le_mul_left hsq hlam
  nlinarith [norm_nonneg (T.tikhonovOp hlam (T x)), norm_nonneg x]

/-- Stronger source-condition bias rate on `range (T^* T)`: if `x = T.adjoint (T z)`, then
`‖x - T.tikhonovOp hlam (T x)‖ ≤ lam * ‖z‖`. -/
theorem norm_sub_tikhonovOp_apply_le_of_mem_range_gram (T : H →L[𝕜] K) {lam : ℝ}
    (hlam : 0 < lam) {x z : H} (hx : x = T.adjoint (T z)) :
    ‖x - T.tikhonovOp hlam (T x)‖ ≤ lam * ‖z‖ := by
  rw [T.sub_tikhonovOp_apply_eq hlam x, hx, ← tikhonovOp_apply, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left (T.norm_tikhonovOp_apply_self_le hlam z) hlam.le

/-- Kernel annihilation: if `x ∈ ker T`, then `T.tikhonovOp hlam (T x) = 0`. -/
theorem tikhonovOp_apply_eq_zero_of_mem_ker (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    {x : H} (hx : x ∈ LinearMap.ker (T : H →ₗ[𝕜] K)) :
    T.tikhonovOp hlam (T x) = 0 := by
  rw [show T x = 0 from LinearMap.mem_ker.mp hx, map_zero]

/-! ### Strong convergence as `lam → 0⁺` -/

/-- Strong zero-damping convergence on `(ker T)ᗮ`: for every `x ∈ (ker T)ᗮ`,
`T.tikhonovOp hlam (T x) → x` as `lam → 0⁺`. -/
theorem tendsto_tikhonovOp_apply_of_mem_ker_orthogonal (T : H →L[𝕜] K) {x : H}
    (hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ) :
    Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then T.tikhonovOp hlam (T x) else x)
      (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx_cl : x ∈ closure (T.adjoint.range : Set H) := by
    have hmem : x ∈ T.adjoint.range.topologicalClosure := T.orthogonal_ker ▸ hx
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨u, hu_range, hxu⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨w, rfl⟩ := hu_range
  rw [dist_eq_norm] at hxu
  change ‖x - T.adjoint w‖ < ε / 2 at hxu
  set δ : ℝ := (ε / (‖w‖ + 1)) ^ 2
  have hden_pos : 0 < ‖w‖ + 1 := by positivity
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hε hden_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with lam hlam_mem
  have hlam : 0 < lam := hlam_mem.1
  rw [dite_eq_left hlam, dist_eq_norm, norm_sub_rev]
  have hsplit : x - T.tikhonovOp hlam (T x) =
      ((x - T.adjoint w) - T.tikhonovOp hlam (T (x - T.adjoint w))) +
        (T.adjoint w - T.tikhonovOp hlam (T (T.adjoint w))) := by
    rw [map_sub, map_sub]
    abel
  have hbound : ‖x - T.tikhonovOp hlam (T x)‖ ≤ ‖x - T.adjoint w‖ + (Real.sqrt lam / 2) * ‖w‖ := by
    calc ‖x - T.tikhonovOp hlam (T x)‖
        = ‖((x - T.adjoint w) - T.tikhonovOp hlam (T (x - T.adjoint w))) +
            (T.adjoint w - T.tikhonovOp hlam (T (T.adjoint w)))‖ := by rw [hsplit]
      _ ≤ ‖(x - T.adjoint w) - T.tikhonovOp hlam (T (x - T.adjoint w))‖ +
            ‖T.adjoint w - T.tikhonovOp hlam (T (T.adjoint w))‖ := norm_add_le _ _
      _ ≤ ‖x - T.adjoint w‖ + (Real.sqrt lam / 2) * ‖w‖ :=
          add_le_add (T.norm_sub_tikhonovOp_apply_le hlam (x - T.adjoint w))
            (T.norm_sub_tikhonovOp_apply_le_of_mem_range_adjoint hlam rfl)
  have hrt_lt : Real.sqrt lam < ε / (‖w‖ + 1) := by
    rw [Real.sqrt_lt' (div_pos hε hden_pos)]
    exact hlam_mem.2
  have hterm : (Real.sqrt lam / 2) * ‖w‖ < ε / 2 := by
    have h1 : Real.sqrt lam * ‖w‖ ≤ Real.sqrt lam * (‖w‖ + 1) := by
      gcongr
      linarith
    have h2 : Real.sqrt lam * (‖w‖ + 1) < ε := by
      calc Real.sqrt lam * (‖w‖ + 1)
          < (ε / (‖w‖ + 1)) * (‖w‖ + 1) := by gcongr
        _ = ε := div_mul_cancel₀ ε hden_pos.ne'
    linarith
  linarith

/-- Strong zero-damping convergence for arbitrary `x : H`:
`T.tikhonovOp hlam (T x)` converges as `lam → 0⁺` to the orthogonal projection of `x` onto
`(ker T)ᗮ`. -/
theorem tendsto_tikhonovOp_apply (T : H →L[𝕜] K) (x : H) :
    Tendsto
      (fun lam : ℝ ↦ if hlam : 0 < lam then T.tikhonovOp hlam (T x)
        else (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ.starProjection x)
      (𝓝[>] 0) (𝓝 ((LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ.starProjection x)) := by
  set U := (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ
  set p := U.starProjection x
  have hp_mem : p ∈ U := Submodule.starProjection_apply_mem U x
  have hsub_ker : x - p ∈ LinearMap.ker (T : H →ₗ[𝕜] K) := by
    have hsub : x - p ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have : CompleteSpace (LinearMap.ker (T : H →ₗ[𝕜] K)) :=
      (ContinuousLinearMap.isClosed_ker T).completeSpace_coe
    rwa [Submodule.orthogonal_orthogonal] at hsub
  have hTp : T x = T p := sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hsub_ker)
  simpa only [hTp] using T.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal hp_mem

/-- Strong zero-damping convergence for injective `T : H →L[𝕜] K`:
`T.tikhonovOp hlam (T x) → x` as `lam → 0⁺` for every `x : H`. -/
theorem tendsto_tikhonovOp_apply_of_injective (T : H →L[𝕜] K) (hT : Function.Injective T) (x : H) :
    Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then T.tikhonovOp hlam (T x) else x)
      (𝓝[>] 0) (𝓝 x) := by
  have hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hT, Submodule.bot_orthogonal_eq_top]
    trivial
  exact T.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal hx

/-- Vanishing of the Tikhonov bias norm along any filter `l` where `α > 0` eventually and
`α → 0`, for every `x ∈ (ker T)ᗮ`. -/
theorem tendsto_norm_bias_tikhonovOp_of_mem_ker_orthogonal (T : H →L[𝕜] K) {ι : Type*}
    {l : Filter ι} {α : ι → ℝ} (hα_pos : ∀ᶠ i in l, 0 < α i) (hα_zero : Tendsto α l (𝓝 0))
    {x : H} (hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ) :
    Tendsto
      (fun i ↦ if h : 0 < α i then ‖(α i : 𝕜) • (T.tikhonovNormalEquiv h).symm x‖ else 0)
      l (𝓝 0) := by
  have hα_gt : Tendsto α l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_zero hα_pos
  have hconv : Tendsto (fun i ↦ if h : 0 < α i then T.tikhonovOp h (T x) else x) l (𝓝 x) :=
    (T.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal hx).comp hα_gt
  have hnorm : Tendsto
      (fun i ↦ ‖x - (if h : 0 < α i then T.tikhonovOp h (T x) else x)‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x)).sub hconv).norm
  refine hnorm.congr fun i ↦ ?_
  by_cases h : 0 < α i
  · simp only [dite_eq_left h, T.sub_tikhonovOp_apply_eq h x]
  · simp only [dite_eq_right h, sub_self, norm_zero]

/-! ### Noisy-data Tikhonov error estimates and convergence -/

/-- Noisy-data Tikhonov error bound decomposing total reconstruction error into bias plus
amplified data noise: `‖x - T.tikhonovOp hlam y_δ‖ ≤ ‖bias‖ + ‖T x - y_δ‖ / (2 * √lam)`. -/
theorem norm_sub_tikhonovOp_noisy_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    (x : H) (y_δ : K) :
    ‖x - T.tikhonovOp hlam y_δ‖ ≤
      ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
        ‖T x - y_δ‖ / (2 * Real.sqrt lam) := by
  have hsplit : x - T.tikhonovOp hlam y_δ =
      (x - T.tikhonovOp hlam (T x)) + T.tikhonovOp hlam (T x - y_δ) := by
    rw [map_sub]
    abel
  calc ‖x - T.tikhonovOp hlam y_δ‖
      = ‖(x - T.tikhonovOp hlam (T x)) + T.tikhonovOp hlam (T x - y_δ)‖ := by rw [hsplit]
    _ ≤ ‖x - T.tikhonovOp hlam (T x)‖ + ‖T.tikhonovOp hlam (T x - y_δ)‖ := norm_add_le _ _
    _ ≤ ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          (2 * Real.sqrt lam)⁻¹ * ‖T x - y_δ‖ := by
        rw [T.sub_tikhonovOp_apply_eq hlam x]
        gcongr
        exact T.norm_tikhonovOp_apply_le hlam (T x - y_δ)
    _ = ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          ‖T x - y_δ‖ / (2 * Real.sqrt lam) := by
        rw [inv_mul_eq_div]

/-- Two-step noisy-data Tikhonov error bound for a preprocessed datum `y_hat` approximating
the noisy observation `y_δ`. -/
theorem norm_sub_tikhonovOp_two_step_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    (x : H) (y_δ y_hat : K) :
    ‖x - T.tikhonovOp hlam y_hat‖ ≤
      ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
        (‖T x - y_δ‖ + ‖y_hat - y_δ‖) / (2 * Real.sqrt lam) := by
  have htri : ‖T x - y_hat‖ ≤ ‖T x - y_δ‖ + ‖y_hat - y_δ‖ := by
    calc ‖T x - y_hat‖ = ‖(T x - y_δ) - (y_hat - y_δ)‖ := by abel_nf
      _ ≤ ‖T x - y_δ‖ + ‖y_hat - y_δ‖ := norm_sub_le _ _
  have hden : 0 ≤ 2 * Real.sqrt lam := by positivity
  calc ‖x - T.tikhonovOp hlam y_hat‖
      ≤ ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          ‖T x - y_hat‖ / (2 * Real.sqrt lam) := T.norm_sub_tikhonovOp_noisy_le hlam x y_hat
    _ ≤ ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          (‖T x - y_δ‖ + ‖y_hat - y_δ‖) / (2 * Real.sqrt lam) := by
        gcongr

/-- Two-step noisy-data Tikhonov error bound under matched accuracy `‖T x - y_δ‖ ≤ δ` and
`‖y_hat - y_δ‖ ≤ δ`: error is bounded by `‖bias‖ + δ / √lam`. -/
theorem norm_sub_tikhonovOp_two_step_le_of_bounds (T : H →L[𝕜] K) {lam δ : ℝ} (hlam : 0 < lam)
    (x : H) {y_δ y_hat : K} (h1 : ‖T x - y_δ‖ ≤ δ) (h2 : ‖y_hat - y_δ‖ ≤ δ) :
    ‖x - T.tikhonovOp hlam y_hat‖ ≤
      ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ + δ / Real.sqrt lam := by
  have hden : 0 ≤ 2 * Real.sqrt lam := by positivity
  calc ‖x - T.tikhonovOp hlam y_hat‖
      ≤ ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          (‖T x - y_δ‖ + ‖y_hat - y_δ‖) / (2 * Real.sqrt lam) :=
        T.norm_sub_tikhonovOp_two_step_le hlam x y_δ y_hat
    _ ≤ ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ +
          (δ + δ) / (2 * Real.sqrt lam) := by
        gcongr
    _ = ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ + δ / Real.sqrt lam := by
        rw [← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- Two-step noisy-data Tikhonov error bound with explicit `2 * δ / √lam` noise term. -/
theorem norm_sub_tikhonovOp_two_step_le_two_mul (T : H →L[𝕜] K) {lam δ : ℝ} (hlam : 0 < lam)
    (x : H) {y_δ y_hat : K} (h1 : ‖T x - y_δ‖ ≤ δ) (h2 : ‖y_hat - y_δ‖ ≤ δ) :
    ‖x - T.tikhonovOp hlam y_hat‖ ≤
      ‖(lam : 𝕜) • (T.tikhonovNormalEquiv hlam).symm x‖ + 2 * δ / Real.sqrt lam := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h1
  have hle : δ / Real.sqrt lam ≤ 2 * δ / Real.sqrt lam := by
    have hrt : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
    exact div_le_div_of_nonneg_right (by linarith) hrt
  exact (T.norm_sub_tikhonovOp_two_step_le_of_bounds hlam x h1 h2).trans (by gcongr)

/-- Strong noisy-data convergence on `(ker T)ᗮ` along any filter `l` under the classical
regularization parameter choice `α → 0⁺` and `δ / √α → 0`. -/
theorem tendsto_tikhonovOp_noisy_of_mem_ker_orthogonal (T : H →L[𝕜] K) {ι : Type*} {l : Filter ι}
    {α δ : ι → ℝ} {y_δ : ι → K} {x : H}
    (hα_pos : ∀ᶠ i in l, 0 < α i) (hα_zero : Tendsto α l (𝓝 0))
    (hratio : Tendsto (fun i ↦ δ i / Real.sqrt (α i)) l (𝓝 0))
    (hnoise : ∀ᶠ i in l, ‖T x - y_δ i‖ ≤ δ i)
    (hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ) :
    Tendsto (fun i ↦ if h : 0 < α i then T.tikhonovOp h (y_δ i) else x) l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbias := T.tendsto_norm_bias_tikhonovOp_of_mem_ker_orthogonal hα_pos hα_zero hx
  have hrhs : Tendsto
      (fun i ↦ (if h : 0 < α i then ‖(α i : 𝕜) • (T.tikhonovNormalEquiv h).symm x‖ else 0) +
        (δ i / Real.sqrt (α i)) / 2) l (𝓝 0) := by
    simpa only [zero_div, add_zero] using hbias.add (hratio.div_const 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [hα_pos, hnoise] with i hi hni
  rw [dite_eq_left hi, dite_eq_left hi, norm_sub_rev]
  have hden : 0 ≤ 2 * Real.sqrt (α i) := by positivity
  calc ‖x - T.tikhonovOp hi (y_δ i)‖
      ≤ ‖(α i : 𝕜) • (T.tikhonovNormalEquiv hi).symm x‖ +
          ‖T x - y_δ i‖ / (2 * Real.sqrt (α i)) := T.norm_sub_tikhonovOp_noisy_le hi x (y_δ i)
    _ ≤ ‖(α i : 𝕜) • (T.tikhonovNormalEquiv hi).symm x‖ +
          δ i / (2 * Real.sqrt (α i)) := by gcongr
    _ = ‖(α i : 𝕜) • (T.tikhonovNormalEquiv hi).symm x‖ +
          (δ i / Real.sqrt (α i)) / 2 := by rw [div_div, mul_comm (Real.sqrt (α i)) 2]

/-- Strong noisy-data convergence for injective `T : H →L[𝕜] K` along any filter `l` under
`α → 0⁺` and `δ / √α → 0`. -/
theorem tendsto_tikhonovOp_noisy_of_injective (T : H →L[𝕜] K) (hT : Function.Injective T)
    {ι : Type*} {l : Filter ι} {α δ : ι → ℝ} {y_δ : ι → K} {x : H}
    (hα_pos : ∀ᶠ i in l, 0 < α i) (hα_zero : Tendsto α l (𝓝 0))
    (hratio : Tendsto (fun i ↦ δ i / Real.sqrt (α i)) l (𝓝 0))
    (hnoise : ∀ᶠ i in l, ‖T x - y_δ i‖ ≤ δ i) :
    Tendsto (fun i ↦ if h : 0 < α i then T.tikhonovOp h (y_δ i) else x) l (𝓝 x) := by
  have hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hT, Submodule.bot_orthogonal_eq_top]
    trivial
  exact T.tendsto_tikhonovOp_noisy_of_mem_ker_orthogonal hα_pos hα_zero hratio hnoise hx

end Convergence

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Closed-form evaluation of `tikhonovOp` for the identity operator on `ℝ`:
`(ContinuousLinearMap.id ℝ ℝ).tikhonovOp hlam x = (1 + lam)⁻¹ * x`. -/
theorem tikhonovOp_id_real {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (ContinuousLinearMap.id ℝ ℝ).tikhonovOp hlam x = (1 + lam)⁻¹ * x := by
  refine (((ContinuousLinearMap.id ℝ ℝ).eq_tikhonovOp_iff_normal_eq hlam x
    ((1 + lam)⁻¹ * x)).mpr ?_).symm
  rw [tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_id]
  simp only [ContinuousLinearMap.id_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
  have hpos : (1 + lam) ≠ 0 := by linarith
  field_simp [hpos]

/-- Positive noisy-data convergence witness on `ℝ` for `T = ContinuousLinearMap.id ℝ ℝ` with
linear parameter choice `α(δ) = δ` and noisy data `y_δ = x + δ`. -/
theorem tendsto_tikhonovOp_id_real_linear_param (x : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ if h : 0 < δ then
        (ContinuousLinearMap.id ℝ ℝ).tikhonovOp h (x + δ) else x)
      (𝓝[>] 0) (𝓝 x) := by
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hzero : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hratio : Tendsto (fun δ : ℝ ↦ δ / Real.sqrt δ) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hsqrt.congr' ?_
    filter_upwards [hpos] with δ hδ
    exact (Real.div_sqrt (x := δ)).symm
  have hnoise : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖(ContinuousLinearMap.id ℝ ℝ) x - (x + δ)‖ ≤ δ := by
    filter_upwards [hpos] with δ hδ
    rw [ContinuousLinearMap.id_apply, show x - (x + δ) = -δ by ring, norm_neg, Real.norm_eq_abs,
      abs_of_pos hδ]
  exact (ContinuousLinearMap.id ℝ ℝ).tendsto_tikhonovOp_noisy_of_injective
    Function.injective_id hpos hzero hratio hnoise

/-- Sharpness of the hypothesis `x ∈ (ker T)ᗮ` on `EuclideanSpace ℝ (Fin 2)`: for the coordinate
projection `T(x₀, x₁) = (x₀, 0)` and `x = (0, 1) ∈ ker T`, `x ≠ 0` while
`T.tikhonovOp hlam (T x) = 0` for all `lam > 0`, so the regularized reconstructions fail to
converge to `x` as `lam → 0⁺`. -/
theorem not_tendsto_tikhonovOp_finTwo_ker :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ LinearMap.ker (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      x ≠ 0 ∧
      (∀ (lam : ℝ) (hlam : 0 < lam), T.tikhonovOp hlam (T x) = 0) ∧
      ¬ Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then T.tikhonovOp hlam (T x) else x)
        (𝓝[>] 0) (𝓝 x) := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight !₂[(1 : ℝ), 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hx_ker :
      x ∈ LinearMap.ker (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    change T x = 0
    simp [T, x]
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [x] at h1
  have hzero : ∀ (lam : ℝ) (hlam : 0 < lam), T.tikhonovOp hlam (T x) = 0 :=
    fun _ hlam ↦ T.tikhonovOp_apply_eq_zero_of_mem_ker hlam hx_ker
  refine ⟨T, x, hx_ker, hx_ne, hzero, fun hlim ↦ hx_ne ?_⟩
  have hlim0 : Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then T.tikhonovOp hlam (T x) else x)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hpos : 0 < lam := hlam
    rw [dite_eq_left hpos, hzero lam hpos]
  exact tendsto_nhds_unique hlim hlim0

/-- Sharpness of `lam → 0`: at fixed `lam = 1` for `T = ContinuousLinearMap.id ℝ ℝ` and `x = 1`,
the reconstruction error is `‖1 - T.tikhonovOp one_pos (T 1)‖ = 1 / 2` (in particular nonzero). -/
theorem norm_sub_tikhonovOp_id_real_one :
    ‖(1 : ℝ) - (ContinuousLinearMap.id ℝ ℝ).tikhonovOp one_pos
      ((ContinuousLinearMap.id ℝ ℝ) 1)‖ = 1 / 2 := by
  rw [ContinuousLinearMap.id_apply, tikhonovOp_id_real]
  norm_num

end Witnesses

end ContinuousLinearMap
