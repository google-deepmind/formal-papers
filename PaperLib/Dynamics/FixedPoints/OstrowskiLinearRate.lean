module

public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Analysis.FixedPoint.TailConvergence
import PaperLib.Dynamics.FixedPoints.OstrowskiStability

/-!
# Attracting Fixed Points and Ostrowski's Exact Linear Convergence Rate Theorem

Euclidean Jacobian matrices, attracting fixed points, R-linear root-convergence factors, and
Ostrowski's theorem on fixed-point attraction and exact linear convergence rate for continuously
differentiable maps on open subsets of `EuclideanSpace ℝ n` (following A. M. Ostrowski, *Solution
of Equations and Systems of Equations*, 2nd ed., Academic Press, 1966, Chapter 22, and
W. C. Rheinboldt, *Methods for Solving Systems of Nonlinear Equations*, 2nd ed., SIAM, 1998):

1. **Jacobian matrices, attracting fixed points, and R-factors (`namespace EuclideanSpace`,
   `namespace HasFDerivAt`)**: `jacobianMatrix`, `IsAttractingFixedPt`, and `rootConvFactor`.
2. **Ostrowski attraction and R-factor upper bound (`namespace EuclideanSpace`)**: geometric decay
   at every rate `q ∈ (ρ(J(x_*)), 1)` via `Dynamics.ostrowski_euclidean_local_linear_convergence`,
   fixed-point attraction, and
   `rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius`.
3. **Exact linear R-convergence rate via Lyapunov invariant cones (`namespace EuclideanSpace`)**:
   when `0 < (jacobianMatrix φ xStar).realSpectralRadius < 1`, invariant cones around the peripheral
   eigenspace yield orbits whose `k`-th root error converges to `ρ(J(x_*))`.
4. **Concrete `Fin 2` benchmarks (`namespace EuclideanSpace`)**: contraction `example` witness and
   unit-radius sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `EuclideanSpace.jacobianMatrix`, `EuclideanSpace.jacobianMatrix_def`,
  `EuclideanSpace.jacobianMatrix_apply`, `EuclideanSpace.toLp_jacobianMatrix_mulVec`,
  `EuclideanSpace.toEuclideanLin_jacobianMatrix`, `HasFDerivAt.jacobianMatrix_eq`.
- `EuclideanSpace.IsAttractingFixedPt`, `EuclideanSpace.isAttractingFixedPt_def`,
  `EuclideanSpace.isAttractingFixedPt_iff`, `EuclideanSpace.IsAttractingFixedPt.mem`,
  `EuclideanSpace.IsAttractingFixedPt.map_eq`, `EuclideanSpace.IsAttractingFixedPt.exists_ball`,
  `EuclideanSpace.rootConvFactor`, `EuclideanSpace.rootConvFactor_def`.
- `EuclideanSpace.exists_ball_geom_bound_of_realSpectralRadius_lt_one`,
  `EuclideanSpace.exists_ball_rootConvFactor_le_realSpectralRadius`,
  `EuclideanSpace.isAttractingFixedPt_of_realSpectralRadius_lt_one`,
  `EuclideanSpace.exists_orbit_tendsto_root_realSpectralRadius`,
  `EuclideanSpace.ostrowski_linear_convergence`,
  `EuclideanSpace.exists_ball_sSup_rootConvFactor_eq_realSpectralRadius`.
- `EuclideanSpace.not_isAttractingFixedPt_id_fin_two`.

## References

* Tommi Muller, Elina Robeva, Konstantin Usevich, *Robust Eigenvectors of Symmetric Tensors*,
  arXiv:2111.06880 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace EuclideanSpace

/-! ### 1. Euclidean Jacobian Matrices, Attracting Fixed Points, and Root-Convergence Factors -/

/-- Jacobian matrix of `φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n` at `x`, with `(i, j)`-th entry
`(fderiv ℝ φ x (EuclideanSpace.single j 1)) i`. -/
@[expose] noncomputable def jacobianMatrix {n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ φ x (EuclideanSpace.single j 1)) i

/-- Definitional expansion of `EuclideanSpace.jacobianMatrix`. -/
theorem jacobianMatrix_def {n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    jacobianMatrix φ x = Matrix.of fun i j ↦ (fderiv ℝ φ x (EuclideanSpace.single j 1)) i := rfl

@[simp, grind =]
theorem jacobianMatrix_apply {n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) (i j : n) :
    jacobianMatrix φ x i j = (fderiv ℝ φ x (EuclideanSpace.single j 1)) i := rfl

private lemma eq_sum_smul_single {n : Type*} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℝ n) :
    v = ∑ j : n, v j • EuclideanSpace.single j 1 := by
  ext i; simp [EuclideanSpace.single, Pi.single_apply]

/-- Matrix-vector action of `EuclideanSpace.jacobianMatrix` reproduces `fderiv ℝ φ x`. -/
theorem toLp_jacobianMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x v : EuclideanSpace ℝ n) :
    WithLp.toLp 2 (jacobianMatrix φ x *ᵥ v.ofLp) = fderiv ℝ φ x v := by
  conv_rhs => rw [eq_sum_smul_single v]
  rw [map_sum]; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Euclidean linear action `(jacobianMatrix φ x).toEuclideanLin v` equals `fderiv ℝ φ x v`. -/
theorem toEuclideanLin_jacobianMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x v : EuclideanSpace ℝ n) :
    (jacobianMatrix φ x).toEuclideanLin v = fderiv ℝ φ x v :=
  toLp_jacobianMatrix_mulVec φ x v

end EuclideanSpace

namespace HasFDerivAt

/-- Compute `EuclideanSpace.jacobianMatrix φ x` from a `HasFDerivAt` witness represented by `M`. -/
theorem jacobianMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n}
    {x : EuclideanSpace ℝ n} {M : Matrix n n ℝ} (hφ : HasFDerivAt φ L x)
    (hM : ∀ v : EuclideanSpace ℝ n, L v = WithLp.toLp 2 (M *ᵥ v.ofLp)) :
    EuclideanSpace.jacobianMatrix φ x = M := by
  ext i j; rw [EuclideanSpace.jacobianMatrix_apply, hφ.fderiv, hM]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

end HasFDerivAt

namespace EuclideanSpace

/-- A point `xStar` is an **attracting fixed point** of `φ` on `U` if `xStar ∈ U`,
`φ xStar = xStar`, and some ball `Metric.ball xStar ε ⊆ U` (`ε > 0`) keeps every orbit in `U` and
converging to `xStar`. -/
@[expose] def IsAttractingFixedPt {n : Type*} [Fintype n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (U : Set (EuclideanSpace ℝ n))
    (xStar : EuclideanSpace ℝ n) : Prop :=
  xStar ∈ U ∧ φ xStar = xStar ∧ ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
    ∀ x₀ ∈ Metric.ball xStar ε,
      (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧ Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar)

/-- Definitional expansion of `EuclideanSpace.IsAttractingFixedPt`. -/
theorem isAttractingFixedPt_def {n : Type*} [Fintype n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (U : Set (EuclideanSpace ℝ n))
    (xStar : EuclideanSpace ℝ n) :
    IsAttractingFixedPt φ U xStar =
      (xStar ∈ U ∧ φ xStar = xStar ∧ ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
        ∀ x₀ ∈ Metric.ball xStar ε,
          (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧ Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar)) := rfl

@[grind =]
theorem isAttractingFixedPt_iff {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} :
    IsAttractingFixedPt φ U xStar ↔
      xStar ∈ U ∧ φ xStar = xStar ∧ ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
        ∀ x₀ ∈ Metric.ball xStar ε,
          (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧ Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) := Iff.rfl

/-- An attracting fixed point on `U` belongs to `U`. -/
theorem IsAttractingFixedPt.mem {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (h : IsAttractingFixedPt φ U xStar) : xStar ∈ U := h.1

/-- An attracting fixed point is a fixed point of `φ`. -/
theorem IsAttractingFixedPt.map_eq {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (h : IsAttractingFixedPt φ U xStar) : φ xStar = xStar := h.2.1

/-- Extraction of a basin ball for `EuclideanSpace.IsAttractingFixedPt`. -/
theorem IsAttractingFixedPt.exists_ball {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (h : IsAttractingFixedPt φ U xStar) :
    ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
      ∀ x₀ ∈ Metric.ball xStar ε,
        (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧ Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) := h.2.2

/-- Root-convergence factor (R-factor) `limsup_{k → ∞} ‖φ^[k] x₀ - xStar‖ ^ (1 / k)` of the
iteration `x_{k+1} = φ(x_k)` starting from `x₀`. -/
@[expose] noncomputable def rootConvFactor {n : Type*} [Fintype n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (xStar x₀ : EuclideanSpace ℝ n) : ℝ :=
  limsup (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop

/-- Definitional expansion of `EuclideanSpace.rootConvFactor`. -/
theorem rootConvFactor_def {n : Type*} [Fintype n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (xStar x₀ : EuclideanSpace ℝ n) :
    rootConvFactor φ xStar x₀ =
      limsup (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop := rfl

/-! ### 2. Quantitative Ostrowski Attraction Bound and R-Factor Upper Bound -/

private lemma fderiv_remainder_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (xStar x : EuclideanSpace ℝ n) :
    φ x - xStar = (jacobianMatrix φ xStar).toEuclideanLin (x - xStar) +
      (φ x - xStar - fderiv ℝ φ xStar (x - xStar)) := by
  rw [toEuclideanLin_jacobianMatrix]; abel

/-- **Quantitative Ostrowski attraction bound**: if `xStar ∈ U` is a fixed point of a `C¹` map
`φ` on an open set `U` and `(jacobianMatrix φ xStar).realSpectralRadius < q < 1`, then there is an
open ball `Metric.ball xStar ε ⊆ U` (`ε > 0`) and a constant `C > 0` on which every orbit remains
in `U` and satisfies `‖φ^[k] x₀ - xStar‖ ≤ C * q ^ k * ‖x₀ - xStar‖` for all `k : ℕ`. -/
theorem exists_ball_geom_bound_of_realSpectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) {q : ℝ} (hq_gt : (jacobianMatrix φ xStar).realSpectralRadius < q)
    (hq_lt : q < 1) :
    ∃ ε > 0, ∃ C > 0, Metric.ball xStar ε ⊆ U ∧
      ∀ x₀ ∈ Metric.ball xStar ε, ∀ k : ℕ,
        φ^[k] x₀ ∈ U ∧ ‖φ^[k] x₀ - xStar‖ ≤ C * q ^ k * ‖x₀ - xStar‖ := by
  let J := jacobianMatrix φ xStar
  have hρ_nn : 0 ≤ J.realSpectralRadius := J.realSpectralRadius_nonneg
  have hq_pos : 0 < q := lt_of_le_of_lt hρ_nn hq_gt
  have hdiff : DifferentiableAt ℝ φ xStar :=
    (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hDeriv : HasFDerivAt φ J.toEuclideanLin.toContinuousLinearMap xStar := by
    convert hdiff.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun v ↦ toEuclideanLin_jacobianMatrix φ xStar v
  obtain ⟨δ, hδ_pos, C, hC_ge_one, hconv⟩ :=
    Dynamics.ostrowski_euclidean_local_linear_convergence hfix hDeriv (hq_gt.trans hq_lt)
      (sub_pos.mpr hq_gt)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  obtain ⟨δU, hδU_pos, hδU_sub⟩ := Metric.isOpen_iff.mp hU xStar hxU
  let ε : ℝ := min δ (δU / C)
  have hε_pos : 0 < ε := lt_min hδ_pos (div_pos hδU_pos hC_pos)
  have hε_le_δU : ε ≤ δU := (min_le_right _ _).trans
    ((div_le_iff₀ hC_pos).mpr (le_mul_of_one_le_right hδU_pos.le hC_ge_one))
  refine ⟨ε, hε_pos, C, hC_pos,
    fun x hx ↦ hδU_sub (Metric.ball_subset_ball hε_le_δU hx), fun x₀ hx₀ k ↦ ?_⟩
  have hx₀_δ : x₀ ∈ Metric.ball xStar δ := Metric.ball_subset_ball (min_le_left _ _) hx₀
  obtain ⟨hbound, _⟩ := hconv x₀ hx₀_δ
  have hk_bound : ‖φ^[k] x₀ - xStar‖ ≤ C * q ^ k * ‖x₀ - xStar‖ := by
    simpa [J, add_sub_cancel] using hbound k
  refine ⟨hδU_sub ?_, hk_bound⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hx₀_norm : ‖x₀ - xStar‖ < δU / C := by
    simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hx₀
  calc ‖φ^[k] x₀ - xStar‖
      ≤ C * q ^ k * ‖x₀ - xStar‖ := hk_bound
    _ ≤ C * 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hq_pos.le hq_lt.le) hC_pos.le) (norm_nonneg _)
    _ = C * ‖x₀ - xStar‖ := by ring
    _ < C * (δU / C) := mul_lt_mul_of_pos_left hx₀_norm hC_pos
    _ = δU := mul_div_cancel₀ δU hC_pos.ne'

/-- **R-linear root-convergence upper bound** under
`(jacobianMatrix φ xStar).realSpectralRadius < 1`: there is an open ball
`Metric.ball xStar ε ⊆ U` (`ε > 0`) on which every orbit remains in `U`, converges to `xStar`, has
bounded `k`-th root sequence, and satisfies
`rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius`. -/
theorem exists_ball_rootConvFactor_le_realSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ : (jacobianMatrix φ xStar).realSpectralRadius < 1) :
    ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
      ∀ x₀ ∈ Metric.ball xStar ε,
        (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧ Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) ∧
        rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius := by
  let ρ := (jacobianMatrix φ xStar).realSpectralRadius
  have hρ_nn : 0 ≤ ρ := (jacobianMatrix φ xStar).realSpectralRadius_nonneg
  let q₀ : ℝ := (ρ + 1) / 2
  have hq₀_gt : ρ < q₀ := by dsimp [q₀]; linarith
  have hq₀_lt : q₀ < 1 := by dsimp [q₀]; linarith
  have hq₀_nn : 0 ≤ q₀ := hρ_nn.trans hq₀_gt.le
  obtain ⟨ε, hε, C₀, _, hball_U, horbit₀⟩ :=
    exists_ball_geom_bound_of_realSpectralRadius_lt_one hU hxU hφ hfix hq₀_gt hq₀_lt
  refine ⟨ε, hε, hball_U, fun x₀ hx₀ ↦ ?_⟩
  have hinU : ∀ k : ℕ, φ^[k] x₀ ∈ U := fun k ↦ (horbit₀ x₀ hx₀ k).1
  have htendsto : Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (horbit₀ x₀ hx₀ k).2) ?_
    have hlim : Tendsto (fun k : ℕ ↦ (C₀ * ‖x₀ - xStar‖) * q₀ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nn hq₀_lt).const_mul
        (C₀ * ‖x₀ - xStar‖)
    exact hlim.congr fun k ↦ by ring
  have htail_geom : ∀ r' : ℝ, ρ < r' → r' < 1 →
      ∃ C > 0, ∀ k ≥ 0, ‖φ^[k] x₀ - xStar‖ ≤ C * r' ^ (k - 0) := fun r' hr'_gt hr'_lt ↦ by
    obtain ⟨ε', hε', C', hC', _, horbit'⟩ :=
      exists_ball_geom_bound_of_realSpectralRadius_lt_one hU hxU hφ hfix hr'_gt hr'_lt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htendsto.eventually (Metric.ball_mem_nhds xStar hε'))
    have hr'_pos : 0 < r' := lt_of_le_of_lt hρ_nn hr'_gt
    let C₁ : ℝ := C' * (‖φ^[N] x₀ - xStar‖ + 1) * (r' ^ N)⁻¹
    have hC₁_pos : 0 < C₁ :=
      mul_pos (mul_pos hC' (by positivity)) (inv_pos.mpr (pow_pos hr'_pos N))
    have htail : ∀ k ≥ N, ‖φ^[k] x₀ - xStar‖ ≤ C₁ * r' ^ k := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm N d, Function.iterate_add_apply, Nat.add_comm d N]
      calc ‖φ^[d] (φ^[N] x₀) - xStar‖
          ≤ C' * r' ^ d * ‖φ^[N] x₀ - xStar‖ := (horbit' (φ^[N] x₀) (hN N le_rfl) d).2
        _ ≤ C' * r' ^ d * (‖φ^[N] x₀ - xStar‖ + 1) := by gcongr; linarith
        _ = C₁ * r' ^ (N + d) := by dsimp [C₁]; rw [pow_add]; field_simp [(pow_pos hr'_pos N).ne']
    let Mpref : ℝ := (Finset.Icc 0 N).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le N)⟩
      (fun j ↦ ‖φ^[j] x₀ - xStar‖) + 1
    have hMpref_pos : 0 < Mpref := by
      have h0 := Finset.le_sup' (s := Finset.Icc 0 N) (fun j ↦ ‖φ^[j] x₀ - xStar‖)
        (Finset.left_mem_Icc.mpr (Nat.zero_le N))
      dsimp [Mpref]; linarith [norm_nonneg (φ^[0] x₀ - xStar)]
    refine ⟨max C₁ (Mpref * (r' ^ N)⁻¹), lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun k _ ↦ ?_⟩
    rw [Nat.sub_zero]
    by_cases hk : N ≤ k
    · exact (htail k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg hr'_pos.le k))
    · have hle_M : ‖φ^[k] x₀ - xStar‖ ≤ Mpref := by
        have hsup := Finset.le_sup' (s := Finset.Icc 0 N) (fun j ↦ ‖φ^[j] x₀ - xStar‖)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩)
        dsimp [Mpref]; linarith
      have h1 : 1 ≤ (r' ^ N)⁻¹ * r' ^ k := (le_inv_mul_iff₀ (pow_pos hr'_pos N)).mpr
        (by simpa using pow_le_pow_of_le_one hr'_pos.le hr'_lt.le (by omega : k ≤ N))
      exact ((by linarith : ‖φ^[k] x₀ - xStar‖ ≤ Mpref * 1).trans
        ((mul_le_mul_of_nonneg_left h1 hMpref_pos.le).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr'_pos.le k))
  obtain ⟨Cbdd, hCbdd_pos, hCbdd⟩ := htail_geom q₀ hq₀_gt hq₀_lt
  exact ⟨hinU, htendsto,
    isBoundedUnder_rpow_inv_of_tail_geom (N := 0) (fun _ _ ↦ norm_nonneg _) hCbdd_pos hq₀_nn hCbdd,
    isCoboundedUnder_rpow_inv_of_nonneg (N := 0) (fun _ _ ↦ norm_nonneg _),
    rootConvFactor_def φ xStar x₀ ▸ limsup_rpow_inv_le_of_forall_tail_geom (N := 0)
      (fun _ _ ↦ norm_nonneg _) hρ_nn hρ htail_geom⟩

/-- **Ostrowski fixed-point attraction criterion**: if `xStar ∈ U` is a fixed point of a `C¹` map
`φ` on an open set `U` and `(jacobianMatrix φ xStar).realSpectralRadius < 1`, then `xStar` is an
attracting fixed point of `φ` on `U`. -/
theorem isAttractingFixedPt_of_realSpectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ : (jacobianMatrix φ xStar).realSpectralRadius < 1) :
    IsAttractingFixedPt φ U xStar := by
  obtain ⟨ε, hε, hball_U, horbit⟩ :=
    exists_ball_rootConvFactor_le_realSpectralRadius hU hxU hφ hfix hρ
  exact ⟨hxU, hfix, ε, hε, hball_U, fun x₀ hx₀ ↦ ⟨(horbit x₀ hx₀).1, (horbit x₀ hx₀).2.1⟩⟩

/-! ### 3. Lyapunov Invariant Cones and Exact Ostrowski Linear Convergence Rate -/

private lemma tendsto_const_mul_rpow_inv {a η : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ a ^ ((1 : ℝ) / (k : ℝ)) * η) atTop (𝓝 η) := by
  have h : Tendsto (fun k : ℕ ↦ a ^ ((1 : ℝ) / (k : ℝ)) * η) atTop (𝓝 (1 * η)) := by
    rw [← Real.rpow_zero a]
    refine (tendsto_const_nhds.rpow ?_ (Or.inl ha.ne')).mul_const η
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  rwa [one_mul] at h

private lemma exists_cone_orbit_near_fixedPt {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ_pos : 0 < (jacobianMatrix φ xStar).realSpectralRadius)
    (hρ_lt : (jacobianMatrix φ xStar).realSpectralRadius < 1) {πEq πLt M : Matrix n n ℝ}
    {u₀ : n → ℝ} (hsum : πEq + πLt = 1) (hidem_lt : πLt * πLt = πLt) (hmul_lt_eq : πLt * πEq = 0)
    (hcomm_eq : jacobianMatrix φ xStar * πEq = πEq * jacobianMatrix φ xStar)
    (hcomm_lt : jacobianMatrix φ xStar * πLt = πLt * jacobianMatrix φ xStar)
    (hJlt_rad : (jacobianMatrix φ xStar * πLt).realSpectralRadius <
      (jacobianMatrix φ xStar).realSpectralRadius)
    (hMJ_eq : M * (jacobianMatrix φ xStar * πEq) = πEq)
    (hM_rad : M.realSpectralRadius ≤ (jacobianMatrix φ xStar).realSpectralRadius⁻¹)
    (hu₀_ne : u₀ ≠ 0) (hu₀_eq : πEq *ᵥ u₀ = u₀) {r ε₀ : ℝ} (hr_pos : 0 < r) (hε₀_pos : 0 < ε₀) :
    ∃ (x₀ : EuclideanSpace ℝ n) (Qeq : Matrix n n ℝ) (Kcone : ℝ),
      x₀ ∈ Metric.ball xStar r ∧ x₀ ∈ Metric.ball xStar ε₀ ∧ x₀ ≠ xStar ∧ Qeq.PosDef ∧ 0 < Kcone ∧
      ∀ k : ℕ,
        ‖φ^[k] x₀ - xStar‖ ≤ Kcone * Qeq.weightedNorm (πEq.toEuclideanLin (φ^[k] x₀ - xStar)) ∧
        0 < Qeq.weightedNorm (πEq.toEuclideanLin (φ^[k] x₀ - xStar)) := by
  let J := jacobianMatrix φ xStar
  let ρ := J.realSpectralRadius
  let qMid : ℝ := (ρ + 1) / 2
  have hqMid_gt : ρ < qMid := by dsimp [qMid]; linarith
  have hqMid_lt : qMid < 1 := by dsimp [qMid]; linarith
  have hqMid_pos : 0 < qMid := lt_trans hρ_pos hqMid_gt
  obtain ⟨εOrb, hεOrb_pos, COrb, hCOrb_pos, _, horbit_geom⟩ :=
    exists_ball_geom_bound_of_realSpectralRadius_lt_one hU hxU hφ hfix hqMid_gt hqMid_lt
  let α₀ : ℝ := (J * πLt).realSpectralRadius
  let s₀ : ℝ := (2 * α₀ + ρ) / 3
  let s₁ : ℝ := (α₀ + 2 * ρ) / 3
  have hs₀_gt : α₀ < s₀ := by dsimp [s₀]; linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_lt (J * πLt).realSpectralRadius_nonneg hs₀_gt
  have hs₀_lt_s₁ : s₀ < s₁ := by dsimp [s₀, s₁]; linarith
  have hs₁_lt_ρ : s₁ < ρ := by dsimp [s₁]; linarith
  obtain ⟨Qlt, hQlt, hQlt_con⟩ :=
    Matrix.exists_posDef_weightedNorm_contraction (J * πLt) hs₀_gt hs₀_pos
  obtain ⟨Qeq, hQeq, hQeq_exp⟩ := Matrix.exists_posDef_weightedNorm_expansion_on_proj hMJ_eq
    hcomm_eq hρ_pos (lt_trans hs₀_pos hs₀_lt_s₁) hs₁_lt_ρ hM_rad
  obtain ⟨mLt, _, hmLt_pos, _, hQlt_bds⟩ := hQlt.exists_weightedNorm_bounds
  obtain ⟨mEq, _, hmEq_pos, _, hQeq_bds⟩ := hQeq.exists_weightedNorm_bounds
  let Kcone : ℝ := mEq⁻¹ + mLt⁻¹
  have hKcone_pos : 0 < Kcone := add_pos (inv_pos.mpr hmEq_pos) (inv_pos.mpr hmLt_pos)
  have hnorm_le_cone : ∀ z : EuclideanSpace ℝ n,
      Qlt.weightedNorm (πLt.toEuclideanLin z) ≤ Qeq.weightedNorm (πEq.toEuclideanLin z) →
      ‖z‖ ≤ Kcone * Qeq.weightedNorm (πEq.toEuclideanLin z) := fun z hcone ↦ by
    have hz_split : z = πEq.toEuclideanLin z + πLt.toEuclideanLin z := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using congrArg (· *ᵥ z.ofLp) hsum.symm
    have h1 : ‖πEq.toEuclideanLin z‖ ≤ mEq⁻¹ * Qeq.weightedNorm (πEq.toEuclideanLin z) :=
      (le_inv_mul_iff₀ hmEq_pos).mpr (hQeq_bds (πEq.toEuclideanLin z)).1
    have h2 : ‖πLt.toEuclideanLin z‖ ≤ mLt⁻¹ * Qeq.weightedNorm (πEq.toEuclideanLin z) :=
      ((le_inv_mul_iff₀ hmLt_pos).mpr (hQlt_bds (πLt.toEuclideanLin z)).1).trans
        (mul_le_mul_of_nonneg_left hcone (inv_nonneg.mpr hmLt_pos.le))
    exact (congrArg norm hz_split).trans_le
      ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [Kcone]; ring)))
  obtain ⟨Llt, hLlt_pos, hQlt_π_le⟩ := hQlt.exists_weightedNorm_toEuclideanLin_le πLt
  obtain ⟨Leq, _, hQeq_π_le⟩ := hQeq.exists_weightedNorm_toEuclideanLin_le πEq
  let Lπ : ℝ := max Llt Leq
  have hLπ_pos : 0 < Lπ := lt_of_lt_of_le hLlt_pos (le_max_left _ _)
  let γ : ℝ := (s₁ - s₀) / 3
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt_s₁ : γ < s₁ := by dsimp [γ]; linarith
  let η₀ : ℝ := γ / (Lπ * Kcone)
  have hη₀_pos : 0 < η₀ := div_pos hγ_pos (mul_pos hLπ_pos hKcone_pos)
  have hdiff : DifferentiableAt ℝ φ xStar :=
    (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hdiff.hasFDerivAt.isLittleO.bound hη₀_pos)
  let rad : ℝ := min (min r ε₀) (min εOrb (δ₁ / (COrb + 1)))
  have hrad_pos : 0 < rad :=
    lt_min (lt_min hr_pos hε₀_pos) (lt_min hεOrb_pos (div_pos hδ₁_pos (by positivity)))
  let u₀Lp : EuclideanSpace ℝ n := WithLp.toLp 2 u₀
  have hu₀Lp_pos : 0 < ‖u₀Lp‖ := norm_pos_iff.mpr fun h0 ↦ hu₀_ne (congrArg WithLp.ofLp h0)
  let t : ℝ := rad / (2 * ‖u₀Lp‖)
  have ht_pos : 0 < t := div_pos hrad_pos (mul_pos zero_lt_two hu₀Lp_pos)
  let x₀ : EuclideanSpace ℝ n := xStar + t • u₀Lp
  have hx₀_sub : x₀ - xStar = t • u₀Lp := add_sub_cancel_left xStar _
  have hx₀_norm : ‖x₀ - xStar‖ = rad / 2 := by
    rw [hx₀_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp [t]; field_simp [hu₀Lp_pos.ne']
  have hx₀_lt_rad : ‖x₀ - xStar‖ < rad := by rw [hx₀_norm]; linarith
  have hx₀_ball_r : x₀ ∈ Metric.ball xStar r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₀_lt_rad.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_ball_ε₀ : x₀ ∈ Metric.ball xStar ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₀_lt_rad.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_ball_εOrb : x₀ ∈ Metric.ball xStar εOrb := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₀_lt_rad.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₀_ne : x₀ ≠ xStar := fun heq ↦ by
    have h0 : ‖x₀ - xStar‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith [hx₀_norm, hrad_pos]
  have horbit_in_δ₁ : ∀ k : ℕ, ‖φ^[k] x₀ - xStar‖ < δ₁ := fun k ↦ by
    have hpow_le : qMid ^ k ≤ 1 := pow_le_one₀ hqMid_pos.le hqMid_lt.le
    have hlt_div : ‖x₀ - xStar‖ < δ₁ / (COrb + 1) :=
      hx₀_lt_rad.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖φ^[k] x₀ - xStar‖
        ≤ COrb * qMid ^ k * ‖x₀ - xStar‖ := (horbit_geom x₀ hx₀_ball_εOrb k).2
      _ ≤ COrb * 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le hCOrb_pos.le) (norm_nonneg _)
      _ ≤ (COrb + 1) * ‖x₀ - xStar‖ := by nlinarith [norm_nonneg (x₀ - xStar)]
      _ < (COrb + 1) * (δ₁ / (COrb + 1)) := mul_lt_mul_of_pos_left hlt_div (by positivity)
      _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
  have horbit_cone : ∀ k : ℕ,
      Qlt.weightedNorm (πLt.toEuclideanLin (φ^[k] x₀ - xStar)) ≤
        Qeq.weightedNorm (πEq.toEuclideanLin (φ^[k] x₀ - xStar)) ∧
      0 < Qeq.weightedNorm (πEq.toEuclideanLin (φ^[k] x₀ - xStar)) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have hz0 : (x₀ - xStar).ofLp = t • u₀ := congrArg WithLp.ofLp hx₀_sub
      have hlt0 : πLt.toEuclideanLin (x₀ - xStar) = 0 := by
        apply WithLp.ofLp_injective 2; change πLt *ᵥ (x₀ - xStar).ofLp = 0
        rw [hz0, Matrix.mulVec_smul, ← hu₀_eq, Matrix.mulVec_mulVec, hmul_lt_eq,
          Matrix.zero_mulVec, smul_zero]
      have heq0 : πEq.toEuclideanLin (x₀ - xStar) = t • u₀Lp := by
        apply WithLp.ofLp_injective 2; change πEq *ᵥ (x₀ - xStar).ofLp = t • u₀
        rw [hz0, Matrix.mulVec_smul, hu₀_eq]
      rw [hlt0, Matrix.weightedNorm_zero, heq0]
      exact ⟨Qeq.weightedNorm_nonneg _,
        Matrix.weightedNorm_pos_of_posDef hQeq
          (smul_ne_zero ht_pos.ne' (norm_pos_iff.mp hu₀Lp_pos))⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let x := φ^[k] x₀
      let z := x - xStar
      let rVec : EuclideanSpace ℝ n := φ x - xStar - fderiv ℝ φ xStar z
      have hr_norm : ‖rVec‖ ≤ η₀ * ‖z‖ := by
        simpa [rVec, z, hfix] using hδ₁ x (by
          rw [Metric.mem_ball, dist_eq_norm]; exact horbit_in_δ₁ k)
      have hrem_mul : Lπ * ‖rVec‖ ≤ γ * Qeq.weightedNorm (πEq.toEuclideanLin z) :=
        (mul_le_mul_of_nonneg_left hr_norm hLπ_pos.le).trans
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hnorm_le_cone z ih.1) hη₀_pos.le) hLπ_pos.le).trans_eq
            (by dsimp [η₀]; field_simp [hLπ_pos.ne', hKcone_pos.ne']))
      have hrem_lt : Qlt.weightedNorm (πLt.toEuclideanLin rVec) ≤
          γ * Qeq.weightedNorm (πEq.toEuclideanLin z) :=
        ((hQlt_π_le rVec).trans
          (mul_le_mul_of_nonneg_right (le_max_left Llt Leq) (norm_nonneg rVec))).trans hrem_mul
      have hrem_eq : Qeq.weightedNorm (πEq.toEuclideanLin rVec) ≤
          γ * Qeq.weightedNorm (πEq.toEuclideanLin z) :=
        ((hQeq_π_le rVec).trans
          (mul_le_mul_of_nonneg_right (le_max_right Llt Leq) (norm_nonneg rVec))).trans hrem_mul
      have hdecomp := fderiv_remainder_decomp φ xStar x
      have hlt_bound : Qlt.weightedNorm (πLt.toEuclideanLin (φ x - xStar)) ≤
          (s₀ + γ) * Qeq.weightedNorm (πEq.toEuclideanLin z) := by
        have hπLt_J : πLt.toEuclideanLin (J.toEuclideanLin z) =
            (J * πLt).toEuclideanLin (πLt.toEuclideanLin z) := by
          apply WithLp.ofLp_injective 2
          change πLt *ᵥ (J *ᵥ z.ofLp) = (J * πLt) *ᵥ (πLt *ᵥ z.ofLp)
          have hm : πLt * J = (J * πLt) * πLt := by
            change πLt * jacobianMatrix φ xStar = (jacobianMatrix φ xStar * πLt) * πLt
            rw [← hcomm_lt, Matrix.mul_assoc, hidem_lt]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
        rw [hdecomp, map_add, hπLt_J]
        exact (Matrix.weightedNorm_add_le_of_posSemidef hQlt.posSemidef _ _).trans
          ((add_le_add (hQlt_con _) hrem_lt).trans
            ((add_le_add (mul_le_mul_of_nonneg_left ih.1 hs₀_pos.le) le_rfl).trans_eq (by ring)))
      have heq_lower : (s₁ - γ) * Qeq.weightedNorm (πEq.toEuclideanLin z) ≤
          Qeq.weightedNorm (πEq.toEuclideanLin (φ x - xStar)) := by
        have hsub := Matrix.weightedNorm_le_add_sub_of_posSemidef hQeq.posSemidef
          (πEq.toEuclideanLin (φ x - xStar)) (πEq.toEuclideanLin (J.toEuclideanLin z))
        have hdiff_eq : πEq.toEuclideanLin (φ x - xStar) -
            πEq.toEuclideanLin (J.toEuclideanLin z) = πEq.toEuclideanLin rVec := by
          rw [hdecomp, map_add, add_sub_cancel_left]
        rw [hdiff_eq] at hsub; linarith [hQeq_exp z]
      have hs_le : s₀ + γ ≤ s₁ - γ := by dsimp [γ]; linarith
      exact ⟨hlt_bound.trans ((mul_le_mul_of_nonneg_right hs_le (Qeq.weightedNorm_nonneg _)).trans
          heq_lower), lt_of_lt_of_le (mul_pos (sub_pos.mpr hγ_lt_s₁) ih.2) heq_lower⟩
  exact ⟨x₀, Qeq, Kcone, hx₀_ball_r, hx₀_ball_ε₀, hx₀_ne, hQeq, hKcone_pos,
    fun k ↦ ⟨hnorm_le_cone _ (horbit_cone k).1, (horbit_cone k).2⟩⟩

/-- **Existence of orbits with exact R-linear convergence rate `ρ(J(x_*))`** when
`0 < (jacobianMatrix φ xStar).realSpectralRadius < 1`: inside every arbitrarily small ball
`Metric.ball xStar r` (`0 < r`), there exists an initial point `x₀ ≠ xStar` whose orbit stays in
`U`, converges to `xStar`, and satisfies `‖φ^[k] x₀ - xStar‖ ^ (1 / k) → ρ(J(x_*))` as `k → ∞`
(in particular `rootConvFactor φ xStar x₀ = ρ(J(x_*))`). -/
theorem exists_orbit_tendsto_root_realSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ_pos : 0 < (jacobianMatrix φ xStar).realSpectralRadius)
    (hρ_lt : (jacobianMatrix φ xStar).realSpectralRadius < 1) {r : ℝ} (hr_pos : 0 < r) :
    ∃ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar ∧ (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧
      Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop
        (𝓝 (jacobianMatrix φ xStar).realSpectralRadius) ∧
      rootConvFactor φ xStar x₀ = (jacobianMatrix φ xStar).realSpectralRadius := by
  let J := jacobianMatrix φ xStar
  let ρ := J.realSpectralRadius
  obtain ⟨ε₀, hε₀_pos, _, hall_upper⟩ :=
    exists_ball_rootConvFactor_le_realSpectralRadius hU hxU hφ hfix hρ_lt
  obtain ⟨πEq, πLt, M, u₀, hsum, _, hidem_lt, _, hmul_lt_eq, hcomm_eq, hcomm_lt, hJlt_rad,
    hMJ_eq, hM_rad, hu₀_ne, hu₀_eq⟩ := J.exists_realSpectralRadius_splitting hρ_pos
  obtain ⟨x₀, Qeq, Kcone, hx₀_ball_r, hx₀_ball_ε₀, hx₀_ne, hQeq, hKcone_pos, horbit_cone⟩ :=
    exists_cone_orbit_near_fixedPt hU hxU hφ hfix hρ_pos hρ_lt hsum hidem_lt hmul_lt_eq
      hcomm_eq hcomm_lt hJlt_rad hMJ_eq hM_rad hu₀_ne hu₀_eq hr_pos hε₀_pos
  obtain ⟨hinU, htendsto, hbdd, _, hrcf_le⟩ := hall_upper x₀ hx₀_ball_ε₀
  obtain ⟨_, MEq, hmEq_pos, hmMEq, hQeq_bds⟩ := hQeq.exists_weightedNorm_bounds
  have hMEq_pos : 0 < MEq := lt_of_lt_of_le hmEq_pos hmMEq
  have hdiff : DifferentiableAt ℝ φ xStar :=
    (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)⟩
  have hcobdd_below : IsCoboundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) := hbdd.isCobounded_ge
  have hρ_le_liminf : ρ ≤ liminf (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun η hη_lt ↦ ?_
    rcases le_or_gt η 0 with hη_le | hη_pos
    · exact hη_le.trans (le_liminf_of_le hcobdd_below
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    · let η₁ : ℝ := (η + ρ) / 2
      have hη₁_gt : η < η₁ := by dsimp [η₁]; linarith
      have hη₁_lt : η₁ < ρ := by dsimp [η₁]; linarith
      let η₂ : ℝ := (η + η₁) / 2
      have hη₂_gt : η < η₂ := by dsimp [η₂]; linarith
      have hη₂_lt : η₂ < η₁ := by dsimp [η₂]; linarith
      have hη₂_pos : 0 < η₂ := lt_trans hη_pos hη₂_gt
      obtain ⟨Qη, hQη, hQη_exp⟩ := Matrix.exists_posDef_weightedNorm_expansion_on_proj hMJ_eq
        hcomm_eq hρ_pos (lt_trans hη_pos hη₁_gt) hη₁_lt hM_rad
      obtain ⟨mη, _, hmη_pos, _, hQη_bds⟩ := hQη.exists_weightedNorm_bounds
      obtain ⟨Lη, hLη_pos, hQη_π_le⟩ := hQη.exists_weightedNorm_toEuclideanLin_le πEq
      have hQeq_le_Qη : ∀ v : EuclideanSpace ℝ n,
          Qeq.weightedNorm v ≤ (MEq / mη) * Qη.weightedNorm v := fun v ↦
        (hQeq_bds v).2.trans
          ((by field_simp [hmη_pos.ne'] : MEq * ‖v‖ = (MEq / mη) * (mη * ‖v‖)).trans_le
            (mul_le_mul_of_nonneg_left (hQη_bds v).1 (div_nonneg hMEq_pos.le hmη_pos.le)))
      let Kη : ℝ := Kcone * (MEq / mη)
      have hKη_pos : 0 < Kη := mul_pos hKcone_pos (div_pos hMEq_pos hmη_pos)
      let cη : ℝ := (η₁ - η₂) / (Lη * Kη)
      have hcη_pos : 0 < cη := div_pos (sub_pos.mpr hη₂_lt) (mul_pos hLη_pos hKη_pos)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
        Metric.eventually_nhds_iff_ball.mp (hdiff.hasFDerivAt.isLittleO.bound hcη_pos)
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (htendsto.eventually (Metric.ball_mem_nhds xStar hδ₂_pos))
      have hstep_η : ∀ k ≥ N,
          η₂ * Qη.weightedNorm (πEq.toEuclideanLin (φ^[k] x₀ - xStar)) ≤
            Qη.weightedNorm (πEq.toEuclideanLin (φ^[k + 1] x₀ - xStar)) := fun k hk ↦ by
        rw [Function.iterate_succ_apply']
        let x := φ^[k] x₀
        let z := x - xStar
        let rVec : EuclideanSpace ℝ n := φ x - xStar - fderiv ℝ φ xStar z
        have hr_norm : ‖rVec‖ ≤ cη * ‖z‖ := by simpa [rVec, z, hfix] using hδ₂ x (hN k hk)
        have hz_le_Qη : ‖z‖ ≤ Kη * Qη.weightedNorm (πEq.toEuclideanLin z) := by
          calc ‖z‖ ≤ Kcone * Qeq.weightedNorm (πEq.toEuclideanLin z) := (horbit_cone k).1
            _ ≤ Kcone * ((MEq / mη) * Qη.weightedNorm (πEq.toEuclideanLin z)) :=
                mul_le_mul_of_nonneg_left (hQeq_le_Qη (πEq.toEuclideanLin z)) hKcone_pos.le
            _ = Kη * Qη.weightedNorm (πEq.toEuclideanLin z) := by dsimp [Kη]; ring
        have hrem_η : Qη.weightedNorm (πEq.toEuclideanLin rVec) ≤
            (η₁ - η₂) * Qη.weightedNorm (πEq.toEuclideanLin z) :=
          (hQη_π_le rVec).trans ((mul_le_mul_of_nonneg_left hr_norm hLη_pos.le).trans
            ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le_Qη hcη_pos.le)
              hLη_pos.le).trans_eq (by dsimp [cη]; field_simp [hLη_pos.ne', hKη_pos.ne'])))
        have hsub := Matrix.weightedNorm_le_add_sub_of_posSemidef hQη.posSemidef
          (πEq.toEuclideanLin (φ x - xStar)) (πEq.toEuclideanLin (J.toEuclideanLin z))
        have hdiff_eq : πEq.toEuclideanLin (φ x - xStar) -
            πEq.toEuclideanLin (J.toEuclideanLin z) = πEq.toEuclideanLin rVec := by
          rw [fderiv_remainder_decomp φ xStar x, map_add, add_sub_cancel_left]
        rw [hdiff_eq] at hsub; linarith [hQη_exp z]
      have hpow_η : ∀ d : ℕ,
          η₂ ^ d * Qη.weightedNorm (πEq.toEuclideanLin (φ^[N] x₀ - xStar)) ≤
            Qη.weightedNorm (πEq.toEuclideanLin (φ^[N + d] x₀ - xStar)) := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          exact ((by rw [pow_succ']; ring :
              η₂ ^ (d + 1) * Qη.weightedNorm (πEq.toEuclideanLin (φ^[N] x₀ - xStar)) =
                η₂ * (η₂ ^ d * Qη.weightedNorm (πEq.toEuclideanLin (φ^[N] x₀ - xStar)))).trans_le
            (mul_le_mul_of_nonneg_left ih hη₂_pos.le)).trans
              (hstep_η (N + d) (Nat.le_add_right N d))
      have hvN_ne : πEq.toEuclideanLin (φ^[N] x₀ - xStar) ≠ 0 := fun h0 ↦
        lt_irrefl 0 ((h0 ▸ (horbit_cone N).2).trans_eq Qeq.weightedNorm_zero)
      let a : ℝ := Qη.weightedNorm (πEq.toEuclideanLin (φ^[N] x₀ - xStar)) / (Lη * η₂ ^ N)
      have ha_pos : 0 < a :=
        div_pos (Matrix.weightedNorm_pos_of_posDef hQη hvN_ne) (mul_pos hLη_pos (pow_pos hη₂_pos N))
      have hnorm_lower : ∀ k ≥ N, a * η₂ ^ k ≤ ‖φ^[k] x₀ - xStar‖ := fun k hk ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        have heq_a : a * η₂ ^ (N + d) =
            (η₂ ^ d * Qη.weightedNorm (πEq.toEuclideanLin (φ^[N] x₀ - xStar))) / Lη := by
          dsimp [a]; rw [pow_add]; field_simp [hLη_pos.ne', (pow_pos hη₂_pos N).ne']
        exact heq_a.trans_le
          ((div_le_iff₀' hLη_pos).mpr ((hpow_η d).trans (hQη_π_le (φ^[N + d] x₀ - xStar))))
      have hev : ∀ᶠ k : ℕ in atTop, η ≤ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ)) := by
        filter_upwards [eventually_ge_atTop (max N 1),
          (tendsto_order.mp (tendsto_const_mul_rpow_inv (η := η₂) ha_pos)).1 η hη₂_gt]
          with k hk hk_gt
        have hkN : N ≤ k := (le_max_left N 1).trans hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hk)
        have hrpow : (a * η₂ ^ k) ^ ((1 : ℝ) / (k : ℝ)) ≤
            ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg ha_pos.le (pow_nonneg hη₂_pos.le k))
            (hnorm_lower k hkN) (one_div_nonneg.mpr hk_pos.le)
        rw [Real.mul_rpow ha_pos.le (pow_nonneg hη₂_pos.le k), ← Real.rpow_natCast η₂ k,
          ← Real.rpow_mul hη₂_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow
        exact hk_gt.le.trans hrpow
      exact le_liminf_of_le hcobdd_below hev
  have hroot_tendsto : Tendsto (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop
      (𝓝 ρ) :=
    tendsto_of_le_liminf_of_limsup_le hρ_le_liminf (by rwa [← rootConvFactor_def]) hbdd hbdd_below
  exact ⟨x₀, hx₀_ball_r, hx₀_ne, hinU, htendsto, hroot_tendsto,
    (rootConvFactor_def φ xStar x₀).trans hroot_tendsto.limsup_eq⟩

/-- **Ostrowski's linear convergence theorem**: if `xStar ∈ U` is a fixed point of a `C¹` map `φ`
on an open set `U ⊆ EuclideanSpace ℝ n` and `0 < (jacobianMatrix φ xStar).realSpectralRadius < 1`,
then `xStar` is an attracting fixed point with exact linear R-convergence rate
`(jacobianMatrix φ xStar).realSpectralRadius ∈ (0, 1)`: there exists `ε > 0` with
`Metric.ball xStar ε ⊆ U` such that
1. every trajectory starting in `Metric.ball xStar ε` stays in `U`, converges to `xStar`, and has
   `rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius`;
2. every sub-ball `Metric.ball xStar r` (`0 < r ≤ ε`) contains `x₀ ≠ xStar` whose `k`-th root error
   `‖φ^[k] x₀ - xStar‖ ^ (1 / k)` converges to `(jacobianMatrix φ xStar).realSpectralRadius`;
3. `sSup (rootConvFactor φ xStar '' Metric.ball xStar ε) =
   (jacobianMatrix φ xStar).realSpectralRadius`. -/
theorem ostrowski_linear_convergence {n : Type*} [Fintype n] [DecidableEq n]
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ_pos : 0 < (jacobianMatrix φ xStar).realSpectralRadius)
    (hρ_lt : (jacobianMatrix φ xStar).realSpectralRadius < 1) :
    ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
      (∀ x₀ ∈ Metric.ball xStar ε, (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧
        Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) ∧
        rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius) ∧
      (∀ r : ℝ, 0 < r → r ≤ ε → ∃ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar ∧
        Tendsto (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop
          (𝓝 (jacobianMatrix φ xStar).realSpectralRadius)) ∧
      sSup (rootConvFactor φ xStar '' Metric.ball xStar ε) =
        (jacobianMatrix φ xStar).realSpectralRadius := by
  let ρ := (jacobianMatrix φ xStar).realSpectralRadius
  obtain ⟨ε, hε_pos, hball_U, hall_upper⟩ :=
    exists_ball_rootConvFactor_le_realSpectralRadius hU hxU hφ hfix hρ_lt
  refine ⟨ε, hε_pos, hball_U,
    fun x₀ hx₀ ↦ ⟨(hall_upper x₀ hx₀).1, (hall_upper x₀ hx₀).2.1, (hall_upper x₀ hx₀).2.2.2.2⟩,
    fun r hr_pos _ ↦ ?_, ?_⟩
  · obtain ⟨x₀, hx₀_mem, hx₀_ne, _, _, hx₀_lim, _⟩ :=
      exists_orbit_tendsto_root_realSpectralRadius hU hxU hφ hfix hρ_pos hρ_lt hr_pos
    exact ⟨x₀, hx₀_mem, hx₀_ne, hx₀_lim⟩
  · obtain ⟨x₀, hx₀_mem, _, _, _, _, hx₀_rcf⟩ :=
      exists_orbit_tendsto_root_realSpectralRadius hU hxU hφ hfix hρ_pos hρ_lt hε_pos
    refine le_antisymm
      (csSup_le ⟨_, ⟨x₀, hx₀_mem, rfl⟩⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact (hall_upper y hy).2.2.2.2)) ?_
    rw [← hx₀_rcf]
    exact le_csSup ⟨ρ, by rintro _ ⟨y, hy, rfl⟩; exact (hall_upper y hy).2.2.2.2⟩ ⟨x₀, hx₀_mem, rfl⟩

/-- **Supremum R-convergence rate identity** when
`0 < (jacobianMatrix φ xStar).realSpectralRadius < 1`: on a sufficiently small ball
`Metric.ball xStar ε ⊆ U` (`ε > 0`), the supremum of `rootConvFactor φ xStar` over
`Metric.ball xStar ε` equals `(jacobianMatrix φ xStar).realSpectralRadius`. -/
theorem exists_ball_sSup_rootConvFactor_eq_realSpectralRadius {n : Type*} [Fintype n]
    [DecidableEq n] {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {U : Set (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hfix : φ xStar = xStar) (hρ_pos : 0 < (jacobianMatrix φ xStar).realSpectralRadius)
    (hρ_lt : (jacobianMatrix φ xStar).realSpectralRadius < 1) :
    ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
      sSup (rootConvFactor φ xStar '' Metric.ball xStar ε) =
        (jacobianMatrix φ xStar).realSpectralRadius := by
  obtain ⟨ε, hε_pos, hball_U, _, _, hsSup⟩ :=
    ostrowski_linear_convergence hU hxU hφ hfix hρ_pos hρ_lt
  exact ⟨ε, hε_pos, hball_U, hsSup⟩

/-! ### 4. Concrete Benchmarks and Unit-Radius Sharpness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete benchmark on `EuclideanSpace ℝ (Fin 2)`: the contraction `φ(x) = (1 / 2 : ℝ) • x` on
`Set.univ` has `jacobianMatrix φ 0 = (1 / 2 : ℝ) • 1`, real spectral radius `1 / 2 ∈ (0, 1)`,
attracting fixed point `0`, and exact linear convergence factor `1 / 2`. -/
example :
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    jacobianMatrix φ 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (jacobianMatrix φ 0).realSpectralRadius = 1 / 2 ∧ IsAttractingFixedPt φ Set.univ 0 ∧
      ∃ ε > 0, sSup (rootConvFactor φ 0 '' Metric.ball 0 ε) = 1 / 2 := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
  have hderiv : HasFDerivAt φ ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      0 := (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).const_smul (1 / 2 : ℝ)
  have hjac : jacobianMatrix φ 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    hderiv.jacobianMatrix_eq fun v ↦ by ext i; simp [Matrix.smul_mulVec]
  have hrad : (jacobianMatrix φ 0).realSpectralRadius = 1 / 2 := by
    rw [hjac, Matrix.realSpectralRadius_smul, Matrix.realSpectralRadius_one]; norm_num
  have hφ_c1 : ContDiffOn ℝ 1 φ Set.univ := (contDiff_id.const_smul (1 / 2 : ℝ)).contDiffOn
  have hfix : φ 0 = 0 := smul_zero (1 / 2 : ℝ)
  have hρ_pos : 0 < (jacobianMatrix φ 0).realSpectralRadius := by rw [hrad]; norm_num
  have hρ_lt : (jacobianMatrix φ 0).realSpectralRadius < 1 := by rw [hrad]; norm_num
  obtain ⟨ε, hε_pos, _, hsSup⟩ :=
    exists_ball_sSup_rootConvFactor_eq_realSpectralRadius isOpen_univ (Set.mem_univ 0) hφ_c1 hfix
      hρ_pos hρ_lt
  exact ⟨hjac, hrad,
    isAttractingFixedPt_of_realSpectralRadius_lt_one isOpen_univ (Set.mem_univ 0) hφ_c1 hfix hρ_lt,
    ε, hε_pos, hsSup.trans hrad⟩

/-- Boundary sharpness on `EuclideanSpace ℝ (Fin 2)`: the identity map `φ = id` is smooth on
`Set.univ` with fixed point `0` and `(jacobianMatrix id 0).realSpectralRadius = 1`, yet `0` is not
an attracting fixed point (showing `(jacobianMatrix φ xStar).realSpectralRadius < 1` cannot be
relaxed to `≤ 1`). -/
theorem not_isAttractingFixedPt_id_fin_two :
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    (jacobianMatrix φ 0).realSpectralRadius = 1 ∧ ¬ IsAttractingFixedPt φ Set.univ 0 := by
  dsimp only
  have hjac : jacobianMatrix (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 = 1 :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).jacobianMatrix_eq fun v ↦ by ext i; simp
  refine ⟨by rw [hjac, Matrix.realSpectralRadius_one], fun hattr ↦ ?_⟩
  obtain ⟨ε, hε_pos, _, horbit⟩ := hattr.exists_ball
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : EuclideanSpace ℝ (Fin 2) := (ε / 2) • e₀
  have hx₀_norm : ‖x₀‖ = ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos), he₀_norm, mul_one]
  have hx₀_ball : x₀ ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; linarith
  have hlim := (horbit x₀ hx₀_ball).2
  simp only [Function.iterate_id, id_eq] at hlim
  have heq : x₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [heq, norm_zero] at hx₀_norm; linarith

end EuclideanSpace
