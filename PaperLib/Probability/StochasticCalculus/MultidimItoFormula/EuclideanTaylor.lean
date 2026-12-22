module

public import PaperLib.Probability.Control.ExitTimeVerification
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Euclidean Taylor Bounds, Pathwise Multidimensional Itô, and Chain-Rule Integrability

Foundation layer for finite-dimensional Euclidean stochastic calculus on `EuclideanSpace ℝ (Fin d)`
relative to raw filtrations `ℱ` (without right-continuity or null-completion assumptions):

1. **Euclidean gradient/Hessian/Laplacian trace identities and uniform Taylor remainder**:
   `ProbabilityTheory.gradient_apply_single`,
   `ProbabilityTheory.laplacian_eq_sum_diag_hessianMatrix`,
   `ProbabilityTheory.laplacian_eq_matrixTrace_hessianMatrix`,
   `ProbabilityTheory.exists_pos_euclidean_taylor_bound_on_closedBall`.
2. **Deterministic multidimensional Föllmer–Itô formula**:
   `ProbabilityTheory.tendsto_leftItoSum_euclidean_comp_of_cross_zero`.
3. **Predictable regularization and Euclidean chain-rule local Brownian integrability**:
   `MeasureTheory.Adapted.isStronglyPredictable_of_continuous`,
   `ProbabilityTheory.locallyBrownianIntegrable_gradient_euclidean_mul`,
   `ProbabilityTheory.locallyBrownianIntegrable_gradient_euclidean_mul_Iic`,
   `ProbabilityTheory.locallyBrownianIntegrable_gradient_euclidean_mul_on`.

## Main declarations

* `MeasureTheory.Adapted.isStronglyPredictable_of_continuous`
* `ProbabilityTheory`: `gradient_apply_single`, `laplacian_eq_sum_diag_hessianMatrix`,
  `laplacian_eq_matrixTrace_hessianMatrix`, `exists_pos_euclidean_taylor_bound_on_closedBall`,
  `tendsto_leftItoSum_euclidean_comp_of_cross_zero`,
  `locallyBrownianIntegrable_gradient_euclidean_mul`,
  `locallyBrownianIntegrable_gradient_euclidean_mul_Iic`,
  `locallyBrownianIntegrable_gradient_euclidean_mul_on`.

## References

* Tim Johnston, Sotirios Sabanis, *A Tamed Euler Scheme for SDEs with Non-Locally Integrable
  Drift Coefficient*, arXiv:2408.08118 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace Laplacian TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology Gradient RealInnerProductSpace Matrix

/-! ### Euclidean Hessian trace, uniform Taylor remainder, and deterministic Föllmer–Itô -/

section EuclideanTaylorAndPathwiseIto

namespace ProbabilityTheory

/-- Coordinate evaluation of the Euclidean gradient: `(∇ F x) i` equals the directional Fréchet
derivative along `EuclideanSpace.single i 1`, unconditionally on regularity. -/
theorem gradient_apply_single {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∇ F x i = fderiv ℝ F x (EuclideanSpace.single i 1) := by
  have h1 : ⟪∇ F x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ F x (EuclideanSpace.single i 1) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h1
  simpa using h1

/-- The basis-free Laplacian `Δ F x` (`Laplacian.laplacian F x`) on `EuclideanSpace ℝ (Fin d)`
equals the diagonal sum `∑ i : Fin d, hessianMatrix F x i i` unconditionally. -/
theorem laplacian_eq_sum_diag_hessianMatrix {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ F x = ∑ i : Fin d, hessianMatrix F x i i := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, hessianMatrix_apply]
  rfl

/-- The basis-free Laplacian `Δ F x` (`Laplacian.laplacian F x`) on `EuclideanSpace ℝ (Fin d)`
equals `Matrix.trace (hessianMatrix F x)` unconditionally. -/
theorem laplacian_eq_matrixTrace_hessianMatrix {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ F x = Matrix.trace (hessianMatrix F x) :=
  laplacian_eq_sum_diag_hessianMatrix F x

private lemma second_order_lagrange_zero_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ ξ ∈ Icc (0 : ℝ) 1,
      φ 1 - φ 0 - deriv φ 0 - (1 / 2) * deriv (deriv φ) 0 =
        (1 / 2) * (deriv (deriv φ) ξ - deriv (deriv φ) 0) := by
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hφ.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) φ (Set.uIcc 0 1))
  have htaylor : taylorWithinEval φ 1 (Set.uIcc 0 1) 0 1 = φ 0 + deriv φ 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul, sub_zero]
    rw [((hφ.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hne 0 left_mem_uIcc)]; ring
  rw [htaylor] at hrem
  change φ 1 - (φ 0 + deriv φ 0) =
    iteratedDeriv 2 φ ξ * (1 - 0) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  rw [uIoo_of_lt zero_lt_one] at hξ
  exact ⟨ξ, Ioo_subset_Icc_self hξ, by linarith⟩

/-- **Uniform Euclidean second-order Taylor remainder on compact closed balls**: for any
`F : EuclideanSpace ℝ (Fin d) → ℝ` of class `C²`, any radius `R : ℝ`, and any `ε > 0`, there
exists `δ > 0` such that all `x, y ∈ Metric.closedBall 0 R` with `‖y - x‖ < δ` satisfy the
quadratic remainder bound `≤ ε * ‖y - x‖ ^ 2`. -/
theorem exists_pos_euclidean_taylor_bound_on_closedBall {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖y - x‖ < δ →
      |F y - F x - ⟪∇ F x, y - x⟫_ℝ -
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          hessianMatrix F x i j * (y i - x i) * (y j - x j)| ≤
        ε * ‖y - x‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ F)
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hH_cont : Continuous H := hF1.continuous_fderiv one_ne_zero
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hH_cont.continuousOn) (2 * ε) (by positivity)
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ x + θ • v
  let φ : ℝ → ℝ := F ∘ γ
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv (θ : ℝ) : HasDerivAt γ v θ := by
    simpa [γ] using ((hasDerivAt_id θ).smul_const v).const_add x
  have hdφ : deriv φ = fun θ ↦ fderiv ℝ F (γ θ) v := funext fun θ ↦
    (((hF.differentiable two_ne_zero) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)).deriv
  have hddφ (θ : ℝ) : deriv (deriv φ) θ = H (γ θ) v v := by
    rw [hdφ]
    have hclm : HasFDerivAt (fun z ↦ fderiv ℝ F z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (H (γ θ))) (γ θ) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ θ)
        ((hF1.differentiable one_ne_zero) (γ θ)).hasFDerivAt
    exact (hclm.comp_hasDerivAt θ (hγ_deriv θ)).deriv
  have hφ0 : φ 0 = F x := by simp [φ, γ]
  have hφ1 : φ 1 = F y := by simp [φ, γ, v]
  have hdφ0 : deriv φ 0 = ⟪∇ F x, v⟫_ℝ := by
    rw [congrFun hdφ 0, show γ 0 = x by simp [γ], ← inner_gradient_left]
  have hH_coord : H x v v =
      ∑ i : Fin d, ∑ j : Fin d, hessianMatrix F x i j * (y i - x i) * (y j - x j) := by
    have hv_sum : v = ∑ i : Fin d, (y i - x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [v, Pi.single_apply]
    conv_lhs => rw [hv_sum]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [H]; rw [hessianMatrix_apply]; ring
  obtain ⟨ξ, hξ, hrem⟩ := second_order_lagrange_zero_one (φ := φ) (hF.comp hγ_c2)
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hφ1, hφ0, hdφ0, hddφ 0, hddφ ξ, hγ0, hH_coord] at hrem
  have hγξ_mem : γ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    have heq : γ ξ = (1 - ξ) • x + ξ • y := by
      ext i; simp only [γ, v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [heq]
    exact convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R hx hy
      (sub_nonneg.mpr hξ.2) hξ.1 (by ring)
  have hdist : dist (γ ξ) x ≤ δ := by
    rw [dist_eq_norm, show γ ξ - x = ξ • v by simp [γ], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hξ.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hξ.2).trans hxy.le
  have hop : ‖H (γ ξ) - H x‖ ≤ 2 * ε := by
    simpa only [dist_eq_norm] using hosc (γ ξ) hγξ_mem x hx hdist
  have hdiff_le : |H (γ ξ) v v - H x v v| ≤ 2 * ε * ‖v‖ ^ 2 := by
    have h1 : ‖(H (γ ξ) - H x) v v‖ ≤ ‖H (γ ξ) - H x‖ * ‖v‖ * ‖v‖ :=
      (H (γ ξ) - H x).le_opNorm₂ v v
    rw [sub_apply, sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans (by nlinarith [norm_nonneg v, hop])
  rw [← hH_coord] at hrem ⊢
  rw [hrem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [hdiff_le]

/-- Continuity of coordinate Hessian matrix entries for `ContDiff ℝ 2 F`. -/
theorem continuous_hessianMatrix_entry {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) (i j : Fin d) :
    Continuous (fun x ↦ hessianMatrix F x i j) := by
  have hcont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have heq : (fun x ↦ hessianMatrix F x i j) = fun x ↦
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
    ext x; rw [hessianMatrix_apply]
  rw [heq]
  exact (hcont.clm_apply continuous_const).clm_apply continuous_const

/-- Deterministic multidimensional Euclidean Föllmer–Itô formula for `F ∈ C²(ℝᵈ)` along a common
partition family `τ` on `[a, b]` (`a ≤ b`) where each coordinate `X · i` has pathwise quadratic
variation `V i` and off-diagonal weighted cross-variation sums vanish along `l`. -/
theorem tendsto_leftItoSum_euclidean_comp_of_cross_zero {d : ℕ}
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : ∀ i : Fin d, HasPathwiseQuadVarAlong (fun s ↦ X s i) (V i) a b l τ)
    (hcross : ∀ i j : Fin d, i ≠ j → ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) →
      Tendsto (fun k ↦ ∑ m : Fin (N k), h (τ k m.castSucc) *
        ((X (τ k m.succ) i - X (τ k m.castSucc) i) *
          (X (τ k m.succ) j - X (τ k m.castSucc) j))) l (𝓝 0))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) :
    Tendsto (fun k ↦ ∑ i : Fin d, leftItoSum (fun s ↦ ∇ F (X s) i) (fun s ↦ X s i) (τ k)) l
      (𝓝 (F (X b) - F (X a) -
        (1 / 2) * ∑ i : Fin d,
          ∫ s in Ioc a b, hessianMatrix F (X s) i i ∂(V i).measure)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : X b = X a := Subsingleton.elim _ _
    simpa [hsub] using tendsto_const_nhds (x := (0 : ℝ)) (f := l)
  · let i₀ : Fin d := ⟨0, hd⟩
    obtain ⟨_, -, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, -⟩ :=
      hasPathwiseQuadVarAlong_iff.mp (hX i₀)
    have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
      ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
    have hX_cont : ContinuousOn X (Icc a b) := by
      have hpi : ContinuousOn (fun s (i : Fin d) ↦ X s i) (Icc a b) :=
        continuousOn_pi.mpr fun i ↦ (hasPathwiseQuadVarAlong_iff.mp (hX i)).1
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn hpi).congr
        fun _ _ ↦ rfl
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
    have hball {s : ℝ} (hs : s ∈ Icc a b) : X s ∈ Metric.closedBall 0 R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR s hs
    let dX (k : κ) (m : Fin (N k)) : EuclideanSpace ℝ (Fin d) :=
      X (τ k m.succ) - X (τ k m.castSucc)
    let Z (k : κ) (m : Fin (N k)) : EuclideanSpace ℝ (Fin d) := X (τ k m.castSucc)
    have hdiag_lim (i : Fin d) :
        Tendsto (fun k ↦ ∑ m : Fin (N k), hessianMatrix F (Z k m) i i * (dX k m i) ^ 2) l
          (𝓝 (∫ s in Ioc a b, hessianMatrix F (X s) i i ∂(V i).measure)) :=
      (hasPathwiseQuadVarAlong_iff.mp (hX i)).2.2.2.2 _
        ((continuous_hessianMatrix_entry hF i i).comp_continuousOn hX_cont)
    have hoff_lim (i j : Fin d) :
        Tendsto (fun k ↦ if i = j then (0 : ℝ) else
          ∑ m : Fin (N k), hessianMatrix F (Z k m) i j * (dX k m i * dX k m j)) l (𝓝 0) := by
      by_cases hij : i = j
      · simpa only [ite_eq_left hij] using tendsto_const_nhds
      · rw [show (fun k ↦ if i = j then (0 : ℝ) else
            ∑ m : Fin (N k), hessianMatrix F (Z k m) i j * (dX k m i * dX k m j)) =
            fun k ↦ ∑ m : Fin (N k), hessianMatrix F (X (τ k m.castSucc)) i j *
              ((X (τ k m.succ) i - X (τ k m.castSucc) i) *
                (X (τ k m.succ) j - X (τ k m.castSucc) j)) by
          ext k; rw [ite_eq_right hij]; rfl]
        exact hcross i j hij (fun s ↦ hessianMatrix F (X s) i j)
          ((continuous_hessianMatrix_entry hF i j).comp_continuousOn hX_cont)
    have hquad_lim : Tendsto (fun k ↦ ∑ m : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
          hessianMatrix F (Z k m) i j * dX k m i * dX k m j) l
        (𝓝 (∑ i : Fin d, ∫ s in Ioc a b, hessianMatrix F (X s) i i ∂(V i).measure)) := by
      have hrew (k : κ) : (∑ m : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
            hessianMatrix F (Z k m) i j * dX k m i * dX k m j) =
          (∑ i : Fin d, ∑ m : Fin (N k), hessianMatrix F (Z k m) i i * (dX k m i) ^ 2) +
          ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else
            ∑ m : Fin (N k), hessianMatrix F (Z k m) i j * (dX k m i * dX k m j) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        have hsplit (j : Fin d) : (∑ m : Fin (N k),
              hessianMatrix F (Z k m) i j * dX k m i * dX k m j) =
            (if i = j then ∑ m : Fin (N k), hessianMatrix F (Z k m) i i * (dX k m i) ^ 2 else 0) +
            (if i = j then 0 else
              ∑ m : Fin (N k), hessianMatrix F (Z k m) i j * (dX k m i * dX k m j)) := by
          by_cases hij : i = j
          · subst hij; simp [pow_two, mul_assoc]
          · simp [hij, mul_assoc]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hrew]
      have hoff_tot : Tendsto (fun k ↦ ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else
          ∑ m : Fin (N k), hessianMatrix F (Z k m) i j * (dX k m i * dX k m j)) l (𝓝 0) := by
        have h := tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ hoff_lim i j
        simpa only [Finset.sum_const_zero] using h
      simpa only [add_zero] using (tendsto_finsetSum Finset.univ fun i _ ↦ hdiag_lim i).add hoff_tot
    let R_rem (k : κ) : ℝ := ∑ m : Fin (N k),
      (F (X (τ k m.succ)) - F (Z k m) - ⟪∇ F (Z k m), dX k m⟫_ℝ -
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, hessianMatrix F (Z k m) i j * dX k m i * dX k m j)
    have hR_zero : Tendsto R_rem l (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let L : ℝ := ∑ i : Fin d, ((V i) b - (V i) a + 1)
      have hterm_ge (i : Fin d) : 1 ≤ (V i) b - (V i) a + 1 := by linarith [(V i).mono hab]
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one <| (hterm_ge i₀).trans
        (Finset.single_le_sum (f := fun i : Fin d ↦ (V i) b - (V i) a + 1)
          (fun i _ ↦ by linarith [hterm_ge i]) (Finset.mem_univ i₀))
      obtain ⟨η_F, hη_F, hrem_F⟩ := exists_pos_euclidean_taylor_bound_on_closedBall hF R
        (ε := ε / (2 * L)) (div_pos hε (by positivity))
      obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η_F hη_F
      have hev_tot : ∀ᶠ k in l, ∀ i : Fin d,
          covariationSum (fun s ↦ X s i) (fun s ↦ X s i) (τ k) < (V i) b - (V i) a + 1 :=
        Filter.eventually_all.mpr fun i ↦ ((hX i).tendsto_covariationSum_self hab).eventually
          (Iio_mem_nhds (lt_add_one _))
      filter_upwards [hδ.eventually (Iio_mem_nhds hη_X), hev_tot] with k hk htot_k
      rw [Real.dist_eq, sub_zero]
      calc |R_rem k|
          ≤ ∑ m : Fin (N k), (ε / (2 * L)) * ‖dX k m‖ ^ 2 := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
            have hd_step : dist (τ k m.succ) (τ k m.castSucc) < η_X := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ m)))]
              exact (hmesh k m).trans_lt hk
            exact hrem_F (Z k m) (hball (hmem k m.castSucc)) (X (τ k m.succ))
              (hball (hmem k m.succ))
              (by simpa only [dist_eq_norm, dX, Z] using
                hosc_X _ (hmem k m.succ) _ (hmem k m.castSucc) hd_step)
        _ = (ε / (2 * L)) * ∑ i : Fin d,
              covariationSum (fun s ↦ X s i) (fun s ↦ X s i) (τ k) := by
            rw [← mul_sum]; congr 1
            simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (covariationSum_self (fun s ↦ X s i) (τ k)).symm
        _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (htot_k i).le) (div_nonneg hε.le (by positivity))
        _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
    have htel (k : κ) :
        (∑ i : Fin d, leftItoSum (fun s ↦ ∇ F (X s) i) (fun s ↦ X s i) (τ k)) =
          F (X b) - F (X a) -
            (1 / 2) * (∑ m : Fin (N k), ∑ i : Fin d, ∑ j : Fin d,
              hessianMatrix F (Z k m) i j * dX k m i * dX k m j) - R_rem k := by
      have hsum_F : ∑ m : Fin (N k), (F (X (τ k m.succ)) - F (Z k m)) = F (X b) - F (X a) := by
        simpa only [hτ_last k, hτ_zero k] using
          Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ F (X (τ k j)))
      have hsum_grad : (∑ i : Fin d, leftItoSum (fun s ↦ ∇ F (X s) i) (fun s ↦ X s i) (τ k)) =
          ∑ m : Fin (N k), ⟪∇ F (Z k m), dX k m⟫_ℝ := by
        simp only [leftItoSum_def]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Z, dX, mul_comm]
      rw [hsum_grad, ← hsum_F]; dsimp only [R_rem]
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [htel]
    simpa only [sub_zero, mul_sum] using
      ((tendsto_const_nhds.sub (hquad_lim.const_mul (1 / 2))).sub hR_zero)

end ProbabilityTheory

end EuclideanTaylorAndPathwiseIto

/-! ### Predictable regularization and Euclidean chain-rule local Brownian integrability -/

section EuclideanLocalIntegrability

/-- Any `ℱ`-adapted process `Y` into a second-countable pseudo-metrizable Borel space whose
sample paths are continuous everywhere is `IsStronglyPredictable ℱ` on the raw filtration `ℱ`. -/
theorem MeasureTheory.Adapted.isStronglyPredictable_of_continuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → E}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω)) :
    IsStronglyPredictable ℱ Y :=
  (show StronglyAdapted ℱ Y from fun t ↦ (hY_ad t).stronglyMeasurable)
    |>.isStronglyPredictable_of_continuous hY_cont

namespace ProbabilityTheory

/-- Borel measurability of `U.indicator g` for any continuous function on an open set `U`. -/
theorem measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : U.indicator g ⁻¹' V = (U ∩ g ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hU hV).measurableSet.union ?_
  split_ifs
  · exact hU.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

/-- Predictable measurability of `(Iic T : Set ℝ≥0) ×ˢ Set.univ`. -/
theorem measurableSet_predictable_Iic_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

/-- Continuity of `∇ F` on an open set `U` for `ContDiffOn ℝ 2 F U`. -/
theorem continuousOn_gradient_of_isOpen {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (∇ F) U := by
  have hdf : ContinuousOn (fderiv ℝ F) U :=
    ((hF.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).congr
      fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm).continuousOn
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
    hdf

/-- Horizon-cut closure of `LocallyBrownianIntegrable` at a deterministic time `T`. -/
theorem locallyBrownianIntegrable_indicator_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (T : ℝ≥0) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator (fun _ ↦ H s ω) s) := by
  have heq : (fun s ω ↦ (Iic T).indicator (fun _ ↦ H s ω) s) =
      fun t ω ↦ ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry H) (t, ω) := by
    ext s ω; by_cases hs : s ≤ T <;> simp [hs]
  rw [heq]
  exact hH.indicator (measurableSet_predictable_Iic_prod ℱ T)

/-- Chain-rule local Brownian integrability for `(∇ F (predictableLeftSample X s ω) i) * σ s ω`
on `EuclideanSpace ℝ (Fin d)` for a global `C²` function `F` on a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_gradient_euclidean_mul {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ≥0 → Ω → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ ∇ F (predictableLeftSample X s ω) i * σ s ω) := by
  have hgi : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (ContDiff.continuous_gradient hF two_ne_zero)
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ ∇ F (predictableLeftSample X s ω) i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hgi.stronglyMeasurable.comp_measurable hpredX.measurable
  exact hσ.mul_continuous_predictable hg_pred (hX_cont.mono fun _ hcω ↦
    (hgi.comp hcω).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcω s])

/-- Horizon-cut chain-rule local Brownian integrability for
`(Iic T).indicator (fun _ ↦ ∇ F (predictableLeftSample X s ω) i * σ s ω) s` on a raw filtration
`ℱ`. -/
theorem locallyBrownianIntegrable_gradient_euclidean_mul_Iic {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ≥0 → Ω → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ ∇ F (predictableLeftSample X s ω) i * σ s ω) s) :=
  locallyBrownianIntegrable_indicator_Iic
    (locallyBrownianIntegrable_gradient_euclidean_mul hF hX_ad hX_cont hσ i) T

/-- Open-domain chain-rule local Brownian integrability for `ContDiffOn ℝ 2 F U` (`IsOpen U`) on
`EuclideanSpace ℝ (Fin d)` over a raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_gradient_euclidean_mul_on {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ≥0 → Ω → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ)
    (i : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hgi_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) U :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn
      (continuousOn_gradient_of_isOpen hU hF)
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω)) s
  have hG_pred : IsStronglyPredictable ℱ G := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hU hgi_cont).comp
        hpredX.measurable).stronglyMeasurable
    have hG_eq : Function.uncurry G = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, G, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry G)
    rw [hG_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hprod_eq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ G s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [G, hs]
  rw [hprod_eq]; refine ⟨hG_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hgi_cont.comp hcX.continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  refine ((hσlp S).const_mul C).mono
    (((hG_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [G]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs),
      predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

end ProbabilityTheory

end EuclideanLocalIntegrability

end
end
