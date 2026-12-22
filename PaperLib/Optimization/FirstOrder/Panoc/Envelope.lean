/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Constrained Forward-Backward Envelope and Projected-Gradient Convergence

Theory of the constrained forward-backward envelope (FBE) and forward-backward splitting (FBS /
projected gradient) for minimizing a smooth function `ℓ : H → ℝ` with `L`-Lipschitz gradient over
a nonempty closed convex subset `U` of a real Hilbert space `H`:

1. **Projected-gradient operator, fixed-point residual, and FBS global convergence**:
   `PaperLib.Optimization.projGradStep` (`T_γ(u) = Π_U(u - γ g(u))`),
   `PaperLib.Optimization.fixedPointResidual` (`R_γ(u) = γ⁻¹ (u - T_γ(u))`),
   `PaperLib.Optimization.projGradIter`, and `PaperLib.Optimization.IsGammaCritical`.
   Establishes `γ`-independence of criticality via the Stampacchia variational inequality
   (`isGammaCritical_iff_isVariationalInequalitySol`), Lipschitz continuity of `T_γ` and `R_γ`,
   projected-gradient sufficient decrease, and global convergence of FBS cluster points to critical
   points for `0 < γ` and `γ * L < 2` (`isGammaCritical_of_mem_clusterSet_projGradIter`).
2. **Constrained Forward-Backward Envelope**: `PaperLib.Optimization.quadUpperModel` and
   `PaperLib.Optimization.constrainedFBE`, completing-the-square identity, exact attainment at
   `T_γ(u)`, strong-convexity lower bound on the quadratic model, exact squared-distance formula,
   exact coincidence with `VariationalAnalysis.forwardBackwardEnvelope` for `charIndicator U`,
   continuity, fundamental sandwich and segment-descent inequalities, and criticality equality.
3. **Equivalence of minima for `0 < γ` and `γ * L < 1`**: exact preservation of infimal values,
   global minima, local minima, strict global minima, strict local minima, global quadratic-growth
   (strong) minima, and local quadratic-growth minima between `constrainedFBE ℓ g U γ` on `H` and
   `ℓ` on `U`.
4. **`C¹` differentiability when `ℓ ∈ C²`**: exact Fréchet gradient formula
   `∇(φ_γ)(u) = (I - γ ∇²ℓ(u)) R_γ(u)` (`hasGradientAt_constrainedFBE_of_contDiff`) and continuous
   differentiability (`contDiff_one_constrainedFBE_of_contDiff_two`).
5. **Nontrivial witnesses**: positive nonconvex witness `ℓ(u) = sin (2 u)` on `[0, 2]` with `L = 4`
   and `γ = 3 / 20`, and sharpness counterexamples for `ℓ(u) = u ^ 2 / 2` (`L = 1`): at `γ = 2`
   (`γ * L = 2 > 1`) on `[-1, 1]`, `0` is a strict global minimizer of `ℓ` on `[-1, 1]` yet not a
   local minimizer of `constrainedFBE`; and at the boundary `γ = 1` (`γ * L = 1`) on `[1, 2]`,
   `constrainedFBE` is identically `1 / 2` so `0 ∉ [1, 2]` is a global minimizer of `constrainedFBE`
   while the strict minimizer `1` of `ℓ` on `[1, 2]` is not a strict local minimizer of
   `constrainedFBE`.

## Main definitions

- `PaperLib.Optimization.projGradStep`: projected-gradient (forward-backward) step
  `T_γ(u) = Π_U(u - γ • g u)`.
- `PaperLib.Optimization.fixedPointResidual`: fixed-point residual `R_γ(u) = γ⁻¹ • (u - T_γ(u))`.
- `PaperLib.Optimization.projGradIter`: projected-gradient iterates `u_{k+1} = T_γ(u_k)`.
- `PaperLib.Optimization.IsGammaCritical`: `γ`-criticality predicate `T_γ(u) = u`.
- `PaperLib.Optimization.quadUpperModel`: quadratic upper model `Q_γ(u, v)`.
- `PaperLib.Optimization.constrainedFBE`: constrained forward-backward envelope `φ_γ(u)`.

## Main results

- `PaperLib.Optimization.isGammaCritical_iff_fixedPointResidual_eq_zero`,
  `PaperLib.Optimization.isGammaCritical_iff_isVariationalInequalitySol`,
  `PaperLib.Optimization.lipschitzWith_projGradStep`,
  `PaperLib.Optimization.lipschitzWith_fixedPointResidual`,
  `PaperLib.Optimization.continuous_projGradStep`,
  `PaperLib.Optimization.continuous_fixedPointResidual`,
  `PaperLib.Optimization.apply_projGradStep_le`,
  `PaperLib.Optimization.isGammaCritical_of_mem_clusterSet_projGradIter`.
- `PaperLib.Optimization.quadUpperModel_eq_sub_add_norm_sq`,
  `PaperLib.Optimization.constrainedFBE_add_le_quadUpperModel`,
  `PaperLib.Optimization.constrainedFBE_eq_quadUpperModel_projGradStep`,
  `PaperLib.Optimization.constrainedFBE_eq_sub_add_infDist_sq`,
  `PaperLib.Optimization.constrainedFBE_eq_toReal_forwardBackwardEnvelope`,
  `PaperLib.Optimization.continuous_constrainedFBE`,
  `PaperLib.Optimization.constrainedFBE_le_sub_half_mul_norm_sq`,
  `PaperLib.Optimization.constrainedFBE_le`,
  `PaperLib.Optimization.apply_projGradStep_add_le_constrainedFBE`,
  `PaperLib.Optimization.constrainedFBE_segment_le`,
  `PaperLib.Optimization.constrainedFBE_projGradStep_le`,
  `PaperLib.Optimization.constrainedFBE_sub_le_of_mem`,
  `PaperLib.Optimization.constrainedFBE_eq_of_isGammaCritical`.
- `PaperLib.Optimization.sInf_constrainedFBE_eq`,
  `PaperLib.Optimization.isMinOn_constrainedFBE_univ_iff`,
  `PaperLib.Optimization.isLocalMin_constrainedFBE_iff`,
  `PaperLib.Optimization.isStrictMinOn_constrainedFBE_iff`,
  `PaperLib.Optimization.isStrictLocalMin_constrainedFBE_iff`,
  `PaperLib.Optimization.hasQuadGrowth_constrainedFBE_iff`,
  `PaperLib.Optimization.hasLocalQuadGrowth_constrainedFBE_iff`.
- `PaperLib.Optimization.hasGradientAt_constrainedFBE_of_contDiff`,
  `PaperLib.Optimization.contDiff_one_constrainedFBE_of_contDiff_two`.
- `PaperLib.Optimization.hasLipschitzGrad_sin_two_mul`,
  `PaperLib.Optimization.isLocalMin_constrainedFBE_sin_two_mul_iff`,
  `PaperLib.Optimization.isStrictMinOn_half_sq_Icc_zero`,
  `PaperLib.Optimization.not_isLocalMin_constrainedFBE_half_sq_two_zero`,
  `PaperLib.Optimization.constrainedFBE_half_sq_Icc_one_two_eq`,
  `PaperLib.Optimization.isMinOn_constrainedFBE_half_sq_one_zero_notMem`.

## References

- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017,
  doi:10.1007/978-3-319-48311-5.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- Amir Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  doi:10.1137/1.9781611974997.
- Andreas Themelis, Lorenzo Stella, and Panagiotis Patrinos, *Forward-backward envelope for the
  sum of two nonconvex functions: Further properties and nonmonotone linesearch algorithms*,
  SIAM J. Optim. 28 (2018), no. 3, 2274–2303, doi:10.1137/16m1080240.
- Lorenzo Stella, Andreas Themelis, Pantelis Sopasakis, and Panagiotis Patrinos, *A simple and
  efficient algorithm for nonlinear model predictive control*, 2017 IEEE 56th Annual Conference
  on Decision and Control (CDC), 2017, doi:10.1109/cdc.2017.8263933.
- Paul H. Calamai and Jorge J. Moré, *Projected gradient methods for linearly constrained
  problems*, Math. Program. 39 (1987), no. 1, 93–116, doi:10.1007/bf02592073.
* Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, et al.,
  *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*,
  arXiv:1904.10546 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped Topology NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Projected-Gradient Operator, Fixed-Point Residual, and FBS Convergence -/

section ProjGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected-gradient (forward-backward) step `T_γ(u) := Π_U(u - γ • g u)` onto a nonempty closed
convex subset `U` of a real Hilbert space `H`. -/
noncomputable def projGradStep (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) : H :=
  GameTheory.hilbertProjection U hne hclosed.isComplete hconv (u - γ • g u)

/-- Definitional unfolding of `PaperLib.Optimization.projGradStep`. -/
theorem projGradStep_def (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) :
    projGradStep g U hne hclosed hconv γ u =
      GameTheory.hilbertProjection U hne hclosed.isComplete hconv (u - γ • g u) := by
  rw [projGradStep]

/-- Fixed-point residual `R_γ(u) := γ⁻¹ • (u - T_γ(u))` of the projected-gradient operator. -/
noncomputable def fixedPointResidual (g : H → H) (U : Set H) (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ : ℝ) (u : H) : H :=
  γ⁻¹ • (u - projGradStep g U hne hclosed hconv γ u)

/-- Definitional unfolding of `PaperLib.Optimization.fixedPointResidual`. -/
theorem fixedPointResidual_def (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) :
    fixedPointResidual g U hne hclosed hconv γ u =
      γ⁻¹ • (u - projGradStep g U hne hclosed hconv γ u) := by
  rw [fixedPointResidual]

/-- Iterates of forward-backward splitting (projected gradient descent) starting at `u₀` with
constant step size `γ`: `u_{k+1} = T_γ(u_k)`. -/
noncomputable def projGradIter (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u₀ : H) : ℕ → H
  | 0 => u₀
  | k + 1 => projGradStep g U hne hclosed hconv γ (projGradIter g U hne hclosed hconv γ u₀ k)

/-- Initial iterate of `PaperLib.Optimization.projGradIter`. -/
@[simp, grind =]
theorem projGradIter_zero (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u₀ : H) :
    projGradIter g U hne hclosed hconv γ u₀ 0 = u₀ := by
  rw [projGradIter]

/-- Successor step of `PaperLib.Optimization.projGradIter`. -/
@[simp, grind =]
theorem projGradIter_succ (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u₀ : H) (k : ℕ) :
    projGradIter g U hne hclosed hconv γ u₀ (k + 1) =
      projGradStep g U hne hclosed hconv γ (projGradIter g U hne hclosed hconv γ u₀ k) := by
  rw [projGradIter]

/-- A point `u : H` is `γ`-critical for `(g, U)` if it is a fixed point of the projected-gradient
operator: `projGradStep g U hne hclosed hconv γ u = u`. -/
def IsGammaCritical (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) : Prop :=
  projGradStep g U hne hclosed hconv γ u = u

/-- Definitional equality for `PaperLib.Optimization.IsGammaCritical`. -/
lemma isGammaCritical_def (g : H → H) (U : Set H) (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) :
    IsGammaCritical g U hne hclosed hconv γ u = (projGradStep g U hne hclosed hconv γ u = u) := by
  rw [IsGammaCritical]

/-- Logical equivalence unfolding `PaperLib.Optimization.IsGammaCritical`. -/
@[simp, grind =]
lemma isGammaCritical_iff {g : H → H} {U : Set H} {hne : U.Nonempty} {hclosed : IsClosed U}
    {hconv : Convex ℝ U} {γ : ℝ} {u : H} :
    IsGammaCritical g U hne hclosed hconv γ u ↔ projGradStep g U hne hclosed hconv γ u = u :=
  Iff.rfl

/-- The projected-gradient step `projGradStep g U hne hclosed hconv γ u` always belongs to `U`. -/
theorem projGradStep_mem (g : H → H) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) (γ : ℝ) (u : H) :
    projGradStep g U hne hclosed hconv γ u ∈ U :=
  GameTheory.hilbertProjection_mem U hne hclosed.isComplete hconv (u - γ • g u)

/-- Every `γ`-critical point belongs to the constraint set `U`. -/
theorem IsGammaCritical.mem {g : H → H} {U : Set H} {hne : U.Nonempty} {hclosed : IsClosed U}
    {hconv : Convex ℝ U} {γ : ℝ} {u : H}
    (hu : IsGammaCritical g U hne hclosed hconv γ u) : u ∈ U :=
  hu ▸ projGradStep_mem g hne hclosed hconv γ u

/-- For `γ ≠ 0`, `projGradStep` equals `u - γ • fixedPointResidual`. -/
theorem projGradStep_eq_sub_smul_fixedPointResidual (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : γ ≠ 0) (u : H) :
    projGradStep g U hne hclosed hconv γ u =
      u - γ • fixedPointResidual g U hne hclosed hconv γ u := by
  rw [fixedPointResidual_def, smul_smul, mul_inv_cancel₀ hγ, one_smul, sub_sub_cancel]

/-- For `γ ≠ 0`, `u` is `γ`-critical if and only if its fixed-point residual vanishes. -/
theorem isGammaCritical_iff_fixedPointResidual_eq_zero {g : H → H} {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : γ ≠ 0) {u : H} :
    IsGammaCritical g U hne hclosed hconv γ u ↔
      fixedPointResidual g U hne hclosed hconv γ u = 0 := by
  rw [isGammaCritical_iff, fixedPointResidual_def, smul_eq_zero]
  simp only [inv_eq_zero, hγ, false_or, sub_eq_zero]
  exact eq_comm

/-- For `0 < γ`, `γ`-criticality is equivalent to solving the Stampacchia variational inequality
`VI(U, g)` — in particular, it is independent of the positive step size `γ`. -/
theorem isGammaCritical_iff_isVariationalInequalitySol {g : H → H} {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {u : H} :
    IsGammaCritical g U hne hclosed hconv γ u ↔ GameTheory.IsVariationalInequalitySol U g u :=
  (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete hconv
    hγ).symm

/-- If `g` is `L`-Lipschitz (`0 ≤ L`) and `0 ≤ γ`, then `projGradStep` is `(1 + γ * L)`-Lipschitz.
-/
theorem lipschitzWith_projGradStep {L : ℝ} {g : H → H} (hL : 0 ≤ L)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 ≤ γ) :
    LipschitzWith (⟨1 + γ * L, by positivity⟩ : ℝ≥0) (projGradStep g U hne hclosed hconv γ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hproj := (GameTheory.lipschitzWith_one_hilbertProjection U hne hclosed.isComplete
    hconv).dist_le_mul (u - γ • g u) (v - γ • g v)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj ⊢
  change ‖projGradStep g U hne hclosed hconv γ u - projGradStep g U hne hclosed hconv γ v‖ ≤
    (1 + γ * L) * ‖u - v‖
  have hsplit : (u - γ • g u) - (v - γ • g v) = (u - v) - γ • (g u - g v) := by
    rw [smul_sub]; abel
  calc ‖projGradStep g U hne hclosed hconv γ u - projGradStep g U hne hclosed hconv γ v‖
      ≤ ‖(u - v) - γ • (g u - g v)‖ := by simpa only [projGradStep_def, hsplit] using hproj
    _ ≤ ‖u - v‖ + ‖γ • (g u - g v)‖ := norm_sub_le _ _
    _ = ‖u - v‖ + γ * ‖g u - g v‖ := by rw [norm_smul, Real.norm_of_nonneg hγ]
    _ ≤ ‖u - v‖ + γ * (L * ‖u - v‖) := by gcongr; exact hg u v
    _ = (1 + γ * L) * ‖u - v‖ := by ring

/-- If `g` is `L`-Lipschitz (`0 ≤ L`) and `0 < γ`, then `fixedPointResidual` is
`(2 / γ + L)`-Lipschitz. -/
theorem lipschitzWith_fixedPointResidual {L : ℝ} {g : H → H} (hL : 0 ≤ L)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith (⟨2 / γ + L, by positivity⟩ : ℝ≥0)
      (fixedPointResidual g U hne hclosed hconv γ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hT : ‖projGradStep g U hne hclosed hconv γ u - projGradStep g U hne hclosed hconv γ v‖ ≤
      (1 + γ * L) * ‖u - v‖ := by
    have h1 := (lipschitzWith_projGradStep hL hg hne hclosed hconv hγ.le).dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1
  simp only [dist_eq_norm]
  rw [fixedPointResidual_def, fixedPointResidual_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  have hsplit : (u - projGradStep g U hne hclosed hconv γ u) -
      (v - projGradStep g U hne hclosed hconv γ v) =
      (u - v) - (projGradStep g U hne hclosed hconv γ u -
        projGradStep g U hne hclosed hconv γ v) := by abel
  rw [hsplit]
  calc γ⁻¹ * ‖(u - v) - (projGradStep g U hne hclosed hconv γ u -
          projGradStep g U hne hclosed hconv γ v)‖
      ≤ γ⁻¹ * (‖u - v‖ + ‖projGradStep g U hne hclosed hconv γ u -
          projGradStep g U hne hclosed hconv γ v‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ γ⁻¹ * (‖u - v‖ + (1 + γ * L) * ‖u - v‖) := by gcongr
    _ = (2 / γ + L) * ‖u - v‖ := by field_simp [hγ.ne']; ring

/-- Continuity of `PaperLib.Optimization.projGradStep` whenever `g` is continuous. -/
theorem continuous_projGradStep {g : H → H} (hg : Continuous g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ : ℝ) :
    Continuous (projGradStep g U hne hclosed hconv γ) :=
  (GameTheory.continuous_hilbertProjection U hne hclosed.isComplete hconv).comp
    (continuous_id.sub (continuous_const.smul hg))

/-- Continuity of `PaperLib.Optimization.fixedPointResidual` whenever `g` is continuous. -/
theorem continuous_fixedPointResidual {g : H → H} (hg : Continuous g) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) (γ : ℝ) :
    Continuous (fixedPointResidual g U hne hclosed hconv γ) :=
  continuous_const.smul (continuous_id.sub (continuous_projGradStep hg hne hclosed hconv γ))

/-- Variational inner-product bound for the projected-gradient step: for any `v ∈ U` and `0 < γ`,
`⟪g u, T_γ(u) - v⟫ ≤ -γ⁻¹ * ⟪T_γ(u) - u, T_γ(u) - v⟫`. -/
private lemma inner_grad_projGradStep_sub_le {g : H → H} {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) {v : H} (hv : v ∈ U) :
    ⟪g u, projGradStep g U hne hclosed hconv γ u - v⟫ ≤
      -γ⁻¹ * ⟪projGradStep g U hne hclosed hconv γ u - u,
        projGradStep g U hne hclosed hconv γ u - v⟫ := by
  set p := projGradStep g U hne hclosed hconv γ u
  have hvi : ⟪(u - γ • g u) - p, v - p⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv (u - γ • g u) hv
  have hrew : (u - γ • g u) - p = -(p - u) - γ • g u := by abel
  have hvrew : v - p = -(p - v) := by abel
  rw [hrew, hvrew, inner_neg_right, inner_sub_left, inner_neg_left, real_inner_smul_left] at hvi
  have h1 : γ * ⟪g u, p - v⟫ ≤ -⟪p - u, p - v⟫ := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hγ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at h2
  linarith

/-- Projected-gradient sufficient decrease: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and
`u ∈ U`, `ℓ (T_γ(u)) ≤ ℓ u - (γ⁻¹ - L / 2) * ‖T_γ(u) - u‖ ^ 2`. -/
theorem apply_projGradStep_le {L : ℝ} {ℓ : H → ℝ} {g : H → H} (hL : TauCeti.HasLipschitzGrad L ℓ g)
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ}
    (hγ : 0 < γ) {u : H} (hu : u ∈ U) :
    ℓ (projGradStep g U hne hclosed hconv γ u) ≤
      ℓ u - (γ⁻¹ - L / 2) * ‖projGradStep g U hne hclosed hconv γ u - u‖ ^ 2 := by
  set p := projGradStep g U hne hclosed hconv γ u
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq u p
  have hvi := inner_grad_projGradStep_sub_le (g := g) hne hclosed hconv hγ u hu
  rw [real_inner_self_eq_norm_sq] at hvi
  linarith

/-- **Global convergence of forward-backward splitting (projected gradient descent)**: for
`TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and `γ * L < 2`, every cluster point of the
projected-gradient sequence `projGradIter g U hne hclosed hconv γ u₀` is `γ`-critical. -/
theorem isGammaCritical_of_mem_clusterSet_projGradIter {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 2) {u₀ uStar : H}
    (hclust : uStar ∈ clusterSet (projGradIter g U hne hclosed hconv γ u₀)) :
    IsGammaCritical g U hne hclosed hconv γ uStar := by
  let u : ℕ → H := projGradIter g U hne hclosed hconv γ u₀
  let c : ℝ := γ⁻¹ - L / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : γ⁻¹ - L / 2 = (2 - γ * L) / (2 * γ) := by field_simp [hγ.ne']
    rw [h1]
    exact div_pos (sub_pos.2 hγL) (by positivity)
  have hu_mem : ∀ k : ℕ, u (k + 1) ∈ U := fun k ↦ projGradStep_mem g hne hclosed hconv γ (u k)
  have hdec : ∀ k : ℕ, ℓ (u (k + 2)) ≤ ℓ (u (k + 1)) - c * ‖u (k + 2) - u (k + 1)‖ ^ 2 :=
    fun k ↦ apply_projGradStep_le hL hne hclosed hconv hγ (hu_mem k)
  have hanti : Antitone (fun k : ℕ ↦ ℓ (u (k + 1))) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hk := hdec k
      have hnn : 0 ≤ c * ‖u (k + 2) - u (k + 1)‖ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
      linarith
  have hclust_shift : MapClusterPt uStar atTop (fun k : ℕ ↦ u (k + 1)) := by
    rw [mem_clusterSet_iff] at hclust
    have hmap : map (fun k : ℕ ↦ u (k + 1)) atTop = map u atTop := by
      change map (u ∘ (· + 1)) atTop = map u atTop
      rw [← Filter.map_map, Filter.map_add_atTop_eq_nat 1]
    change ClusterPt uStar (map (fun k : ℕ ↦ u (k + 1)) atTop)
    rwa [hmap]
  have hℓ_clust : MapClusterPt (ℓ uStar) atTop (fun k : ℕ ↦ ℓ (u (k + 1))) :=
    hclust_shift.map (hL.continuous.continuousAt) tendsto_map
  have hℓ_bdd : ∀ k : ℕ, ℓ uStar ≤ ℓ (u (k + 1)) := fun k ↦ by
    have hmem_Iic : ∀ᶠ n in atTop, ℓ (u (n + 1)) ∈ Set.Iic (ℓ (u (k + 1))) :=
      Filter.eventually_atTop.2 ⟨k, fun n hn ↦ hanti hn⟩
    exact isClosed_Iic.mem_of_mapClusterPt hℓ_clust hmem_Iic
  have hℓ_tendsto : Tendsto (fun k : ℕ ↦ ℓ (u (k + 1))) atTop (𝓝 (ℓ uStar)) := by
    have hbdd_below : BddBelow (Set.range fun k : ℕ ↦ ℓ (u (k + 1))) :=
      ⟨ℓ uStar, by rintro _ ⟨k, rfl⟩; exact hℓ_bdd k⟩
    have ht := tendsto_atTop_ciInf hanti hbdd_below
    have heq : ℓ uStar = ⨅ k : ℕ, ℓ (u (k + 1)) :=
      eq_of_nhds_neBot (hℓ_clust.clusterPt.mono ht)
    rwa [← heq] at ht
  have hdiff_zero : Tendsto (fun k : ℕ ↦ ℓ (u (k + 1)) - ℓ (u (k + 2))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ ℓ (u (k + 2))) atTop (𝓝 (ℓ uStar)) :=
      hℓ_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa [sub_self] using hℓ_tendsto.sub ht1
  have hsq_zero : Tendsto (fun k : ℕ ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hdiff_zero.div_const c)
    rw [le_div_iff₀ hc_pos]
    linarith [hdec k]
  have hnorm_zero : Tendsto (fun k : ℕ ↦ ‖projGradStep g U hne hclosed hconv γ (u (k + 1)) -
      u (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    change Real.sqrt (‖u (k + 2) - u (k + 1)‖ ^ 2) = _
    rw [Real.sqrt_sq (norm_nonneg _)]
    rfl
  let φ : H → ℝ := fun z ↦ ‖projGradStep g U hne hclosed hconv γ z - z‖
  have hφ_cont : Continuous φ :=
    ((continuous_projGradStep hL.continuous_grad hne hclosed hconv γ).sub continuous_id).norm
  have hφ_clust : MapClusterPt (φ uStar) atTop (fun k : ℕ ↦ φ (u (k + 1))) :=
    hclust_shift.map hφ_cont.continuousAt tendsto_map
  have hφ_zero : φ uStar = 0 := eq_of_nhds_neBot (hφ_clust.clusterPt.mono hnorm_zero)
  exact sub_eq_zero.1 (norm_eq_zero.1 hφ_zero)

end ProjGrad

/-! ### Constrained Forward-Backward Envelope -/

section ConstrainedFBEBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic upper model `Q_γ(u, v) := ℓ u + ⟪g u, v - u⟫ + (2 * γ)⁻¹ * ‖v - u‖ ^ 2` around `u`
with step-size parameter `γ`. -/
noncomputable def quadUpperModel (ℓ : H → ℝ) (g : H → H) (γ : ℝ) (u v : H) : ℝ :=
  ℓ u + ⟪g u, v - u⟫ + (2 * γ)⁻¹ * ‖v - u‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.quadUpperModel`. -/
theorem quadUpperModel_def (ℓ : H → ℝ) (g : H → H) (γ : ℝ) (u v : H) :
    quadUpperModel ℓ g γ u v = ℓ u + ⟪g u, v - u⟫ + (2 * γ)⁻¹ * ‖v - u‖ ^ 2 := by
  rw [quadUpperModel]

/-- The **constrained forward-backward envelope** (FBE) of `ℓ` over `U` with gradient `g` and
step size `γ`: `φ_γ(u) := inf_{v ∈ U} (ℓ u + ⟪g u, v - u⟫ + (2 * γ)⁻¹ * ‖v - u‖ ^ 2)`. -/
noncomputable def constrainedFBE (ℓ : H → ℝ) (g : H → H) (U : Set H) (γ : ℝ) (u : H) : ℝ :=
  sInf (quadUpperModel ℓ g γ u '' U)

/-- Definitional unfolding of `PaperLib.Optimization.constrainedFBE`. -/
theorem constrainedFBE_def (ℓ : H → ℝ) (g : H → H) (U : Set H) (γ : ℝ) (u : H) :
    constrainedFBE ℓ g U γ u = sInf (quadUpperModel ℓ g γ u '' U) := by
  rw [constrainedFBE]

/-- Exact completing-the-square identity for `quadUpperModel`: for `γ ≠ 0`,
`quadUpperModel ℓ g γ u v = ℓ u - (γ / 2) * ‖g u‖ ^ 2 + (2 * γ)⁻¹ * ‖v - (u - γ • g u)‖ ^ 2`. -/
theorem quadUpperModel_eq_sub_add_norm_sq (ℓ : H → ℝ) (g : H → H) {γ : ℝ} (hγ : γ ≠ 0) (u v : H) :
    quadUpperModel ℓ g γ u v =
      ℓ u - (γ / 2) * ‖g u‖ ^ 2 + (2 * γ)⁻¹ * ‖v - (u - γ • g u)‖ ^ 2 := by
  rw [quadUpperModel_def]
  have hnorm : ‖v - (u - γ • g u)‖ ^ 2 =
      ‖v - u‖ ^ 2 + 2 * γ * ⟪g u, v - u⟫ + γ ^ 2 * ‖g u‖ ^ 2 := by
    have hrew : v - (u - γ • g u) = (v - u) + γ • g u := by abel
    rw [hrew, norm_add_sq_real, real_inner_smul_right, real_inner_comm (v - u), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm]
  field_simp [hγ]
  ring

end ConstrainedFBEBasic

section ConstrainedFBE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic growth of `quadUpperModel ℓ g γ u` around the minimizer `T_γ(u)` on `U`:
for `0 < γ` and every `v ∈ U`,
`quadUpperModel ℓ g γ u (T_γ(u)) + (2 * γ)⁻¹ * ‖v - T_γ(u)‖ ^ 2 ≤ quadUpperModel ℓ g γ u v`. -/
private lemma quadUpperModel_projGradStep_add_le (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ)
    (u : H) {v : H} (hv : v ∈ U) :
    quadUpperModel ℓ g γ u (projGradStep g U hne hclosed hconv γ u) +
        (2 * γ)⁻¹ * ‖v - projGradStep g U hne hclosed hconv γ u‖ ^ 2 ≤
      quadUpperModel ℓ g γ u v := by
  set z := u - γ • g u
  set p := projGradStep g U hne hclosed hconv γ u
  rw [quadUpperModel_eq_sub_add_norm_sq ℓ g hγ.ne' u p,
    quadUpperModel_eq_sub_add_norm_sq ℓ g hγ.ne' u v]
  have hvi : ⟪z - p, v - p⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv z hv
  have hpyth : ‖p - z‖ ^ 2 + ‖v - p‖ ^ 2 ≤ ‖v - z‖ ^ 2 := by
    have hsplit : v - z = (v - p) + (p - z) := by abel
    rw [hsplit, norm_add_sq_real]
    have hneg : ⟪v - p, p - z⟫ = -⟪z - p, v - p⟫ := by
      rw [real_inner_comm, show p - z = -(z - p) by abel, inner_neg_left]
    linarith
  have hpos : 0 ≤ (2 * γ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpyth hpos
  linarith

/-- Exact attainment of `constrainedFBE` at the projected-gradient step `T_γ(u)`: for `0 < γ`,
`constrainedFBE ℓ g U γ u = quadUpperModel ℓ g γ u (projGradStep g U hne hclosed hconv γ u)`. -/
theorem constrainedFBE_eq_quadUpperModel_projGradStep (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    constrainedFBE ℓ g U γ u =
      quadUpperModel ℓ g γ u (projGradStep g U hne hclosed hconv γ u) := by
  rw [constrainedFBE_def]
  have hp_mem : quadUpperModel ℓ g γ u (projGradStep g U hne hclosed hconv γ u) ∈
      quadUpperModel ℓ g γ u '' U :=
    ⟨projGradStep g U hne hclosed hconv γ u, projGradStep_mem g hne hclosed hconv γ u, rfl⟩
  have hlb : ∀ r ∈ quadUpperModel ℓ g γ u '' U,
      quadUpperModel ℓ g γ u (projGradStep g U hne hclosed hconv γ u) ≤ r := by
    rintro _ ⟨v, hv, rfl⟩
    have h := quadUpperModel_projGradStep_add_le ℓ g hne hclosed hconv hγ u hv
    have hnn : 0 ≤ (2 * γ)⁻¹ * ‖v - projGradStep g U hne hclosed hconv γ u‖ ^ 2 := by positivity
    linarith
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hp_mem) (le_csInf ⟨_, hp_mem⟩ hlb)

/-- Strong-convexity lower bound on `quadUpperModel` from `constrainedFBE`: for `0 < γ` and every
`v ∈ U`, `constrainedFBE ℓ g U γ u + (2 * γ)⁻¹ * ‖v - T_γ(u)‖ ^ 2 ≤ quadUpperModel ℓ g γ u v`. -/
theorem constrainedFBE_add_le_quadUpperModel (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) {v : H} (hv : v ∈ U) :
    constrainedFBE ℓ g U γ u + (2 * γ)⁻¹ * ‖v - projGradStep g U hne hclosed hconv γ u‖ ^ 2 ≤
      quadUpperModel ℓ g γ u v := by
  rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ u]
  exact quadUpperModel_projGradStep_add_le ℓ g hne hclosed hconv hγ u hv

/-- Exact squared-distance representation of `constrainedFBE`: for `0 < γ`,
`constrainedFBE ℓ g U γ u = ℓ u - (γ / 2) * ‖g u‖ ^ 2 +
(2 * γ)⁻¹ * (Metric.infDist (u - γ • g u) U) ^ 2`. -/
theorem constrainedFBE_eq_sub_add_infDist_sq (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    constrainedFBE ℓ g U γ u =
      ℓ u - (γ / 2) * ‖g u‖ ^ 2 + (2 * γ)⁻¹ * (Metric.infDist (u - γ • g u) U) ^ 2 := by
  rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ u,
    quadUpperModel_eq_sub_add_norm_sq ℓ g hγ.ne' u]
  congr 2
  set z := u - γ • g u
  set p := projGradStep g U hne hclosed hconv γ u
  have hp_dist : ‖p - z‖ = Metric.infDist z U := by
    rw [norm_sub_rev]
    have hinf := GameTheory.norm_sub_hilbertProjection_eq_iInf U hne hclosed.isComplete hconv z
    change ‖z - GameTheory.hilbertProjection U hne hclosed.isComplete hconv z‖ = Metric.infDist z U
    refine le_antisymm ?_ ?_
    · rw [hinf]
      have hne_sub : Nonempty ↥U := hne.to_subtype
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w, hwU, hlt⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right _ hε)
      exact (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨w, hwU⟩).trans
        (by simpa [dist_eq_norm] using hlt.le)
    · simpa [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (x := z)
          (GameTheory.hilbertProjection_mem U hne hclosed.isComplete hconv z)
  rw [hp_dist]

/-- Exact coincidence between `PaperLib.Optimization.constrainedFBE` and the real part of
`VariationalAnalysis.forwardBackwardEnvelope` with the indicator `charIndicator U`, whenever
`∀ x, HasFDerivAt ℓ (innerSL ℝ (g x)) x` and `0 < γ`. -/
theorem constrainedFBE_eq_toReal_forwardBackwardEnvelope {ℓ : H → ℝ} {g : H → H}
    (hdiff : ∀ x : H, HasFDerivAt ℓ (innerSL ℝ (g x)) x) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    constrainedFBE ℓ g U γ u =
      (VariationalAnalysis.forwardBackwardEnvelope ℓ
        (VariationalAnalysis.charIndicator U) γ u).toReal := by
  have hgrad : gradient ℓ u = g u := by
    have hg : HasGradientAt ℓ (g u) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hdiff u).congr_fderiv (ContinuousLinearMap.ext fun v ↦ rfl)
    exact hg.gradient
  rw [constrainedFBE_eq_sub_add_infDist_sq ℓ g hne hclosed hconv hγ u,
    VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv ℓ
      (VariationalAnalysis.charIndicator U) hγ.ne' u,
    hgrad, VariationalAnalysis.highOrderMoreauEnv_charIndicator hne hγ (u - γ • g u),
    ← EReal.coe_add, EReal.toReal_coe]
  ring

/-- Continuity of `PaperLib.Optimization.constrainedFBE` whenever `ℓ` and `g` are continuous
and `0 < γ`. -/
theorem continuous_constrainedFBE {ℓ : H → ℝ} {g : H → H} (hℓ : Continuous ℓ) (hg : Continuous g)
    {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ}
    (hγ : 0 < γ) : Continuous (constrainedFBE ℓ g U γ) := by
  have hfun : constrainedFBE ℓ g U γ = fun u ↦
      ℓ u - (γ / 2) * ‖g u‖ ^ 2 + (2 * γ)⁻¹ * (Metric.infDist (u - γ • g u) U) ^ 2 :=
    funext (constrainedFBE_eq_sub_add_infDist_sq ℓ g hne hclosed hconv hγ)
  rw [hfun]
  have hsub : Continuous (fun u : H ↦ u - γ • g u) := continuous_id.sub (continuous_const.smul hg)
  have hinf : Continuous (fun u : H ↦ Metric.infDist (u - γ • g u) U) :=
    (Metric.continuous_infDist_pt U).comp hsub
  fun_prop

/-- Fundamental upper bound of `constrainedFBE` on `U`: for `0 < γ` and `u ∈ U`,
`constrainedFBE ℓ g U γ u ≤ ℓ u - (γ / 2) * ‖R_γ(u)‖ ^ 2`. -/
theorem constrainedFBE_le_sub_half_mul_norm_sq (ℓ : H → ℝ) (g : H → H) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {u : H}
    (hu : u ∈ U) :
    constrainedFBE ℓ g U γ u ≤
      ℓ u - (γ / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := by
  have h := constrainedFBE_add_le_quadUpperModel ℓ g hne hclosed hconv hγ u hu
  rw [quadUpperModel_def, sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero] at h
  have hres : (γ / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 =
      (2 * γ)⁻¹ * ‖u - projGradStep g U hne hclosed hconv γ u‖ ^ 2 := by
    rw [fixedPointResidual_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), mul_pow]
    field_simp [hγ.ne']
  linarith

/-- On the constraint set `U`, `constrainedFBE ℓ g U γ u ≤ ℓ u` for every `0 < γ`. -/
theorem constrainedFBE_le (ℓ : H → ℝ) (g : H → H) {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {u : H} (hu : u ∈ U) :
    constrainedFBE ℓ g U γ u ≤ ℓ u := by
  have h := constrainedFBE_le_sub_half_mul_norm_sq ℓ g hne hclosed hconv hγ hu
  have hnn : 0 ≤ (γ / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := by positivity
  linarith

/-- Fundamental lower bound of `constrainedFBE` in terms of `ℓ (T_γ(u))`: for
`TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and EVERY `u : H`,
`ℓ (T_γ(u)) + (γ * (1 - γ * L) / 2) * ‖R_γ(u)‖ ^ 2 ≤ constrainedFBE ℓ g U γ u`. -/
theorem apply_projGradStep_add_le_constrainedFBE {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    ℓ (projGradStep g U hne hclosed hconv γ u) +
        (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 ≤
      constrainedFBE ℓ g U γ u := by
  set p := projGradStep g U hne hclosed hconv γ u
  rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ u, quadUpperModel_def]
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq u p
  have hres : (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 =
      ((2 * γ)⁻¹ - L / 2) * ‖p - u‖ ^ 2 := by
    rw [fixedPointResidual_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), mul_pow,
      norm_sub_rev u p]
    field_simp [hγ.ne']
  linarith

/-- Line-segment descent along the projected-gradient direction: for
`TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, any `u : H`, and any `t ∈ Set.Icc 0 1`,
`constrainedFBE ℓ g U γ ((1 - t) • u + t • T_γ(u)) ≤
  constrainedFBE ℓ g U γ u - (t * (2 - t) / (2 * γ)) * (1 - γ * L) * ‖T_γ(u) - u‖ ^ 2`. -/
theorem constrainedFBE_segment_le {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    constrainedFBE ℓ g U γ ((1 - t) • u + t • projGradStep g U hne hclosed hconv γ u) ≤
      constrainedFBE ℓ g U γ u -
        (t * (2 - t) / (2 * γ)) * (1 - γ * L) *
          ‖projGradStep g U hne hclosed hconv γ u - u‖ ^ 2 := by
  set p := projGradStep g U hne hclosed hconv γ u
  set w := (1 - t) • u + t • p
  have hpU : p ∈ U := projGradStep_mem g hne hclosed hconv γ u
  have h1 : constrainedFBE ℓ g U γ w ≤ quadUpperModel ℓ g γ w p := by
    have h := constrainedFBE_add_le_quadUpperModel ℓ g hne hclosed hconv hγ w hpU
    have hnn : 0 ≤ (2 * γ)⁻¹ * ‖p - projGradStep g U hne hclosed hconv γ w‖ ^ 2 := by positivity
    linarith
  have hpw : p - w = (1 - t) • (p - u) := by
    dsimp only [w]
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hwu : w - u = t • (p - u) := by
    dsimp only [w]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hℓw : ℓ w ≤ ℓ u + t * ⟪g u, p - u⟫ + (L / 2) * t ^ 2 * ‖p - u‖ ^ 2 := by
    have h := hL.apply_le_add_inner_add_div_norm_sq u w
    rw [hwu, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1, mul_pow] at h
    linarith
  have hgw : ⟪g w, p - w⟫ ≤ (1 - t) * ⟪g u, p - u⟫ + L * t * (1 - t) * ‖p - u‖ ^ 2 := by
    have hcs : ⟪g w - g u, p - u⟫ ≤ L * t * ‖p - u‖ ^ 2 := by
      calc ⟪g w - g u, p - u⟫
          ≤ ‖g w - g u‖ * ‖p - u‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖w - u‖) * ‖p - u‖ :=
            mul_le_mul_of_nonneg_right (hL.lipschitz w u) (norm_nonneg _)
        _ = L * t * ‖p - u‖ ^ 2 := by
            rw [hwu, norm_smul, Real.norm_of_nonneg ht.1]; ring
    have h1mt : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rw [hpw, real_inner_smul_right]
    have hsplit : ⟪g w, p - u⟫ = ⟪g u, p - u⟫ + ⟪g w - g u, p - u⟫ := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    nlinarith
  have hnorm_pw : ‖p - w‖ ^ 2 = (1 - t) ^ 2 * ‖p - u‖ ^ 2 := by
    rw [hpw, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), mul_pow]
  have hquad_u : constrainedFBE ℓ g U γ u =
      ℓ u + ⟪g u, p - u⟫ + (2 * γ)⁻¹ * ‖p - u‖ ^ 2 := by
    rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ u,
      quadUpperModel_def]
  have hquad_w : quadUpperModel ℓ g γ w p = ℓ w + ⟪g w, p - w⟫ + (2 * γ)⁻¹ * ‖p - w‖ ^ 2 := rfl
  have hcoef : (2 * γ)⁻¹ * (1 - t) ^ 2 + (L / 2) * t ^ 2 + L * t * (1 - t) =
      (2 * γ)⁻¹ - (t * (2 - t) / (2 * γ)) * (1 - γ * L) := by
    field_simp [hγ.ne']
    ring
  rw [hquad_w, hnorm_pw] at h1
  rw [hquad_u]
  nlinarith

/-- One-step FBE descent under the projected-gradient step: for `TauCeti.HasLipschitzGrad L ℓ g`,
`0 < γ`, and EVERY `u : H`,
`constrainedFBE ℓ g U γ (T_γ(u)) ≤ constrainedFBE ℓ g U γ u - (γ * (1 - γ * L) / 2) * ‖R_γ(u)‖ ^ 2`.
-/
theorem constrainedFBE_projGradStep_le {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    constrainedFBE ℓ g U γ (projGradStep g U hne hclosed hconv γ u) ≤
      constrainedFBE ℓ g U γ u -
        (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := by
  have h1 := constrainedFBE_le ℓ g hne hclosed hconv hγ (projGradStep_mem g hne hclosed hconv γ u)
  have h2 := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
  linarith

/-- Quadratic upper bound on `constrainedFBE ℓ g U γ w - ℓ uStar` for any `uStar ∈ U` and any
`w : H`: `constrainedFBE ℓ g U γ w - ℓ uStar ≤ ((1 + γ * L) / (2 * γ)) * ‖w - uStar‖ ^ 2`. -/
theorem constrainedFBE_sub_le_of_mem {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {uStar : H} (huStar : uStar ∈ U) (w : H) :
    constrainedFBE ℓ g U γ w - ℓ uStar ≤ ((1 + γ * L) / (2 * γ)) * ‖w - uStar‖ ^ 2 := by
  have h1 : constrainedFBE ℓ g U γ w ≤ quadUpperModel ℓ g γ w uStar := by
    have h := constrainedFBE_add_le_quadUpperModel ℓ g hne hclosed hconv hγ w huStar
    have hnn : 0 ≤ (2 * γ)⁻¹ * ‖uStar - projGradStep g U hne hclosed hconv γ w‖ ^ 2 := by positivity
    linarith
  have hsand := (abs_le.1 (hL.abs_sub_sub_inner_le w uStar)).1
  rw [quadUpperModel_def] at h1
  have hcoef : (2 * γ)⁻¹ + L / 2 = (1 + γ * L) / (2 * γ) := by
    field_simp [hγ.ne']
  rw [norm_sub_rev uStar w] at h1 hsand
  nlinarith

/-- At any `γ`-critical point `uStar`, `constrainedFBE ℓ g U γ uStar = ℓ uStar` (for `0 < γ`). -/
theorem constrainedFBE_eq_of_isGammaCritical (ℓ : H → ℝ) {g : H → H} {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {uStar : H}
    (hcrit : IsGammaCritical g U hne hclosed hconv γ uStar) :
    constrainedFBE ℓ g U γ uStar = ℓ uStar := by
  rw [constrainedFBE_eq_quadUpperModel_projGradStep ℓ g hne hclosed hconv hγ uStar,
    isGammaCritical_iff.1 hcrit, quadUpperModel_def, sub_self, inner_zero_right, add_zero,
    norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

end ConstrainedFBE

/-! ### Equivalence of Minima for `0 < γ` and `γ * L < 1` -/

section MinimaEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every local minimizer of `ℓ` on `U` is `γ`-critical for any `0 < γ`. -/
private lemma isGammaCritical_of_isLocalMinOn {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) {uStar : H} (huStar : uStar ∈ U)
    (hloc : IsLocalMinOn ℓ U uStar) : IsGammaCritical g U hne hclosed hconv γ uStar := by
  rw [isGammaCritical_iff_isVariationalInequalitySol hne hclosed hconv hγ]
  refine ⟨huStar, fun v hv ↦ ?_⟩
  let path : ℝ → H := fun t ↦ (1 - t) • uStar + t • v
  have hpath_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, path t ∈ U := fun t ht ↦
    hconv huStar hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hpath_deriv : HasDerivAt path (v - uStar) 0 := by
    have hrew : path = fun t : ℝ ↦ uStar + t • (v - uStar) := by
      ext t; dsimp only [path]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hrew]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - uStar)).const_add uStar
  have hcomp : HasDerivAt (ℓ ∘ path) ⟪g uStar, v - uStar⟫ 0 := by
    have h0 : path 0 = uStar := by simp [path]
    have hfd : HasFDerivAt ℓ (innerSL ℝ (g uStar)) (path 0) := by
      rw [h0]; exact hL.hasFDerivAt uStar
    simpa [innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hpath_deriv
  have hpath_tendsto : Tendsto path (𝓝[≥] (0 : ℝ)) (𝓝[U] uStar) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous path :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have h0 : path 0 = uStar := by simp [path]
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
    · filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      exact hpath_mem t ht
  have hev_ge : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ℓ uStar ≤ (ℓ ∘ path) t := by
    have hloc' : ∀ᶠ y in 𝓝[U] uStar, ℓ uStar ≤ ℓ y := hloc
    exact hpath_tendsto.eventually hloc'
  by_contra hlt
  push Not at hlt
  have hslope := hcomp.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * ((ℓ ∘ path) t - (ℓ ∘ path) 0) < 0 := by
    have h1 := hslope.eventually (Iio_mem_nhds hlt)
    simpa [smul_eq_mul, zero_add] using h1
  have hev_ge' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ uStar ≤ (ℓ ∘ path) t :=
    hev_ge.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  obtain ⟨t, ⟨ht_neg, ht_ge⟩, ht_pos⟩ :=
    ((hev_neg.and hev_ge').and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  change 0 < t at ht_pos
  have h0 : (ℓ ∘ path) 0 = ℓ uStar := by simp [path]
  rw [h0] at ht_neg
  have hmul : (ℓ ∘ path) t - ℓ uStar < 0 := by
    have h := mul_lt_mul_of_pos_left ht_neg ht_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at h
    exact h
  linarith

/-- Every local minimizer of `constrainedFBE ℓ g U γ` is `γ`-critical when `0 < γ` and
`γ * L < 1`. -/
private lemma isGammaCritical_of_isLocalMin_constrainedFBE {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H}
    (hloc : IsLocalMin (constrainedFBE ℓ g U γ) uStar) :
    IsGammaCritical g U hne hclosed hconv γ uStar := by
  by_contra hnc
  set p := projGradStep g U hne hclosed hconv γ uStar
  have hne_p : p ≠ uStar := hnc
  have hnorm_pos : 0 < ‖p - uStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hne_p)
  have hseg_tendsto : Tendsto (fun t : ℝ ↦ (1 - t) • uStar + t • p) (𝓝[>] (0 : ℝ)) (𝓝 uStar) := by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) • uStar + t • p) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (1 - (0 : ℝ)) • uStar + (0 : ℝ) • p = uStar := by simp
    exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
  have hev_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      constrainedFBE ℓ g U γ uStar ≤ constrainedFBE ℓ g U γ ((1 - t) • uStar + t • p) :=
    hseg_tendsto.eventually hloc
  obtain ⟨t, ht_ge, ht_mem⟩ := (hev_ge.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hdec := constrainedFBE_segment_le hL hne hclosed hconv hγ uStar ⟨ht_mem.1.le, ht_mem.2.le⟩
  have hpos_term : 0 < (t * (2 - t) / (2 * γ)) * (1 - γ * L) * ‖p - uStar‖ ^ 2 :=
    mul_pos (mul_pos (div_pos (mul_pos ht_mem.1 (by linarith [ht_mem.2])) (by positivity))
      (sub_pos.2 hγL)) hnorm_pos
  linarith

private lemma tendsto_projGradStep_nhdsWithin {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} {uStar : H}
    (hcrit : IsGammaCritical g U hne hclosed hconv γ uStar) :
    Tendsto (projGradStep g U hne hclosed hconv γ) (𝓝 uStar) (𝓝[U] uStar) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (projGradStep_mem g hne hclosed hconv γ)⟩
  have hcont := (continuous_projGradStep hL.continuous_grad hne hclosed hconv γ).continuousAt
    (x := uStar)
  simpa [isGammaCritical_iff.1 hcrit] using hcont.tendsto

/-- Global infimum equality: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, `γ * L < 1`, and
`BddBelow (ℓ '' U)`, `sInf (Set.range (constrainedFBE ℓ g U γ)) = sInf (ℓ '' U)`. -/
theorem sInf_constrainedFBE_eq {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) (hbdd : BddBelow (ℓ '' U)) :
    sInf (Set.range (constrainedFBE ℓ g U γ)) = sInf (ℓ '' U) := by
  have hcoef : 0 ≤ γ * (1 - γ * L) / 2 :=
    div_nonneg (mul_nonneg hγ.le (sub_nonneg.2 hγL.le)) zero_le_two
  have hbdd_fbe : BddBelow (Set.range (constrainedFBE ℓ g U γ)) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
    have hnn : 0 ≤ (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := mul_nonneg hcoef (sq_nonneg _)
    have hm_p : m ≤ ℓ (projGradStep g U hne hclosed hconv γ u) :=
      hm ⟨projGradStep g U hne hclosed hconv γ u, projGradStep_mem g hne hclosed hconv γ u, rfl⟩
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image ℓ) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le hbdd_fbe ⟨u, rfl⟩).trans (constrainedFBE_le ℓ g hne hclosed hconv hγ hu)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
    have hnn : 0 ≤ (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 := mul_nonneg hcoef (sq_nonneg _)
    have hinf_le : sInf (ℓ '' U) ≤ ℓ (projGradStep g U hne hclosed hconv γ u) :=
      csInf_le hbdd ⟨projGradStep g U hne hclosed hconv γ u,
        projGradStep_mem g hne hclosed hconv γ u, rfl⟩
    linarith

/-- Equivalence of global minimizers: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and
`γ * L < 1`, `uStar` globally minimizes `constrainedFBE ℓ g U γ` on `H` if and only if
`uStar ∈ U` and `uStar` minimizes `ℓ` on `U`. -/
theorem isMinOn_constrainedFBE_univ_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    IsMinOn (constrainedFBE ℓ g U γ) Set.univ uStar ↔ uStar ∈ U ∧ IsMinOn ℓ U uStar := by
  constructor
  · intro hmin
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL
      (hmin.isLocalMin Filter.univ_mem)
    refine ⟨hcrit.mem, fun v hv ↦ ?_⟩
    have hle := hmin (Set.mem_univ v)
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at hle
    exact hle.trans (constrainedFBE_le ℓ g hne hclosed hconv hγ hv)
  · rintro ⟨huStar, hmin⟩
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hmin.isLocalMinOn
    intro u _
    change constrainedFBE ℓ g U γ uStar ≤ constrainedFBE ℓ g U γ u
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit]
    have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
    have hnn : 0 ≤ (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hγ.le (sub_nonneg.2 hγL.le)) zero_le_two) (sq_nonneg _)
    have hmp : ℓ uStar ≤ ℓ (projGradStep g U hne hclosed hconv γ u) :=
      hmin (projGradStep_mem g hne hclosed hconv γ u)
    linarith

/-- Equivalence of local minimizers: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and
`γ * L < 1`, `uStar` is a local minimizer of `constrainedFBE ℓ g U γ` on `H` if and only if
`uStar ∈ U` and `uStar` is a local minimizer of `ℓ` on `U`. -/
theorem isLocalMin_constrainedFBE_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    IsLocalMin (constrainedFBE ℓ g U γ) uStar ↔ uStar ∈ U ∧ IsLocalMinOn ℓ U uStar := by
  constructor
  · intro hloc
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL hloc
    refine ⟨hcrit.mem, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hloc, self_mem_nhdsWithin] with v hv hvU
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at hv
    exact hv.trans (constrainedFBE_le ℓ g hne hclosed hconv hγ hvU)
  · rintro ⟨huStar, hloc⟩
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hloc
    filter_upwards [(tendsto_projGradStep_nhdsWithin hL hne hclosed hconv hcrit).eventually hloc]
      with u hu
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit]
    have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
    have hnn : 0 ≤ (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hγ.le (sub_nonneg.2 hγL.le)) zero_le_two) (sq_nonneg _)
    linarith

private lemma lt_constrainedFBE_of_strict_projGradStep {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar u : H}
    (hcrit : IsGammaCritical g U hne hclosed hconv γ uStar) (hne_u : u ≠ uStar)
    (hstrict : projGradStep g U hne hclosed hconv γ u ≠ uStar →
      ℓ uStar < ℓ (projGradStep g U hne hclosed hconv γ u)) :
    constrainedFBE ℓ g U γ uStar < constrainedFBE ℓ g U γ u := by
  rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit]
  have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
  have hcoef : 0 < γ * (1 - γ * L) / 2 := div_pos (mul_pos hγ (sub_pos.2 hγL)) two_pos
  rcases eq_or_ne (projGradStep g U hne hclosed hconv γ u) uStar with hp_eq | hp_ne
  · have hres_ne : fixedPointResidual g U hne hclosed hconv γ u ≠ 0 := by
      rw [fixedPointResidual_def, hp_eq, ne_eq, smul_eq_zero]
      push Not
      exact ⟨inv_ne_zero hγ.ne', sub_ne_zero.2 hne_u⟩
    have hpos : 0 < (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
      mul_pos hcoef (sq_pos_of_pos (norm_pos_iff.2 hres_ne))
    rw [hp_eq] at hlow
    linarith
  · have hlt := hstrict hp_ne
    have hnn : 0 ≤ (γ * (1 - γ * L) / 2) *
        ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 :=
      mul_nonneg hcoef.le (sq_nonneg _)
    linarith

/-- Equivalence of strict global minimizers: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and
`γ * L < 1`, `uStar` is a strict global minimizer of `constrainedFBE ℓ g U γ` on `H` if and only
if `uStar ∈ U` and `uStar` is a strict global minimizer of `ℓ` on `U`. -/
theorem isStrictMinOn_constrainedFBE_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    (∀ u ≠ uStar, constrainedFBE ℓ g U γ uStar < constrainedFBE ℓ g U γ u) ↔
      uStar ∈ U ∧ ∀ v ∈ U, v ≠ uStar → ℓ uStar < ℓ v := by
  constructor
  · intro hstrict
    have hmin : IsMinOn (constrainedFBE ℓ g U γ) Set.univ uStar := fun u _ ↦
      (eq_or_ne u uStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict u h).le
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL
      (hmin.isLocalMin Filter.univ_mem)
    refine ⟨hcrit.mem, fun v hv hne_v ↦ ?_⟩
    have hlt := hstrict v hne_v
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at hlt
    exact lt_of_lt_of_le hlt (constrainedFBE_le ℓ g hne hclosed hconv hγ hv)
  · rintro ⟨huStar, hstrict⟩
    have hmin : IsMinOn ℓ U uStar := fun v hv ↦
      (eq_or_ne v uStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict v hv h).le
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hmin.isLocalMinOn
    exact fun u hne_u ↦ lt_constrainedFBE_of_strict_projGradStep hL hne hclosed hconv hγ hγL hcrit
      hne_u (hstrict _ (projGradStep_mem g hne hclosed hconv γ u))

/-- Equivalence of strict local minimizers: for `TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and
`γ * L < 1`, `uStar` is a strict local minimizer of `constrainedFBE ℓ g U γ` on `H` if and only
if `uStar ∈ U` and `uStar` is a strict local minimizer of `ℓ` on `U`. -/
theorem isStrictLocalMin_constrainedFBE_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    (∀ᶠ u in 𝓝 uStar, u ≠ uStar → constrainedFBE ℓ g U γ uStar < constrainedFBE ℓ g U γ u) ↔
      uStar ∈ U ∧ ∀ᶠ v in 𝓝[U] uStar, v ≠ uStar → ℓ uStar < ℓ v := by
  constructor
  · intro hstrict
    have hloc : IsLocalMin (constrainedFBE ℓ g U γ) uStar :=
      hstrict.mono fun u hu ↦ (eq_or_ne u uStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hu h).le
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL hloc
    refine ⟨hcrit.mem, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hstrict, self_mem_nhdsWithin] with v hv hvU hne_v
    have hlt := hv hne_v
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at hlt
    exact lt_of_lt_of_le hlt (constrainedFBE_le ℓ g hne hclosed hconv hγ hvU)
  · rintro ⟨huStar, hstrict⟩
    have hloc : IsLocalMinOn ℓ U uStar :=
      hstrict.mono fun v hv ↦ (eq_or_ne v uStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hv h).le
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hloc
    filter_upwards [(tendsto_projGradStep_nhdsWithin hL hne hclosed hconv hcrit).eventually hstrict]
      with u hu hne_u
    exact lt_constrainedFBE_of_strict_projGradStep hL hne hclosed hconv hγ hγL hcrit hne_u hu

/-- Key quadratic-growth algebraic estimate: if `ℓ uStar + (μ / 2) * ‖p - uStar‖ ^ 2 ≤ ℓ p`
and `0 < c_1 := (1 - γ * L) / γ`, then
`ℓ uStar + (min μ ((1 - γ * L) / γ) / 4) * ‖u - uStar‖ ^ 2 ≤ constrainedFBE ℓ g U γ u`. -/
private lemma quadGrowth_constrainedFBE_step {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ μ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) (hμ : 0 < μ) {uStar u : H}
    (hgrowth : ℓ uStar + (μ / 2) * ‖projGradStep g U hne hclosed hconv γ u - uStar‖ ^ 2 ≤
      ℓ (projGradStep g U hne hclosed hconv γ u)) :
    ℓ uStar + ((min μ ((1 - γ * L) / γ) / 2) / 2) * ‖u - uStar‖ ^ 2 ≤
      constrainedFBE ℓ g U γ u := by
  set p := projGradStep g U hne hclosed hconv γ u
  set c := min μ ((1 - γ * L) / γ)
  have hc_pos : 0 < c := lt_min hμ (div_pos (sub_pos.2 hγL) hγ)
  have hc_le_μ : c ≤ μ := min_le_left _ _
  have hc_le_γ : c ≤ (1 - γ * L) / γ := min_le_right _ _
  have hlow := apply_projGradStep_add_le_constrainedFBE hL hne hclosed hconv hγ u
  have hres_sq : (γ * (1 - γ * L) / 2) * ‖fixedPointResidual g U hne hclosed hconv γ u‖ ^ 2 =
      (((1 - γ * L) / γ) / 2) * ‖u - p‖ ^ 2 := by
    rw [fixedPointResidual_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), mul_pow]
    change (γ * (1 - γ * L) / 2) * (γ⁻¹ ^ 2 * ‖u - p‖ ^ 2) = (((1 - γ * L) / γ) / 2) * ‖u - p‖ ^ 2
    field_simp [hγ.ne']
  rw [hres_sq] at hlow
  have htri : ‖u - uStar‖ ^ 2 ≤ 2 * (‖u - p‖ ^ 2 + ‖p - uStar‖ ^ 2) := by
    have h1 : ‖u - uStar‖ ≤ ‖u - p‖ + ‖p - uStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u - p) (p - uStar)
    have h2 : ‖u - uStar‖ ^ 2 ≤ (‖u - p‖ + ‖p - uStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖u - p‖ - ‖p - uStar‖)]
  have hc1 : (c / 2) * ‖p - uStar‖ ^ 2 ≤ (μ / 2) * ‖p - uStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖p - uStar‖]
  have hc2 : (c / 2) * ‖u - p‖ ^ 2 ≤ (((1 - γ * L) / γ) / 2) * ‖u - p‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u - p‖]
  nlinarith

/-- Equivalence of global quadratic-growth (strong) minimizers: for
`TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and `γ * L < 1`, `uStar` is a strong global minimizer
of `constrainedFBE ℓ g U γ` on `H` if and only if `uStar ∈ U` and `uStar` is a strong global
minimizer of `ℓ` on `U`. -/
theorem hasQuadGrowth_constrainedFBE_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    (∃ μ > 0, ∀ u : H,
      constrainedFBE ℓ g U γ uStar + (μ / 2) * ‖u - uStar‖ ^ 2 ≤ constrainedFBE ℓ g U γ u) ↔
    uStar ∈ U ∧ ∃ μ > 0, ∀ v ∈ U, ℓ uStar + (μ / 2) * ‖v - uStar‖ ^ 2 ≤ ℓ v := by
  constructor
  · rintro ⟨μ, hμ, hgrowth⟩
    have hmin : IsMinOn (constrainedFBE ℓ g U γ) Set.univ uStar := fun u _ ↦ by
      change constrainedFBE ℓ g U γ uStar ≤ constrainedFBE ℓ g U γ u
      linarith [hgrowth u, mul_nonneg (half_pos hμ).le (sq_nonneg ‖u - uStar‖)]
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL
      (hmin.isLocalMin Filter.univ_mem)
    refine ⟨hcrit.mem, μ, hμ, fun v hv ↦ ?_⟩
    have h := hgrowth v
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at h
    exact h.trans (constrainedFBE_le ℓ g hne hclosed hconv hγ hv)
  · rintro ⟨huStar, μ, hμ, hgrowth⟩
    have hmin : IsMinOn ℓ U uStar := fun v hv ↦ by
      change ℓ uStar ≤ ℓ v
      linarith [hgrowth v hv, mul_nonneg (half_pos hμ).le (sq_nonneg ‖v - uStar‖)]
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hmin.isLocalMinOn
    refine ⟨min μ ((1 - γ * L) / γ) / 2,
      half_pos (lt_min hμ (div_pos (sub_pos.2 hγL) hγ)), fun u ↦ ?_⟩
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit]
    exact quadGrowth_constrainedFBE_step hL hne hclosed hconv hγ hγL hμ
      (hgrowth _ (projGradStep_mem g hne hclosed hconv γ u))

/-- Equivalence of local quadratic-growth (strong local) minimizers: for
`TauCeti.HasLipschitzGrad L ℓ g`, `0 < γ`, and `γ * L < 1`, `uStar` is a strong local minimizer of
`constrainedFBE ℓ g U γ` on `H` if and only if `uStar ∈ U` and `uStar` is a strong local minimizer
of `ℓ` on `U`. -/
theorem hasLocalQuadGrowth_constrainedFBE_iff {L : ℝ} {ℓ : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L ℓ g) {U : Set H} (hne : U.Nonempty) (hclosed : IsClosed U)
    (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (hγL : γ * L < 1) {uStar : H} :
    (∃ μ > 0, ∀ᶠ u in 𝓝 uStar,
      constrainedFBE ℓ g U γ uStar + (μ / 2) * ‖u - uStar‖ ^ 2 ≤ constrainedFBE ℓ g U γ u) ↔
    uStar ∈ U ∧ ∃ μ > 0, ∀ᶠ v in 𝓝[U] uStar, ℓ uStar + (μ / 2) * ‖v - uStar‖ ^ 2 ≤ ℓ v := by
  constructor
  · rintro ⟨μ, hμ, hgrowth⟩
    have hloc : IsLocalMin (constrainedFBE ℓ g U γ) uStar :=
      hgrowth.mono fun u hu ↦ by linarith [mul_nonneg (half_pos hμ).le (sq_nonneg ‖u - uStar‖)]
    have hcrit := isGammaCritical_of_isLocalMin_constrainedFBE hL hne hclosed hconv hγ hγL hloc
    refine ⟨hcrit.mem, μ, hμ, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hgrowth, self_mem_nhdsWithin] with v hv hvU
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit] at hv
    exact hv.trans (constrainedFBE_le ℓ g hne hclosed hconv hγ hvU)
  · rintro ⟨huStar, μ, hμ, hgrowth⟩
    have hloc : IsLocalMinOn ℓ U uStar :=
      hgrowth.mono fun v hv ↦ by linarith [mul_nonneg (half_pos hμ).le (sq_nonneg ‖v - uStar‖)]
    have hcrit := isGammaCritical_of_isLocalMinOn hL hne hclosed hconv hγ huStar hloc
    refine ⟨min μ ((1 - γ * L) / γ) / 2,
      half_pos (lt_min hμ (div_pos (sub_pos.2 hγL) hγ)), ?_⟩
    filter_upwards [(tendsto_projGradStep_nhdsWithin hL hne hclosed hconv hcrit).eventually hgrowth]
      with u hu
    rw [constrainedFBE_eq_of_isGammaCritical ℓ hne hclosed hconv hγ hcrit]
    exact quadGrowth_constrainedFBE_step hL hne hclosed hconv hγ hγL hμ hu

end MinimaEquivalence

/-! ### `C¹` Differentiability of the Constrained FBE when `ℓ ∈ C²` -/

section SmoothFBE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma convex_epigraph_charIndicator {U : Set H} (hconv : Convex ℝ U) :
    Convex ℝ {q : H × ℝ | VariationalAnalysis.charIndicator U q.1 ≤ q.2} := by
  have heq : {q : H × ℝ | VariationalAnalysis.charIndicator U q.1 ≤ q.2} =
      U ×ˢ Set.Ici (0 : ℝ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hq : q.1 ∈ U
    · simp [hq, VariationalAnalysis.charIndicator_of_mem]
    · simp [hq, VariationalAnalysis.charIndicator_of_notMem, EReal.coe_ne_top]
  rw [heq]
  exact hconv.prod (convex_Ici (0 : ℝ))

private lemma proximalOp_charIndicator_eq_hilbertProjection {U : Set H} (hne : U.Nonempty)
    (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (z : H) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator U) γ.toNNReal z =
      GameTheory.hilbertProjection U hne hclosed.isComplete hconv z := by
  have hψ : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator U) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot U,
      let ⟨u₀, hu₀⟩ := hne; ⟨u₀, by simp [hu₀]⟩⟩
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator U) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  have hepi := convex_epigraph_charIndicator hconv
  have hsing := VariationalAnalysis.highOrderProxOp_two_eq_singleton_proximalOp hψ hepi hlsc hγ z
  rw [VariationalAnalysis.highOrderProxOp_charIndicator hne hγ z] at hsing
  have hp_mem : GameTheory.hilbertProjection U hne hclosed.isComplete hconv z ∈
      {y ∈ U | dist z y = Metric.infDist z U} := by
    refine ⟨GameTheory.hilbertProjection_mem U hne hclosed.isComplete hconv z, ?_⟩
    rw [dist_eq_norm]
    have hinf := GameTheory.norm_sub_hilbertProjection_eq_iInf U hne hclosed.isComplete hconv z
    refine le_antisymm ?_ ?_
    · rw [hinf]
      have hne_sub : Nonempty ↥U := hne.to_subtype
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w, hwU, hlt⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right _ hε)
      exact (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨w, hwU⟩).trans
        (by simpa [dist_eq_norm] using hlt.le)
    · simpa [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (x := z)
          (GameTheory.hilbertProjection_mem U hne hclosed.isComplete hconv z)
  rw [hsing, Set.mem_singleton_iff] at hp_mem
  exact hp_mem.symm

/-- Exact gradient formula for the constrained FBE when `ℓ ∈ C²`: for `ContDiff ℝ 2 ℓ`, `0 < γ`,
and any `u : H`, `constrainedFBE ℓ (gradient ℓ) U γ` has Fréchet gradient
`(I - γ • fderiv ℝ (gradient ℓ) u) (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u)`
at `u`. -/
theorem hasGradientAt_constrainedFBE_of_contDiff {ℓ : H → ℝ} (hℓ : ContDiff ℝ 2 ℓ) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) (u : H) :
    HasGradientAt (constrainedFBE ℓ (gradient ℓ) U γ)
      ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
        (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u)) u := by
  have hdiff : ∀ x : H, HasFDerivAt ℓ (innerSL ℝ (gradient ℓ x)) x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.1
      (hℓ.differentiable (by norm_num) x).hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hfun : constrainedFBE ℓ (gradient ℓ) U γ =
      fun z ↦ (VariationalAnalysis.forwardBackwardEnvelope ℓ
        (VariationalAnalysis.charIndicator U) γ z).toReal :=
    funext (constrainedFBE_eq_toReal_forwardBackwardEnvelope hdiff hne hclosed hconv hγ)
  rw [hfun]
  have hψ : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator U) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot U,
      let ⟨u₀, hu₀⟩ := hne; ⟨u₀, by simp [hu₀]⟩⟩
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator U) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  have hgrad := VariationalAnalysis.hasGradientAt_toReal_forwardBackwardEnvelope_of_convex
    (hℓ.contDiffAt (x := u)) hψ (convex_epigraph_charIndicator hconv) hlsc hγ
  have hprox := proximalOp_charIndicator_eq_hilbertProjection hne hclosed hconv hγ
    (u - γ • gradient ℓ u)
  rw [hprox] at hgrad
  have hvec : γ⁻¹ • ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
      (u - GameTheory.hilbertProjection U hne hclosed.isComplete hconv (u - γ • gradient ℓ u))) =
      (ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
        (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u) := by
    rw [fixedPointResidual_def, projGradStep_def, map_smul]
  exact hvec ▸ hgrad

/-- Continuous differentiability (`C¹`) of the constrained FBE when `ℓ ∈ C²` and `0 < γ`. -/
theorem contDiff_one_constrainedFBE_of_contDiff_two {ℓ : H → ℝ} (hℓ : ContDiff ℝ 2 ℓ) {U : Set H}
    (hne : U.Nonempty) (hclosed : IsClosed U) (hconv : Convex ℝ U) {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ 1 (constrainedFBE ℓ (gradient ℓ) U γ) := by
  rw [contDiff_one_iff_fderiv]
  have hgrad_at : ∀ u : H, HasGradientAt (constrainedFBE ℓ (gradient ℓ) U γ)
      ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
        (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u)) u :=
    hasGradientAt_constrainedFBE_of_contDiff hℓ hne hclosed hconv hγ
  refine ⟨fun u ↦ (hgrad_at u).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (constrainedFBE ℓ (gradient ℓ) U γ) =
      fun u ↦ InnerProductSpace.toDual ℝ H
        ((ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u)
          (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ u)) := by
    ext u v
    have hfd := (hasGradientAt_iff_hasFDerivAt.1 (hgrad_at u)).fderiv
    exact congrArg (· v) hfd
  rw [hfderiv_eq]
  have hH_cont : Continuous (fderiv ℝ (gradient ℓ)) :=
    (hℓ.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hL_cont : Continuous (fun u : H ↦
      ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient ℓ) u) :=
    continuous_const.sub (hH_cont.const_smul γ)
  have hR_cont : Continuous (fixedPointResidual (gradient ℓ) U hne hclosed hconv γ) :=
    continuous_fixedPointResidual (hℓ.continuous_gradient (by norm_num)) hne hclosed hconv γ
  exact (InnerProductSpace.toDual ℝ H).continuous.comp (hL_cont.clm_apply hR_cont)

end SmoothFBE

/-! ### Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Positive nonconvex smoothness witness: `ℓ(u) = Real.sin (2 * u)` on `ℝ` has `4`-Lipschitz
gradient `u ↦ 2 * Real.cos (2 * u)`. -/
theorem hasLipschitzGrad_sin_two_mul :
    TauCeti.HasLipschitzGrad 4 (fun u : ℝ ↦ Real.sin (2 * u))
      (fun u : ℝ ↦ 2 * Real.cos (2 * u)) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hc : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (Real.cos (2 * x) * 2) x :=
      (Real.hasDerivAt_sin (2 * x)).comp x hlin
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (2 * Real.cos (2 * x)) x :=
      hc.congr_deriv (mul_comm _ _)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [innerSL_apply_apply, RCLike.inner_apply])
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, show 2 * Real.cos (2 * x) - 2 * Real.cos (2 * y) =
      2 * (Real.cos (2 * x) - Real.cos (2 * y)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    have hcos : |Real.cos (2 * x) - Real.cos (2 * y)| ≤ |2 * x - 2 * y| := by
      have h1 := Real.abs_sin_sub_sin_le (Real.pi / 2 - 2 * x) (Real.pi / 2 - 2 * y)
      rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub,
        show Real.pi / 2 - 2 * x - (Real.pi / 2 - 2 * y) = -(2 * x - 2 * y) by ring, abs_neg] at h1
      exact h1
    have habs : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith

/-- Positive nonconvex FBE witness on `U = [0, 2]`: for `ℓ(u) = Real.sin (2 * u)` (`L = 4`) and
`γ = 3 / 20` (`0 < γ`, `γ * 4 < 1`), the local minimizers of `constrainedFBE` on `ℝ` coincide
exactly with the local minimizers of `ℓ` on `[0, 2]`. -/
theorem isLocalMin_constrainedFBE_sin_two_mul_iff (uStar : ℝ) :
    (0 : ℝ) < (3 / 20 : ℝ) ∧ (3 / 20 : ℝ) * 4 < 1 ∧
      (IsLocalMin (constrainedFBE (fun u : ℝ ↦ Real.sin (2 * u))
        (fun u : ℝ ↦ 2 * Real.cos (2 * u)) (Set.Icc (0 : ℝ) 2) (3 / 20)) uStar ↔
        uStar ∈ Set.Icc (0 : ℝ) 2 ∧
          IsLocalMinOn (fun u : ℝ ↦ Real.sin (2 * u)) (Set.Icc (0 : ℝ) 2) uStar) := by
  have hne : (Set.Icc (0 : ℝ) 2).Nonempty := ⟨0, by norm_num⟩
  refine ⟨by norm_num, by norm_num,
    isLocalMin_constrainedFBE_iff hasLipschitzGrad_sin_two_mul hne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num)⟩

/-- On `U = [-1, 1]`, `0` is a strict global minimizer of the `1`-smooth quadratic
`ℓ(u) = u ^ 2 / 2` (`TauCeti.hasLipschitzGrad_half_norm_sq`). -/
theorem isStrictMinOn_half_sq_Icc_zero :
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ v ∈ Set.Icc (-1 : ℝ) 1, v ≠ 0 → (0 : ℝ) ^ 2 / 2 < v ^ 2 / 2 := by
  refine ⟨by norm_num, fun v _ hv ↦ ?_⟩
  have hsq : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  linarith

/-- Sharpness counterexample at `γ * L > 1`: for `ℓ(u) = u ^ 2 / 2` (`L = 1`) on `U = [-1, 1]` at
`γ = 2` (`γ * L = 2 > 1`), `constrainedFBE ℓ id U 2 u = -(u ^ 2) / 2` on `[-1, 1]`, so `0` is NOT
a local minimizer of `constrainedFBE ℓ id U 2` even though `0` is a strict global minimizer of `ℓ`
on `[-1, 1]`. -/
theorem not_isLocalMin_constrainedFBE_half_sq_two_zero :
    ¬ IsLocalMin (constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id (Set.Icc (-1 : ℝ) 1) 2) 0 := by
  let U : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hne : U.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hval : ∀ u ∈ U, constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id U 2 u = -(u ^ 2) / 2 := by
    intro u hu
    rw [constrainedFBE_eq_sub_add_infDist_sq _ _ hne isClosed_Icc (convex_Icc (-1) 1)
      (by norm_num : (0 : ℝ) < 2) u]
    have hneg_mem : u - (2 : ℝ) • id u ∈ U := by
      have hrew : u - (2 : ℝ) • id u = -u := by simp; ring
      rw [hrew]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Metric.infDist_zero_of_mem hneg_mem, id_eq, Real.norm_eq_abs, sq_abs]
    ring
  intro hloc
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hball⟩ := hloc
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε) one_pos
  have ht_lt : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht_mem : t ∈ U := ⟨by linarith, min_le_right _ _⟩
  have h0_mem : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hle := hball ht_lt
  rw [hval t ht_mem, hval 0 h0_mem] at hle
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  linarith

/-- Boundary evaluation at `γ * L = 1`: for `ℓ(u) = u ^ 2 / 2` (`L = 1`) on `U = [1, 2]` at
`γ = 1`, `constrainedFBE ℓ id U 1 u = 1 / 2` identically on `ℝ`. -/
theorem constrainedFBE_half_sq_Icc_one_two_eq (u : ℝ) :
    constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id (Set.Icc (1 : ℝ) 2) 1 u = 1 / 2 := by
  let U : Set ℝ := Set.Icc (1 : ℝ) 2
  have hne : U.Nonempty := ⟨1, ⟨le_rfl, by norm_num⟩⟩
  rw [constrainedFBE_eq_sub_add_infDist_sq _ _ hne isClosed_Icc (convex_Icc 1 2) one_pos u]
  have harg : u - (1 : ℝ) • id u = 0 := by simp
  have hinf : Metric.infDist (0 : ℝ) U = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist hne).2 fun y hy ↦ ?_)
    · have h := Metric.infDist_le_dist_of_mem (x := (0 : ℝ))
        (show (1 : ℝ) ∈ U from ⟨le_rfl, by norm_num⟩)
      simpa [Real.dist_eq] using h
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hy.1])]
      exact hy.1
  rw [harg, hinf, id_eq, Real.norm_eq_abs, sq_abs]
  ring

/-- Sharpness counterexample at the boundary `γ * L = 1`: for `ℓ(u) = u ^ 2 / 2` (`L = 1`) on
`U = [1, 2]` at `γ = 1`, `0 ∉ U` is a global minimizer of `constrainedFBE ℓ id U 1` on `ℝ`,
showing that the strict condition `γ * L < 1` in `isMinOn_constrainedFBE_univ_iff` and
`isLocalMin_constrainedFBE_iff` cannot be relaxed to `γ * L ≤ 1`. -/
theorem isMinOn_constrainedFBE_half_sq_one_zero_notMem :
    (0 : ℝ) ∉ Set.Icc (1 : ℝ) 2 ∧
      IsMinOn (constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id (Set.Icc (1 : ℝ) 2) 1) Set.univ 0 := by
  refine ⟨by norm_num, fun u _ ↦ ?_⟩
  change constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id (Set.Icc (1 : ℝ) 2) 1 0 ≤
    constrainedFBE (fun x : ℝ ↦ x ^ 2 / 2) id (Set.Icc (1 : ℝ) 2) 1 u
  rw [constrainedFBE_half_sq_Icc_one_two_eq u, constrainedFBE_half_sq_Icc_one_two_eq 0]

end Witnesses

end PaperLib.Optimization
