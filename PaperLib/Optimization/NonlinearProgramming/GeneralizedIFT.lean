module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Generalized Implicit Function Theorems, KKT Strong Regularity, and A.E. Calculus

Local implicit function theorems for strongly monotone operators and strongly regular variational
inclusions in complete real inner product spaces, block saddle-point / KKT strong regularity, and
finite-dimensional almost-everywhere calculus tools for locally Lipschitz maps:

1. **Strongly monotone implicit function theorem**: ball-level unique root existence
   (`existsUnique_root_closedBall_of_stronglyMonotone`) under `‖F x₀‖ < σ * r_x`, and the
   parametric strongly monotone IFT (`exists_implicit_root_of_stronglyMonotone`) with sharp
   perturbation and `L_θ / σ` Lipschitz bounds.
2. **Generalized IFT for variational inclusions & KKT strong regularity**: `IsLipschitzVIInverse`
   predicate (`isLipschitzVIInverse_def`, `isLipschitzVIInverse_iff`), normal-cone inclusion bridge
   (`isVariationalInequalitySol_iff_neg_mem_hilbertNormalCone`), Robinson / Dontchev–Rockafellar
   generalized IFT (`exists_implicit_vi_sol_of_strongRegularity`), and global Lipschitz
   invertibility of coercive saddle-point operators in Hilbert spaces
   (`exists_lipschitz_inverse_saddle_vi`) and finite-dimensional KKT linearizations
   (`exists_lipschitz_inverse_kkt_linearization`, valid down to `α = 0`).
3. **Stampacchia zero-set lemma, line-perturbation monotonicity, and `$C^1$` upgrade**:
   `ae_fderiv_eq_zero_on_zero_set` (and `ae_fderiv_eq_zero_on_zero_set_of_locallyLipschitzOn`),
   `strongMonotoneOn_of_ae_inner_fderiv_ge`,
   `hasGradientAt_of_locallyLipschitzOn_of_ae_fderiv_eq`, and
   `contDiffOn_one_of_locallyLipschitzOn_of_ae_fderiv_eq`.
4. **Nontrivial positive and sharpness witnesses**: non-differentiable `1`-Lipschitz implicit VI
   solution `max θ 0` on `ℝ`, negative witness `not_isLipschitzVIInverse_zero_real`, a `Fin 2` KKT
   linearization witness at `α = 0`, and non-differentiable strongly monotone `x ↦ x + max x 0`.

## Main declarations

- `Optimization.existsUnique_root_closedBall_of_stronglyMonotone`,
  `Optimization.exists_implicit_root_of_stronglyMonotone`.
- `Optimization.IsLipschitzVIInverse`, `Optimization.isLipschitzVIInverse_def`,
  `Optimization.isLipschitzVIInverse_iff`, `Optimization.IsLipschitzVIInverse.sol`,
  `Optimization.IsLipschitzVIInverse.unique`, `Optimization.IsLipschitzVIInverse.norm_sub_le`,
  `Optimization.isVariationalInequalitySol_iff_neg_mem_hilbertNormalCone`,
  `Optimization.exists_implicit_vi_sol_of_strongRegularity`,
  `Optimization.exists_lipschitz_inverse_saddle_vi`,
  `Optimization.exists_lipschitz_inverse_kkt_linearization`.
- `Optimization.ae_fderiv_eq_zero_on_zero_set`,
  `Optimization.ae_fderiv_eq_zero_on_zero_set_of_locallyLipschitzOn`,
  `Optimization.strongMonotoneOn_of_ae_inner_fderiv_ge`,
  `Optimization.hasGradientAt_of_locallyLipschitzOn_of_ae_fderiv_eq`,
  `Optimization.contDiffOn_one_of_locallyLipschitzOn_of_ae_fderiv_eq`.
- `Optimization.exists_nondiff_implicit_vi_sol_real`,
  `Optimization.not_isLipschitzVIInverse_zero_real`,
  `Optimization.exists_kkt_linearization_fin2_zero_reg`,
  `Optimization.isStronglyMonotoneOperatorOn_add_max_zero`.

## References

* Gopal Tiwari, Md Abu Talhamainuddin Ansary, *Adaptive Variance-Reduced Stochastic Sequential
  (Quadratic Constrained) Quadratic Programming*, arXiv:2610.18428 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Strongly Monotone Implicit Function Theorem -/

section StronglyMonotoneIFT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Ball-level root existence for strongly monotone Lipschitz operators**: if `F : E → E` is
`σ`-strongly monotone (`0 < σ`) and `L_x`-Lipschitz on `Metric.closedBall x₀ r_x` (`0 < r_x`), and
`‖F x₀‖ < σ * r_x`, then `F` admits a unique root `x ∈ Metric.closedBall x₀ r_x`. -/
theorem existsUnique_root_closedBall_of_stronglyMonotone {F : E → E} {x₀ : E} {r_x σ L_x : ℝ}
    (hrx : 0 < r_x) (hσ : 0 < σ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Metric.closedBall x₀ r_x) σ F)
    (hlip : ∀ x₁ ∈ Metric.closedBall x₀ r_x, ∀ x₂ ∈ Metric.closedBall x₀ r_x,
      ‖F x₁ - F x₂‖ ≤ L_x * ‖x₁ - x₂‖)
    (hres : ‖F x₀‖ < σ * r_x) :
    ∃! x, x ∈ Metric.closedBall x₀ r_x ∧ F x = 0 := by
  let K : Set E := Metric.closedBall x₀ r_x
  have hx₀K : x₀ ∈ K := Metric.mem_closedBall_self hrx.le
  obtain ⟨xStar, hxStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      ⟨x₀, hx₀K⟩ Metric.isClosed_closedBall.isComplete (convex_closedBall x₀ r_x)
      hσ (le_max_left σ L_x) hstrong fun x₁ hx₁ x₂ hx₂ ↦
        (hlip x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_right (le_max_right σ L_x) (norm_nonneg _))
  have hnorm_lt : ‖xStar - x₀‖ < r_x := by
    have hvi := hxStar.inner_nonneg hx₀K
    rw [show x₀ - xStar = -(xStar - x₀) by abel, inner_neg_right] at hvi
    have hstr := hstrong xStar hxStar.mem x₀ hx₀K; rw [inner_sub_left] at hstr
    have hcs : -⟪F x₀, xStar - x₀⟫ ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-F x₀) (xStar - x₀)
    have hle : σ * ‖xStar - x₀‖ ≤ ‖F x₀‖ := by
      rcases eq_or_ne xStar x₀ with rfl | hne
      · simp
      · refine le_of_mul_le_mul_right ?_ (norm_sub_pos_iff.mpr hne)
        have hsq : σ * ‖xStar - x₀‖ ^ 2 ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by linarith
        simpa only [sq, mul_assoc] using hsq
    nlinarith
  have hFx : F xStar = 0 := by
    by_contra hne
    have hFn : 0 < ‖F xStar‖ := norm_pos_iff.mpr hne
    set t : ℝ := (r_x - ‖xStar - x₀‖) / ‖F xStar‖
    have ht : 0 < t := div_pos (sub_pos.mpr hnorm_lt) hFn
    have hyK : xStar - t • F xStar ∈ K := by
      rw [Metric.mem_closedBall, dist_eq_norm, show xStar - t • F xStar - x₀ =
        (xStar - x₀) - t • F xStar by abel]
      calc ‖(xStar - x₀) - t • F xStar‖ ≤ ‖xStar - x₀‖ + ‖t • F xStar‖ := norm_sub_le _ _
        _ = ‖xStar - x₀‖ + t * ‖F xStar‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ = r_x := by dsimp [t]; field_simp; ring
    have hvi := hxStar.inner_nonneg hyK
    rw [show xStar - t • F xStar - xStar = -(t • F xStar) by abel, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hvi
    linarith [mul_pos ht (sq_pos_of_pos hFn)]
  exact ⟨xStar, ⟨hxStar.mem, hFx⟩, fun x ⟨hxK, hFx0⟩ ↦
    huniq x ⟨hxK, fun _ _ ↦ by rw [hFx0, inner_zero_left]⟩⟩

/-- **Strongly monotone implicit function theorem**: if `G : Θ → E → E` satisfies `G θ₀ x₀ = 0`,
is uniformly `σ`-strongly monotone (`0 < σ`) and `L_x`-Lipschitz in `x` on
`Metric.closedBall x₀ r_x` for `θ ∈ Metric.closedBall θ₀ r_θ`, and is uniformly `L_θ`-Lipschitz
in `θ` (`0 ≤ L_θ`), then there exist `δ ∈ (0, r_θ]` and a unique local implicit root map
`xStar : Θ → E` on `Metric.closedBall θ₀ δ` satisfying `xStar θ₀ = x₀`,
`‖xStar θ₁ - xStar θ₂‖ ≤ ‖G θ₁ (xStar θ₂) - G θ₂ (xStar θ₂)‖ / σ`, and
`‖xStar θ₁ - xStar θ₂‖ ≤ (L_θ / σ) * dist θ₁ θ₂`. -/
theorem exists_implicit_root_of_stronglyMonotone {Θ : Type*} [PseudoMetricSpace Θ]
    {G : Θ → E → E} {θ₀ : Θ} {x₀ : E} {r_θ r_x σ L_x L_θ : ℝ}
    (hrθ : 0 < r_θ) (hrx : 0 < r_x) (hσ : 0 < σ) (hLθ : 0 ≤ L_θ) (h0 : G θ₀ x₀ = 0)
    (hstrong : ∀ θ ∈ Metric.closedBall θ₀ r_θ,
      GameTheory.IsStronglyMonotoneOperatorOn (Metric.closedBall x₀ r_x) σ (G θ))
    (hlip_x : ∀ θ ∈ Metric.closedBall θ₀ r_θ,
      ∀ x₁ ∈ Metric.closedBall x₀ r_x, ∀ x₂ ∈ Metric.closedBall x₀ r_x,
        ‖G θ x₁ - G θ x₂‖ ≤ L_x * ‖x₁ - x₂‖)
    (hlip_θ : ∀ θ₁ ∈ Metric.closedBall θ₀ r_θ, ∀ θ₂ ∈ Metric.closedBall θ₀ r_θ,
      ∀ x ∈ Metric.closedBall x₀ r_x, ‖G θ₁ x - G θ₂ x‖ ≤ L_θ * dist θ₁ θ₂) :
    ∃ δ > 0, δ ≤ r_θ ∧ ∃ xStar : Θ → E,
      xStar θ₀ = x₀ ∧
      (∀ θ ∈ Metric.closedBall θ₀ δ,
        xStar θ ∈ Metric.closedBall x₀ r_x ∧ G θ (xStar θ) = 0) ∧
      (∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x ∈ Metric.closedBall x₀ r_x,
        G θ x = 0 → x = xStar θ) ∧
      (∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
        ‖xStar θ₁ - xStar θ₂‖ ≤ ‖G θ₁ (xStar θ₂) - G θ₂ (xStar θ₂)‖ / σ) ∧
      (∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
        ‖xStar θ₁ - xStar θ₂‖ ≤ (L_θ / σ) * dist θ₁ θ₂) := by
  classical
  set δ : ℝ := min r_θ (σ * r_x / (L_θ + 1))
  have hδ_pos : 0 < δ := lt_min hrθ (div_pos (mul_pos hσ hrx) (by linarith))
  have hδ_le : δ ≤ r_θ := min_le_left _ _
  have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ r_θ := Metric.mem_closedBall_self hrθ.le
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ r_x := Metric.mem_closedBall_self hrx.le
  have hex : ∀ θ ∈ Metric.closedBall θ₀ δ, ∃! x, x ∈ Metric.closedBall x₀ r_x ∧ G θ x = 0 := by
    intro θ hθ
    have hθr : θ ∈ Metric.closedBall θ₀ r_θ := Metric.closedBall_subset_closedBall hδ_le hθ
    have h0' : ‖G θ x₀‖ ≤ L_θ * dist θ θ₀ := by
      simpa only [h0, sub_zero] using hlip_θ θ hθr θ₀ hθ₀_mem x₀ hx₀_mem
    have h1 : ‖G θ x₀‖ ≤ L_θ * (σ * r_x / (L_θ + 1)) :=
      h0'.trans (mul_le_mul_of_nonneg_left
        ((Metric.mem_closedBall.mp hθ).trans (min_le_right _ _)) hLθ)
    have h2 : L_θ * (σ * r_x / (L_θ + 1)) < (L_θ + 1) * (σ * r_x / (L_θ + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos (mul_pos hσ hrx) (by linarith))
    have h3 : (L_θ + 1) * (σ * r_x / (L_θ + 1)) = σ * r_x := by
      have hne : L_θ + 1 ≠ 0 := by linarith
      field_simp
    exact existsUnique_root_closedBall_of_stronglyMonotone hrx hσ (hstrong θ hθr)
      (hlip_x θ hθr) (lt_of_le_of_lt h1 (lt_of_lt_of_eq h2 h3))
  let xStar : Θ → E := fun θ ↦ if h : θ ∈ Metric.closedBall θ₀ δ then (hex θ h).choose else x₀
  have hxStar_spec : ∀ θ (h : θ ∈ Metric.closedBall θ₀ δ),
      xStar θ ∈ Metric.closedBall x₀ r_x ∧ G θ (xStar θ) = 0 := fun θ h ↦ by
    have heq : xStar θ = (hex θ h).choose := dite_eq_left h
    exact heq ▸ (hex θ h).choose_spec.1
  have hxStar_uniq : ∀ θ (h : θ ∈ Metric.closedBall θ₀ δ), ∀ x ∈ Metric.closedBall x₀ r_x,
      G θ x = 0 → x = xStar θ := fun θ h x hxK hGx ↦ by
    have heq : xStar θ = (hex θ h).choose := dite_eq_left h
    exact heq.symm ▸ (hex θ h).choose_spec.2 x ⟨hxK, hGx⟩
  have hpert : ∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
      ‖xStar θ₁ - xStar θ₂‖ ≤ ‖G θ₁ (xStar θ₂) - G θ₂ (xStar θ₂)‖ / σ := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
    have hs₁ := hxStar_spec θ₁ hθ₁; have hs₂ := hxStar_spec θ₂ hθ₂
    exact GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hσ
      ⟨hs₁.1, fun _ _ ↦ by rw [hs₁.2, inner_zero_left]⟩
      ⟨hs₂.1, fun _ _ ↦ by rw [hs₂.2, inner_zero_left]⟩
      (hstrong θ₁ (Metric.closedBall_subset_closedBall hδ_le hθ₁))
  refine ⟨δ, hδ_pos, hδ_le, xStar,
    (hxStar_uniq θ₀ (Metric.mem_closedBall_self hδ_pos.le) x₀ hx₀_mem h0).symm,
    hxStar_spec, hxStar_uniq, hpert, fun θ₁ hθ₁ θ₂ hθ₂ ↦ (hpert θ₁ hθ₁ θ₂ hθ₂).trans ?_⟩
  exact (div_le_div_of_nonneg_right
    (hlip_θ θ₁ (Metric.closedBall_subset_closedBall hδ_le hθ₁)
      θ₂ (Metric.closedBall_subset_closedBall hδ_le hθ₂) (xStar θ₂) (hxStar_spec θ₂ hθ₂).1)
    hσ.le).trans_eq (mul_div_right_comm L_θ (dist θ₁ θ₂) σ)

end StronglyMonotoneIFT

/-! ### 2. Generalized IFT for Normal-Cone Variational Inclusions and KKT Strong Regularity -/

section GeneralizedIFTVI

/-- `IsLipschitzVIInverse K L lam T` states that `T : E → E` is the unique globally `lam`-Lipschitz
single-valued solution map for the canonically perturbed variational inequality
`VI(K, u ↦ L u - r)`. -/
def IsLipschitzVIInverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (L : E → E) (lam : ℝ) (T : E → E) : Prop :=
  (∀ r : E, GameTheory.IsVariationalInequalitySol K (fun u ↦ L u - r) (T r)) ∧
    (∀ r u : E, GameTheory.IsVariationalInequalitySol K (fun u' ↦ L u' - r) u → u = T r) ∧
    (∀ r₁ r₂ : E, ‖T r₁ - T r₂‖ ≤ lam * ‖r₁ - r₂‖)

/-- Definitional unfolding of `Optimization.IsLipschitzVIInverse`. -/
theorem isLipschitzVIInverse_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (L : E → E) (lam : ℝ) (T : E → E) :
    IsLipschitzVIInverse K L lam T =
      ((∀ r : E, GameTheory.IsVariationalInequalitySol K (fun u ↦ L u - r) (T r)) ∧
        (∀ r u : E, GameTheory.IsVariationalInequalitySol K (fun u' ↦ L u' - r) u → u = T r) ∧
        (∀ r₁ r₂ : E, ‖T r₁ - T r₂‖ ≤ lam * ‖r₁ - r₂‖)) := rfl

@[simp, grind =]
theorem isLipschitzVIInverse_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → E} {lam : ℝ} {T : E → E} :
    IsLipschitzVIInverse K L lam T ↔
      (∀ r : E, GameTheory.IsVariationalInequalitySol K (fun u ↦ L u - r) (T r)) ∧
        (∀ r u : E, GameTheory.IsVariationalInequalitySol K (fun u' ↦ L u' - r) u → u = T r) ∧
        (∀ r₁ r₂ : E, ‖T r₁ - T r₂‖ ≤ lam * ‖r₁ - r₂‖) := Iff.rfl

theorem IsLipschitzVIInverse.sol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → E} {lam : ℝ} {T : E → E} (h : IsLipschitzVIInverse K L lam T) (r : E) :
    GameTheory.IsVariationalInequalitySol K (fun u ↦ L u - r) (T r) := h.1 r

theorem IsLipschitzVIInverse.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → E} {lam : ℝ} {T : E → E} (h : IsLipschitzVIInverse K L lam T)
    {r u : E} (hu : GameTheory.IsVariationalInequalitySol K (fun u' ↦ L u' - r) u) :
    u = T r := h.2.1 r u hu

theorem IsLipschitzVIInverse.norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → E} {lam : ℝ} {T : E → E} (h : IsLipschitzVIInverse K L lam T)
    (r₁ r₂ : E) : ‖T r₁ - T r₂‖ ≤ lam * ‖r₁ - r₂‖ := h.2.2 r₁ r₂

/-- On a convex set `K` in a real inner product space `E`, `u` solves the Stampacchia variational
inequality `VI(K, G)` if and only if `-G u` lies in the Hilbert regular normal cone
`PaperLib.Optimization.hilbertNormalCone K u`. -/
theorem isVariationalInequalitySol_iff_neg_mem_hilbertNormalCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} (hK : Convex ℝ K)
    {G : E → E} {u : E} :
    GameTheory.IsVariationalInequalitySol K G u ↔
      -G u ∈ PaperLib.Optimization.hilbertNormalCone K u := by
  rw [GameTheory.isVariationalInequalitySol_iff,
    PaperLib.Optimization.mem_hilbertNormalCone_iff_of_convex hK]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by rw [inner_neg_left, neg_nonpos]

/-- **Generalized implicit function theorem for strongly regular variational inequalities**
(Robinson / Dontchev–Rockafellar): let `u₀` solve `VI(K, F · θ₀)`, and suppose `L : E → E` admits
a globally `lam`-Lipschitz single-valued inverse `T : E → E` (`0 < lam`). If on
`Metric.closedBall u₀ r_u × Metric.closedBall θ₀ r_θ` the remainder `u ↦ F u θ - L u` is
`κ`-Lipschitz with `lam * κ < 1` and `θ ↦ F u θ` is `L_θ`-Lipschitz, then there exist
`δ ∈ (0, r_θ]` and a unique local implicit VI solution `uStar : Θ → E` on `Metric.closedBall θ₀ δ`
satisfying `uStar θ₀ = u₀`,
`‖uStar θ₁ - uStar θ₂‖ ≤ (lam / (1 - lam * κ)) * ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖`, and
`(lam * L_θ / (1 - lam * κ))`-Lipschitz continuity. -/
theorem exists_implicit_vi_sol_of_strongRegularity {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [PseudoMetricSpace Θ]
    {K : Set E} {F : E → Θ → E} {L T : E → E} {u₀ : E} {θ₀ : Θ} {r_u r_θ lam κ L_θ : ℝ}
    (hru : 0 < r_u) (hrθ : 0 < r_θ) (hlam : 0 < lam) (hκ : 0 ≤ κ)
    (hcontr : lam * κ < 1) (hLθ : 0 ≤ L_θ)
    (h0 : GameTheory.IsVariationalInequalitySol K (fun u ↦ F u θ₀) u₀)
    (hT : IsLipschitzVIInverse K L lam T)
    (hrem : ∀ θ ∈ Metric.closedBall θ₀ r_θ,
      ∀ u₁ ∈ Metric.closedBall u₀ r_u, ∀ u₂ ∈ Metric.closedBall u₀ r_u,
        ‖(F u₁ θ - L u₁) - (F u₂ θ - L u₂)‖ ≤ κ * ‖u₁ - u₂‖)
    (hFθ : ∀ u ∈ Metric.closedBall u₀ r_u,
      ∀ θ₁ ∈ Metric.closedBall θ₀ r_θ, ∀ θ₂ ∈ Metric.closedBall θ₀ r_θ,
        ‖F u θ₁ - F u θ₂‖ ≤ L_θ * dist θ₁ θ₂) :
    ∃ δ > 0, δ ≤ r_θ ∧ ∃ uStar : Θ → E,
      uStar θ₀ = u₀ ∧
      (∀ θ ∈ Metric.closedBall θ₀ δ,
        uStar θ ∈ Metric.closedBall u₀ r_u ∧
          GameTheory.IsVariationalInequalitySol K (fun u ↦ F u θ) (uStar θ)) ∧
      (∀ θ ∈ Metric.closedBall θ₀ δ, ∀ u ∈ Metric.closedBall u₀ r_u,
        GameTheory.IsVariationalInequalitySol K (fun u' ↦ F u' θ) u → u = uStar θ) ∧
      (∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
        ‖uStar θ₁ - uStar θ₂‖ ≤
          (lam / (1 - lam * κ)) * ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖) ∧
      (∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
        ‖uStar θ₁ - uStar θ₂‖ ≤ (lam * L_θ / (1 - lam * κ)) * dist θ₁ θ₂) := by
  classical
  let Φ : Θ → E → E := fun θ u ↦ T (L u - F u θ)
  have hvi_iff_fix : ∀ θ u,
      GameTheory.IsVariationalInequalitySol K (fun u' ↦ F u' θ) u ↔ u = Φ θ u := fun θ u ↦
    ⟨fun hu ↦ hT.unique
      (by simpa only [GameTheory.isVariationalInequalitySol_iff, sub_sub_cancel] using hu),
    fun heq ↦ by
      have hsol : GameTheory.IsVariationalInequalitySol K
          (fun u' ↦ L u' - (L u - F u θ)) (Φ θ u) := hT.sol (L u - F u θ)
      rw [← heq] at hsol
      simpa only [GameTheory.isVariationalInequalitySol_iff, sub_sub_cancel] using hsol⟩
  have hΦ0 : Φ θ₀ u₀ = u₀ := ((hvi_iff_fix θ₀ u₀).mp h0).symm
  let B : Set E := Metric.closedBall u₀ r_u
  have hu₀B : u₀ ∈ B := Metric.mem_closedBall_self hru.le
  have hθ₀r : θ₀ ∈ Metric.closedBall θ₀ r_θ := Metric.mem_closedBall_self hrθ.le
  have h1m : 0 < 1 - lam * κ := sub_pos.mpr hcontr
  set δ : ℝ := min r_θ ((1 - lam * κ) * r_u / (lam * L_θ + 1))
  have hδ_pos : 0 < δ := lt_min hrθ (div_pos (mul_pos h1m hru) (by positivity))
  have hδ_le : δ ≤ r_θ := min_le_left _ _
  have hΦ_lip : ∀ θ ∈ Metric.closedBall θ₀ r_θ, ∀ u₁ ∈ B, ∀ u₂ ∈ B,
      ‖Φ θ u₁ - Φ θ u₂‖ ≤ (lam * κ) * ‖u₁ - u₂‖ := fun θ hθ u₁ hu₁ u₂ hu₂ ↦ by
    calc ‖Φ θ u₁ - Φ θ u₂‖ ≤ lam * ‖(L u₁ - F u₁ θ) - (L u₂ - F u₂ θ)‖ := hT.norm_sub_le _ _
      _ = lam * ‖(F u₁ θ - L u₁) - (F u₂ θ - L u₂)‖ := by
          rw [show (L u₁ - F u₁ θ) - (L u₂ - F u₂ θ) = -((F u₁ θ - L u₁) - (F u₂ θ - L u₂)) by
            abel, norm_neg]
      _ ≤ (lam * κ) * ‖u₁ - u₂‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hrem θ hθ u₁ hu₁ u₂ hu₂) hlam.le
  have hΦ_maps : ∀ θ ∈ Metric.closedBall θ₀ δ, Set.MapsTo (Φ θ) B B := by
    intro θ hθ u hu
    have hθr : θ ∈ Metric.closedBall θ₀ r_θ := Metric.closedBall_subset_closedBall hδ_le hθ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hstep1 : ‖Φ θ u - Φ θ u₀‖ ≤ (lam * κ) * r_u :=
      (hΦ_lip θ hθr u hu u₀ hu₀B).trans (mul_le_mul_of_nonneg_left
        (dist_eq_norm u u₀ ▸ Metric.mem_closedBall.mp hu) (mul_nonneg hlam.le hκ))
    have hstep2 : ‖Φ θ u₀ - u₀‖ ≤ lam * L_θ * dist θ θ₀ := by
      calc ‖Φ θ u₀ - u₀‖ = ‖Φ θ u₀ - Φ θ₀ u₀‖ := by rw [hΦ0]
        _ ≤ lam * ‖(L u₀ - F u₀ θ) - (L u₀ - F u₀ θ₀)‖ := hT.norm_sub_le _ _
        _ = lam * ‖F u₀ θ - F u₀ θ₀‖ := by
            rw [show (L u₀ - F u₀ θ) - (L u₀ - F u₀ θ₀) = -(F u₀ θ - F u₀ θ₀) by abel, norm_neg]
        _ ≤ lam * L_θ * dist θ θ₀ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hFθ u₀ hu₀B θ hθr θ₀ hθ₀r) hlam.le
    have hstep3 : lam * L_θ * dist θ θ₀ ≤ (1 - lam * κ) * r_u := by
      calc lam * L_θ * dist θ θ₀
          ≤ lam * L_θ * ((1 - lam * κ) * r_u / (lam * L_θ + 1)) :=
            mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hθ).trans (min_le_right _ _))
              (mul_nonneg hlam.le hLθ)
        _ ≤ (lam * L_θ + 1) * ((1 - lam * κ) * r_u / (lam * L_θ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (div_nonneg (mul_nonneg h1m.le hru.le) (by positivity))
        _ = (1 - lam * κ) * r_u := by
            have hne : lam * L_θ + 1 ≠ 0 := by positivity
            field_simp
    have htri : ‖Φ θ u - u₀‖ ≤ ‖Φ θ u - Φ θ u₀‖ + ‖Φ θ u₀ - u₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (Φ θ u - Φ θ u₀) (Φ θ u₀ - u₀)
    linarith
  let q : ℝ≥0 := ⟨lam * κ, mul_nonneg hlam.le hκ⟩
  have hex : ∀ θ ∈ Metric.closedBall θ₀ δ, ∃ u ∈ B, Φ θ u = u := fun θ hθ ↦ by
    have hθr : θ ∈ Metric.closedBall θ₀ r_θ := Metric.closedBall_subset_closedBall hδ_le hθ
    have hsf := hΦ_maps θ hθ
    have hcontract : ContractingWith q (hsf.restrict (Φ θ) B B) := ⟨hcontr, by
      rw [lipschitzWith_iff_dist_le_mul]; intro u v
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply]
      exact hΦ_lip θ hθr u.val u.property v.val v.property⟩
    obtain ⟨u, huB, hfix, -, -⟩ := hcontract.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hsf hu₀B (edist_ne_top u₀ (Φ θ u₀))
    exact ⟨u, huB, hfix⟩
  let uStar : Θ → E := fun θ ↦ if h : θ ∈ Metric.closedBall θ₀ δ then (hex θ h).choose else u₀
  have huStar_mem : ∀ θ (h : θ ∈ Metric.closedBall θ₀ δ), uStar θ ∈ B := fun θ h ↦ by
    have heq : uStar θ = (hex θ h).choose := dite_eq_left h; exact heq ▸ (hex θ h).choose_spec.1
  have huStar_fix : ∀ θ (h : θ ∈ Metric.closedBall θ₀ δ), Φ θ (uStar θ) = uStar θ := fun θ h ↦ by
    have heq : uStar θ = (hex θ h).choose := dite_eq_left h; exact heq ▸ (hex θ h).choose_spec.2
  have huStar_uniq : ∀ θ (h : θ ∈ Metric.closedBall θ₀ δ), ∀ u ∈ B,
      GameTheory.IsVariationalInequalitySol K (fun u' ↦ F u' θ) u → u = uStar θ := by
    intro θ h u huB hvi
    have hle : ‖u - uStar θ‖ ≤ (lam * κ) * ‖u - uStar θ‖ := by
      calc ‖u - uStar θ‖ = ‖Φ θ u - Φ θ (uStar θ)‖ := by
            rw [← (hvi_iff_fix θ u).mp hvi, huStar_fix θ h]
        _ ≤ (lam * κ) * ‖u - uStar θ‖ :=
            hΦ_lip θ (Metric.closedBall_subset_closedBall hδ_le h) u huB (uStar θ) (huStar_mem θ h)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - uStar θ)]))
  have hpert : ∀ θ₁ ∈ Metric.closedBall θ₀ δ, ∀ θ₂ ∈ Metric.closedBall θ₀ δ,
      ‖uStar θ₁ - uStar θ₂‖ ≤
        (lam / (1 - lam * κ)) * ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖ := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have h1 : ‖uStar θ₁ - uStar θ₂‖ ≤
        lam * (κ * ‖uStar θ₁ - uStar θ₂‖ + ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖) := by
      calc ‖uStar θ₁ - uStar θ₂‖
          = ‖Φ θ₁ (uStar θ₁) - Φ θ₂ (uStar θ₂)‖ := by rw [huStar_fix θ₁ hθ₁, huStar_fix θ₂ hθ₂]
        _ ≤ lam * ‖(L (uStar θ₁) - F (uStar θ₁) θ₁) - (L (uStar θ₂) - F (uStar θ₂) θ₂)‖ :=
            hT.norm_sub_le _ _
        _ ≤ lam * (‖(F (uStar θ₁) θ₁ - L (uStar θ₁)) - (F (uStar θ₂) θ₁ - L (uStar θ₂))‖ +
            ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam.le
            rw [show (L (uStar θ₁) - F (uStar θ₁) θ₁) - (L (uStar θ₂) - F (uStar θ₂) θ₂) =
              -((F (uStar θ₁) θ₁ - L (uStar θ₁)) - (F (uStar θ₂) θ₁ - L (uStar θ₂))) -
                (F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂) by abel]
            simpa only [norm_neg] using
              norm_sub_le (-((F (uStar θ₁) θ₁ - L (uStar θ₁)) - (F (uStar θ₂) θ₁ - L (uStar θ₂))))
                (F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂)
        _ ≤ lam * (κ * ‖uStar θ₁ - uStar θ₂‖ + ‖F (uStar θ₂) θ₁ - F (uStar θ₂) θ₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add_left (hrem θ₁
              (Metric.closedBall_subset_closedBall hδ_le hθ₁)
              (uStar θ₁) (huStar_mem θ₁ hθ₁) (uStar θ₂) (huStar_mem θ₂ hθ₂)) _) hlam.le
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m, mul_comm]; linarith
  refine ⟨δ, hδ_pos, hδ_le, uStar,
    (huStar_uniq θ₀ (Metric.mem_closedBall_self hδ_pos.le) u₀ hu₀B h0).symm,
    fun θ hθ ↦ ⟨huStar_mem θ hθ, (hvi_iff_fix θ (uStar θ)).mpr (huStar_fix θ hθ).symm⟩,
    huStar_uniq, hpert, fun θ₁ hθ₁ θ₂ hθ₂ ↦ (hpert θ₁ hθ₁ θ₂ hθ₂).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (hFθ (uStar θ₂) (huStar_mem θ₂ hθ₂)
      θ₁ (Metric.closedBall_subset_closedBall hδ_le hθ₁)
      θ₂ (Metric.closedBall_subset_closedBall hδ_le hθ₂))
    (div_nonneg hlam.le h1m.le)).trans_eq (by ring)

private lemma exists_continuousLinearMap_inv_of_coercive {E₁ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (A : E₁ →L[ℝ] E₁) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ x : E₁, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    ∃ B : E₁ →L[ℝ] E₁, (∀ x, A (B x) = x) ∧ (∀ x, B (A x) = x) ∧ ‖B‖ ≤ 1 / μ := by
  have hvi_eq : ∀ b x : E₁,
      GameTheory.IsVariationalInequalitySol Set.univ (fun u ↦ A u - b) x ↔ A x = b := by
    intro b x; rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_,
      fun h ↦ ⟨Set.mem_univ _, fun _ _ ↦ by rw [h, sub_self, inner_zero_left]⟩⟩
    have htest := h (x - (A x - b)) (Set.mem_univ _)
    rw [show x - (A x - b) - x = -(A x - b) by abel, inner_neg_right,
      real_inner_self_eq_norm_sq, neg_nonneg] at htest
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (A x - b)]))
  have hex : ∀ b : E₁, ∃! x : E₁, A x = b := fun b ↦ by
    have hsol := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (K := (Set.univ : Set E₁)) ⟨0, Set.mem_univ 0⟩ isClosed_univ.isComplete convex_univ
      hμ (le_max_left μ ‖A‖)
      (fun x _ y _ ↦ by
        rw [show (A x - b) - (A y - b) = A (x - y) by rw [map_sub]; abel]; exact hA _)
      (fun x _ y _ ↦ by
        rw [show (A x - b) - (A y - b) = A (x - y) by rw [map_sub]; abel]
        exact (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_right μ ‖A‖) (norm_nonneg _)))
    simpa only [hvi_eq] using hsol
  let f : E₁ → E₁ := fun b ↦ (hex b).choose
  have hf_right : ∀ b, A (f b) = b := fun b ↦ (hex b).choose_spec.1
  have hf_left : ∀ x, f (A x) = x := fun x ↦ ((hex (A x)).choose_spec.2 x rfl).symm
  let flin : E₁ →ₗ[ℝ] E₁ :=
    { toFun := f
      map_add' := fun b₁ b₂ ↦ by rw [← hf_left (f b₁ + f b₂), map_add, hf_right, hf_right]
      map_smul' := fun c b ↦ by rw [RingHom.id_apply, ← hf_left (c • f b), map_smul, hf_right] }
  have hbound : ∀ b : E₁, ‖flin b‖ ≤ (1 / μ) * ‖b‖ := fun b ↦ by
    have h1 := hA (flin b); rw [show A (flin b) = b from hf_right b] at h1
    have hmul : μ * ‖flin b‖ ≤ ‖b‖ := by
      rcases eq_or_ne (flin b) 0 with h0 | hne
      · simp [h0]
      · exact le_of_mul_le_mul_right
          (by simpa only [sq, mul_assoc] using h1.trans (real_inner_le_norm b (flin b)))
          (norm_pos_iff.mpr hne)
    rwa [one_div_mul_eq_div, le_div_iff₀ hμ, mul_comm]
  exact ⟨flin.mkContinuous (1 / μ) hbound, hf_right, hf_left,
    flin.mkContinuous_norm_le (by positivity) hbound⟩

private lemma isVariationalInequalitySol_prod_univ_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₂} {G : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)} {u : WithLp 2 (E₁ × E₂)} :
    GameTheory.IsVariationalInequalitySol (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S)) G u ↔
      (WithLp.ofLp (G u)).1 = 0 ∧
        GameTheory.IsVariationalInequalitySol S
          (fun _ ↦ (WithLp.ofLp (G u)).2) (WithLp.ofLp u).2 := by
  rw [GameTheory.isVariationalInequalitySol_iff, GameTheory.isVariationalInequalitySol_iff]
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
  refine ⟨fun ⟨huS, hvi⟩ ↦ ⟨?_, huS, fun y hy ↦ ?_⟩, fun ⟨h1, huS, h2⟩ ↦ ⟨huS, fun v hv ↦ ?_⟩⟩
  · let v : WithLp 2 (E₁ × E₂) :=
      WithLp.toLp 2 ((WithLp.ofLp u).1 - (WithLp.ofLp (G u)).1, (WithLp.ofLp u).2)
    have htest := hvi v huS
    have hsub1 : (WithLp.ofLp (v - u)).1 = -(WithLp.ofLp (G u)).1 := by
      change ((WithLp.ofLp u).1 - (WithLp.ofLp (G u)).1) - (WithLp.ofLp u).1 = _; abel
    rw [WithLp.prod_inner_apply, hsub1, show (WithLp.ofLp (v - u)).2 = 0 from sub_self _,
      inner_zero_right, add_zero, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at htest
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (WithLp.ofLp (G u)).1])
  · let v : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 ((WithLp.ofLp u).1, y)
    have htest := hvi v hy
    rwa [WithLp.prod_inner_apply, show (WithLp.ofLp (v - u)).1 = 0 from sub_self _,
      inner_zero_right, zero_add] at htest
  · rw [WithLp.prod_inner_apply, h1, inner_zero_left, zero_add]; exact h2 (WithLp.ofLp v).2 hv

private lemma prod_norm_le_l2 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (v : WithLp 2 (E₁ × E₂)) : ‖(WithLp.ofLp v).1‖ ≤ ‖v‖ ∧ ‖(WithLp.ofLp v).2‖ ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 v
  exact ⟨by nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).1, sq_nonneg ‖(WithLp.ofLp v).2‖],
    by nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).2, sq_nonneg ‖(WithLp.ofLp v).1‖]⟩

/-- **Global Lipschitz invertibility for coercive saddle-point variational inequalities in Hilbert
spaces**: let `E₁, E₂` be complete real inner product spaces, `S ⊆ E₂` nonempty closed convex,
`A : E₁ →L[ℝ] E₁` `μ`-coercive (`0 < μ`), `M : E₂ →L[ℝ] E₁` bounded below by `c_M > 0`, and
`0 ≤ ρ`. Then `L(x, y) = (A x + M y, -M† x + ρ • y)` over `Set.univ ×ˢ S` admits a unique globally
Lipschitz single-valued inverse `T` (even when `ρ = 0`). -/
theorem exists_lipschitz_inverse_saddle_vi {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {S : Set E₂} (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (A : E₁ →L[ℝ] E₁) (M : E₂ →L[ℝ] E₁) {μ c_M ρ : ℝ}
    (hμ : 0 < μ) (hcM : 0 < c_M) (hρ : 0 ≤ ρ)
    (hA : ∀ x : E₁, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) (hM : ∀ y : E₂, c_M * ‖y‖ ≤ ‖M y‖) :
    ∃ lam > 0, ∃ T : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂),
      IsLipschitzVIInverse (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
        (fun u ↦ WithLp.toLp 2 (A (WithLp.ofLp u).1 + M (WithLp.ofLp u).2,
          -(ContinuousLinearMap.adjoint M) (WithLp.ofLp u).1 + ρ • (WithLp.ofLp u).2)) lam T := by
  let Madj : E₁ →L[ℝ] E₂ := ContinuousLinearMap.adjoint M
  let L : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) := fun u ↦
    WithLp.toLp 2 (A (WithLp.ofLp u).1 + M (WithLp.ofLp u).2,
      -Madj (WithLp.ofLp u).1 + ρ • (WithLp.ofLp u).2)
  obtain ⟨Ainv, hA_right, hA_left, _⟩ := exists_continuousLinearMap_inv_of_coercive A hμ hA
  let schur : E₂ →L[ℝ] E₂ := Madj.comp (Ainv.comp M) + ρ • ContinuousLinearMap.id ℝ E₂
  set σS : ℝ := μ * c_M ^ 2 / (‖A‖ ^ 2 + 1)
  have hσS_pos : 0 < σS := div_pos (mul_pos hμ (sq_pos_of_pos hcM)) (by positivity)
  have hschur_coerc : ∀ y : E₂, σS * ‖y‖ ^ 2 ≤ ⟪schur y, y⟫ := fun y ↦ by
    set w : E₁ := Ainv (M y)
    have hAw : A w = M y := hA_right (M y)
    have hsq := pow_le_pow_left₀ (mul_nonneg hcM.le (norm_nonneg _))
      ((hM y).trans (hAw ▸ A.le_opNorm w)) 2
    rw [mul_pow, mul_pow] at hsq
    have hdiv : c_M ^ 2 * ‖y‖ ^ 2 / (‖A‖ ^ 2 + 1) ≤ ‖w‖ ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ‖w‖])
    have hterm1 : σS * ‖y‖ ^ 2 ≤ ⟪Madj w, y⟫ := by
      rw [show Madj w = (ContinuousLinearMap.adjoint M) w from rfl,
        ContinuousLinearMap.adjoint_inner_left, ← hAw, real_inner_comm]
      exact (by dsimp [σS]; ring : σS * ‖y‖ ^ 2 = μ * (c_M ^ 2 * ‖y‖ ^ 2 / (‖A‖ ^ 2 + 1))) ▸
        (mul_le_mul_of_nonneg_left hdiv hμ.le).trans (hA w)
    have hterm2 : 0 ≤ ⟪ρ • y, y⟫ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; exact mul_nonneg hρ (sq_nonneg _)
    change σS * ‖y‖ ^ 2 ≤ ⟪Madj w + ρ • y, y⟫; rw [inner_add_left]; linarith
  let rhs : WithLp 2 (E₁ × E₂) → E₂ :=
    fun r ↦ -((WithLp.ofLp r).2 + Madj (Ainv (WithLp.ofLp r).1))
  set Crhs : ℝ := 1 + ‖Madj‖ * ‖Ainv‖
  have hrhs_lip : ∀ r₁ r₂, ‖rhs r₁ - rhs r₂‖ ≤ Crhs * ‖r₁ - r₂‖ := fun r₁ r₂ ↦ by
    have hsub : rhs r₁ - rhs r₂ =
        -((WithLp.ofLp (r₁ - r₂)).2 + Madj (Ainv (WithLp.ofLp (r₁ - r₂)).1)) := by
      change -((WithLp.ofLp r₁).2 + Madj (Ainv (WithLp.ofLp r₁).1)) -
          -((WithLp.ofLp r₂).2 + Madj (Ainv (WithLp.ofLp r₂).1)) =
        -(((WithLp.ofLp r₁).2 - (WithLp.ofLp r₂).2) +
          Madj (Ainv ((WithLp.ofLp r₁).1 - (WithLp.ofLp r₂).1)))
      rw [map_sub, map_sub]; abel
    rw [hsub, norm_neg]
    obtain ⟨h1, h2⟩ := prod_norm_le_l2 (r₁ - r₂)
    calc ‖(WithLp.ofLp (r₁ - r₂)).2 + Madj (Ainv (WithLp.ofLp (r₁ - r₂)).1)‖
        ≤ ‖(WithLp.ofLp (r₁ - r₂)).2‖ + ‖Madj (Ainv (WithLp.ofLp (r₁ - r₂)).1)‖ := norm_add_le _ _
      _ ≤ ‖r₁ - r₂‖ + ‖Madj‖ * (‖Ainv‖ * ‖r₁ - r₂‖) := add_le_add h2
          ((Madj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((Ainv.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
            (norm_nonneg _)))
      _ = Crhs * ‖r₁ - r₂‖ := by dsimp [Crhs]; ring
  obtain ⟨yStar, hyStar_sol, -⟩ :=
    GameTheory.existsUnique_isParametricVISol_affine hne hclosed.isComplete hconv hσS_pos
      schur rhs hschur_coerc
  have hyStar_lip : ∀ r₁ r₂, ‖yStar r₁ - yStar r₂‖ ≤ (Crhs / σS) * ‖r₁ - r₂‖ := fun r₁ r₂ ↦
    ((GameTheory.norm_sub_le_of_isParametricVISol_affine hσS_pos
      schur rhs yStar hschur_coerc hyStar_sol r₁ r₂).trans
      (div_le_div_of_nonneg_right (hrhs_lip r₁ r₂) hσS_pos.le)).trans_eq (mul_div_right_comm _ _ _)
  let xStar : WithLp 2 (E₁ × E₂) → E₁ := fun r ↦ Ainv ((WithLp.ofLp r).1 - M (yStar r))
  let T : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) := fun r ↦ WithLp.toLp 2 (xStar r, yStar r)
  have hsol_iff : ∀ r u,
      GameTheory.IsVariationalInequalitySol (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
        (fun u' ↦ L u' - r) u ↔
        (WithLp.ofLp u).1 = Ainv ((WithLp.ofLp r).1 - M (WithLp.ofLp u).2) ∧
        GameTheory.IsVariationalInequalitySol S (fun y ↦ schur y + rhs r) (WithLp.ofLp u).2 := by
    intro r u; rw [isVariationalInequalitySol_prod_univ_iff]
    set x := (WithLp.ofLp u).1; set y := (WithLp.ofLp u).2
    have h1_iff : A x + M y - (WithLp.ofLp r).1 = 0 ↔ x = Ainv ((WithLp.ofLp r).1 - M y) :=
      ⟨fun h ↦ by rw [← hA_left x, eq_sub_of_add_eq (sub_eq_zero.mp h)],
        fun h ↦ by rw [h, hA_right]; abel⟩
    have heq_fn : x = Ainv ((WithLp.ofLp r).1 - M y) →
        (WithLp.ofLp (L u - r)).2 = schur y + rhs r := fun hx ↦ by
      change -Madj x + ρ • y - (WithLp.ofLp r).2 =
        (Madj (Ainv (M y)) + ρ • y) + -((WithLp.ofLp r).2 + Madj (Ainv (WithLp.ofLp r).1))
      rw [hx, map_sub, map_sub]; abel
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1_iff.mp h1,
        by simpa only [GameTheory.isVariationalInequalitySol_iff, heq_fn (h1_iff.mp h1)] using h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1_iff.mpr h1,
        by simpa only [GameTheory.isVariationalInequalitySol_iff, heq_fn h1] using h2⟩⟩
  set Ly : ℝ := Crhs / σS
  set Lx : ℝ := ‖Ainv‖ * (1 + ‖M‖ * Ly)
  set lam : ℝ := Lx + Ly + 1
  have hLy_nn : 0 ≤ Ly := div_nonneg (by positivity) hσS_pos.le
  have hLx_nn : 0 ≤ Lx := mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨lam, by linarith, T, fun r ↦ (hsol_iff r (T r)).mpr ⟨rfl, hyStar_sol r⟩, ?_, ?_⟩
  · intro r u hu
    obtain ⟨hx, hy⟩ := (hsol_iff r u).mp hu
    have hy_eq : (WithLp.ofLp u).2 = yStar r :=
      GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
        ((GameTheory.isStronglyMonotoneOperatorOn_affine (K := S) schur (rhs r) hschur_coerc
          |>.isStrictlyMonotoneOperatorOn) hσS_pos) hy (hyStar_sol r)
    apply WithLp.ofLp_injective; exact Prod.ext (by rw [hx, hy_eq]) hy_eq
  · intro r₁ r₂
    have hy_bound : ‖yStar r₁ - yStar r₂‖ ≤ Ly * ‖r₁ - r₂‖ := hyStar_lip r₁ r₂
    have hx_bound : ‖xStar r₁ - xStar r₂‖ ≤ Lx * ‖r₁ - r₂‖ := by
      rw [show xStar r₁ - xStar r₂ =
        Ainv (((WithLp.ofLp r₁).1 - (WithLp.ofLp r₂).1) - M (yStar r₁ - yStar r₂)) by
        dsimp only [xStar]; rw [← Ainv.map_sub, M.map_sub]; congr 1; abel]
      exact (Ainv.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (prod_norm_le_l2 (r₁ - r₂)).1
          ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy_bound (norm_nonneg _)))))
        (norm_nonneg _)).trans_eq (by dsimp [Lx]; ring))
    have hprod_le : ‖T r₁ - T r₂‖ ≤ ‖xStar r₁ - xStar r₂‖ + ‖yStar r₁ - yStar r₂‖ := by
      have hsq : ‖T r₁ - T r₂‖ ^ 2 = ‖xStar r₁ - xStar r₂‖ ^ 2 + ‖yStar r₁ - yStar r₂‖ ^ 2 := by
        simp [T, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (T r₁ - T r₂), norm_nonneg (xStar r₁ - xStar r₂),
        norm_nonneg (yStar r₁ - yStar r₂)]
    exact hprod_le.trans ((by linarith : _ ≤ (Lx + Ly) * ‖r₁ - r₂‖).trans
      (mul_le_mul_of_nonneg_right (by dsimp [lam]; linarith) (norm_nonneg _)))

/-- **Strong regularity of finite-dimensional block-KKT linearizations**: given a `μ`-coercive
matrix `A : Matrix (Fin m) (Fin m) ℝ` (`0 < μ`), a full-column-rank constraint Jacobian matrix
`M : Matrix (Fin m) (Fin k) ℝ` (`Function.Injective M.mulVec`), a nonempty closed convex dual cone
`S ⊆ EuclideanSpace ℝ (Fin k)`, and any regularization parameter `α : ℝ` (including `α = 0`), the
block KKT linearization `L(x, y) = (A x + M y, -Mᵀ x + α ^ 2 • y)` over `Set.univ ×ˢ S` admits a
unique globally Lipschitz single-valued inverse `T`. -/
theorem exists_lipschitz_inverse_kkt_linearization {m k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin k))}
    (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (A : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin k) ℝ) {μ : ℝ} (α : ℝ) (hμ : 0 < μ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin m), μ * ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫)
    (hM : Function.Injective M.mulVec) :
    ∃ lam > 0, ∃ T : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) →
        WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)),
      IsLipschitzVIInverse (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
        (fun u ↦ WithLp.toLp 2 (A.toEuclideanLin (WithLp.ofLp u).1 +
          M.toEuclideanLin (WithLp.ofLp u).2,
          -M.transpose.toEuclideanLin (WithLp.ofLp u).1 + α ^ 2 • (WithLp.ofLp u).2)) lam T := by
  let Aclm := A.toEuclideanLin.toContinuousLinearMap
  let Mclm := M.toEuclideanLin.toContinuousLinearMap
  have hMinj : Function.Injective M.toEuclideanLin := fun y₁ y₂ hy ↦ by
    apply WithLp.ofLp_injective; exact hM (congrArg WithLp.ofLp hy)
  obtain ⟨K, hKpos, hKanti⟩ :=
    M.toEuclideanLin.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hMinj)
  have hM_low : ∀ y : EuclideanSpace ℝ (Fin k), (K : ℝ)⁻¹ * ‖y‖ ≤ ‖Mclm y‖ := fun y ↦ by
    have h1 : ‖y‖ ≤ (K : ℝ) * ‖M.toEuclideanLin y‖ := by
      simpa only [dist_zero_right, map_zero] using hKanti.le_mul_dist y 0
    rwa [inv_mul_eq_div, div_le_iff₀ (NNReal.coe_pos.mpr hKpos), mul_comm]
  have hMadj : ∀ x : EuclideanSpace ℝ (Fin m),
      (ContinuousLinearMap.adjoint Mclm) x = M.transpose.toEuclideanLin x := fun x ↦ by
    have hct : M.conjTranspose = M.transpose := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← hct]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ↦ f x)
      ((Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).trans
        (LinearMap.adjoint_eq_toCLM_adjoint M.toEuclideanLin)).symm
  simpa only [Aclm, Mclm, hMadj, LinearMap.coe_toContinuousLinearMap'] using
    exists_lipschitz_inverse_saddle_vi hne hclosed hconv Aclm Mclm hμ
      (inv_pos.mpr (NNReal.coe_pos.mpr hKpos)) (sq_nonneg α) hA hM_low

end GeneralizedIFTVI

/-! ### 3. Stampacchia Zero-Set Derivative Lemma and Line-Perturbation Calculus -/

section StampacchiaAndLinePerturbation

/-- **Stampacchia zero-set derivative lemma**: if `E` is a finite-dimensional real normed space
equipped with an additive Haar measure `μ`, `F` is a real normed space, and `f : E → F` is
Fréchet-differentiable `μ`-almost everywhere on `U : Set E`, then `fderiv ℝ f x = 0` for
`μ`-almost every `x ∈ {x ∈ U | f x = 0}`. -/
theorem ae_fderiv_eq_zero_on_zero_set {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (hdiff : ∀ᵐ x ∂μ.restrict U, DifferentiableAt ℝ f x) :
    ∀ᵐ x ∂μ.restrict {x ∈ U | f x = 0}, fderiv ℝ f x = 0 := by
  let S : Set E := {x ∈ U | f x = 0}
  filter_upwards [ae_mono (Measure.restrict_mono (fun _ hx ↦ hx.1 : S ⊆ U) le_rfl) hdiff,
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 4] with x hdx hdens
  have hfx0 : f x = 0 := by
    have htend := hdens (fun _ : ℝ ↦ x) id tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
          exact Metric.mem_closedBall_self (by change 0 ≤ 4 * r; linarith))
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (S ∩ Metric.closedBall x r) ≠ 0 := by
      filter_upwards [htend.eventually_ne one_ne_zero] with r hr hzero using hr (by simp [hzero])
    have hxcl : x ∈ closure S := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hrm, hrε⟩ := (hev.and ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds hε))).exists
      obtain ⟨y, hyS, hyB⟩ := nonempty_of_measure_ne_zero hrm
      exact ⟨y, hyS, lt_of_le_of_lt (dist_comm x y ▸ Metric.mem_closedBall.mp hyB) hrε⟩
    obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp hxcl
    exact tendsto_nhds_unique (hdx.continuousAt.tendsto.comp hu_lim)
      (tendsto_const_nhds.congr fun n ↦ ((huS n).2).symm)
  by_contra hLne
  set L : E →L[ℝ] F := fderiv ℝ f x
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hLne
  have hv_exists : ∃ v : E, ‖v‖ = 1 ∧ (1 / 2 : ℝ) * ‖L‖ < ‖L v‖ := by
    by_contra hno; push Not at hno
    have hle : ‖L‖ ≤ (1 / 2 : ℝ) * ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound L (by positivity) fun w ↦ by
        rcases eq_or_ne w 0 with rfl | hw
        · simp
        · have hwn : ‖‖w‖⁻¹ • w‖ = 1 := by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
          have h1 := hno (‖w‖⁻¹ • w) hwn
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
          rwa [mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul] at h2
    linarith
  obtain ⟨v, hv1, hLv⟩ := hv_exists
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hdx.hasFDerivAt).bound (c := (1 / 8 : ℝ) * ‖L‖) (by positivity))
  have hdisj : ∀ᶠ r : ℝ in 𝓝[>] 0, S ∩ Metric.closedBall (x + r • v) (r / 4) = ∅ := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < (4 / 5 : ℝ) * ρ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r (hr : 0 < r) hrρ
    ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyS hyB
    have hdist_y : ‖y - (x + r • v)‖ ≤ r / 4 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hyB
    have hyx : ‖y - x‖ ≤ (5 / 4 : ℝ) * r := by
      rw [show y - x = r • v + (y - (x + r • v)) by abel]
      calc ‖r • v + (y - (x + r • v))‖ ≤ ‖r • v‖ + ‖y - (x + r • v)‖ := norm_add_le _ _
        _ = r * 1 + ‖y - (x + r • v)‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le, hv1]
        _ ≤ (5 / 4 : ℝ) * r := by linarith
    have herr := hρ (by rw [dist_eq_norm]; linarith : dist y x < ρ)
    rw [hyS.2, hfx0, sub_zero, zero_sub, norm_neg] at herr
    have hLy : (1 / 4 : ℝ) * ‖L‖ * r < ‖L (y - x)‖ := by
      rw [show y - x = r • v + (y - (x + r • v)) by abel, map_add, map_smul]
      have h1 := norm_add_le (r • L v + L (y - (x + r • v))) (-L (y - (x + r • v)))
      simp only [add_neg_cancel_right, norm_neg] at h1
      have h2 : ‖r • L v‖ = r * ‖L v‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      have h3 := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist_y (norm_nonneg _))
      nlinarith
    have herr' : ‖L (y - x)‖ ≤ (5 / 32 : ℝ) * ‖L‖ * r :=
      herr.trans ((mul_le_mul_of_nonneg_left hyx (by positivity)).trans_eq (by ring))
    nlinarith
  have hδlim : Tendsto (fun r : ℝ ↦ r / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
      using div_pos hr (by norm_num)⟩
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using hid.div_const (4 : ℝ)
  have htend1 := hdens (fun r : ℝ ↦ x + r • v) (fun r : ℝ ↦ r / 4) hδlim
    (by filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
        rw [Metric.mem_closedBall, dist_eq_norm, show x - (x + r • v) = -(r • v) by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hr.le, hv1]; linarith)
  have htend0 : Tendsto
      (fun r : ℝ ↦ μ (S ∩ Metric.closedBall (x + r • v) (r / 4)) /
        μ (Metric.closedBall (x + r • v) (r / 4)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [hdisj] with r hr; simp [hr])
  exact zero_ne_one (tendsto_nhds_unique htend0 htend1)

/-- Corollary of Stampacchia's zero-set lemma for locally Lipschitz maps on open sets via
Rademacher's theorem. -/
theorem ae_fderiv_eq_zero_on_zero_set_of_locallyLipschitzOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ.restrict {x ∈ U | f x = 0}, fderiv ℝ f x = 0 :=
  ae_fderiv_eq_zero_on_zero_set ((ae_restrict_iff' hU.measurableSet).mpr
    (hf.ae_differentiableAt_of_mem hU))

private lemma exists_good_perturbation_seq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Bad : Set E} (hBad : μ Bad = 0) (x₀ v : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℕ → E, (∀ n, w n ∈ Metric.ball (0 : E) δ) ∧
      Tendsto w atTop (𝓝 0) ∧ ∀ n, ∀ᵐ t : ℝ ∂volume, x₀ + w n + t • v ∉ Bad := by
  let N : Set E := toMeasurable μ Bad
  have hN_zero : μ N = 0 := by rwa [measure_toMeasurable]
  let A : Set (E × ℝ) := {p | x₀ + p.1 + p.2 • v ∉ N}
  have hA_meas : MeasurableSet A :=
    (measurableSet_toMeasurable μ Bad).compl.preimage
      ((continuous_const.add continuous_fst).add (continuous_snd.smul continuous_const)).measurable
  have hslice : ∀ᵐ t : ℝ ∂volume, ∀ᵐ w ∂μ, (w, t) ∈ A := Filter.Eventually.of_forall fun t ↦ by
    have hpre : {w : E | (w, t) ∉ A} = (fun w : E ↦ w + (x₀ + t • v)) ⁻¹' N := by
      ext w; simp only [A, Set.mem_ofPred_eq, not_not, Set.mem_preimage]
      rw [show w + (x₀ + t • v) = x₀ + w + t • v by abel]
    rw [ae_iff, hpre, measure_preimage_add_right]; exact hN_zero
  have hae : ∀ᵐ w ∂μ, ∀ᵐ t : ℝ ∂volume, x₀ + w + t • v ∉ Bad := by
    filter_upwards [(Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ)) hA_meas).mpr hslice]
      with w hw
    filter_upwards [hw] with t ht hmem using ht (subset_toMeasurable μ Bad hmem)
  have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : E) (δ / ((n : ℝ) + 1)),
      ∀ᵐ t : ℝ ∂volume, x₀ + w + t • v ∉ Bad := fun n ↦ by
    have hr : 0 < δ / ((n : ℝ) + 1) := div_pos hδ (by positivity)
    have hpos : 0 < μ (Metric.ball (0 : E) (δ / ((n : ℝ) + 1))) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
    by_contra hno; push Not at hno
    exact hpos.ne' (measure_mono_null (fun w hw ↦ hno w hw) (ae_iff.mp hae))
  choose w hwB hw_good using hex
  refine ⟨w, fun n ↦ Metric.ball_subset_ball (div_le_self hδ.le (by linarith)) (hwB n), ?_, hw_good⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (δ / ε)
  refine ⟨N0, fun n hn ↦ (Metric.mem_ball.mp (hwB n)).trans ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hN' : δ / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN0 (by exact_mod_cast Nat.le_succ_of_le hn)
  linarith [(div_lt_iff₀ hε).mp hN']

private lemma exists_ball_segment_subset_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x₀ v : E} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ U) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (0 : E) δ, ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + w + t • v ∈ U := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image
    (continuous_const.add (continuous_id.smul continuous_const))).exists_thickening_subset_open hU
    (by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht)
  exact ⟨δ, hδ, fun w hw t ht ↦ hthick <| Metric.mem_thickening_iff.mpr ⟨x₀ + t • v, ⟨t, ht, rfl⟩,
    by rw [dist_eq_norm, show x₀ + w + t • v - (x₀ + t • v) = w by abel]
       simpa only [Metric.mem_ball, dist_zero_right] using hw⟩⟩

private lemma absolutelyContinuousOnInterval_affine_line {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ p + t • v) 0 1 := by
  have hlip : LipschitzWith ‖v‖₊ (fun t : ℝ ↦ p + t • v) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro s t
    rw [dist_eq_norm, Real.dist_eq, show (p + s • v) - (p + t • v) = (s - t) • v by
      rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, mul_comm, coe_nnNorm]
  exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval

/-- **Line-perturbation strong monotonicity theorem**: if `U` is a convex open subset of a
finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ`,
`G : E → E` is locally Lipschitz on `U`, and for `μ`-almost every `x ∈ U` its Fréchet derivative
satisfies `σ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ G x v, v⟫` for all `v : E`, then `G` is `σ`-strongly monotone
on `U`. -/
theorem strongMonotoneOn_of_ae_inner_fderiv_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) {G : E → E}
    (hG : LocallyLipschitzOn U G) {σ : ℝ}
    (hderiv : ∀ᵐ x ∂μ.restrict U, ∀ v : E, σ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ G x v, v⟫) :
    GameTheory.IsStronglyMonotoneOperatorOn U σ G := by
  intro x₁ hx₁ x₀ hx₀
  set v : E := x₁ - x₀
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ U := fun t ht ↦ by
    rw [show x₀ + t • v = (1 - t) • x₀ + t • x₁ by
      dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv hx₀ hx₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨δ, hδ, hball⟩ := exists_ball_segment_subset_open hU hseg
  let Bad : Set E :=
    {x ∈ U | ¬ (DifferentiableAt ℝ G x ∧ ∀ u : E, σ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ G x u, u⟫)}
  have hBad : μ Bad = 0 := by
    have hgood : ∀ᵐ x ∂μ.restrict U,
        DifferentiableAt ℝ G x ∧ ∀ u : E, σ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ G x u, u⟫ := by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).mpr (hG.ae_differentiableAt_of_mem hU),
        hderiv] with x hx1 hx2 using ⟨hx1, hx2⟩
    rw [ae_restrict_iff' hU.measurableSet, ae_iff] at hgood
    rwa [show Bad = {x | ¬ (x ∈ U → DifferentiableAt ℝ G x ∧
      ∀ u : E, σ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ G x u, u⟫)} by ext x; simp [Bad]]
  obtain ⟨w, hwB, hw_lim, hw_good⟩ := exists_good_perturbation_seq (μ := μ) hBad x₀ v hδ
  have hstep : ∀ n : ℕ, σ * ‖v‖ ^ 2 ≤ ⟪G (x₁ + w n) - G (x₀ + w n), v⟫ := fun n ↦ by
    let γ : ℝ → E := fun t ↦ x₀ + w n + t • v
    let φ : ℝ → ℝ := ⇑(innerSL ℝ v) ∘ (G ∘ γ)
    have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hγ_maps : Set.MapsTo γ (Set.uIcc (0 : ℝ) 1) U := fun t ht ↦
      hball (w n) (hwB n) t (huIcc ▸ ht)
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
      (innerSL ℝ v).lipschitzWith.comp_absolutelyContinuousOnInterval
        (hG.comp_absolutelyContinuousOnInterval hγ_maps
          (absolutelyContinuousOnInterval_affine_line (x₀ + w n) v))
    have hae_le : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), σ * ‖v‖ ^ 2 ≤ deriv φ t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hw_good n] with t ht htIcc
      have hnot := by_contra fun hbad ↦ ht ⟨hball (w n) (hwB n) t htIcc, hbad⟩
      have hγ_deriv : HasDerivAt γ v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (x₀ + w n)
      have hφ_deriv : HasDerivAt φ ⟪fderiv ℝ G (γ t) v, v⟫ t := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
            (hnot.1.hasFDerivAt.comp_hasDerivAt t hγ_deriv)
      rw [hφ_deriv.deriv]; exact hnot.2 v
    have hint_le := intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
      hφ_ac.intervalIntegrable_deriv hae_le
    rw [intervalIntegral.integral_const, sub_zero, one_smul, hφ_ac.integral_deriv_eq_sub] at hint_le
    have hdiff_φ : φ 1 - φ 0 = ⟪G (x₁ + w n) - G (x₀ + w n), v⟫ := by
      simp only [φ, Function.comp_apply, innerSL_apply_apply,
        show γ 1 = x₁ + w n by dsimp [γ, v]; rw [one_smul]; abel,
        show γ 0 = x₀ + w n by dsimp [γ]; rw [zero_smul, add_zero]]
      rw [real_inner_comm (G (x₁ + w n)) v, real_inner_comm (G (x₀ + w n)) v, inner_sub_left]
    rwa [hdiff_φ] at hint_le
  have hlim1 := (hG.continuousOn.continuousAt (hU.mem_nhds hx₁)).tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hw_lim)
  have hlim0 := (hG.continuousOn.continuousAt (hU.mem_nhds hx₀)).tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hw_lim)
  exact ge_of_tendsto' ((hlim1.sub hlim0).inner tendsto_const_nhds) hstep

/-- **Pointwise `$C^1$` upgrade from an a.e. continuous gradient**: if `U` is an open subset of a
finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ`,
`φ : E → ℝ` is locally Lipschitz on `U`, `g : E → E` is continuous on `U`, and
`fderiv ℝ φ x = innerSL ℝ (g x)` for `μ`-almost every `x ∈ U`, then `HasGradientAt φ (g x₀) x₀`
holds at every `x₀ ∈ U`. -/
theorem hasGradientAt_of_locallyLipschitzOn_of_ae_fderiv_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} (hφ : LocallyLipschitzOn U φ)
    {g : E → E} (hg : ContinuousOn g U)
    (hderiv : ∀ᵐ x ∂μ.restrict U, fderiv ℝ φ x = innerSL ℝ (g x))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasGradientAt φ (g x₀) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, hgε⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (hU.mem_nhds hx₀)) ε hε
  set r : ℝ := min r₁ r₂
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  set h : E := y - x₀
  have hh_lt : ‖h‖ < r := by simpa only [dist_eq_norm] using hy
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • h ∈ Metric.ball x₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hh_lt
  obtain ⟨δ, hδ, hballr⟩ := exists_ball_segment_subset_open Metric.isOpen_ball hseg
  let Bad : Set E := {x ∈ U | ¬ (DifferentiableAt ℝ φ x ∧ fderiv ℝ φ x = innerSL ℝ (g x))}
  have hBad : μ Bad = 0 := by
    have hgood : ∀ᵐ x ∂μ.restrict U, DifferentiableAt ℝ φ x ∧ fderiv ℝ φ x = innerSL ℝ (g x) := by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).mpr (hφ.ae_differentiableAt_of_mem hU),
        hderiv] with x hx1 hx2 using ⟨hx1, hx2⟩
    rw [ae_restrict_iff' hU.measurableSet, ae_iff] at hgood
    rwa [show Bad = {x | ¬ (x ∈ U → DifferentiableAt ℝ φ x ∧ fderiv ℝ φ x = innerSL ℝ (g x))} by
      ext x; simp [Bad]]
  obtain ⟨w, hwB, hw_lim, hw_good⟩ := exists_good_perturbation_seq (μ := μ) hBad x₀ h hδ
  have hstep : ∀ n : ℕ, ‖φ (y + w n) - φ (x₀ + w n) - ⟪g x₀, h⟫‖ ≤ ε * ‖h‖ := fun n ↦ by
    let γ : ℝ → E := fun t ↦ x₀ + w n + t • h
    have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := Set.uIoc_of_le zero_le_one
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := hballr (w n) (hwB n)
    have hγ_maps : Set.MapsTo γ (Set.uIcc (0 : ℝ) 1) U := fun t ht ↦
      hballU (Metric.ball_subset_ball (min_le_left r₁ r₂) (hγ_ball t (huIcc ▸ ht)))
    have hψ_ac : AbsolutelyContinuousOnInterval (φ ∘ γ) 0 1 :=
      hφ.comp_absolutelyContinuousOnInterval hγ_maps
        (absolutelyContinuousOnInterval_affine_line (x₀ + w n) h)
    have hftc : ∫ t in (0 : ℝ)..1, deriv (φ ∘ γ) t = φ (γ 1) - φ (γ 0) :=
      hψ_ac.integral_deriv_eq_sub
    have hae_eq : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → deriv (φ ∘ γ) t = ⟪g (γ t), h⟫ := by
      filter_upwards [hw_good n] with t ht htIoc
      have htU : γ t ∈ U := hballU (Metric.ball_subset_ball (min_le_left r₁ r₂)
        (hγ_ball t (Set.Ioc_subset_Icc_self (huIoc ▸ htIoc))))
      have hnot := by_contra fun hbad ↦ ht ⟨htU, hbad⟩
      have hγ_deriv : HasDerivAt γ h t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add (x₀ + w n)
      rw [(hnot.1.hasFDerivAt.comp_hasDerivAt t hγ_deriv).deriv, hnot.2, innerSL_apply_apply]
    have hint_diff : φ (y + w n) - φ (x₀ + w n) - ⟪g x₀, h⟫ =
        ∫ t in (0 : ℝ)..1, ⟪g (γ t) - g x₀, h⟫ := by
      rw [show y + w n = γ 1 by dsimp [γ, h]; rw [one_smul]; abel,
        show x₀ + w n = γ 0 by dsimp [γ]; rw [zero_smul, add_zero], ← hftc,
        show ⟪g x₀, h⟫ = ∫ _ in (0 : ℝ)..1, ⟪g x₀, h⟫ by
          rw [intervalIntegral.integral_const, sub_zero, one_smul],
        ← intervalIntegral.integral_sub hψ_ac.intervalIntegrable_deriv intervalIntegrable_const]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_eq] with t ht htIoc using by rw [ht htIoc, inner_sub_left]
    rw [hint_diff]
    have hnorm_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖⟪g (γ t) - g x₀, h⟫‖ ≤ ε * ‖h‖ := fun t ht ↦ by
      have ht_r2 : dist (γ t) x₀ < r₂ := lt_of_lt_of_le
        (Metric.mem_ball.mp (hγ_ball t (Set.Ioc_subset_Icc_self (huIoc ▸ ht))))
        (min_le_right r₁ r₂)
      have hd := hgε ht_r2; rw [dist_eq_norm] at hd
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound).trans_eq (by norm_num)
  have hyU : y ∈ U := hballU (Metric.ball_subset_ball (min_le_left r₁ r₂) hy)
  have hlim_y := (hφ.continuousOn.continuousAt (hU.mem_nhds hyU)).tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hw_lim)
  have hlim_x₀ := (hφ.continuousOn.continuousAt (hU.mem_nhds hx₀)).tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hw_lim)
  have hle := le_of_tendsto' (((hlim_y.sub hlim_x₀).sub tendsto_const_nhds).norm) hstep
  change ‖φ y - φ x₀ - (InnerProductSpace.toDual ℝ E (g x₀)) (y - x₀)‖ ≤ ε * ‖y - x₀‖
  rwa [InnerProductSpace.toDual_apply_apply]

/-- **`$C^1$` regularity on an open set from an a.e. continuous gradient**: under the hypotheses of
`hasGradientAt_of_locallyLipschitzOn_of_ae_fderiv_eq`, `φ` is continuously differentiable
(`ContDiffOn ℝ 1 φ U`) on `U`. -/
theorem contDiffOn_one_of_locallyLipschitzOn_of_ae_fderiv_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} (hφ : LocallyLipschitzOn U φ)
    {g : E → E} (hg : ContinuousOn g U)
    (hderiv : ∀ᵐ x ∂μ.restrict U, fderiv ℝ φ x = innerSL ℝ (g x)) :
    ContDiffOn ℝ 1 φ U := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  exact ⟨by simp, fun x ↦ innerSL ℝ (g x),
    contDiffOn_zero.mpr ((innerSL ℝ).continuous.comp_continuousOn hg), fun x hx ↦
      (hasGradientAt_of_locallyLipschitzOn_of_ae_fderiv_eq hU hφ hg hderiv hx).hasFDerivAt
        |>.hasFDerivWithinAt⟩

end StampacchiaAndLinePerturbation

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private lemma not_differentiableAt_of_derivWithin_ne {f : ℝ → ℝ} {a d₁ d₂ : ℝ} (hne : d₁ ≠ d₂)
    (h₁ : HasDerivWithinAt f d₁ (Set.Iio a) a) (h₂ : HasDerivWithinAt f d₂ (Set.Ioi a) a) :
    ¬ DifferentiableAt ℝ f a := fun hd ↦ hne <|
  ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio a)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Iio a))).symm.trans
    ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
      (h₂.derivWithin (uniqueDiffWithinAt_Ioi a)))

/-- Active-set switching witness in `ℝ` for `exists_implicit_vi_sol_of_strongRegularity`: for
`K = Set.Ici 0` and `F(u, θ) = u - θ`, the unique implicit VI solution `u*(θ) = max θ 0` exists
locally via strong regularity, is `1`-Lipschitz, and fails to be differentiable at `θ = 0`. -/
theorem exists_nondiff_implicit_vi_sol_real :
    ∃ δ > 0, ∃ uStar : ℝ → ℝ,
      uStar 0 = 0 ∧
      (∀ θ ∈ Metric.closedBall (0 : ℝ) δ,
        uStar θ = max θ 0 ∧
          GameTheory.IsVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun u ↦ u - θ) (uStar θ)) ∧
      (∀ θ₁ ∈ Metric.closedBall (0 : ℝ) δ, ∀ θ₂ ∈ Metric.closedBall (0 : ℝ) δ,
        ‖uStar θ₁ - uStar θ₂‖ ≤ dist θ₁ θ₂) ∧
      ¬ DifferentiableAt ℝ uStar 0 := by
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let F : ℝ → ℝ → ℝ := fun u θ ↦ u - θ
  let T : ℝ → ℝ := fun r ↦ max r 0
  have hT_sol : ∀ r : ℝ, GameTheory.IsVariationalInequalitySol K (fun u ↦ u - r) (T r) := fun r ↦
    ⟨le_max_right r 0, fun v hv ↦ by
      change 0 ≤ (v - max r 0) * (max r 0 - r)
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, sub_zero, zero_sub]; nlinarith [Set.mem_Ici.mp hv]
      · rw [max_eq_left hr, sub_self, mul_zero]⟩
  have hT : IsLipschitzVIInverse K id 1 T :=
    ⟨hT_sol, fun r u hu ↦
        GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
          (fun x _ y _ hne ↦ by
            simp only [id_eq, sub_sub_sub_cancel_right, RCLike.inner_apply, conj_trivial]
            exact mul_self_pos.mpr (sub_ne_zero.mpr hne)) hu (hT_sol r),
      fun r₁ r₂ ↦ by simp only [one_mul, Real.norm_eq_abs, T]; exact abs_max_sub_max_le_abs r₁ r₂ 0⟩
  have h0_sol : GameTheory.IsVariationalInequalitySol K (fun u ↦ F u 0) 0 := by
    have h := hT_sol 0; rwa [show T 0 = 0 from max_self 0] at h
  obtain ⟨δ, hδ, -, uStar, hu0, huSol, huUniq, -, huLip⟩ :=
    exists_implicit_vi_sol_of_strongRegularity (K := K) (F := F) (L := id) (T := T)
      (u₀ := (0 : ℝ)) (θ₀ := (0 : ℝ)) (r_u := 1) (r_θ := 1) (lam := 1) (κ := 0) (L_θ := 1)
      one_pos one_pos one_pos le_rfl (by norm_num) zero_le_one h0_sol hT
      (fun θ _ u₁ _ u₂ _ ↦ by simp [F])
      (fun u _ θ₁ _ θ₂ _ ↦ by simp [F, Real.dist_eq, abs_sub_comm])
  have hEq : ∀ θ ∈ Metric.closedBall (0 : ℝ) (min δ 1), uStar θ = max θ 0 := fun θ hθ ↦ by
    have hθ1 : |θ| ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        Metric.closedBall_subset_closedBall (min_le_right δ 1) hθ
    have hmax_mem : max θ 0 ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      rcases le_total θ 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h, abs_of_nonneg h]; exact (le_abs_self θ).trans hθ1
    exact (huUniq θ (Metric.closedBall_subset_closedBall (min_le_left δ 1) hθ)
      (max θ 0) hmax_mem (hT_sol θ)).symm
  refine ⟨min δ 1, lt_min hδ one_pos, uStar, hu0, fun θ hθ ↦
    ⟨hEq θ hθ, (huSol θ (Metric.closedBall_subset_closedBall (min_le_left δ 1) hθ)).2⟩,
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_, ?_⟩
  · have hb := huLip θ₁ (Metric.closedBall_subset_closedBall (min_le_left δ 1) hθ₁)
      θ₂ (Metric.closedBall_subset_closedBall (min_le_left δ 1) hθ₂)
    linarith
  · have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    refine not_differentiableAt_of_derivWithin_ne zero_ne_one ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr_of_eventuallyEq ?_ hu0
      rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨min δ 1, hδ', fun t ht ht0 ↦ by
        rw [hEq t (Metric.ball_subset_closedBall ht), max_eq_right (le_of_lt ht0)]⟩
    · refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).congr_of_eventuallyEq ?_ hu0
      rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨min δ 1, hδ', fun t ht ht0 ↦ by
        rw [hEq t (Metric.ball_subset_closedBall ht), max_eq_left (le_of_lt ht0), id_eq]⟩

/-- Negative sharpness witness for `IsLipschitzVIInverse`: the zero operator on `Set.univ : Set ℝ`
admits no single-valued Lipschitz VI inverse (both solvability at `r = 1` and uniqueness at `r = 0`
fail). -/
theorem not_isLipschitzVIInverse_zero_real (lam : ℝ) (T : ℝ → ℝ) :
    ¬ IsLipschitzVIInverse (Set.univ : Set ℝ) (fun _ ↦ 0) lam T := by
  rintro ⟨hsol, _, _⟩
  have h1 := (hsol 1).inner_nonneg (Set.mem_univ (T 1 + 1))
  simp only [zero_sub, add_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h1
  linarith

/-- Concrete `Fin 2` witness for `exists_lipschitz_inverse_kkt_linearization` at `α = 0` with
`A = I₂`, `M = (1, 0)ᵀ`, and dual cone `S = {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0}`. -/
theorem exists_kkt_linearization_fin2_zero_reg :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y 0}
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    ∃ lam > 0, ∃ T : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      IsLipschitzVIInverse (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S))
        (fun u ↦ WithLp.toLp 2 (A.toEuclideanLin (WithLp.ofLp u).1 +
          M.toEuclideanLin (WithLp.ofLp u).2,
          -M.transpose.toEuclideanLin (WithLp.ofLp u).1 + (0 : ℝ) ^ 2 • (WithLp.ofLp u).2))
        lam T := by
  intro S A M
  refine exists_lipschitz_inverse_kkt_linearization ⟨0, by simp⟩
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
    (fun y₁ hy₁ y₂ hy₂ a b ha hb _ ↦ add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂))
    A M (0 : ℝ) one_pos (fun x ↦ by simp [A]) ?_
  intro y₁ y₂ hy; ext j; fin_cases j
  simpa [M, Matrix.mulVec, dotProduct] using congrFun hy 0

/-- Concrete non-differentiable piecewise-linear witness for
`strongMonotoneOn_of_ae_inner_fderiv_ge`: `x ↦ x + max x 0` is `1`-strongly monotone on
`Set.univ : Set ℝ` despite not being differentiable at `0`. -/
theorem isStronglyMonotoneOperatorOn_add_max_zero :
    GameTheory.IsStronglyMonotoneOperatorOn (Set.univ : Set ℝ) 1 (fun x : ℝ ↦ x + max x 0) ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ ↦ x + max x 0) 0 := by
  let G : ℝ → ℝ := fun x ↦ x + max x 0
  have hG_lip : LocallyLipschitzOn (Set.univ : Set ℝ) G := by
    refine (LipschitzWith.locallyLipschitz (K := 2) ?_).locallyLipschitzOn
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simp only [NNReal.coe_ofNat, Real.dist_eq, G]
    have h1 : |(x + max x 0) - (y + max y 0)| ≤ |x - y| + |max x 0 - max y 0| := by
      simpa only [show (x + max x 0) - (y + max y 0) = (x - y) + (max x 0 - max y 0) by ring]
        using abs_add_le (x - y) (max x 0 - max y 0)
    linarith [abs_max_sub_max_le_abs x y 0]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict Set.univ,
      ∀ v : ℝ, (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ G x v, v⟫ := by
    rw [Measure.restrict_univ]
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx v
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have heq : G =ᶠ[𝓝 x] id := by
        filter_upwards [Iio_mem_nhds hneg] with y hy; simp [G, max_eq_right (le_of_lt hy)]
      rw [((hasFDerivAt_id x).congr_of_eventuallyEq heq).fderiv, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, one_mul]
    · have heq : G =ᶠ[𝓝 x] (fun y : ℝ ↦ (2 : ℝ) • y) := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy; simp [G, max_eq_left (le_of_lt hy), two_mul]
      rw [(((hasFDerivAt_id x).const_smul (2 : ℝ)).congr_of_eventuallyEq heq).fderiv, smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖v‖]
  refine ⟨strongMonotoneOn_of_ae_inner_fderiv_ge isOpen_univ convex_univ hG_lip hae, ?_⟩
  have hG0 : G 0 = 0 := by simp [G]
  refine not_differentiableAt_of_derivWithin_ne (by norm_num : (1 : ℝ) ≠ 2) ?_ ?_
  · refine (hasDerivWithinAt_id (0 : ℝ) (Set.Iio 0)).congr_of_eventuallyEq ?_ hG0
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    change t + max t 0 = t
    rw [max_eq_right ht.le, add_zero]
  · have h2 : HasDerivWithinAt (fun t : ℝ ↦ t * 2) (1 * 2) (Set.Ioi (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).mul_const (2 : ℝ)
    rw [one_mul] at h2
    refine h2.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    rw [max_eq_left ht.le]; ring

end Witnesses

end Optimization
