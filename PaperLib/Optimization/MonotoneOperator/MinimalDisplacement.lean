/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.ProperCone

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Minimal Displacement, Pazy Convexity, and Baillon–Bruck–Reich Asymptotic Theory

Classical Hilbert-space theory of the displacement range, minimal displacement vector, and
asymptotic iterate behavior of firmly nonexpansive operators, together with a cone-projection
difference limit lemma. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Pazy's convexity theorem**: for any firmly nonexpansive operator $T : H \to H$ on a real
   Hilbert space $H$, $\overline{\mathrm{range}(I - T)}$ is closed, nonempty, and convex; when $T$
   is positively homogeneous, it forms a proper cone `MonotoneOperator.closureRangeSubCone` whose
   polar cone is characterized directly on $\mathrm{range}(I - T)$.
2. **Minimal displacement vector and constant-drift shifts**: the unique minimum-norm element
   `MonotoneOperator.minimalDisplacement` of $\overline{\mathrm{range}(I - T)}$, its variational
   and squared-distance characterizations, invariance of firm nonexpansiveness under constant
   translations $x \mapsto T(x) + c$, and $-v_{T + c} = \Pi_{K^\circ}(c) = c - \Pi_K(c)$ for
   positively homogeneous $T$.
3. **Baillon–Bruck–Reich asymptotic displacement theorem**: for every firmly nonexpansive
   operator $T$ on a real Hilbert space and every $x_0 \in H$, $T^{k+1}(x_0) - T^k(x_0) \to -v_T$.
4. **Fixed-point structure and convergence in proper Hilbert spaces**: closedness and convexity
   of $\mathrm{Fix}(T)$, `MonotoneOperator.fixedPointsCone` for positively homogeneous $T$, and
   iterate convergence when $\mathrm{Fix}(T) \ne \emptyset$ and $H$ is proper.
5. **Cone-projection difference convergence**: for any proper cone $K \subseteq H$ and sequence
   $(x_k)$ with $x_{k+1} - x_k \to d$, $\Pi_K(x_{k+1}) - \Pi_K(x_k) \to \Pi_K(d)$.

## Main definitions

* `MonotoneOperator.closureRangeSubCone`: proper convex cone $\overline{\mathrm{range}(I - T)}$
  for a positively homogeneous firmly nonexpansive operator $T$.
* `MonotoneOperator.minimalDisplacement`: unique minimum-norm element $v_T$ of
  $\overline{\mathrm{range}(I - T)}$.
* `MonotoneOperator.fixedPointsCone`: proper convex cone $\mathrm{Fix}(T)$ for a positively
  homogeneous firmly nonexpansive operator $T$.

## Main results

* `MonotoneOperator.convex_closure_range_sub`, `MonotoneOperator.mem_polar_closureRangeSubCone_iff`:
  Pazy's convexity theorem and direct polar-cone characterization of
  $\overline{\mathrm{range}(I - T)}$.
* `MonotoneOperator.eq_minimalDisplacement_iff`,
  `MonotoneOperator.eq_minimalDisplacement_iff_inner_le`,
  `MonotoneOperator.minimalDisplacement_eq_zero_iff`,
  `MonotoneOperator.neg_minimalDisplacement_add_const_eq_polar_proj`,
  `MonotoneOperator.neg_minimalDisplacement_add_const_eq_sub_proj`:
  variational characterizations of $v_T$ and Moreau-complement constant-drift shift formulas.
* `MonotoneOperator.tendsto_iterate_sub_iterate_succ_minimalDisplacement`,
  `MonotoneOperator.tendsto_iterate_succ_sub_neg_minimalDisplacement`:
  Baillon–Bruck–Reich norm convergence of successive iterate differences.
* `MonotoneOperator.isClosed_fixedPoints_of_isFirmlyNonexpansive`,
  `MonotoneOperator.convex_fixedPoints_of_isFirmlyNonexpansive`,
  `MonotoneOperator.exists_mem_fixedPoints_tendsto_iterate`:
  closed convexity of $\mathrm{Fix}(T)$ and Picard iterate convergence in proper Hilbert spaces.
* `MonotoneOperator.tendsto_proj_sub_of_tendsto_sub`:
  cone-projection difference convergence $\Pi_K(x_{k+1}) - \Pi_K(x_k) \to \Pi_K(d)$.
* `MonotoneOperator.minimalDisplacement_add_one_real`,
  `MonotoneOperator.tendsto_iterate_half_smul_real`,
  `MonotoneOperator.not_tendsto_iterate_succ_sub_neg_real`:
  real-line examples illustrating nonzero drift, fixed-point convergence, and sharpness of firm
  nonexpansiveness.

## References

* A. Pazy, *Asymptotic behavior of contractions in Hilbert space*, Israel Journal of Mathematics
  **9** (1971), 235–240, doi:10.1007/bf02771588.
* H. Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de
  Hilbert*, North-Holland, Amsterdam (1973), doi:10.1016/s0304-0208(08)x7125-7.
* R. E. Bruck, *Asymptotic convergence of nonlinear contraction semigroups in Hilbert space*,
  Journal of Functional Analysis **18** (1975), 15–26, doi:10.1016/0022-1236(75)90027-0.
* J.-B. Baillon, R. E. Bruck, and S. Reich, *On the asymptotic behavior of nonexpansive mappings
  and semigroups in Banach spaces*, Houston Journal of Mathematics **4** (1978), 1–9.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham (2017), doi:10.1007/978-3-319-48311-5.
* Shucheng Kang, Heng Yang, *Local Second-Order Limit Dynamics of the Alternating Direction
  Method of Multipliers for Semidefinite Programming*, arXiv:2602.20103 (2026) (source licensed
  under CC BY 4.0).

## Tags

monotone operator, firmly nonexpansive, minimal displacement, Pazy convexity, Baillon-Bruck-Reich,
proper cone
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Local Firm Nonexpansiveness Helpers -/

section FirmlyNonexpansiveHelpers

private lemma lipschitzWith_one_of_firmlyNonexpansive {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E}
    (hT : ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [hT x y, sq_nonneg ‖(x - T x) - (y - T y)‖]

private lemma norm_sub_le_of_firmlyNonexpansive {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E}
    (hT : ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x y : E) :
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_of_firmlyNonexpansive hT).dist_le_mul x y

private lemma norm_sub_sq_le_inner_sub_of_firmlyNonexpansive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x y : H) :
    ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ⟪(x - T x) - (y - T y), x - y⟫_ℝ := by
  have h1 := hT x y
  have h2 : ‖T x - T y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪x - y, (x - T x) - (y - T y)⟫_ℝ + ‖(x - T x) - (y - T y)‖ ^ 2 := by
    rw [show T x - T y = (x - y) - ((x - T x) - (y - T y)) by abel, norm_sub_sq_real]
  rw [real_inner_comm]
  linarith

private lemma inner_sub_nonneg_of_firmlyNonexpansive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x y : H) :
    0 ≤ ⟪(x - T x) - (y - T y), x - y⟫_ℝ :=
  (sq_nonneg _).trans (norm_sub_sq_le_inner_sub_of_firmlyNonexpansive hT x y)

private lemma tendsto_norm_zero_of_sq {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    (hf : Tendsto (fun n ↦ ‖f n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hf
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end FirmlyNonexpansiveHelpers

/-! ### Pazy's Convexity Theorem and the Displacement Cone -/

section ClosureRangeSub

variable {H : Type*} [NormedAddCommGroup H]

/-- The closure of the displacement range $\mathrm{range}(I - T)$ is closed. -/
theorem isClosed_closure_range_sub (T : H → H) :
    IsClosed (closure (Set.range fun x ↦ x - T x)) :=
  isClosed_closure

/-- The closure of the displacement range $\mathrm{range}(I - T)$ is nonempty. -/
theorem nonempty_closure_range_sub (T : H → H) :
    (closure (Set.range fun x ↦ x - T x)).Nonempty :=
  ⟨0 - T 0, subset_closure ⟨0, rfl⟩⟩

end ClosureRangeSub

section PazyConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma convex_combo_mem_closure_range_sub {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (u₁ u₂ : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (u₁ - T u₁) + b • (u₂ - T u₂) ∈ closure (Set.range fun x ↦ x - T x) := by
  let y₁ : H := u₁ - T u₁
  let y₂ : H := u₂ - T u₂
  let y : H := a • y₁ + b • y₂
  let u : H := a • u₁ + b • u₂
  let C : ℝ := -(a * ⟪y - y₁, u₁⟫_ℝ + b * ⟪y - y₂, u₂⟫_ℝ)
  have hmono : ∀ x z : H, 0 ≤ ⟪(x - T x) - (z - T z), x - z⟫_ℝ :=
    inner_sub_nonneg_of_firmlyNonexpansive hT
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- Step 1: Choose ε > 0 small enough and build the strict contraction F x = (1 + ε)⁻¹ • (T x + y).
  have hden : 0 < |C| + ‖u‖ ^ 2 + 1 := by positivity
  let ε : ℝ := min 1 (δ ^ 2 / (4 * (|C| + ‖u‖ ^ 2 + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_frac : ε ≤ δ ^ 2 / (4 * (|C| + ‖u‖ ^ 2 + 1)) := min_le_right _ _
  let K : ℝ≥0 := ⟨(1 + ε)⁻¹, inv_nonneg.mpr (by linarith)⟩
  let F : H → H := fun x ↦ (1 + ε)⁻¹ • (T x + y)
  have hlip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show F x₁ - F x₂ = (1 + ε)⁻¹ • (T x₁ - T x₂) by
      simp only [F, ← smul_sub, add_sub_add_right_eq_sub]]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + ε))]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_firmlyNonexpansive hT x₁ x₂) K.coe_nonneg
  have hcontr : ContractingWith K F :=
    ⟨by change (1 + ε)⁻¹ < (1 : ℝ); exact inv_lt_one_of_one_lt₀ (by linarith), hlip⟩
  let xε : H := ContractingWith.fixedPoint F hcontr
  -- Step 2: Express the residual xε - T xε = y - ε • xε and apply monotonicity against u₁, u₂.
  have hres : xε - T xε = y - ε • xε := by
    have h1 : T xε + y = (1 + ε) • xε := by
      have hfix := congrArg ((1 + ε) • ·) (ContractingWith.fixedPoint_isFixedPt hcontr)
      dsimp only [F] at hfix
      rwa [smul_inv_smul₀ (by linarith : (1 + ε : ℝ) ≠ 0)] at hfix
    rw [add_smul, one_smul] at h1
    have h2 : (xε + ε • xε) - T xε = y := by rw [← h1]; abel
    rw [← h2]; abel
  have hstep : ∀ (ui : H),
      0 ≤ ⟪y - (ui - T ui), xε⟫_ℝ - ⟪y - (ui - T ui), ui⟫_ℝ -
        ε * ‖xε‖ ^ 2 + ε * ⟪xε, ui⟫_ℝ := by
    intro ui
    have hm := hmono xε ui
    have hsub : (xε - T xε) - (ui - T ui) = (y - (ui - T ui)) - ε • xε := by rw [hres]; abel
    rw [hsub, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
    linarith
  -- Step 3: Take the convex combination (a, b) so the linear xε terms cancel, then apply Young.
  have hcomb := add_nonneg (mul_nonneg ha (hstep u₁)) (mul_nonneg hb (hstep u₂))
  have hcancel : a * ⟪y - y₁, xε⟫_ℝ + b * ⟪y - y₂, xε⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    have hz : a • (y - y₁) + b • (y - y₂) = 0 := by
      calc a • (y - y₁) + b • (y - y₂)
          = (a + b) • y - (a • y₁ + b • y₂) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [hz, inner_zero_left]
  have hu_eq : a * ⟪xε, u₁⟫_ℝ + b * ⟪xε, u₂⟫_ℝ = ⟪xε, u⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
  have hquad : ε * ‖xε‖ ^ 2 ≤ C + ε * ⟪xε, u⟫_ℝ := by
    have hre : a * (⟪y - y₁, xε⟫_ℝ - ⟪y - y₁, u₁⟫_ℝ - ε * ‖xε‖ ^ 2 + ε * ⟪xε, u₁⟫_ℝ) +
        b * (⟪y - y₂, xε⟫_ℝ - ⟪y - y₂, u₂⟫_ℝ - ε * ‖xε‖ ^ 2 + ε * ⟪xε, u₂⟫_ℝ) =
        (a * ⟪y - y₁, xε⟫_ℝ + b * ⟪y - y₂, xε⟫_ℝ) -
          (a * ⟪y - y₁, u₁⟫_ℝ + b * ⟪y - y₂, u₂⟫_ℝ) -
          (a + b) * (ε * ‖xε‖ ^ 2) + ε * (a * ⟪xε, u₁⟫_ℝ + b * ⟪xε, u₂⟫_ℝ) := by ring
    change 0 ≤ _ at hcomb
    rw [hre, hcancel, hab, one_mul, hu_eq] at hcomb
    linarith
  have hyoung : 2 * ⟪xε, u⟫_ℝ ≤ ‖xε‖ ^ 2 + ‖u‖ ^ 2 := by
    have hsq := norm_sub_sq_real xε u
    nlinarith [sq_nonneg ‖xε - u‖]
  have hnorm_sq : ‖ε • xε‖ ^ 2 ≤ 2 * ε * |C| + ε ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
    have h1' : 2 * (ε ^ 2 * ‖xε‖ ^ 2) ≤ 2 * ε * C + ε ^ 2 * (2 * ⟪xε, u⟫_ℝ) := by
      nlinarith [hquad, hε_pos]
    have h2' : ε ^ 2 * (2 * ⟪xε, u⟫_ℝ) ≤ ε ^ 2 * (‖xε‖ ^ 2 + ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hyoung (sq_nonneg ε)
    nlinarith [h1', h2', le_abs_self C, hε_pos]
  -- Step 4: Conclude ‖y - (xε - T xε)‖ = ‖ε • xε‖ < δ.
  have hsq_lt : ‖ε • xε‖ ^ 2 < δ ^ 2 := by
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_le_one]
    have hmul : 2 * ε * (|C| + ‖u‖ ^ 2 + 1) ≤ δ ^ 2 / 2 := by
      have h' := mul_le_mul_of_nonneg_left hε_le_frac
        (by positivity : (0 : ℝ) ≤ 2 * (|C| + ‖u‖ ^ 2 + 1))
      have hsimp : 2 * (|C| + ‖u‖ ^ 2 + 1) * (δ ^ 2 / (4 * (|C| + ‖u‖ ^ 2 + 1))) = δ ^ 2 / 2 := by
        field_simp [hden.ne']
        ring
      linarith
    nlinarith [hnorm_sq, hε_sq, hmul, sq_nonneg ‖u‖, sq_pos_of_pos hδ]
  refine ⟨xε - T xε, ⟨xε, rfl⟩, ?_⟩
  rw [dist_eq_norm, show y - (xε - T xε) = ε • xε by rw [hres]; abel]
  have habs := sq_lt_sq.mp hsq_lt
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ] at habs

/-- **Pazy's convexity theorem**: for any firmly nonexpansive operator $T : H \to H$ on a real
Hilbert space, the closure of the displacement range $\overline{\mathrm{range}(I - T)}$ is
convex. -/
theorem convex_closure_range_sub {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    Convex ℝ (closure (Set.range fun x ↦ x - T x)) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨_, ⟨u₁, rfl⟩, hy₁⟩ := Metric.mem_closure_iff.mp hw₁ (δ / 2) (by linarith)
  obtain ⟨_, ⟨u₂, rfl⟩, hy₂⟩ := Metric.mem_closure_iff.mp hw₂ (δ / 2) (by linarith)
  have hmem := convex_combo_mem_closure_range_sub hT u₁ u₂ ha hb hab
  obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.mp hmem (δ / 2) (by linarith)
  refine ⟨z, hz, (dist_triangle _ (a • (u₁ - T u₁) + b • (u₂ - T u₂)) _).trans_lt ?_⟩
  have hdist_combo : dist (a • w₁ + b • w₂) (a • (u₁ - T u₁) + b • (u₂ - T u₂)) < δ / 2 := by
    rw [dist_eq_norm] at hy₁ hy₂ ⊢
    calc ‖(a • w₁ + b • w₂) - (a • (u₁ - T u₁) + b • (u₂ - T u₂))‖
        = ‖a • (w₁ - (u₁ - T u₁)) + b • (w₂ - (u₂ - T u₂))‖ := by congr 1; module
      _ ≤ ‖a • (w₁ - (u₁ - T u₁))‖ + ‖b • (w₂ - (u₂ - T u₂))‖ := norm_add_le _ _
      _ = a * ‖w₁ - (u₁ - T u₁)‖ + b * ‖w₂ - (u₂ - T u₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * (δ / 2) + b * (δ / 2) := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have ha1 : a = 1 := by linarith
              rw [ha1]; linarith
            · exact add_lt_add (mul_lt_mul_of_pos_left hy₁ ha_pos)
                (mul_lt_mul_of_pos_left hy₂ hb_pos)
      _ = δ / 2 := by rw [← add_mul, hab, one_mul]
  linarith

private lemma smul_mem_closure_range_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) {c : ℝ} (hc : 0 ≤ c) {w : E}
    (hw : w ∈ closure (Set.range fun x ↦ x - T x)) :
    c • w ∈ closure (Set.range fun x ↦ x - T x) := by
  have hcont : Continuous fun z : E ↦ c • z := continuous_const.smul continuous_id
  have himg : (fun z : E ↦ c • z) '' (Set.range fun x ↦ x - T x) ⊆
      Set.range fun x ↦ x - T x := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨c • x, by dsimp only; rw [hhom c hc x, smul_sub]⟩
  exact closure_mono himg (image_closure_subset_closure_image hcont ⟨w, hw, rfl⟩)

/-- For a positively homogeneous firmly nonexpansive operator $T : H \to H$ on a real Hilbert
space, the closure of the displacement range $\overline{\mathrm{range}(I - T)}$ is a proper
convex cone. -/
@[expose] def closureRangeSubCone {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) : ProperCone ℝ H where
  carrier := closure (Set.range fun x ↦ x - T x)
  zero_mem' := by
    have hT0 : T 0 = 0 := by simpa using hhom 0 le_rfl 0
    exact subset_closure ⟨0, by simp [hT0]⟩
  smul_mem' c {_} hw := by exact smul_mem_closure_range_sub hhom c.val_nonneg hw
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    have hmid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ closure (Set.range fun x ↦ x - T x) :=
      convex_closure_range_sub hT hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)
    have h2 := smul_mem_closure_range_sub hhom zero_le_two hmid
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) = w₁ + w₂ := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rwa [heq] at h2
  isClosed' := isClosed_closure

/-- Definitional carrier equality for `MonotoneOperator.closureRangeSubCone`. -/
lemma closureRangeSubCone_def {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) :
    (closureRangeSubCone hT hhom : Set H) = closure (Set.range fun x ↦ x - T x) :=
  rfl

/-- Membership in `closureRangeSubCone hT hhom` coincides with membership in
$\overline{\mathrm{range}(I - T)}$. -/
@[simp, grind =]
lemma mem_closureRangeSubCone_iff {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) {w : H} :
    w ∈ closureRangeSubCone hT hhom ↔ w ∈ closure (Set.range fun x ↦ x - T x) :=
  Iff.rfl

/-- Polar cone characterization of `closureRangeSubCone`: taking the closure does not change the
polar cone, so $y \in \overline{\mathrm{range}(I - T)}^\circ$ if and only if
$\langle x - T(x), y \rangle \le 0$ for all $x \in H$. -/
theorem mem_polar_closureRangeSubCone_iff {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) {y : H} :
    y ∈ (closureRangeSubCone hT hhom).polar ↔ ∀ x : H, ⟪x - T x, y⟫_ℝ ≤ 0 := by
  rw [ProperCone.mem_polar_iff]
  refine ⟨fun h x ↦ h (x - T x) (subset_closure ⟨x, rfl⟩), fun h w hw ↦ ?_⟩
  have hclosed : IsClosed {z : H | ⟪z, y⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  exact closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x) hclosed hw

end PazyConvexity

/-! ### Minimal Displacement Vector and Constant-Drift Shift -/

section ConstantDriftBasic

/-- Adding a constant drift vector $c$ preserves firm nonexpansiveness. -/
theorem isFirmlyNonexpansive_add_const {H : Type*} [SeminormedAddCommGroup H]
    {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (c : H) :
    ∀ x y : H,
      ‖(T x + c) - (T y + c)‖ ^ 2 + ‖(x - (T x + c)) - (y - (T y + c))‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  intro x y
  rw [add_sub_add_right_eq_sub, show (x - (T x + c)) - (y - (T y + c)) = (x - T x) - (y - T y)
    by abel]
  exact hT x y

/-- Shifting an operator by a constant drift vector $c$ translates the closure of the displacement
range by $-c$. -/
theorem closure_range_sub_add_const {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (T : H → H) (c : H) :
    closure (Set.range fun x ↦ x - (T x + c)) =
      (fun z ↦ z - c) '' closure (Set.range fun x ↦ x - T x) := by
  change closure (Set.range fun x ↦ x - (T x + c)) =
    Homeomorph.subRight c '' closure (Set.range fun x ↦ x - T x)
  rw [(Homeomorph.subRight c).image_closure]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_image, Homeomorph.subRight_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x - T x, ⟨x, rfl⟩, by rw [← hx]; abel⟩,
    fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x, by rw [← h]; abel⟩⟩

end ConstantDriftBasic

section MinimalDisplacement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The *minimal displacement vector* $v_T$ of a firmly nonexpansive operator $T : H \to H$ on a
real Hilbert space, defined as the unique minimum-norm element of
$\overline{\mathrm{range}(I - T)}$. -/
@[expose] noncomputable def minimalDisplacement {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) : H :=
  (exists_norm_eq_iInf_of_complete_convex (nonempty_closure_range_sub T)
    (isClosed_closure_range_sub T).isComplete (convex_closure_range_sub hT) 0).choose

/-- Definitional formula for `MonotoneOperator.minimalDisplacement`. -/
lemma minimalDisplacement_def {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    minimalDisplacement hT =
      (exists_norm_eq_iInf_of_complete_convex (nonempty_closure_range_sub T)
        (isClosed_closure_range_sub T).isComplete (convex_closure_range_sub hT) 0).choose :=
  rfl

/-- The minimal displacement vector belongs to $\overline{\mathrm{range}(I - T)}$. -/
theorem minimalDisplacement_mem {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    minimalDisplacement hT ∈ closure (Set.range fun x ↦ x - T x) :=
  (exists_norm_eq_iInf_of_complete_convex (nonempty_closure_range_sub T)
    (isClosed_closure_range_sub T).isComplete (convex_closure_range_sub hT) 0).choose_spec.1

private lemma norm_zero_sub_minimalDisplacement_eq_iInf {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    ‖(0 : H) - minimalDisplacement hT‖ =
      ⨅ w : ↥(closure (Set.range fun x ↦ x - T x)), ‖(0 : H) - w.val‖ :=
  (exists_norm_eq_iInf_of_complete_convex (nonempty_closure_range_sub T)
    (isClosed_closure_range_sub T).isComplete (convex_closure_range_sub hT) 0).choose_spec.2

/-- The minimal displacement vector achieves the minimum norm over
$\overline{\mathrm{range}(I - T)}$. -/
theorem norm_minimalDisplacement_le {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    {w : H} (hw : w ∈ closure (Set.range fun x ↦ x - T x)) :
    ‖minimalDisplacement hT‖ ≤ ‖w‖ := by
  have hbdd : BddBelow (Set.range fun u : ↥(closure (Set.range fun x ↦ x - T x)) ↦
      ‖(0 : H) - u.val‖) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  have hle := ciInf_le hbdd ⟨w, hw⟩
  rw [← norm_zero_sub_minimalDisplacement_eq_iInf hT] at hle
  simpa using hle

/-- The norm of the minimal displacement vector is at most $\|x - T(x)\|$ for every $x \in H$. -/
theorem norm_minimalDisplacement_le_sub {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x : H) :
    ‖minimalDisplacement hT‖ ≤ ‖x - T x‖ :=
  norm_minimalDisplacement_le hT (subset_closure ⟨x, rfl⟩)

/-- Variational inequality for the minimal displacement vector:
$\|v_T\|^2 \le \langle v_T, w \rangle$ for all $w \in \overline{\mathrm{range}(I - T)}$. -/
theorem inner_minimalDisplacement_le {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    {w : H} (hw : w ∈ closure (Set.range fun x ↦ x - T x)) :
    ‖minimalDisplacement hT‖ ^ 2 ≤ ⟪minimalDisplacement hT, w⟫_ℝ := by
  have hvi :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_closure_range_sub hT)
      (minimalDisplacement_mem hT)).mp (norm_zero_sub_minimalDisplacement_eq_iInf hT) w hw
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvi
  linarith

/-- Squared-distance bound toward the minimal displacement vector:
$\|w - v_T\|^2 \le \|w\|^2 - \|v_T\|^2$ for all $w \in \overline{\mathrm{range}(I - T)}$. -/
theorem norm_sub_minimalDisplacement_sq_le {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    {w : H} (hw : w ∈ closure (Set.range fun x ↦ x - T x)) :
    ‖w - minimalDisplacement hT‖ ^ 2 ≤ ‖w‖ ^ 2 - ‖minimalDisplacement hT‖ ^ 2 := by
  have hin := inner_minimalDisplacement_le hT hw
  rw [norm_sub_sq_real, real_inner_comm]
  linarith

/-- Minimum-norm uniqueness characterization of `MonotoneOperator.minimalDisplacement`. -/
theorem eq_minimalDisplacement_iff {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    {v : H} :
    v = minimalDisplacement hT ↔
      v ∈ closure (Set.range fun x ↦ x - T x) ∧
        ∀ w ∈ closure (Set.range fun x ↦ x - T x), ‖v‖ ≤ ‖w‖ := by
  refine ⟨?_, fun ⟨hv, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨minimalDisplacement_mem hT, fun _ hw ↦ norm_minimalDisplacement_le hT hw⟩
  · have hpow : ‖v‖ ^ 2 ≤ ‖minimalDisplacement hT‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ (minimalDisplacement_mem hT)) 2
    have hzero : ‖v - minimalDisplacement hT‖ ^ 2 ≤ 0 := by
      linarith [norm_sub_minimalDisplacement_sq_le hT hv]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (by nlinarith [norm_nonneg (v - minimalDisplacement hT)]))

/-- Variational-inequality characterization of `MonotoneOperator.minimalDisplacement`. -/
theorem eq_minimalDisplacement_iff_inner_le {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    {v : H} :
    v = minimalDisplacement hT ↔
      v ∈ closure (Set.range fun x ↦ x - T x) ∧
        ∀ w ∈ closure (Set.range fun x ↦ x - T x), ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
  refine ⟨?_, fun ⟨hv, hvi⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨minimalDisplacement_mem hT, fun _ hw ↦ inner_minimalDisplacement_le hT hw⟩
  · have h1 := hvi _ (minimalDisplacement_mem hT)
    have h2 := inner_minimalDisplacement_le hT hv
    rw [real_inner_comm] at h2
    have hsq : ‖v - minimalDisplacement hT‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real]; linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (by nlinarith [norm_nonneg (v - minimalDisplacement hT)]))

/-- The minimal displacement vector vanishes if and only if
$0 \in \overline{\mathrm{range}(I - T)}$. -/
theorem minimalDisplacement_eq_zero_iff {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    minimalDisplacement hT = 0 ↔ (0 : H) ∈ closure (Set.range fun x ↦ x - T x) := by
  refine ⟨fun h ↦ h ▸ minimalDisplacement_mem hT, fun h0 ↦ ?_⟩
  exact norm_le_zero_iff.mp (by simpa using norm_minimalDisplacement_le hT h0)

/-- If a firmly nonexpansive operator has a fixed point, its minimal displacement vector is $0$. -/
theorem minimalDisplacement_eq_zero_of_fixedPoints_nonempty {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hfix : (Function.fixedPoints T).Nonempty) :
    minimalDisplacement hT = 0 := by
  obtain ⟨z, hz⟩ := hfix
  rw [minimalDisplacement_eq_zero_iff]
  exact subset_closure ⟨z, by dsimp only; rw [hz.eq, sub_self]⟩

/-- For a positively homogeneous firmly nonexpansive operator $T$ and any constant drift $c \in H$,
the negated minimal displacement vector of $x \mapsto T(x) + c$ equals the metric projection of
$c$ onto the polar cone of `closureRangeSubCone`. -/
theorem neg_minimalDisplacement_add_const_eq_polar_proj {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) (c : H) :
    -minimalDisplacement (isFirmlyNonexpansive_add_const hT c) =
      (closureRangeSubCone hT hhom).polar.proj c := by
  let K : ProperCone ℝ H := closureRangeSubCone hT hhom
  have hv : K.proj c - c = minimalDisplacement (isFirmlyNonexpansive_add_const hT c) := by
    rw [eq_minimalDisplacement_iff, closure_range_sub_add_const]
    refine ⟨⟨K.proj c, K.proj_mem c, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hbdd : BddBelow (Set.range fun u : ↥(K : Set H) ↦ ‖c - u.val‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    have hle : ‖c - K.proj c‖ ≤ ‖c - z‖ := by
      rw [K.norm_sub_proj_eq_iInf c]
      exact ciInf_le hbdd ⟨z, hz⟩
    rwa [norm_sub_rev (K.proj c) c, norm_sub_rev z c]
  have hsub : -minimalDisplacement (isFirmlyNonexpansive_add_const hT c) = c - K.proj c := by
    rw [← hv]; abel
  rw [hsub]
  exact (eq_sub_of_add_eq' (K.add_polar_proj_eq_self c)).symm

/-- Moreau-complement form of `neg_minimalDisplacement_add_const_eq_polar_proj`:
$-v_{T + c} = c - \Pi_K(c)$ where $K = \overline{\mathrm{range}(I - T)}$. -/
theorem neg_minimalDisplacement_add_const_eq_sub_proj {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) (c : H) :
    -minimalDisplacement (isFirmlyNonexpansive_add_const hT c) =
      c - (closureRangeSubCone hT hhom).proj c := by
  rw [neg_minimalDisplacement_add_const_eq_polar_proj hT hhom c]
  exact eq_sub_of_add_eq' ((closureRangeSubCone hT hhom).add_polar_proj_eq_self c)

end MinimalDisplacement

/-! ### Baillon–Bruck–Reich Asymptotic Displacement Theorem -/

section BaillonBruckReich

private lemma norm_iterate_sub_iterate_add_le {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E}
    (hT : ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x₀ : E) (k n : ℕ) :
    ‖T^[n] x₀ - T^[n + k] x₀‖ ≤ ‖x₀ - T^[k] x₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖T^[n + 1] x₀ - T^[n + 1 + k] x₀‖
        = ‖T (T^[n] x₀) - T (T^[n + k] x₀)‖ := by
            rw [show n + 1 + k = n + k + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
      _ ≤ ‖T^[n] x₀ - T^[n + k] x₀‖ := norm_sub_le_of_firmlyNonexpansive hT _ _
      _ ≤ ‖x₀ - T^[k] x₀‖ := ih

private lemma norm_iterate_sub_le_linear {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E}
    (hT : ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x₀ y : E) (m : ℕ) :
    ‖T^[m] x₀ - y‖ ≤ ‖x₀ - y‖ + (m : ℝ) * ‖y - T y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : ‖T^[m + 1] x₀ - y‖ ≤ ‖T (T^[m] x₀) - T y‖ + ‖T y - y‖ := by
      rw [Function.iterate_succ_apply',
        show T (T^[m] x₀) - y = (T (T^[m] x₀) - T y) + (T y - y) by abel]
      exact norm_add_le _ _
    rw [norm_sub_rev (T y) y] at htri
    push_cast
    linarith [norm_sub_le_of_firmlyNonexpansive hT (T^[m] x₀) y]

private lemma tendsto_iterate_diff_shift_zero {H : Type*} [NormedAddCommGroup H]
    {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x₀ : H) (k : ℕ) :
    Tendsto (fun n ↦ (T^[n + k] x₀ - T^[n + k + 1] x₀) - (T^[n] x₀ - T^[n + 1] x₀))
      atTop (𝓝 0) := by
  let x : ℕ → H := fun m ↦ T^[m] x₀
  let d : ℕ → H := fun m ↦ x m - x (m + 1)
  have hx_succ : ∀ m, x (m + 1) = T (x m) := fun m ↦ Function.iterate_succ_apply' T m x₀
  have hsum : Summable (fun n : ℕ ↦ ‖d n - d (n + k)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖x 0 - x k‖ ^ 2) fun N ↦ ?_
    have hstep : ∀ n : ℕ, ‖d n - d (n + k)‖ ^ 2 ≤
        ‖x n - x (n + k)‖ ^ 2 - ‖x (n + 1) - x (n + 1 + k)‖ ^ 2 := by
      intro n
      have hfne := hT (x n) (x (n + k))
      rw [← hx_succ n, ← hx_succ (n + k), show n + k + 1 = n + 1 + k by omega] at hfne
      have hdnk : x (n + k) - x (n + 1 + k) = d (n + k) := by
        dsimp only [d]; rw [show n + 1 + k = n + k + 1 by omega]
      rw [hdnk] at hfne
      change ‖x (n + 1) - x (n + 1 + k)‖ ^ 2 + ‖d n - d (n + k)‖ ^ 2 ≤ ‖x n - x (n + k)‖ ^ 2
        at hfne
      linarith
    calc ∑ n ∈ Finset.range N, ‖d n - d (n + k)‖ ^ 2
        ≤ ∑ n ∈ Finset.range N,
            (‖x n - x (n + k)‖ ^ 2 - ‖x (n + 1) - x (n + 1 + k)‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = ‖x 0 - x (0 + k)‖ ^ 2 - ‖x N - x (N + k)‖ ^ 2 :=
          Finset.sum_range_sub' (fun n ↦ ‖x n - x (n + k)‖ ^ 2) N
      _ ≤ ‖x 0 - x k‖ ^ 2 := by rw [zero_add]; linarith [sq_nonneg ‖x N - x (N + k)‖]
  have hnorm_zero : Tendsto (fun n ↦ ‖d n - d (n + k)‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_sq hsum.tendsto_atTop_zero
  simpa [d, x, neg_sub] using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero).neg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Baillon–Bruck–Reich asymptotic displacement theorem** (backward difference form):
for every firmly nonexpansive operator $T : H \to H$ on a real Hilbert space and every initial
point $x_0 \in H$, the differences $T^k(x_0) - T^{k+1}(x_0)$ converge in norm to
`minimalDisplacement hT`. -/
theorem tendsto_iterate_sub_iterate_succ_minimalDisplacement {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x₀ : H) :
    Tendsto (fun k ↦ T^[k] x₀ - T^[k + 1] x₀) atTop (𝓝 (minimalDisplacement hT)) := by
  let x : ℕ → H := fun k ↦ T^[k] x₀
  let d : ℕ → H := fun k ↦ x k - x (k + 1)
  set v : H := minimalDisplacement hT
  have hx_succ : ∀ k, x (k + 1) = T (x k) := fun k ↦ Function.iterate_succ_apply' T k x₀
  -- Step 1: The step norms ‖d k‖ are nonincreasing and converge to L := ⨅ k, ‖d k‖ ≥ ‖v‖.
  have hanti : Antitone (fun k ↦ ‖d k‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    calc ‖d (k + 1)‖ = ‖T (x k) - T (x (k + 1))‖ := by
          dsimp only [d]; rw [hx_succ (k + 1), hx_succ k]
      _ ≤ ‖d k‖ := norm_sub_le_of_firmlyNonexpansive hT (x k) (x (k + 1))
  have hbdd : BddBelow (Set.range fun k ↦ ‖d k‖) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  let L : ℝ := ⨅ k, ‖d k‖
  have hL_tendsto : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hv_le_L : ‖v‖ ≤ L := le_ciInf fun k ↦ by
    simpa [d, hx_succ k] using norm_minimalDisplacement_le_sub hT (x k)
  -- Step 2: Telescoping the shift differences yields the lower bound m * L ≤ ‖x 0 - x m‖.
  have hs_zero : ∀ m : ℕ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range m, (d (n + j) - d n)) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih.add (tendsto_iterate_diff_shift_zero hT x₀ m)
      rw [add_zero] at h
      exact h.congr fun n ↦ (Finset.sum_range_succ (fun j ↦ d (n + j) - d n) m).symm
  have hmL_le : ∀ m : ℕ, (m : ℝ) * L ≤ ‖x 0 - x m‖ := by
    intro m
    have htele : ∀ n : ℕ,
        x n - x (n + m) = (m : ℝ) • d n + ∑ j ∈ Finset.range m, (d (n + j) - d n) := by
      intro n
      have hsum_d : ∑ j ∈ Finset.range m, d (n + j) = x n - x (n + m) := by
        simpa [d, add_assoc] using Finset.sum_range_sub' (fun j ↦ x (n + j)) m
      rw [Finset.sum_sub_distrib, hsum_d, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ m (d n)]
      abel
    have hineq : ∀ n : ℕ,
        (m : ℝ) * ‖d n‖ - ‖∑ j ∈ Finset.range m, (d (n + j) - d n)‖ ≤ ‖x 0 - x m‖ := by
      intro n
      have htri := norm_sub_le ((m : ℝ) • d n + ∑ j ∈ Finset.range m, (d (n + j) - d n))
        (∑ j ∈ Finset.range m, (d (n + j) - d n))
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m),
        ← htele n] at htri
      have hshift : ‖x n - x (n + m)‖ ≤ ‖x 0 - x m‖ :=
        norm_iterate_sub_iterate_add_le hT x₀ m n
      linarith
    have hsum_norm :
        Tendsto (fun n ↦ ‖∑ j ∈ Finset.range m, (d (n + j) - d n)‖) atTop (𝓝 0) := by
      have h := (hs_zero m).norm
      rwa [norm_zero] at h
    have hlhs : Tendsto (fun n ↦ (m : ℝ) * ‖d n‖ - ‖∑ j ∈ Finset.range m, (d (n + j) - d n)‖)
        atTop (𝓝 ((m : ℝ) * L)) := by
      have h := (hL_tendsto.const_mul (m : ℝ)).sub hsum_norm
      rwa [sub_zero] at h
    exact le_of_tendsto hlhs (Eventually.of_forall hineq)
  -- Step 3: Compare against linear orbit growth from any y ∈ H to deduce L ≤ ‖y - T y‖.
  have hL_le_sub : ∀ y : H, L ≤ ‖y - T y‖ := by
    intro y
    have hbound : ∀ m : ℕ, 1 ≤ m → L ≤ 2 * ‖x 0 - y‖ / (m : ℝ) + ‖y - T y‖ := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h0m : ‖x 0 - x m‖ ≤ 2 * ‖x 0 - y‖ + (m : ℝ) * ‖y - T y‖ := by
        have htri : ‖x 0 - x m‖ ≤ ‖x 0 - y‖ + ‖x m - y‖ := by
          rw [show x 0 - x m = (x 0 - y) - (x m - y) by abel]
          exact norm_sub_le _ _
        have hgrow : ‖x m - y‖ ≤ ‖x 0 - y‖ + (m : ℝ) * ‖y - T y‖ :=
          norm_iterate_sub_le_linear hT x₀ y m
        linarith
      have hdiv := (le_div_iff₀' hm_pos).mpr ((hmL_le m).trans h0m)
      rwa [add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
    have hinv : Tendsto (fun m : ℕ ↦ 2 * ‖x 0 - y‖ / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrhs : Tendsto (fun m : ℕ ↦ 2 * ‖x 0 - y‖ / (m : ℝ) + ‖y - T y‖)
        atTop (𝓝 ‖y - T y‖) := by
      have h := hinv.add (tendsto_const_nhds (x := ‖y - T y‖))
      rwa [zero_add] at h
    exact ge_of_tendsto hrhs (eventually_atTop.mpr ⟨1, hbound⟩)
  -- Step 4: Extend L ≤ ‖·‖ to the closure to obtain L = ‖v‖, then squeeze ‖d n - v‖² → 0.
  have hL_le_v : L ≤ ‖v‖ :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hL_le_sub y)
      (isClosed_Ici.preimage continuous_norm) (minimalDisplacement_mem hT)
  have hsq_tendsto : Tendsto (fun n ↦ ‖d n - v‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ norm_sub_minimalDisplacement_sq_le hT (subset_closure ⟨x n, by simp [d, hx_succ n]⟩))
      ?_
    have hsq := (hL_tendsto.pow 2).sub (tendsto_const_nhds (x := ‖v‖ ^ 2))
    rwa [le_antisymm hL_le_v hv_le_L, sub_self] at hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_zero_of_sq hsq_tendsto)

/-- **Baillon–Bruck–Reich asymptotic displacement theorem**: for every firmly nonexpansive
operator $T : H \to H$ on a real Hilbert space and every initial point $x_0 \in H$, the
successive iterate differences $T^{k+1}(x_0) - T^k(x_0)$ converge in norm to
`-minimalDisplacement hT`. -/
theorem tendsto_iterate_succ_sub_neg_minimalDisplacement {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (x₀ : H) :
    Tendsto (fun k ↦ T^[k + 1] x₀ - T^[k] x₀) atTop (𝓝 (-minimalDisplacement hT)) :=
  (tendsto_iterate_sub_iterate_succ_minimalDisplacement hT x₀).neg.congr fun _ ↦ by abel

end BaillonBruckReich

/-! ### Fixed-Point Structure and Iterate Convergence in Proper Spaces -/

section FixedPointsClosed

variable {H : Type*} [NormedAddCommGroup H]

/-- The fixed-point set of a firmly nonexpansive operator on a normed additive commutative group
is closed. -/
theorem isClosed_fixedPoints_of_isFirmlyNonexpansive {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    IsClosed (Function.fixedPoints T) :=
  isClosed_eq (lipschitzWith_one_of_firmlyNonexpansive hT).continuous continuous_id

end FixedPointsClosed

section FixedPointsStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fixed-point set of a firmly nonexpansive operator on a real inner product space is
convex. -/
theorem convex_fixedPoints_of_isFirmlyNonexpansive {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  let z : H := a • x + b • y
  have hzx : ‖z - T z‖ ^ 2 ≤ ⟪z - T z, z - x⟫_ℝ := by
    have h := norm_sub_sq_le_inner_sub_of_firmlyNonexpansive hT z x
    rwa [hx.eq, sub_self, sub_zero] at h
  have hzy : ‖z - T z‖ ^ 2 ≤ ⟪z - T z, z - y⟫_ℝ := by
    have h := norm_sub_sq_le_inner_sub_of_firmlyNonexpansive hT z y
    rwa [hy.eq, sub_self, sub_zero] at h
  have hcomb : (a + b) * ‖z - T z‖ ^ 2 ≤ ⟪z - T z, a • (z - x) + b • (z - y)⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
  have hzero_vec : a • (z - x) + b • (z - y) = 0 := by
    calc a • (z - x) + b • (z - y)
        = (a + b) • z - (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  rw [hab, one_mul, hzero_vec, inner_zero_right] at hcomb
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (z - T z)]))).symm

/-- For a positively homogeneous firmly nonexpansive operator $T : H \to H$ on a real inner
product space, the fixed-point set $\mathrm{Fix}(T)$ forms a proper convex cone. -/
@[expose] def fixedPointsCone {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) : ProperCone ℝ H where
  carrier := Function.fixedPoints T
  zero_mem' := by change T 0 = 0; simpa using hhom 0 le_rfl 0
  smul_mem' c {x} hx := by
    change T ((c : ℝ) • x) = (c : ℝ) • x
    rw [hhom c c.val_nonneg x, hx.eq]
  add_mem' {x y} hx hy := by
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Function.fixedPoints T :=
      convex_fixedPoints_of_isFirmlyNonexpansive hT hx hy (by norm_num) (by norm_num) (by norm_num)
    change T (x + y) = x + y
    have heq : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [heq, hhom 2 zero_le_two, hmid.eq]
  isClosed' := isClosed_fixedPoints_of_isFirmlyNonexpansive hT

/-- Definitional carrier equality for `MonotoneOperator.fixedPointsCone`. -/
lemma fixedPointsCone_def {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) :
    (fixedPointsCone hT hhom : Set H) = Function.fixedPoints T :=
  rfl

/-- Membership in `fixedPointsCone hT hhom` coincides with being a fixed point of $T$. -/
@[simp, grind =]
lemma mem_fixedPointsCone_iff {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, T (c • x) = c • T x) {x : H} :
    x ∈ fixedPointsCone hT hhom ↔ x ∈ Function.fixedPoints T :=
  Iff.rfl

end FixedPointsStructure

section IterateConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- In a proper real Hilbert space (in particular, any finite-dimensional real inner product
space), the Picard iterates $T^k(x_0)$ of a firmly nonexpansive operator with a nonempty
fixed-point set converge in norm to a fixed point of $T$. -/
theorem exists_mem_fixedPoints_tendsto_iterate {T : H → H}
    (hT : ∀ x y : H, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : H) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) := by
  have hanti_pt : ∀ {z : H}, z ∈ Function.fixedPoints T →
      Antitone (fun k ↦ ‖T^[k] x₀ - z‖) := by
    intro z hz
    refine antitone_nat_of_succ_le fun k ↦ ?_
    calc ‖T^[k + 1] x₀ - z‖ = ‖T (T^[k] x₀) - T z‖ := by
          rw [Function.iterate_succ_apply', hz.eq]
      _ ≤ ‖T^[k] x₀ - z‖ := norm_sub_le_of_firmlyNonexpansive hT (T^[k] x₀) z
  obtain ⟨z, hz⟩ := hfix
  have hmem_ball : ∀ k : ℕ, T^[k] x₀ ∈ Metric.closedBall z ‖x₀ - z‖ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hanti_pt hz (Nat.zero_le k)
  obtain ⟨xStar, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall z ‖x₀ - z‖).tendsto_subseq hmem_ball
  have hdisp_zero : Tendsto (fun k ↦ T^[k + 1] x₀ - T^[k] x₀) atTop (𝓝 0) := by
    have h := tendsto_iterate_succ_sub_neg_minimalDisplacement hT x₀
    rwa [minimalDisplacement_eq_zero_of_fixedPoints_nonempty hT ⟨z, hz⟩, neg_zero] at h
  have hsub_zero : Tendsto (fun k ↦ T (T^[φ k] x₀) - T^[φ k] x₀) atTop (𝓝 0) :=
    (hdisp_zero.comp hφ_mono.tendsto_atTop).congr fun k ↦ by
      simp only [Function.comp_apply, Function.iterate_succ_apply']
  have hsub_lim : Tendsto (fun k ↦ T (T^[φ k] x₀) - T^[φ k] x₀) atTop (𝓝 (T xStar - xStar)) :=
    (((lipschitzWith_one_of_firmlyNonexpansive hT).continuous.tendsto xStar).comp
      hφ_tendsto).sub hφ_tendsto
  have hxStar_fix : xStar ∈ Function.fixedPoints T := by
    change T xStar = xStar
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hsub_zero)
  have hbdd : BddBelow (Set.range fun k ↦ ‖T^[k] x₀ - xStar‖) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have hnorm_lim := tendsto_atTop_ciInf (hanti_pt hxStar_fix) hbdd
  have hinf_zero : (⨅ k, ‖T^[k] x₀ - xStar‖) = 0 :=
    tendsto_nhds_unique (hnorm_lim.comp hφ_mono.tendsto_atTop)
      (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tendsto)
  rw [hinf_zero] at hnorm_lim
  exact ⟨xStar, hxStar_fix, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim⟩

end IterateConvergence

/-! ### Cone-Projection Difference Convergence Lemma -/

section ConeProjectionDifference

private lemma tendsto_inv_nat_smul_of_tendsto_sub {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {x : ℕ → H} {d : H}
    (hx : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • x k) atTop (𝓝 d) := by
  let a : ℕ → H := fun j ↦ (x (j + 1) - x j) - d
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using hx.sub (tendsto_const_nhds (x := d))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Split the Cesàro error sum at N where ‖a j‖ < ε / 2 for all j ≥ N.
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by linarith)
  let M : ℝ := ‖x 0‖ + ‖∑ j ∈ Finset.range N, a j‖
  refine ⟨max (max N 1) (Nat.floor (2 * M / ε) + 1), fun k hk ↦ ?_⟩
  have hkN : N ≤ k := (le_max_left N 1).trans ((le_max_left _ _).trans hk)
  have hk1 : 1 ≤ k := (le_max_right N 1).trans ((le_max_left _ _).trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have htele : x k - (k : ℝ) • d =
      (x 0 + ∑ j ∈ Finset.range N, a j) + ∑ j ∈ Finset.Ico N k, a j := by
    have hsum : ∑ j ∈ Finset.range k, a j = (x k - x 0) - (k : ℝ) • d := by
      have hsplit : ∑ j ∈ Finset.range k, a j =
          (∑ j ∈ Finset.range k, (x (j + 1) - x j)) - ∑ _j ∈ Finset.range k, d :=
        Finset.sum_sub_distrib _ _
      rw [hsplit, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ k d]
    rw [add_assoc, Finset.sum_range_add_sum_Ico a hkN, hsum]
    abel
  -- Step 2: Bound the tail average by ε / 2 and the fixed head average by < ε / 2.
  have htail : ‖∑ j ∈ Finset.Ico N k, a j‖ ≤ ((k - N : ℕ) : ℝ) * (ε / 2) := by
    calc ‖∑ j ∈ Finset.Ico N k, a j‖
        ≤ ∑ j ∈ Finset.Ico N k, ‖a j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico N k, (ε / 2) := Finset.sum_le_sum fun j hj ↦
          (by simpa [dist_eq_norm] using hN j (Finset.mem_Ico.mp hj).1 : ‖a j‖ < ε / 2).le
      _ = ((k - N : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htail_div : (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.Ico N k, a j‖ ≤ ε / 2 := by
    have hkn : ((k - N : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k N)
    calc (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.Ico N k, a j‖
        ≤ (k : ℝ)⁻¹ * (((k - N : ℕ) : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hk_pos.le)
      _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) * (ε / 2)) := by gcongr
      _ = ε / 2 := by field_simp [hk_pos.ne']
  have hhead : (k : ℝ)⁻¹ * M < ε / 2 := by
    have hk_gt : 2 * M / ε < (k : ℝ) :=
      (by push_cast; exact Nat.lt_floor_add_one _ :
        2 * M / ε < ((Nat.floor (2 * M / ε) + 1 : ℕ) : ℝ)).trans_le
        (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
    rw [inv_mul_lt_iff₀ hk_pos]
    linarith [(div_lt_iff₀ hε).mp hk_gt]
  -- Step 3: Combine head and tail estimates by the triangle inequality.
  rw [dist_eq_norm, show (k : ℝ)⁻¹ • x k - d =
      (k : ℝ)⁻¹ • (x 0 + ∑ j ∈ Finset.range N, a j) + (k : ℝ)⁻¹ • ∑ j ∈ Finset.Ico N k, a j by
    rw [← smul_add, ← htele, smul_sub, inv_smul_smul₀ hk_pos.ne']]
  calc ‖(k : ℝ)⁻¹ • (x 0 + ∑ j ∈ Finset.range N, a j) +
          (k : ℝ)⁻¹ • ∑ j ∈ Finset.Ico N k, a j‖
      ≤ ‖(k : ℝ)⁻¹ • (x 0 + ∑ j ∈ Finset.range N, a j)‖ +
          ‖(k : ℝ)⁻¹ • ∑ j ∈ Finset.Ico N k, a j‖ := norm_add_le _ _
    _ = (k : ℝ)⁻¹ * ‖x 0 + ∑ j ∈ Finset.range N, a j‖ +
          (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.Ico N k, a j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    _ ≤ (k : ℝ)⁻¹ * M + (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.Ico N k, a j‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead htail_div
    _ = ε := add_halves ε

/-- **Cone-projection difference convergence**: if $K$ is a proper convex cone in a real Hilbert
space and a sequence $(x_k)$ has convergent increments $x_{k+1} - x_k \to d$, then the increments
of its metric projections $\Pi_K(x_{k+1}) - \Pi_K(x_k)$ converge to $\Pi_K(d)$. -/
theorem tendsto_proj_sub_of_tendsto_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : ProperCone ℝ H) {x : ℕ → H} {d : H}
    (hx : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 d)) :
    Tendsto (fun k ↦ K.proj (x (k + 1)) - K.proj (x k)) atTop (𝓝 (K.proj d)) := by
  -- Step 1: Cesàro averages y k = k⁻¹ • x k converge to d, so K.proj (y (k + 1)) → K.proj d.
  let y : ℕ → H := fun k ↦ (k : ℝ)⁻¹ • x k
  have hy : Tendsto y atTop (𝓝 d) := tendsto_inv_nat_smul_of_tendsto_sub hx
  have hproj_succ : Tendsto (fun k ↦ K.proj (y (k + 1))) atTop (𝓝 (K.proj d)) :=
    (K.continuous_proj.tendsto d).comp (hy.comp (tendsto_add_atTop_nat 1))
  -- Step 2: Show k • (y (k + 1) - y k) → 0, and transfer via 1-Lipschitzness of K.proj.
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine (by simpa using tendsto_const_nhds.sub hinv :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1)).congr fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk1]; ring
  have hdiff_y : Tendsto (fun k : ℕ ↦ (k : ℝ) • (y (k + 1) - y k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) • ((x (k + 1) - x k) - y k))
        atTop (𝓝 0) := by simpa using hratio.smul (hx.sub hy)
    refine h0.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [y, smul_sub, smul_smul]
    have hc1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (k : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
    have hc2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) + (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ =
        (k : ℝ) * (k : ℝ)⁻¹ := by push_cast; field_simp [hk_ne, hk1_ne]
    calc ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) • x (k + 1) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) • x k -
            ((k : ℝ) / ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹) • x k
        = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) • x (k + 1) -
            ((k : ℝ) / ((k + 1 : ℕ) : ℝ) + (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹) • x k := by
            rw [add_smul]; abel
      _ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) • x (k + 1) - ((k : ℝ) * (k : ℝ)⁻¹) • x k := by
            rw [hc2, hc1]
  have hdiff_proj :
      Tendsto (fun k : ℕ ↦ (k : ℝ) • (K.proj (y (k + 1)) - K.proj (y k))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hdiff_y.norm)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    have hlip : ‖K.proj (y (k + 1)) - K.proj (y k)‖ ≤ ‖y (k + 1) - y k‖ := by
      simpa [dist_eq_norm] using K.lipschitzWith_one_proj.dist_le_mul (y (k + 1)) (y k)
    exact mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg k)
  -- Step 3: Rewrite K.proj (x (k + 1)) - K.proj (x k) by positive homogeneity of K.proj.
  refine (by simpa using hproj_succ.add hdiff_proj :
      Tendsto (fun k ↦ K.proj (y (k + 1)) + (k : ℝ) • (K.proj (y (k + 1)) - K.proj (y k)))
        atTop (𝓝 (K.proj d))).congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hxk : x k = (k : ℝ) • y k := by simp only [y, smul_inv_smul₀ hk_ne]
  have hxk1 : x (k + 1) = ((k + 1 : ℕ) : ℝ) • y (k + 1) := by simp only [y, smul_inv_smul₀ hk1_ne]
  rw [hxk1, hxk, K.proj_smul_of_nonneg (Nat.cast_nonneg (k + 1)),
    K.proj_smul_of_nonneg (Nat.cast_nonneg k), Nat.cast_add, Nat.cast_one, add_smul, one_smul,
    smul_sub]
  abel

end ConeProjectionDifference

/-! ### Real-Line Examples and Sharpness -/

section SharpnessWitnesses

private lemma isFirmlyNonexpansive_half_smul_real :
    ∀ x y : ℝ,
      ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ ^ 2 +
        ‖(x - (1 / 2 : ℝ) • x) - (y - (1 / 2 : ℝ) • y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  intro x y
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  linarith [sq_nonneg (x - y)]

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_add_one_real :
    ∀ x y : ℝ,
      ‖(x + 1) - (y + 1)‖ ^ 2 + ‖(x - (x + 1)) - (y - (y + 1))‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  isFirmlyNonexpansive_add_const (fun _ _ ↦ by simp) 1

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ has empty fixed-point set. -/
theorem fixedPoints_add_one_real_eq_empty :
    Function.fixedPoints (fun x : ℝ ↦ x + 1) = ∅ := by
  ext x
  simp only [Function.mem_fixedPoints_iff, Set.mem_empty_iff_false, iff_false]
  linarith

/-- The minimal displacement vector of the unit translation $x \mapsto x + 1$ on $\mathbb{R}$ is
$-1$. -/
theorem minimalDisplacement_add_one_real :
    minimalDisplacement isFirmlyNonexpansive_add_one_real = (-1 : ℝ) := by
  symm
  rw [eq_minimalDisplacement_iff]
  have hrange : (Set.range fun x : ℝ ↦ x - (x + 1)) = {(-1 : ℝ)} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by linarith, fun hz ↦ ⟨0, by linarith⟩⟩
  rw [hrange, closure_singleton]
  exact ⟨rfl, fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]⟩

/-- The successive iterate differences of $x \mapsto x + 1$ on $\mathbb{R}$ converge to $1$. -/
theorem tendsto_iterate_succ_sub_add_one_real (x₀ : ℝ) :
    Tendsto (fun k ↦ (fun x : ℝ ↦ x + 1)^[k + 1] x₀ - (fun x : ℝ ↦ x + 1)^[k] x₀)
      atTop (𝓝 (1 : ℝ)) := by
  have h := tendsto_iterate_succ_sub_neg_minimalDisplacement isFirmlyNonexpansive_add_one_real x₀
  rwa [minimalDisplacement_add_one_real, neg_neg] at h

/-- The displacement cone of the positively homogeneous firmly nonexpansive half-scaling operator
$x \mapsto \frac{1}{2} x$ on $\mathbb{R}$ is the total cone `⊤`. -/
theorem closureRangeSubCone_half_smul_real :
    closureRangeSubCone (T := fun x : ℝ ↦ (1 / 2 : ℝ) • x)
      (fun x y ↦ by
        simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
        linarith [sq_nonneg (x - y)])
      (fun c _ x ↦ by simp [smul_eq_mul]; ring) = ⊤ := by
  ext y
  simp only [mem_closureRangeSubCone_iff, ClosedSubmodule.mem_top, iff_true]
  exact subset_closure ⟨2 * y, by simp [smul_eq_mul]; ring⟩

/-- The fixed-point cone of the positively homogeneous firmly nonexpansive half-scaling operator
$x \mapsto \frac{1}{2} x$ on $\mathbb{R}$ is the zero cone `⊥`. -/
theorem fixedPointsCone_half_smul_real :
    fixedPointsCone (T := fun x : ℝ ↦ (1 / 2 : ℝ) • x)
      (fun x y ↦ by
        simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
        linarith [sq_nonneg (x - y)])
      (fun c _ x ↦ by simp [smul_eq_mul]; ring) = ⊥ := by
  ext x
  simp only [mem_fixedPointsCone_iff, Function.mem_fixedPoints_iff, ClosedSubmodule.mem_bot,
    smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- The half-scaling operator $x \mapsto \frac{1}{2} x$ on $\mathbb{R}$ has minimal displacement
vector $0$. -/
theorem minimalDisplacement_half_smul_real :
    minimalDisplacement (T := fun x : ℝ ↦ (1 / 2 : ℝ) • x)
      (fun x y ↦ by
        simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
        linarith [sq_nonneg (x - y)]) = (0 : ℝ) :=
  minimalDisplacement_eq_zero_of_fixedPoints_nonempty _ ⟨0, by simp [Function.IsFixedPt]⟩

/-- The iterates of the positively homogeneous firmly nonexpansive operator
$x \mapsto \frac{1}{2} x$ on $\mathbb{R}$ converge to $0$ from every initial point $x_0$. -/
theorem tendsto_iterate_half_smul_real (x₀ : ℝ) :
    Tendsto (fun k ↦ (fun x : ℝ ↦ (1 / 2 : ℝ) • x)^[k] x₀) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨xStar, hxStar, hlim⟩ :=
    exists_mem_fixedPoints_tendsto_iterate isFirmlyNonexpansive_half_smul_real
      ⟨0, by simp [Function.IsFixedPt]⟩ x₀
  have hx0 : xStar = 0 := by
    change (1 / 2 : ℝ) • xStar = xStar at hxStar
    rw [smul_eq_mul] at hxStar
    linarith
  rwa [hx0] at hlim

/-- Sharpness of firm nonexpansiveness in the Baillon–Bruck–Reich theorem: for the $1$-Lipschitz
reflection $x \mapsto -x$ on $\mathbb{R}$ (which fails to be firmly nonexpansive), the successive
iterate differences oscillate between $-2 x_0$ and $2 x_0$ and fail to converge for every
$x_0 \ne 0$. -/
theorem not_tendsto_iterate_succ_sub_neg_real {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun k ↦ (fun x : ℝ ↦ -x)^[k + 1] x₀ - (fun x : ℝ ↦ -x)^[k] x₀)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hiter : ∀ k : ℕ, (fun x : ℝ ↦ -x)^[k] x₀ = (-1 : ℝ) ^ k * x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  have heven : Tendsto (fun k : ℕ ↦
      (fun x : ℝ ↦ -x)^[2 * k + 1] x₀ - (fun x : ℝ ↦ -x)^[2 * k] x₀) atTop (𝓝 (-2 * x₀)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hiter (2 * k + 1), hiter (2 * k), pow_succ, pow_mul]; norm_num; ring
  have hodd : Tendsto (fun k : ℕ ↦
      (fun x : ℝ ↦ -x)^[(2 * k + 1) + 1] x₀ - (fun x : ℝ ↦ -x)^[2 * k + 1] x₀)
      atTop (𝓝 (2 * x₀)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hiter ((2 * k + 1) + 1), hiter (2 * k + 1), pow_succ, pow_succ, pow_mul]; norm_num; ring
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k zero_lt_two) tendsto_id
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id
  have hL_even : L = -2 * x₀ := tendsto_nhds_unique (hL.comp h2k) heven
  have hL_odd : L = 2 * x₀ := tendsto_nhds_unique (hL.comp h2k1) hodd
  exact hx₀ (by linarith)

end SharpnessWitnesses

end MonotoneOperator
