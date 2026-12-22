/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Fixed-Point Proximity Algorithm (FPPA) for Linearly Composed Upper-Orthant Indicators

This module develops averaged-operator composition, upper-orthant proximal calculus on finite
Euclidean spaces, linearly composed upper-orthant projections, and the Fixed-Point Proximity
Algorithm (FPPA) of Micchelli, Shen, and Xu for solving
$\min_{u \in E} \bigl\{\frac{1}{2} \|u - p\|_2^2 + \delta_{\{y \ge q\}}(Q u)\bigr\}$:

1. **Averaged-operator calculus**:
   - `PaperLib.Optimization.isAveraged_comp`: Combettes–Yamada composition of $\alpha_1$- and
     $\alpha_2$-averaged operators on a real inner product space, yielding averagedness with
     parameter $(\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2) / (1 - \alpha_1\alpha_2)$.
   - `PaperLib.Optimization.isAveraged_affine_sub_comp_adjoint`: averagedness of the affine
     gradient step $z \mapsto c + z - \theta Q Q^* z$ on a real Hilbert space for $0 < \theta$ with
     $\theta \|Q\|^2 < 2$.
2. **Upper-orthant sets and coordinatewise max proximity**:
   - `PaperLib.Optimization.upperOrthant`, `PaperLib.Optimization.upperOrthantIndicator`,
     `PaperLib.Optimization.coordMax`,
     `PaperLib.Optimization.moreauYosidaResolvent_upperOrthantIndicator`,
     `PaperLib.Optimization.proximalOp_upperOrthantIndicator`, and
     `PaperLib.Optimization.isFirmlyNonexpansive_sub_coordMax`.
3. **Linearly composed upper-orthant feasibility and projection**:
   - `PaperLib.Optimization.linearUpperOrthant`, convexity, closedness, polyhedrality
     (`PaperLib.Optimization.isConvexPolyhedron_linearUpperOrthant`), potential regularity of
     $u \mapsto \delta_{\{y \ge q\}}(Q u)$, and identification of its unit-step proximal operator
     with `GameTheory.hilbertProjection`
     (`PaperLib.Optimization.proximalOp_upperOrthantIndicator_comp_eq_hilbertProjection`,
     `PaperLib.Optimization.eq_proximalOp_upperOrthantIndicator_comp_iff`).
4. **FPPA dual operator, fixed-point KKT characterization, and strong convergence**:
   - `PaperLib.Optimization.fppaStep`, `PaperLib.Optimization.fppaDualSeq`,
     `PaperLib.Optimization.fppaPrimalSeq`, the KKT fixed-point characterization
     (`PaperLib.Optimization.mem_fixedPoints_fppaStep_iff`), primal recovery
     (`PaperLib.Optimization.primal_eq_proximalOp_of_mem_fixedPoints_fppaStep`), fixed-point
     existence via polyhedral KKT duality (`PaperLib.Optimization.nonempty_fixedPoints_fppaStep`),
     averagedness (`PaperLib.Optimization.isAveraged_fppaStep`), and strong dual and primal
     convergence (`PaperLib.Optimization.tendsto_fppaDualSeq_and_fppaPrimalSeq`).

## Main definitions

- `PaperLib.Optimization.upperOrthant`, `PaperLib.Optimization.upperOrthantIndicator`,
  `PaperLib.Optimization.coordMax`, `PaperLib.Optimization.linearUpperOrthant`.
- `PaperLib.Optimization.fppaStep`, `PaperLib.Optimization.fppaDualSeq`,
  `PaperLib.Optimization.fppaPrimalSeq`.

## Main results

- `PaperLib.Optimization.isAveraged_comp`,
  `PaperLib.Optimization.isAveraged_affine_sub_comp_adjoint`.
- `PaperLib.Optimization.upperOrthant_nonempty`, `PaperLib.Optimization.convex_upperOrthant`,
  `PaperLib.Optimization.isClosed_upperOrthant`,
  `PaperLib.Optimization.isProperPotential_upperOrthantIndicator`,
  `PaperLib.Optimization.convex_epigraph_upperOrthantIndicator`,
  `PaperLib.Optimization.lowerSemicontinuous_upperOrthantIndicator`,
  `PaperLib.Optimization.moreauYosidaResolvent_upperOrthantIndicator`,
  `PaperLib.Optimization.proximalOp_upperOrthantIndicator`,
  `PaperLib.Optimization.isFirmlyNonexpansive_sub_coordMax`.
- `PaperLib.Optimization.convex_linearUpperOrthant`,
  `PaperLib.Optimization.isClosed_linearUpperOrthant`,
  `PaperLib.Optimization.isConvexPolyhedron_linearUpperOrthant`,
  `PaperLib.Optimization.isProperPotential_upperOrthantIndicator_comp`,
  `PaperLib.Optimization.convex_epigraph_upperOrthantIndicator_comp`,
  `PaperLib.Optimization.lowerSemicontinuous_upperOrthantIndicator_comp`,
  `PaperLib.Optimization.proximalOp_upperOrthantIndicator_comp_eq_hilbertProjection`,
  `PaperLib.Optimization.eq_proximalOp_upperOrthantIndicator_comp_iff`.
- `PaperLib.Optimization.mem_fixedPoints_fppaStep_iff`,
  `PaperLib.Optimization.primal_eq_proximalOp_of_mem_fixedPoints_fppaStep`,
  `PaperLib.Optimization.nonempty_fixedPoints_fppaStep`,
  `PaperLib.Optimization.isAveraged_fppaStep`,
  `PaperLib.Optimization.tendsto_fppaDualSeq_and_fppaPrimalSeq`.

## References

- C. A. Micchelli, L. Shen, and Y. Xu, *Proximity algorithms for image models: denoising*,
  Inverse Problems 27 (2011), 045009, `doi:10.1088/0266-5611/27/4/045009`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer (2017), `doi:10.1007/978-3-319-48311-5`.
- A. Beck, *First-Order Methods in Optimization*, SIAM (2017),
  `doi:10.1137/1.9781611974997`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  `doi:10.1007/978-3-642-02431-3`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
* Yizun Lin, Yangyu Zhang, Zhao-Rong Lai, Cheng Li, *Autonomous Sparse Mean-CVaR Portfolio
  Optimization*, arXiv:2405.08047 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

namespace PaperLib.Optimization

/-! ### Averaged-Operator Composition and Affine Adjoint Steps -/

section AveragedOperators

private lemma isAveraged_of_norm_sub_sq_add_div_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℝ} {T : H → H} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ x y : H, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    IsAveraged α T := by
  have hα0 : 0 < α := hα.1
  have hα_ne : α ≠ 0 := hα0.ne'
  refine ⟨hα, fun x ↦ α⁻¹ • (T x - (1 - α) • x), ?_, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    set N : H → H := fun u ↦ α⁻¹ • (T u - (1 - α) • u)
    have hTN : ∀ u : H, T u = (1 - α) • u + α • N u := fun u ↦ by
      dsimp only [N]
      rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
      abel
    have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
      rw [hTN x, hTN y, smul_sub, smul_sub]
      abel
    have hsubI : (x - T x) - (y - T y) = α • ((x - N x) - (y - N y)) := by
      rw [hTN x, hTN y, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hdiff : (x - y) - (N x - N y) = (x - N x) - (y - N y) := by abel
    have hIsq : (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 =
        α * (1 - α) * ‖(x - N x) - (y - N y)‖ ^ 2 := by
      rw [hsubI, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hα_ne]
    have hbound := hle x y
    rw [hsubT, norm_one_sub_smul_add_smul_sq, hdiff, hIsq] at hbound
    have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    abel

/-- **Combettes–Yamada composition theorem for averaged operators**: on any real inner product
space, the composition `T₁ ∘ T₂` of an `α₁`-averaged operator `T₁` and an `α₂`-averaged operator
`T₂` is `α`-averaged with `α = (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)`. -/
theorem isAveraged_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α₁ α₂ : ℝ} {T₁ T₂ : H → H} (h₁ : IsAveraged α₁ T₁) (h₂ : IsAveraged α₂ T₂) :
    IsAveraged ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) (T₁ ∘ T₂) := by
  have h10 : 0 < α₁ := h₁.1.1
  have h11 : α₁ < 1 := h₁.1.2
  have h20 : 0 < α₂ := h₂.1.1
  have h21 : α₂ < 1 := h₂.1.2
  set w₁ : ℝ := α₁ / (1 - α₁)
  set w₂ : ℝ := α₂ / (1 - α₂)
  have hw₁ : 0 < w₁ := div_pos h10 (sub_pos.2 h11)
  have hw₂ : 0 < w₂ := div_pos h20 (sub_pos.2 h21)
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith
  set α : ℝ := (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hnum hden, (div_lt_one hden).2 ?_⟩
    nlinarith
  have hratio : (1 - α) / α = 1 / (w₁ + w₂) := by
    have h1_sub : 1 - α₁ ≠ 0 := (sub_pos.2 h11).ne'
    have h2_sub : 1 - α₂ ≠ 0 := (sub_pos.2 h21).ne'
    have h1_α : 1 - α = (1 - α₁) * (1 - α₂) / (1 - α₁ * α₂) := by
      dsimp only [α]; field_simp [hden.ne']; ring
    have hw_sum : w₁ + w₂ = (α₁ + α₂ - 2 * α₁ * α₂) / ((1 - α₁) * (1 - α₂)) := by
      dsimp only [w₁, w₂]; field_simp [h1_sub, h2_sub]; ring
    rw [h1_α, hw_sum]; dsimp only [α]; field_simp [hden.ne', hnum.ne', h1_sub, h2_sub]
  have h1_inv : (1 - α₁) / α₁ = 1 / w₁ := by
    dsimp only [w₁]; have h1_sub : 1 - α₁ ≠ 0 := (sub_pos.2 h11).ne'
    field_simp [h10.ne', h1_sub]
  have h2_inv : (1 - α₂) / α₂ = 1 / w₂ := by
    dsimp only [w₂]; have h2_sub : 1 - α₂ ≠ 0 := (sub_pos.2 h21).ne'
    field_simp [h20.ne', h2_sub]
  refine isAveraged_of_norm_sub_sq_add_div_le hα_mem fun x y ↦ ?_
  set a : H := (x - T₂ x) - (y - T₂ y)
  set b : H := (T₂ x - T₁ (T₂ x)) - (T₂ y - T₁ (T₂ y))
  have hab : (x - (T₁ ∘ T₂) x) - (y - (T₁ ∘ T₂) y) = a + b := by
    simp only [Function.comp_apply, a, b]; abel
  have hbound₁ : ‖T₁ (T₂ x) - T₁ (T₂ y)‖ ^ 2 + (1 / w₁) * ‖b‖ ^ 2 ≤ ‖T₂ x - T₂ y‖ ^ 2 := by
    simpa only [h1_inv, b] using h₁.norm_sub_sq_add_div_le (T₂ x) (T₂ y)
  have hbound₂ : ‖T₂ x - T₂ y‖ ^ 2 + (1 / w₂) * ‖a‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    simpa only [h2_inv, a] using h₂.norm_sub_sq_add_div_le x y
  have hquad : 1 / (w₁ + w₂) * ‖a + b‖ ^ 2 ≤ 1 / w₁ * ‖b‖ ^ 2 + 1 / w₂ * ‖a‖ ^ 2 := by
    have hident :
        (w₁ + w₂) * (w₂ * ‖b‖ ^ 2 + w₁ * ‖a‖ ^ 2) - w₁ * w₂ * ‖a + b‖ ^ 2 =
          ‖w₂ • b - w₁ • a‖ ^ 2 := by
      rw [norm_sub_sq_real (w₂ • b) (w₁ • a), norm_add_sq_real a b, norm_smul, norm_smul,
        Real.norm_of_nonneg hw₂.le, Real.norm_of_nonneg hw₁.le, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm b a]
      ring
    have hnonneg : 0 ≤ (w₁ + w₂) * (w₂ * ‖b‖ ^ 2 + w₁ * ‖a‖ ^ 2) - w₁ * w₂ * ‖a + b‖ ^ 2 := by
      rw [hident]; exact sq_nonneg _
    have hdiv_nonneg :
        0 ≤ ((w₁ + w₂) * (w₂ * ‖b‖ ^ 2 + w₁ * ‖a‖ ^ 2) - w₁ * w₂ * ‖a + b‖ ^ 2) /
          (w₁ * w₂ * (w₁ + w₂)) :=
      div_nonneg hnonneg (by positivity)
    have hrewrite :
        ((w₁ + w₂) * (w₂ * ‖b‖ ^ 2 + w₁ * ‖a‖ ^ 2) - w₁ * w₂ * ‖a + b‖ ^ 2) /
          (w₁ * w₂ * (w₁ + w₂)) =
          1 / w₁ * ‖b‖ ^ 2 + 1 / w₂ * ‖a‖ ^ 2 - 1 / (w₁ + w₂) * ‖a + b‖ ^ 2 := by
      field_simp [hw₁.ne', hw₂.ne', (add_pos hw₁ hw₂).ne']
    linarith
  rw [hab, hratio]; simp only [Function.comp_apply]; linarith

/-- For a continuous linear operator `Q : E →L[ℝ] F` between real Hilbert spaces, any shift
`c : F`, and step size `0 < θ` satisfying `θ * ‖Q‖ ^ 2 < 2`, the affine map
`z ↦ c + z - θ • Q (Q.adjoint z)` is `max (1 / 2) (θ * ‖Q‖ ^ 2 / 2)`-averaged. -/
theorem isAveraged_affine_sub_comp_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Q : E →L[ℝ] F) (c : F) {θ : ℝ} (hθ : 0 < θ) (hstep : θ * ‖Q‖ ^ 2 < 2) :
    IsAveraged (max (1 / 2 : ℝ) (θ * ‖Q‖ ^ 2 / 2)) (fun z ↦ c + z - θ • Q (Q.adjoint z)) := by
  set α : ℝ := max (1 / 2 : ℝ) (θ * ‖Q‖ ^ 2 / 2)
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα_lt_one : α < 1 := max_lt (by norm_num) (by linarith)
  have hα_ge : θ * ‖Q‖ ^ 2 / 2 ≤ α := le_max_right _ _
  refine ⟨⟨hα_pos, hα_lt_one⟩, fun z ↦ α⁻¹ • c + z - (θ / α) • Q (Q.adjoint z), ?_, fun z ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    set t : ℝ := θ / α
    set v : F := z₁ - z₂
    have ht_pos : 0 < t := div_pos hθ hα_pos
    have htQ : t * ‖Q‖ ^ 2 ≤ 2 := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hα_pos]
      linarith
    have hdiff :
        (α⁻¹ • c + z₁ - t • Q (Q.adjoint z₁)) - (α⁻¹ • c + z₂ - t • Q (Q.adjoint z₂)) =
          v - t • Q (Q.adjoint v) := by
      have hlin : Q (Q.adjoint v) = Q (Q.adjoint z₁) - Q (Q.adjoint z₂) := by
        simp only [v, map_sub]
      rw [hlin, smul_sub]
      dsimp only [v]
      abel
    have hinner : ⟪v, Q (Q.adjoint v)⟫_ℝ = ‖Q.adjoint v‖ ^ 2 := by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hnormQ : ‖Q (Q.adjoint v)‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖Q.adjoint v‖ ^ 2 := by
      have hle := Q.le_opNorm (Q.adjoint v)
      calc ‖Q (Q.adjoint v)‖ ^ 2 ≤ (‖Q‖ * ‖Q.adjoint v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖Q‖ ^ 2 * ‖Q.adjoint v‖ ^ 2 := mul_pow _ _ 2
    have hsq : ‖v - t • Q (Q.adjoint v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow]
      have hterm : t ^ 2 * ‖Q (Q.adjoint v)‖ ^ 2 ≤ t * (t * ‖Q‖ ^ 2) * ‖Q.adjoint v‖ ^ 2 := by
        calc t ^ 2 * ‖Q (Q.adjoint v)‖ ^ 2
            ≤ t ^ 2 * (‖Q‖ ^ 2 * ‖Q.adjoint v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnormQ (sq_nonneg t)
          _ = t * (t * ‖Q‖ ^ 2) * ‖Q.adjoint v‖ ^ 2 := by ring
      have hnonneg : 0 ≤ t * (2 - t * ‖Q‖ ^ 2) * ‖Q.adjoint v‖ ^ 2 :=
        mul_nonneg (mul_nonneg ht_pos.le (sub_nonneg.2 htQ)) (sq_nonneg _)
      linarith
    rw [hdiff]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  · rw [smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      mul_div_cancel₀ θ hα_pos.ne', sub_smul, one_smul]
    abel_nf

end AveragedOperators

/-! ### Upper Orthant, Characteristic Indicator, and Coordinatewise Max Proximity -/

section UpperOrthantDefs

variable {κ : Type*}

/-- The upper orthant `{u : EuclideanSpace ℝ κ | ∀ i, q i ≤ u i}` rooted at `q`. -/
def upperOrthant (q : EuclideanSpace ℝ κ) : Set (EuclideanSpace ℝ κ) := {u | ∀ i, q i ≤ u i}

/-- Definitional unfolding of `PaperLib.Optimization.upperOrthant`. -/
theorem upperOrthant_def (q : EuclideanSpace ℝ κ) :
    upperOrthant q = {u | ∀ i, q i ≤ u i} := by rfl

/-- Coordinatewise membership characterization of `PaperLib.Optimization.upperOrthant`. -/
@[grind =]
theorem mem_upperOrthant_iff {q u : EuclideanSpace ℝ κ} : u ∈ upperOrthant q ↔ ∀ i, q i ≤ u i :=
  Iff.rfl

/-- Every upper orthant `upperOrthant q` is nonempty (it contains `q`). -/
theorem upperOrthant_nonempty (q : EuclideanSpace ℝ κ) : (upperOrthant q).Nonempty :=
  ⟨q, fun _ ↦ le_rfl⟩

/-- Every upper orthant `upperOrthant q` is convex. -/
theorem convex_upperOrthant (q : EuclideanSpace ℝ κ) : Convex ℝ (upperOrthant q) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * q i ≤ a * x i := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 : b * q i ≤ b * y i := mul_le_mul_of_nonneg_left (hy i) hb
  have hq : q i = a * q i + b * q i := by linear_combination -(q i) * hab
  linarith

/-- Every upper orthant `upperOrthant q` is closed. -/
theorem isClosed_upperOrthant (q : EuclideanSpace ℝ κ) : IsClosed (upperOrthant q) := by
  have heq : upperOrthant q = ⋂ i : κ, {u : EuclideanSpace ℝ κ | q i ≤ u i} := by
    ext u; simp [mem_upperOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((EuclideanSpace.proj i).continuous)

/-- The extended-real characteristic indicator `δ_{upperOrthant q}` of the upper orthant. -/
noncomputable def upperOrthantIndicator (q : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ → EReal :=
  VariationalAnalysis.charIndicator (upperOrthant q)

/-- Definitional unfolding of `PaperLib.Optimization.upperOrthantIndicator`. -/
theorem upperOrthantIndicator_def (q : EuclideanSpace ℝ κ) :
    upperOrthantIndicator q = VariationalAnalysis.charIndicator (upperOrthant q) := by rfl

/-- On any vector `u ∈ upperOrthant q`, `upperOrthantIndicator q u = 0`. -/
@[simp, grind =]
theorem upperOrthantIndicator_of_mem {q u : EuclideanSpace ℝ κ} (hu : u ∈ upperOrthant q) :
    upperOrthantIndicator q u = 0 := VariationalAnalysis.charIndicator_of_mem hu

/-- Outside `upperOrthant q`, `upperOrthantIndicator q u = ⊤`. -/
@[simp, grind =]
theorem upperOrthantIndicator_of_notMem {q u : EuclideanSpace ℝ κ} (hu : u ∉ upperOrthant q) :
    upperOrthantIndicator q u = ⊤ := VariationalAnalysis.charIndicator_of_notMem hu

/-- `upperOrthantIndicator q` is a proper potential on `EuclideanSpace ℝ κ`. -/
theorem isProperPotential_upperOrthantIndicator (q : EuclideanSpace ℝ κ) :
    VariationalAnalysis.IsProperPotential (upperOrthantIndicator q) :=
  ⟨VariationalAnalysis.charIndicator_ne_bot (upperOrthant q), q, by simp [mem_upperOrthant_iff]⟩

/-- The real epigraph of `upperOrthantIndicator q` is convex. -/
theorem convex_epigraph_upperOrthantIndicator (q : EuclideanSpace ℝ κ) :
    Convex ℝ {p : EuclideanSpace ℝ κ × ℝ | upperOrthantIndicator q p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_upperOrthant q)

/-- `upperOrthantIndicator q` is lower semicontinuous. -/
theorem lowerSemicontinuous_upperOrthantIndicator (q : EuclideanSpace ℝ κ) :
    LowerSemicontinuous (upperOrthantIndicator q) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_upperOrthant q)

/-- Coordinatewise maximum `i ↦ max (x i) (q i)` in `EuclideanSpace ℝ κ`. -/
def coordMax (x q : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun i ↦ max (x i) (q i)

/-- Definitional unfolding of `PaperLib.Optimization.coordMax`. -/
theorem coordMax_def (x q : EuclideanSpace ℝ κ) :
    coordMax x q = WithLp.toLp 2 fun i ↦ max (x i) (q i) := by rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.coordMax`. -/
@[simp, grind =]
theorem coordMax_apply (x q : EuclideanSpace ℝ κ) (i : κ) :
    coordMax x q i = max (x i) (q i) := by rfl

end UpperOrthantDefs

section UpperOrthantProx

variable {κ : Type*} [Fintype κ]

/-- For every step size `τ > 0`, the Moreau–Yosida resolvent of `upperOrthantIndicator q` at `x`
is the singleton `{coordMax x q}`. -/
theorem moreauYosidaResolvent_upperOrthantIndicator (q : EuclideanSpace ℝ κ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ κ) :
    TauCeti.moreauYosidaResolvent (upperOrthantIndicator q) τ x = {coordMax x q} := by
  have hmem_m : coordMax x q ∈ upperOrthant q := fun i ↦ le_max_right (x i) (q i)
  have hsub : (τ : ℝ)⁻¹ • (x - coordMax x q) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (upperOrthantIndicator q) (coordMax x q) := by
    rw [upperOrthantIndicator_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨hmem_m, fun y hy ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (NNReal.coe_nonneg τ)) ?_
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [star_trivial, PiLp.sub_apply, coordMax_apply]
    rcases le_total (x i) (q i) with hxq | hqx
    · rw [max_eq_right hxq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxq) (sub_nonneg.2 (hy i))
    · rw [max_eq_left hqx, sub_self, zero_mul]
  have hres : coordMax x q ∈ TauCeti.moreauYosidaResolvent (upperOrthantIndicator q) τ x :=
    VariationalAnalysis.mem_moreauYosidaResolvent_of_mem_subdifferential hτ hsub
  have hsubsing := VariationalAnalysis.subsingleton_moreauYosidaResolvent hτ
    (isProperPotential_upperOrthantIndicator q).ne_bot
    (convex_epigraph_upperOrthantIndicator q)
    (isProperPotential_upperOrthantIndicator q).exists_ne_top x
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hres, fun hy ↦ hy ▸ hres⟩

/-- For every step size `τ > 0`, the proximal operator of `upperOrthantIndicator q` at `x` equals
`coordMax x q`. -/
theorem proximalOp_upperOrthantIndicator (q : EuclideanSpace ℝ κ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ κ) :
    VariationalAnalysis.proximalOp (upperOrthantIndicator q) τ x = coordMax x q :=
  VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    (moreauYosidaResolvent_upperOrthantIndicator q hτ x)

/-- The proximal complement `x ↦ x - coordMax x q` of the upper-orthant projection is firmly
nonexpansive on `EuclideanSpace ℝ κ`. -/
theorem isFirmlyNonexpansive_sub_coordMax (q : EuclideanSpace ℝ κ) :
    IsFirmlyNonexpansive (fun x : EuclideanSpace ℝ κ ↦ x - coordMax x q) := by
  have hfn := VariationalAnalysis.isFirmlyNonexpansive_id_sub_proximalOp
    (isProperPotential_upperOrthantIndicator q)
    (convex_epigraph_upperOrthantIndicator q)
    (lowerSemicontinuous_upperOrthantIndicator q)
    (zero_lt_one : (0 : ℝ≥0) < 1)
  have heq : (fun x : EuclideanSpace ℝ κ ↦ x -
      VariationalAnalysis.proximalOp (upperOrthantIndicator q) 1 x) =
      (fun x : EuclideanSpace ℝ κ ↦ x - coordMax x q) := by
    ext x i
    rw [proximalOp_upperOrthantIndicator q zero_lt_one x]
  rwa [heq] at hfn

end UpperOrthantProx

/-! ### Linearly Composed Upper-Orthant Feasible Sets and Projections -/

section LinearUpperOrthantBasic

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linearly constrained upper-orthant feasible set `{u : E | ∀ i, q i ≤ (Q u) i}` associated
with a continuous linear map `Q : E →L[ℝ] EuclideanSpace ℝ κ` and lower bound `q`. -/
def linearUpperOrthant (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ) : Set E :=
  {u | ∀ i, q i ≤ (Q u) i}

/-- Definitional unfolding of `PaperLib.Optimization.linearUpperOrthant`. -/
theorem linearUpperOrthant_def (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ) :
    linearUpperOrthant Q q = {u | ∀ i, q i ≤ (Q u) i} := by
  rfl

/-- Coordinatewise membership characterization of `PaperLib.Optimization.linearUpperOrthant`. -/
@[grind =]
theorem mem_linearUpperOrthant_iff {Q : E →L[ℝ] EuclideanSpace ℝ κ} {q : EuclideanSpace ℝ κ}
    {u : E} : u ∈ linearUpperOrthant Q q ↔ ∀ i, q i ≤ (Q u) i :=
  Iff.rfl

private lemma upperOrthantIndicator_comp_eq_charIndicator (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) :
    (fun u : E ↦ upperOrthantIndicator q (Q u)) =
      VariationalAnalysis.charIndicator (linearUpperOrthant Q q) := by
  ext u
  by_cases hu : u ∈ linearUpperOrthant Q q
  · have hQu : Q u ∈ upperOrthant q := hu
    rw [upperOrthantIndicator_of_mem hQu, VariationalAnalysis.charIndicator_of_mem hu]
  · have hQu : Q u ∉ upperOrthant q := hu
    rw [upperOrthantIndicator_of_notMem hQu, VariationalAnalysis.charIndicator_of_notMem hu]

/-- `linearUpperOrthant Q q` is convex. -/
theorem convex_linearUpperOrthant (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ) :
    Convex ℝ (linearUpperOrthant Q q) := by
  have heq : linearUpperOrthant Q q = Q ⁻¹' upperOrthant q := rfl
  rw [heq]
  exact (convex_upperOrthant q).linear_preimage Q.toLinearMap

/-- `linearUpperOrthant Q q` is closed. -/
theorem isClosed_linearUpperOrthant (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ) :
    IsClosed (linearUpperOrthant Q q) := by
  have heq : linearUpperOrthant Q q = Q ⁻¹' upperOrthant q := rfl
  rw [heq]
  exact (isClosed_upperOrthant q).preimage Q.continuous

/-- `linearUpperOrthant Q q` is a convex polyhedron in `E` whenever `κ` is finite. -/
theorem isConvexPolyhedron_linearUpperOrthant [Finite κ] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) :
    TauCeti.IsConvexPolyhedron (linearUpperOrthant Q q) := by
  let g : κ → (E →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousAffineMap.const ℝ E (q i) - ((EuclideanSpace.proj i).comp Q).toContinuousAffineMap
  have heq : linearUpperOrthant Q q = {u : E | ∀ i, g i u ≤ 0} := by
    ext u
    simp only [mem_linearUpperOrthant_iff, Set.mem_ofPred_eq, g, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.comp_apply,
      sub_nonpos]
    rfl
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- When `linearUpperOrthant Q q` is nonempty, the composed indicator
`u ↦ upperOrthantIndicator q (Q u)` is a proper potential on `E`. -/
theorem isProperPotential_upperOrthantIndicator_comp {Q : E →L[ℝ] EuclideanSpace ℝ κ}
    {q : EuclideanSpace ℝ κ} (hne : (linearUpperOrthant Q q).Nonempty) :
    VariationalAnalysis.IsProperPotential (fun u ↦ upperOrthantIndicator q (Q u)) := by
  rw [upperOrthantIndicator_comp_eq_charIndicator]
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨VariationalAnalysis.charIndicator_ne_bot _, u₀, by simp [hu₀]⟩

/-- The real epigraph of `u ↦ upperOrthantIndicator q (Q u)` is convex. -/
theorem convex_epigraph_upperOrthantIndicator_comp (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) :
    Convex ℝ {p : E × ℝ | upperOrthantIndicator q (Q p.1) ≤ (p.2 : EReal)} := by
  have heq :
      {p : E × ℝ | upperOrthantIndicator q (Q p.1) ≤ (p.2 : EReal)} =
        {p : E × ℝ | VariationalAnalysis.charIndicator (linearUpperOrthant Q q) p.1 ≤
          (p.2 : EReal)} := by
    ext ⟨u, r⟩
    change upperOrthantIndicator q (Q u) ≤ (r : EReal) ↔
      VariationalAnalysis.charIndicator (linearUpperOrthant Q q) u ≤ (r : EReal)
    rw [congrFun (upperOrthantIndicator_comp_eq_charIndicator Q q) u]
  rw [heq]
  exact VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_linearUpperOrthant Q q)

/-- The composed indicator `u ↦ upperOrthantIndicator q (Q u)` is lower semicontinuous. -/
theorem lowerSemicontinuous_upperOrthantIndicator_comp (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) :
    LowerSemicontinuous (fun u ↦ upperOrthantIndicator q (Q u)) := by
  rw [upperOrthantIndicator_comp_eq_charIndicator]
  exact VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
    (isClosed_linearUpperOrthant Q q)

/-- Unique variational characterization of the unit-step proximal operator of the composed
upper-orthant indicator: `u = proximalOp (fun v ↦ upperOrthantIndicator q (Q v)) 1 p` if and only
if `u ∈ linearUpperOrthant Q q` and `⟪p - u, y - u⟫_ℝ ≤ 0` for all `y ∈ linearUpperOrthant Q q`. -/
theorem eq_proximalOp_upperOrthantIndicator_comp_iff [CompleteSpace E]
    {Q : E →L[ℝ] EuclideanSpace ℝ κ} {q : EuclideanSpace ℝ κ}
    (hne : (linearUpperOrthant Q q).Nonempty) {p u : E} :
    u = VariationalAnalysis.proximalOp (fun v ↦ upperOrthantIndicator q (Q v)) 1 p ↔
      u ∈ linearUpperOrthant Q q ∧ ∀ y ∈ linearUpperOrthant Q q, ⟪p - u, y - u⟫_ℝ ≤ 0 := by
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_upperOrthantIndicator_comp hne)
    (convex_epigraph_upperOrthantIndicator_comp Q q)
    (lowerSemicontinuous_upperOrthantIndicator_comp Q q)
    (zero_lt_one : (0 : ℝ≥0) < 1)]
  rw [upperOrthantIndicator_comp_eq_charIndicator,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [NNReal.coe_one, inv_one, one_smul, innerₗ_apply_apply, real_inner_comm]

/-- On a real Hilbert space `E`, when `linearUpperOrthant Q q` is nonempty, the unit-step proximal
operator of `u ↦ upperOrthantIndicator q (Q u)` coincides with `GameTheory.hilbertProjection` onto
`linearUpperOrthant Q q`. -/
theorem proximalOp_upperOrthantIndicator_comp_eq_hilbertProjection [CompleteSpace E]
    {Q : E →L[ℝ] EuclideanSpace ℝ κ} {q : EuclideanSpace ℝ κ}
    (hne : (linearUpperOrthant Q q).Nonempty) (p : E) :
    VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p =
      GameTheory.hilbertProjection (linearUpperOrthant Q q) hne
        (isClosed_linearUpperOrthant Q q).isComplete (convex_linearUpperOrthant Q q) p := by
  symm
  rw [eq_proximalOp_upperOrthantIndicator_comp_iff hne]
  exact ⟨GameTheory.hilbertProjection_mem _ _ _ _ p,
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne
      (isClosed_linearUpperOrthant Q q).isComplete (convex_linearUpperOrthant Q q) p hy⟩

end LinearUpperOrthantBasic

/-! ### Fixed-Point Proximity Algorithm (FPPA): Operator, Characterization, and Convergence -/

section FPPA

variable {E κ : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One dual iteration of the Fixed-Point Proximity Algorithm (FPPA) for the linearly composed
upper-orthant indicator problem:
`x = Q p + z - θ • Q (Q.adjoint z)` followed by `x - coordMax x q`. -/
noncomputable def fppaStep [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  let x := Q p + z - θ • Q (Q.adjoint z)
  x - coordMax x q

/-- Definitional unfolding of `PaperLib.Optimization.fppaStep`. -/
theorem fppaStep_def [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z : EuclideanSpace ℝ κ) :
    fppaStep Q q θ p z =
      (let x := Q p + z - θ • Q (Q.adjoint z); x - coordMax x q) := by rfl

/-- The FPPA dual iterate sequence `z l = (fppaStep Q q θ p)^[l] z₀`. -/
noncomputable def fppaDualSeq [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) (l : ℕ) :
    EuclideanSpace ℝ κ := (fppaStep Q q θ p)^[l] z₀

/-- Definitional unfolding of `PaperLib.Optimization.fppaDualSeq`. -/
theorem fppaDualSeq_def [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) (l : ℕ) :
    fppaDualSeq Q q θ p z₀ l = (fppaStep Q q θ p)^[l] z₀ := by rfl

/-- Initial value of the FPPA dual sequence at index `0`. -/
@[simp, grind =]
theorem fppaDualSeq_zero [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) :
    fppaDualSeq Q q θ p z₀ 0 = z₀ := by rfl

/-- Recursive step of the FPPA dual sequence at index `l + 1`. -/
@[simp, grind =]
theorem fppaDualSeq_succ [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) (l : ℕ) :
    fppaDualSeq Q q θ p z₀ (l + 1) = fppaStep Q q θ p (fppaDualSeq Q q θ p z₀ l) :=
  Function.iterate_succ_apply' (fppaStep Q q θ p) l z₀

/-- The FPPA primal reconstruction sequence `u l = p - θ • Q.adjoint (fppaDualSeq Q q θ p z₀ l)`. -/
noncomputable def fppaPrimalSeq [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) (l : ℕ) : E :=
  p - θ • Q.adjoint (fppaDualSeq Q q θ p z₀ l)

/-- Definitional unfolding of `PaperLib.Optimization.fppaPrimalSeq`. -/
theorem fppaPrimalSeq_def [CompleteSpace E] (Q : E →L[ℝ] EuclideanSpace ℝ κ)
    (q : EuclideanSpace ℝ κ) (θ : ℝ) (p : E) (z₀ : EuclideanSpace ℝ κ) (l : ℕ) :
    fppaPrimalSeq Q q θ p z₀ l = p - θ • Q.adjoint (fppaDualSeq Q q θ p z₀ l) := by rfl

private lemma scalar_sub_max_eq_iff (a b c : ℝ) :
    a + b - max (a + b) c = b ↔ c ≤ a ∧ b ≤ 0 ∧ b * (a - c) = 0 := by
  constructor
  · intro h
    have hmax : max (a + b) c = a := by linarith
    have hc : c ≤ a := by linarith [le_max_right (a + b) c]
    have hb : b ≤ 0 := by linarith [le_max_left (a + b) c]
    have hcomp : b * (a - c) = 0 := by
      rcases le_total (a + b) c with hle | hge
      · rw [max_eq_right hle] at hmax
        rw [hmax, sub_self, mul_zero]
      · rw [max_eq_left hge] at hmax
        have hb0 : b = 0 := by linarith
        rw [hb0, zero_mul]
    exact ⟨hc, hb, hcomp⟩
  · rintro ⟨hc, hb, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | hac
    · rw [add_zero, max_eq_left hc]
      ring
    · have ha : a = c := sub_eq_zero.mp hac
      rw [ha, max_eq_right (by linarith : c + b ≤ c)]
      ring

/-- **Dual fixed-point KKT characterization**: a dual vector `z` is a fixed point of
`fppaStep Q q θ p` if and only if the reconstructed primal vector `u = p - θ • Q.adjoint z` lies
in `linearUpperOrthant Q q`, `z ≤ 0` coordinatewise, and `z` satisfies coordinatewise complementary
slackness `z i * ((Q u) i - q i) = 0`. -/
theorem mem_fixedPoints_fppaStep_iff [CompleteSpace E]
    (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ)
    (θ : ℝ) (p : E) (z : EuclideanSpace ℝ κ) :
    z ∈ Function.fixedPoints (fppaStep Q q θ p) ↔
      (p - θ • Q.adjoint z) ∈ linearUpperOrthant Q q ∧
        (∀ i, z i ≤ 0) ∧ ∀ i, z i * (Q (p - θ • Q.adjoint z) i - q i) = 0 := by
  rw [Function.mem_fixedPoints_iff, fppaStep_def]
  have hx : Q p + z - θ • Q (Q.adjoint z) = Q (p - θ • Q.adjoint z) + z := by
    rw [map_sub, map_smul]
    abel
  dsimp only
  rw [hx]
  constructor
  · intro hfix
    have hcoord : ∀ i : κ,
        Q (p - θ • Q.adjoint z) i + z i - max (Q (p - θ • Q.adjoint z) i + z i) (q i) = z i :=
      fun i ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℝ κ ↦ v i) hfix
        simpa [PiLp.sub_apply, PiLp.add_apply, coordMax_apply] using hi
    have hall : ∀ i : κ,
        q i ≤ Q (p - θ • Q.adjoint z) i ∧ z i ≤ 0 ∧
          z i * (Q (p - θ • Q.adjoint z) i - q i) = 0 :=
      fun i ↦ (scalar_sub_max_eq_iff (Q (p - θ • Q.adjoint z) i) (z i) (q i)).1 (hcoord i)
    exact ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2.1, fun i ↦ (hall i).2.2⟩
  · rintro ⟨hfeas, hnonpos, hcomp⟩
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, coordMax_apply]
    exact (scalar_sub_max_eq_iff (Q (p - θ • Q.adjoint z) i) (z i) (q i)).2
      ⟨hfeas i, hnonpos i, hcomp i⟩

/-- **Primal recovery from any FPPA dual fixed point**: if `0 < θ` and `z` is a fixed point of
`fppaStep Q q θ p`, then `p - θ • Q.adjoint z` equals the unit-step proximal operator
`VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p`. -/
theorem primal_eq_proximalOp_of_mem_fixedPoints_fppaStep [CompleteSpace E]
    (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ)
    {θ : ℝ} (hθ : 0 < θ) (p : E) {z : EuclideanSpace ℝ κ}
    (hz : z ∈ Function.fixedPoints (fppaStep Q q θ p)) :
    p - θ • Q.adjoint z =
      VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p := by
  obtain ⟨hfeas, hnonpos, hcomp⟩ := (mem_fixedPoints_fppaStep_iff Q q θ p z).1 hz
  set u : E := p - θ • Q.adjoint z
  have hne : (linearUpperOrthant Q q).Nonempty := ⟨u, hfeas⟩
  rw [eq_proximalOp_upperOrthantIndicator_comp_iff hne]
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hsub : p - u = θ • Q.adjoint z := by
    dsimp only [u]
    abel
  rw [hsub, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine mul_nonpos_of_nonneg_of_nonpos hθ.le ?_
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hsplit : (Q (y - u)) i = ((Q y) i - q i) - ((Q u) i - q i) := by
    rw [map_sub, PiLp.sub_apply]
    ring
  simp only [star_trivial]
  rw [hsplit, sub_mul, mul_comm ((Q u) i - q i) (z i), hcomp i, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hy i)) (hnonpos i)

/-- **Existence of an FPPA dual fixed point**: in finite dimensions, whenever
`linearUpperOrthant Q q` is nonempty and `0 < θ`, `fppaStep Q q θ p` admits a fixed point. -/
theorem nonempty_fixedPoints_fppaStep [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ)
    {θ : ℝ} (hθ : 0 < θ) (hne : (linearUpperOrthant Q q).Nonempty) (p : E) :
    (Function.fixedPoints (fppaStep Q q θ p)).Nonempty := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let a : κ → E := fun i ↦ Q.adjoint (EuclideanSpace.single i (1 : ℝ))
  have ha_inner : ∀ (i : κ) (u : E), ⟪a i, u⟫_ℝ = (Q u) i := fun i u ↦ by
    dsimp only [a]
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul]
  have hK_eq :
      linearUpperOrthant Q q =
        (Set.univ : Set E) ∩ {u : E | ∀ i : κ, q i - ⟪a i, u⟫_ℝ ≤ 0} := by
    ext u
    simp only [mem_linearUpperOrthant_iff, Set.mem_inter_iff, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, ha_inner, sub_nonpos]
  set uStar : E := GameTheory.hilbertProjection (linearUpperOrthant Q q) hne
    (isClosed_linearUpperOrthant Q q).isComplete (convex_linearUpperOrthant Q q) p
  have huStar_mem : uStar ∈ (Set.univ : Set E) ∩ {u : E | ∀ i : κ, q i - ⟪a i, u⟫_ℝ ≤ 0} := by
    rw [← hK_eq]
    exact GameTheory.hilbertProjection_mem _ _ _ _ p
  let F : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - p‖ ^ 2
  have hmin : IsLocalMinOn F ((Set.univ : Set E) ∩ {u : E | ∀ i : κ, q i - ⟪a i, u⟫_ℝ ≤ 0})
      uStar := by
    refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [← hK_eq] at hy
    have hobt : ⟪p - uStar, y - uStar⟫_ℝ ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero hne (isClosed_linearUpperOrthant Q q).isComplete
        (convex_linearUpperOrthant Q q) p hy
    have hsplit : y - p = (y - uStar) - (p - uStar) := by abel
    have hsq : ‖uStar - p‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
      have hrhs : ‖y - p‖ ^ 2 =
          ‖y - uStar‖ ^ 2 - 2 * ⟪y - uStar, p - uStar⟫_ℝ + ‖p - uStar‖ ^ 2 := by
        rw [hsplit, norm_sub_sq_real (y - uStar) (p - uStar)]
      rw [hrhs, norm_sub_rev p uStar, real_inner_comm (p - uStar) (y - uStar)]
      nlinarith [sq_nonneg ‖y - uStar‖]
    dsimp only [F]
    linarith
  have hgrad : HasGradientAt F (uStar - p) uStar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasStrictFDerivAt_norm_sq (uStar - p)).hasFDerivAt.comp uStar
      ((hasFDerivAt_id uStar).sub_const p)).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  obtain ⟨lam, hlam_nonneg, hlam_comp, hvi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub
      (TauCeti.isConvexPolyhedron_univ (E := E)) a q huStar_mem hmin hgrad
  have hzero : uStar - p - ∑ i : κ, lam i • a i = 0 := by
    set g : E := uStar - p - ∑ i : κ, lam i • a i
    have hpos : 0 ≤ ⟪g, -g⟫_ℝ := by simpa using hvi (uStar - g) (Set.mem_univ _)
    rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hpos
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg g])
  let zStar : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i ↦ -(θ⁻¹ * lam i)
  have hadj_zStar : Q.adjoint zStar = -(θ⁻¹ • ∑ i : κ, lam i • a i) := by
    have hz_sum : zStar = ∑ i : κ, (-(θ⁻¹ * lam i)) • EuclideanSpace.single i (1 : ℝ) := by
      apply ext_inner_left ℝ
      intro y
      rw [inner_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right, star_trivial, conj_trivial,
        one_mul]
    rw [hz_sum, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    dsimp only [a]
    rw [neg_smul, smul_smul, ← smul_neg]
  have hprimal : p - θ • Q.adjoint zStar = uStar := by
    rw [hadj_zStar, smul_neg, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
    symm
    exact eq_of_sub_eq_zero (by rw [← hzero]; abel)
  refine ⟨zStar, (mem_fixedPoints_fppaStep_iff Q q θ p zStar).2 ⟨?_, ?_, ?_⟩⟩
  · rw [hprimal]
    exact GameTheory.hilbertProjection_mem _ _ _ _ p
  · intro i
    change -(θ⁻¹ * lam i) ≤ 0
    exact neg_nonpos.2 (mul_nonneg (inv_nonneg.2 hθ.le) (hlam_nonneg i))
  · intro i
    rw [hprimal]
    have hci := hlam_comp i
    rw [ha_inner i uStar] at hci
    change -(θ⁻¹ * lam i) * (Q uStar i - q i) = 0
    have hcalc : -(θ⁻¹ * lam i) * (Q uStar i - q i) = θ⁻¹ * (lam i * (q i - Q uStar i)) := by ring
    rw [hcalc, hci, mul_zero]

/-- **Averagedness of the FPPA dual operator**: on a real Hilbert space `E`, whenever `0 < θ` and
`θ * ‖Q‖ ^ 2 < 2`, `fppaStep Q q θ p` is `α`-averaged for an explicit parameter `α ∈ (0, 1)`. -/
theorem isAveraged_fppaStep [CompleteSpace E]
    (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ)
    {θ : ℝ} (hθ : 0 < θ) (hstep : θ * ‖Q‖ ^ 2 < 2) (p : E) :
    ∃ α : ℝ, IsAveraged α (fppaStep Q q θ p) := by
  have h1 : IsAveraged (1 / 2 : ℝ) (fun x : EuclideanSpace ℝ κ ↦ x - coordMax x q) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp (isFirmlyNonexpansive_sub_coordMax q)
  have h2 := isAveraged_affine_sub_comp_adjoint Q (Q p) hθ hstep
  exact ⟨_, isAveraged_comp h1 h2⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a t)
    have h2 : Tendsto (fun k ↦ ∑ i ∈ t, f i k) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : Tendsto (fun k ↦ f a k + ∑ i ∈ t, f i k) atTop (𝓝 (0 + 0)) := h1.add h2
    simpa [Finset.sum_insert ha] using hsum

private lemma tendsto_of_tendsto_toWeakSpace_euclideanSpace {ι : Type*} [Finite ι]
    {z : ℕ → EuclideanSpace ℝ ι} {zStar : EuclideanSpace ℝ ι}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ ι) (z k)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ ι) zStar))) :
    Tendsto z atTop (𝓝 zStar) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hcoord : ∀ i : ι, Tendsto (fun k ↦ z k i) atTop (𝓝 (zStar i)) := by
    intro i
    let f : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) f
    have hfeval : ∀ v : EuclideanSpace ℝ ι, f v = v i := fun v ↦ by
      change ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i
      simp [EuclideanSpace.inner_single_left]
    simpa only [hfeval] using hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖z k - zStar‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ∑ i : ι, (z k i - zStar i) ^ 2) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
        simpa using ((hcoord i).sub (tendsto_const_nhds (x := zStar i))).pow 2
    refine hsum.congr fun k ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.sub_apply, Real.norm_eq_abs]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Strong convergence of the Fixed-Point Proximity Algorithm (FPPA)**: on a finite-dimensional
real inner product space `E`, assuming `linearUpperOrthant Q q` is nonempty and
`0 < θ` with `θ * ‖Q‖ ^ 2 < 2`, for every initial dual vector `z₀` there exists a dual fixed point
`zStar ∈ Function.fixedPoints (fppaStep Q q θ p)` such that `fppaDualSeq Q q θ p z₀` converges in
norm to `zStar` and `fppaPrimalSeq Q q θ p z₀` converges in norm to the unique projection
`VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p`. -/
theorem tendsto_fppaDualSeq_and_fppaPrimalSeq [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] EuclideanSpace ℝ κ) (q : EuclideanSpace ℝ κ)
    {θ : ℝ} (hθ : 0 < θ) (hstep : θ * ‖Q‖ ^ 2 < 2)
    (hne : (linearUpperOrthant Q q).Nonempty) (p : E) (z₀ : EuclideanSpace ℝ κ) :
    ∃ zStar ∈ Function.fixedPoints (fppaStep Q q θ p),
      Tendsto (fppaDualSeq Q q θ p z₀) atTop (𝓝 zStar) ∧
      Tendsto (fppaPrimalSeq Q q θ p z₀) atTop
        (𝓝 (VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨α, havg⟩ := isAveraged_fppaStep Q q hθ hstep p
  have hfix : (Function.fixedPoints (fppaStep Q q θ p)).Nonempty :=
    nonempty_fixedPoints_fppaStep Q q hθ hne p
  have hsqne : MonotoneOperator.IsStronglyQuasiNonexpansive ((1 - α) / α) (fppaStep Q q θ p) :=
    havg.isStronglyQuasiNonexpansive
  have hdemi : MonotoneOperator.IsWeaklyDemiclosedAtZero (fppaStep Q q θ p) :=
    havg.isWeaklyDemiclosedAtZero
  have hpos : 0 < (1 - α) / α := div_pos (sub_pos.2 havg.1.2) havg.1.1
  open MonotoneOperator in
  obtain ⟨zStar, ⟨hzStar_fix, hweak⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hsqne hfix hdemi (γ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ ⟨zero_le_one, by linarith⟩)
      ⟨(1 - α) / α, hpos, fun _ ↦ by ring_nf; exact le_rfl⟩ z₀
  have hkm_eq : krasnoselskiiMann (fppaStep Q q θ p) (fun _ ↦ (1 : ℝ)) z₀ =
      fppaDualSeq Q q θ p z₀ := by
    funext l
    induction l with
    | zero => simp
    | succ l ih => simp [krasnoselskiiMann_succ, fppaDualSeq_succ, ih]
  rw [hkm_eq] at hweak
  have hdual : Tendsto (fppaDualSeq Q q θ p z₀) atTop (𝓝 zStar) :=
    tendsto_of_tendsto_toWeakSpace_euclideanSpace hweak
  have hcont : Continuous (fun z : EuclideanSpace ℝ κ ↦ p - θ • Q.adjoint z) :=
    continuous_const.sub (continuous_const.smul Q.adjoint.continuous)
  have hprimal_lim : Tendsto (fppaPrimalSeq Q q θ p z₀) atTop (𝓝 (p - θ • Q.adjoint zStar)) :=
    (hcont.tendsto zStar).comp hdual
  rw [primal_eq_proximalOp_of_mem_fixedPoints_fppaStep Q q hθ p hzStar_fix] at hprimal_lim
  exact ⟨zStar, hzStar_fix, hdual, hprimal_lim⟩

end FPPA

/-! ### Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness for FPPA on `EuclideanSpace ℝ (Fin 2)`: with `Q = id`,
`q = (1, 0)`, `p = (0, 2)`, and `θ = 1`, we have `0 < θ * ‖Q‖ ^ 2 < 2`, the unique dual fixed
point is `zStar = (-1, 0)`, the projection is `uStar = (1, 2)`, and the FPPA dual and primal
sequences from `z₀ = (0, 0)` converge to `zStar` and `uStar` respectively. -/
private theorem exists_fppa_fin2_witness :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (q p z₀ zStar uStar : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      Q ≠ 0 ∧
      0 < θ ∧
      θ * ‖Q‖ ^ 2 < 2 ∧
      (linearUpperOrthant Q q).Nonempty ∧
      zStar ∈ Function.fixedPoints (fppaStep Q q θ p) ∧
      uStar = VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p ∧
      uStar = p - θ • Q.adjoint zStar ∧
      zStar ≠ 0 ∧
      uStar ≠ p ∧
      Tendsto (fppaDualSeq Q q θ p z₀) atTop (𝓝 zStar) ∧
      Tendsto (fppaPrimalSeq Q q θ p z₀) atTop (𝓝 uStar) := by
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let θ : ℝ := 1
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 : Q q = 0 := by rw [h0]; rfl
    have h00 : q 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    norm_num [q] at h00
  have hQ_norm : ‖Q‖ = 1 := ContinuousLinearMap.norm_id
  have hθ_pos : 0 < θ := zero_lt_one
  have hstep : θ * ‖Q‖ ^ 2 < 2 := by rw [hQ_norm]; norm_num [θ]
  have hne : (linearUpperOrthant Q q).Nonempty := ⟨q, fun _ ↦ le_rfl⟩
  have hQ_adj : Q.adjoint = Q := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  have hu_eq : p - θ • Q.adjoint zStar = uStar := by
    rw [hQ_adj]; ext i; fin_cases i <;> norm_num [Q, p, zStar, uStar, θ]
  have hz_fix : zStar ∈ Function.fixedPoints (fppaStep Q q θ p) := by
    rw [mem_fixedPoints_fppaStep_iff Q q θ p zStar, hu_eq]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [Q, q, uStar],
      fun i ↦ by fin_cases i <;> norm_num [zStar],
      fun i ↦ by fin_cases i <;> norm_num [Q, q, zStar, uStar]⟩
  have hprox :
      uStar = VariationalAnalysis.proximalOp (fun u ↦ upperOrthantIndicator q (Q u)) 1 p := by
    rw [← hu_eq]
    exact primal_eq_proximalOp_of_mem_fixedPoints_fppaStep Q q hθ_pos p hz_fix
  have hz_ne : zStar ≠ 0 := fun h0 ↦ by
    have h00 : zStar 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [zStar] at h00
  have hu_ne : uStar ≠ p := fun h0 ↦ by
    have h00 : uStar 0 = p 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [uStar, p] at h00
  have hstep_const : ∀ z : EuclideanSpace ℝ (Fin 2), fppaStep Q q θ p z = zStar := fun z ↦ by
    rw [fppaStep_def, hQ_adj]; dsimp only
    ext i; fin_cases i <;> norm_num [Q, q, p, zStar, θ, coordMax_apply]
  have hdual_ev : ∀ l : ℕ, 1 ≤ l → fppaDualSeq Q q θ p z₀ l = zStar := fun l hl ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hl) with ⟨m, rfl⟩
    rw [fppaDualSeq_succ, hstep_const]
  have hdual : Tendsto (fppaDualSeq Q q θ p z₀) atTop (𝓝 zStar) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) hdual_ev
  have hprimal_ev : ∀ l : ℕ, 1 ≤ l → fppaPrimalSeq Q q θ p z₀ l = uStar := fun l hl ↦ by
    rw [fppaPrimalSeq_def, hdual_ev l hl, hu_eq]
  have hprimal : Tendsto (fppaPrimalSeq Q q θ p z₀) atTop (𝓝 uStar) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) hprimal_ev
  exact ⟨Q, q, p, z₀, zStar, uStar, θ, hQ_ne, hθ_pos, hstep, hne, hz_fix, hprox,
    hu_eq.symm, hz_ne, hu_ne, hdual, hprimal⟩

end Witness

end PaperLib.Optimization
