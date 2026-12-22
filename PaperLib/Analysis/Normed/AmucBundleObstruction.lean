module

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Combinatorics.SimpleGraph.BundleGraph
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quantitative Bundle-Graph Embedding Obstruction for AMUC Banach Spaces

This module establishes the quantitative bi-Lipschitz embedding obstruction for countably
branching bundle graphs into real normed spaces satisfying asymptotic midpoint uniform convexity
(`AsymptoticConvexity.IsAMUC`), following Baudier--Gartland--Schlumprecht (2020) and Swift (2018),
under standard Lean axioms:

1. **Separated approximate midpoints obstruction in `IsAMUC` spaces**
   (`AsymptoticConvexity.IsAMUC.exists_midpoint_separation_bound`): in any real `AMUC` normed
   space, for every `ε > 0` there exists `δ > 0` such that no unit vector admits an
   infinite `ε`-separated sequence `(seq k)` satisfying `max ‖x + seq k‖ ‖x - seq k‖ ≤ 1 + δ`
   for all `k : ℕ`, together with an asymmetric midpoint contraction lemma for `θ ∈ [1/3, 1/2]`.
2. **Pole embedding, edge-copy maps, and iterated stretch contraction**
   (`SimpleGraph.BundleGraph.replaceLeftVert`, `SimpleGraph.BundleGraph.dist_replaceLeftVert`,
   `SimpleGraph.BundleGraph.IsEdgeCopyMap`, `SimpleGraph.BundleGraph.IsEdgeCopyMap.isometry`,
   `SimpleGraph.BundleGraph.iterated_add_one_add`, and
   `SimpleGraph.BundleGraph.not_forall_biLipschitzDistortion_iterated_of_isAMUC`): replacing edges
   of `G` by `H` scales `G`-distances by `H.height`, contracts the maximal edge-copy pole stretch
   by a strict factor `contractionFactor G δ < 1` whenever `G` is non-trivial, and forces
   unbounded bi-Lipschitz distortion for `(G.iterated n)` as `n → ∞`.
-/

public section

open Filter Metric Set

universe u

namespace AsymptoticConvexity

private lemma exists_weak_approx_of_quotient_equiv {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Submodule ℝ X}
    [IsClosed (Y : Set X)] {d : ℕ} (e : (X ⧸ Y) ≃L[ℝ] (Fin d → ℝ))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (f : Fin d → StrongDual ℝ X) (η : ℝ),
      0 < η ∧ ∀ w : X, (∀ i : Fin d, |f i w| < η) → ∃ y ∈ Y, ‖w - y‖ < μ := by
  let qCLM : X →L[ℝ] (X ⧸ Y) :=
    LinearMap.mkContinuous Y.mkQ 1 fun x ↦ by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le Y x
  let f : Fin d → StrongDual ℝ X :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp qCLM)
  let C : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] (X ⧸ Y))‖
  let η : ℝ := μ / (C + 1)
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hη : 0 < η := div_pos hμ hC1
  refine ⟨f, η, hη, fun w hw ↦ ?_⟩
  let v : Fin d → ℝ := e (Submodule.Quotient.mk w)
  have hv_lt : ‖v‖ < η := by
    rw [pi_norm_lt_iff hη]
    intro i
    have hvi : v i = f i w := rfl
    rw [hvi, Real.norm_eq_abs]
    exact hw i
  have hq_norm : ‖(Submodule.Quotient.mk w : X ⧸ Y)‖ < μ := by
    have hmk : (Submodule.Quotient.mk w : X ⧸ Y) = e.symm v := by
      simp [v]
    have hle : ‖(Submodule.Quotient.mk w : X ⧸ Y)‖ ≤ C * ‖v‖ := by
      rw [hmk]
      exact ContinuousLinearMap.le_opNorm (e.symm : (Fin d → ℝ) →L[ℝ] (X ⧸ Y)) v
    calc
      ‖(Submodule.Quotient.mk w : X ⧸ Y)‖ ≤ C * ‖v‖ := hle
      _ ≤ C * η := mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg _)
      _ < (C + 1) * η := mul_lt_mul_of_pos_right (lt_add_one C) hη
      _ = μ := mul_div_cancel₀ μ hC1.ne'
  have hq_norm' : ‖(QuotientAddGroup.mk w : X ⧸ Y.toAddSubgroup)‖ < μ := hq_norm
  rw [QuotientAddGroup.norm_lt_iff] at hq_norm'
  obtain ⟨m, hm_eq, hm_norm⟩ := hq_norm'
  have hm_eq' : (Submodule.Quotient.mk m : X ⧸ Y) = Submodule.Quotient.mk w := hm_eq
  have hm_sub : w - m ∈ Y := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Y.mkQ_apply, map_sub, Y.mkQ_apply, Y.mkQ_apply,
      hm_eq', sub_self]
  exact ⟨w - m, hm_sub, by simpa using hm_norm⟩

private lemma exists_weak_approx_of_mem_cofSubspaces {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Submodule ℝ X}
    (hY : Y ∈ cofSubspaces ℝ X) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (d : ℕ) (f : Fin d → StrongDual ℝ X) (η : ℝ),
      0 < η ∧ ∀ w : X, (∀ i : Fin d, |f i w| < η) → ∃ y ∈ Y, ‖w - y‖ < μ := by
  obtain ⟨hY_closed, hY_fin⟩ := (mem_cofSubspaces_iff ℝ X).mp hY
  have : IsClosed (Y : Set X) := hY_closed
  have : FiniteDimensional ℝ (X ⧸ Y) := hY_fin
  let e : (X ⧸ Y) ≃L[ℝ] (Fin (Module.finrank ℝ (X ⧸ Y)) → ℝ) :=
    (Module.finBasis ℝ (X ⧸ Y)).equivFun.toContinuousLinearEquiv
  obtain ⟨f, η, hη, hf⟩ := exists_weak_approx_of_quotient_equiv e hμ
  exact ⟨Module.finrank ℝ (X ⧸ Y), f, η, hη, hf⟩

private lemma max_norm_ge_of_ge_t {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : ‖x‖ = 1) {Y : Submodule ℝ X} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hbound : ∀ z : Y, ‖(z : X)‖ = 1 →
      1 + δ ≤ max ‖x + t • (z : X)‖ ‖x - t • (z : X)‖)
    {w : X} (hwY : w ∈ Y) (hwt : t ≤ ‖w‖) :
    1 + δ ≤ max ‖x + w‖ ‖x - w‖ := by
  let r : ℝ := ‖w‖
  have hr : 0 < r := ht.trans_le hwt
  let z : Y := ⟨r⁻¹ • w, Y.smul_mem r⁻¹ hwY⟩
  have hz_norm : ‖(z : X)‖ = 1 := by
    change ‖r⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  let α : ℝ := t / r
  have hα_pos : 0 < α := div_pos ht hr
  have hα_le : α ≤ 1 := div_le_one_of_le₀ hwt hr.le
  have hadd : x + t • (z : X) = (1 - α) • x + α • (x + w) := by
    change x + t • (r⁻¹ • w) = (1 - t / r) • x + (t / r) • (x + w)
    rw [smul_add, sub_smul, one_smul, smul_smul, div_eq_mul_inv]
    abel
  have hsub : x - t • (z : X) = (1 - α) • x + α • (x - w) := by
    change x - t • (r⁻¹ • w) = (1 - t / r) • x + (t / r) • (x - w)
    rw [smul_sub, sub_smul, one_smul, smul_smul, div_eq_mul_inv]
    abel
  let M : ℝ := max ‖x + w‖ ‖x - w‖
  have hle_pos : ‖x + t • (z : X)‖ ≤ (1 - α) + α * M := by
    rw [hadd]
    calc
      ‖(1 - α) • x + α • (x + w)‖ ≤ ‖(1 - α) • x‖ + ‖α • (x + w)‖ := norm_add_le _ _
      _ = (1 - α) * ‖x‖ + α * ‖x + w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_le),
            Real.norm_of_nonneg hα_pos.le]
      _ ≤ (1 - α) + α * M := by
          rw [hx, mul_one]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hα_pos.le)
  have hle_neg : ‖x - t • (z : X)‖ ≤ (1 - α) + α * M := by
    rw [hsub]
    calc
      ‖(1 - α) • x + α • (x - w)‖ ≤ ‖(1 - α) • x‖ + ‖α • (x - w)‖ := norm_add_le _ _
      _ = (1 - α) * ‖x‖ + α * ‖x - w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_le),
            Real.norm_of_nonneg hα_pos.le]
      _ ≤ (1 - α) + α * M := by
          rw [hx, mul_one]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) hα_pos.le)
  have hM_bound : 1 + δ ≤ (1 - α) + α * M :=
    (hbound z hz_norm).trans (max_le hle_pos hle_neg)
  have hM1 : 0 ≤ M - 1 := by nlinarith
  nlinarith

/-- In an `AMUC` real normed space, for every `ε > 0` there exists `δ > 0` such that no unit
vector admits an infinite `ε`-separated sequence inside its `δ`-approximate midpoint slab. -/
theorem IsAMUC.exists_midpoint_separation_bound {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : IsAMUC ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 → ¬ ∃ seq : ℕ → X,
      (∀ k : ℕ, max ‖x + seq k‖ ‖x - seq k‖ ≤ 1 + δ) ∧
      (∀ j k : ℕ, j ≠ k → ε ≤ ‖seq j - seq k‖) := by
  let t : ℝ := ε / 4
  have ht : 0 < t := by positivity
  obtain ⟨δ₀, hδ₀, hx_amuc⟩ := (isAMUC_iff.mp hX) t ht
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  rintro x hx_norm ⟨seq, hseq_bound, hseq_sep⟩
  obtain ⟨Y, hY, hy_bound⟩ := hx_amuc x hx_norm
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hy_bound
  let μ : ℝ := min (δ₀ / 4) (ε / 8)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  obtain ⟨d, f, η, hη, happrox⟩ := exists_weak_approx_of_mem_cofSubspaces hY hμ
  let T : X →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi f
  have hseq_norm : ∀ k : ℕ, ‖seq k‖ ≤ 1 + δ₀ / 2 := fun k ↦ by
    have h2 : (2 : ℝ) * ‖seq k‖ ≤ 2 * (1 + δ₀ / 2) := by
      have htri : ‖(2 : ℝ) • seq k‖ ≤ ‖x + seq k‖ + ‖x - seq k‖ := by
        have hid : (2 : ℝ) • seq k = (x + seq k) - (x - seq k) := by rw [two_smul]; abel
        rw [hid]
        exact norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
      linarith [(hseq_bound k).trans (le_refl _), le_max_left ‖x + seq k‖ ‖x - seq k‖,
        le_max_right ‖x + seq k‖ ‖x - seq k‖]
    linarith
  have htb : TotallyBounded (Set.range (T ∘ seq)) := by
    have hsub :
        Set.range (T ∘ seq) ⊆ Metric.closedBall (0 : Fin d → ℝ) (‖T‖ * (1 + δ₀ / 2)) := by
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (T.le_opNorm (seq k)).trans
        (mul_le_mul_of_nonneg_left (hseq_norm k) (norm_nonneg _))
    exact ((isCompact_closedBall (0 : Fin d → ℝ) _).totallyBounded).subset hsub
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp htb (η / 2) (half_pos hη)
  have : Finite s := hs_fin.to_subtype
  have hcov_k : ∀ k : ℕ, ∃ c : s, T (seq k) ∈ Metric.ball c.val (η / 2) := fun k ↦ by
    rcases Set.mem_iUnion₂.mp (hs_cov ⟨k, rfl⟩) with ⟨c, hc, hball⟩
    exact ⟨⟨c, hc⟩, hball⟩
  let g : ℕ → s := fun k ↦ Classical.choose (hcov_k k)
  have hg : ∀ k : ℕ, T (seq k) ∈ Metric.ball (g k).val (η / 2) :=
    fun k ↦ Classical.choose_spec (hcov_k k)
  obtain ⟨j, k, hjk, hgj⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hT_dist : ‖T (seq j) - T (seq k)‖ < η := by
    have hj := Metric.mem_ball.mp (hg j)
    have hk := Metric.mem_ball.mp (hg k)
    rw [← hgj] at hk
    calc
      ‖T (seq j) - T (seq k)‖ = dist (T (seq j)) (T (seq k)) := (dist_eq_norm _ _).symm
      _ ≤ dist (T (seq j)) (g j).val + dist (T (seq k)) (g j).val := dist_triangle_right _ _ _
      _ < η / 2 + η / 2 := add_lt_add hj hk
      _ = η := add_halves η
  let v : X := (2⁻¹ : ℝ) • (seq j - seq k)
  have hfv : ∀ i : Fin d, |f i v| < η := fun i ↦ by
    have hf_lin : f i v = (2⁻¹ : ℝ) * ((T (seq j) - T (seq k)) i) := by
      simp [v, T, map_smul, map_sub]
    rw [hf_lin, abs_mul, abs_of_pos (by positivity)]
    have hcomp : |(T (seq j) - T (seq k)) i| ≤ ‖T (seq j) - T (seq k)‖ :=
      norm_le_pi_norm (T (seq j) - T (seq k)) i
    linarith
  obtain ⟨y, hyY, hvy⟩ := happrox v hfv
  have hv_slab : max ‖x + v‖ ‖x - v‖ ≤ 1 + δ₀ / 2 := by
    have hadd_id : x + v = (2⁻¹ : ℝ) • (x + seq j) + (2⁻¹ : ℝ) • (x - seq k) := by
      dsimp only [v]
      rw [smul_add, smul_sub, smul_sub]
      module
    have hsub_id : x - v = (2⁻¹ : ℝ) • (x - seq j) + (2⁻¹ : ℝ) • (x + seq k) := by
      dsimp only [v]
      rw [smul_sub, smul_sub, smul_add]
      module
    have hpos : ‖x + v‖ ≤ 1 + δ₀ / 2 := by
      rw [hadd_id]
      calc
        ‖(2⁻¹ : ℝ) • (x + seq j) + (2⁻¹ : ℝ) • (x - seq k)‖
            ≤ ‖(2⁻¹ : ℝ) • (x + seq j)‖ + ‖(2⁻¹ : ℝ) • (x - seq k)‖ := norm_add_le _ _
        _ = 2⁻¹ * ‖x + seq j‖ + 2⁻¹ * ‖x - seq k‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 2⁻¹ * (1 + δ₀ / 2) + 2⁻¹ * (1 + δ₀ / 2) := by
            have hj := (le_max_left ‖x + seq j‖ ‖x - seq j‖).trans (hseq_bound j)
            have hk := (le_max_right ‖x + seq k‖ ‖x - seq k‖).trans (hseq_bound k)
            linarith
        _ = 1 + δ₀ / 2 := by ring
    have hneg : ‖x - v‖ ≤ 1 + δ₀ / 2 := by
      rw [hsub_id]
      calc
        ‖(2⁻¹ : ℝ) • (x - seq j) + (2⁻¹ : ℝ) • (x + seq k)‖
            ≤ ‖(2⁻¹ : ℝ) • (x - seq j)‖ + ‖(2⁻¹ : ℝ) • (x + seq k)‖ := norm_add_le _ _
        _ = 2⁻¹ * ‖x - seq j‖ + 2⁻¹ * ‖x + seq k‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 2⁻¹ * (1 + δ₀ / 2) + 2⁻¹ * (1 + δ₀ / 2) := by
            have hj := (le_max_right ‖x + seq j‖ ‖x - seq j‖).trans (hseq_bound j)
            have hk := (le_max_left ‖x + seq k‖ ‖x - seq k‖).trans (hseq_bound k)
            linarith
        _ = 1 + δ₀ / 2 := by ring
    exact max_le hpos hneg
  have hy_lt : max ‖x + y‖ ‖x - y‖ < 1 + δ₀ := by
    have hvy_δ : ‖v - y‖ < δ₀ / 4 := hvy.trans_le (min_le_left _ _)
    have h1 : ‖x + y‖ < 1 + δ₀ := by
      have heq : x + y = (x + v) - (v - y) := by abel
      calc
        ‖x + y‖ = ‖(x + v) - (v - y)‖ := congrArg norm heq
        _ ≤ ‖x + v‖ + ‖v - y‖ := norm_sub_le _ _
        _ < (1 + δ₀ / 2) + δ₀ / 4 := add_lt_add_of_le_of_lt
            ((le_max_left _ _).trans hv_slab) hvy_δ
        _ < 1 + δ₀ := by linarith
    have h2 : ‖x - y‖ < 1 + δ₀ := by
      have heq : x - y = (x - v) + (v - y) := by abel
      calc
        ‖x - y‖ = ‖(x - v) + (v - y)‖ := congrArg norm heq
        _ ≤ ‖x - v‖ + ‖v - y‖ := norm_add_le _ _
        _ < (1 + δ₀ / 2) + δ₀ / 4 := add_lt_add_of_le_of_lt
            ((le_max_right _ _).trans hv_slab) hvy_δ
        _ < 1 + δ₀ := by linarith
    exact max_lt h1 h2
  have hy_norm_lt : ‖y‖ < ε / 4 := by
    by_contra hge
    push Not at hge
    exact absurd (max_norm_ge_of_ge_t hx_norm ht hδ₀ hy_bound hyY hge) (not_le_of_gt hy_lt)
  have hvy_ε : ‖v - y‖ < ε / 8 := hvy.trans_le (min_le_right _ _)
  have hv_norm_lt : ‖v‖ < 3 * ε / 8 := by
    have heq : v = y + (v - y) := by abel
    calc
      ‖v‖ = ‖y + (v - y)‖ := congrArg norm heq
      _ ≤ ‖y‖ + ‖v - y‖ := norm_add_le _ _
      _ < ε / 4 + ε / 8 := add_lt_add hy_norm_lt hvy_ε
      _ = 3 * ε / 8 := by ring
  have hdiff_lt : ‖seq j - seq k‖ < ε := by
    have heq : seq j - seq k = (2 : ℝ) • v := by dsimp only [v]; rw [smul_smul]; norm_num
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  exact absurd (hseq_sep j k hjk) (not_le_of_gt hdiff_lt)

private lemma asymmetric_midpoint_contraction {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    (hsep : ∀ x : X, ‖x‖ = 1 → ¬ ∃ seq : ℕ → X,
      (∀ k : ℕ, max ‖x + seq k‖ ‖x - seq k‖ ≤ 1 + δ) ∧
      (∀ j k : ℕ, j ≠ k → (1 / (4 * D)) ≤ ‖seq j - seq k‖))
    {a b : X} {y : ℕ → X} {θ d L : ℝ}
    (hθ_lo : (1 / 3 : ℝ) ≤ θ) (hθ_hi : θ ≤ 1 / 2) (hd : 0 < d) (hL : 0 < L)
    (hba_lo : d ≤ ‖b - a‖) (hba_hi : ‖b - a‖ ≤ D * d)
    (hy_sep : ∀ j k : ℕ, j ≠ k → 2 * θ * d ≤ ‖y j - y k‖)
    (hy_ends : ∀ k : ℕ, ‖y k - a‖ ≤ θ * L * d ∧ ‖b - y k‖ ≤ (1 - θ) * L * d) :
    ‖b - a‖ ≤ (1 + δ)⁻¹ * L * d := by
  by_contra hlt
  push Not at hlt
  have hLd_lt : L * d < (1 + δ) * ‖b - a‖ := by
    have h1δ : 0 < 1 + δ := by linarith
    calc
      L * d = (1 + δ) * ((1 + δ)⁻¹ * L * d) := by field_simp
      _ < (1 + δ) * ‖b - a‖ := mul_lt_mul_of_pos_left hlt h1δ
  have h1θ : 0 < 1 - θ := by linarith
  have hba_pos : 0 < ‖b - a‖ := hd.trans_le hba_lo
  let p : X := a + θ • (b - a)
  let u : X := (1 - θ) • (b - a)
  let r : ℝ := ‖u‖
  have hr_eq : r = (1 - θ) * ‖b - a‖ := by
    dsimp only [r, u]
    rw [norm_smul, Real.norm_of_nonneg h1θ.le]
  have hr_pos : 0 < r := hr_eq ▸ mul_pos h1θ hba_pos
  let uHat : X := r⁻¹ • u
  have huHat_norm : ‖uHat‖ = 1 := by
    dsimp only [uHat]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  let seq : ℕ → X := fun k ↦ r⁻¹ • (y k - p)
  refine hsep uHat huHat_norm ⟨seq, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsub_id : uHat - seq k = r⁻¹ • (b - y k) := by
      dsimp only [uHat, seq, u, p]
      rw [← smul_sub, sub_smul, one_smul]
      congr 1
      abel
    have hadd_id : uHat + seq k = r⁻¹ • ((1 - 2 * θ) • (b - a) + (y k - a)) := by
      dsimp only [uHat, seq, u, p]
      rw [← smul_add]
      congr 1
      module
    have hneg_lt : ‖uHat - seq k‖ ≤ 1 + δ := by
      rw [hsub_id, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_le_iff₀ hr_pos]
      calc
        ‖b - y k‖ ≤ (1 - θ) * L * d := (hy_ends k).2
        _ = (1 - θ) * (L * d) := by ring
        _ ≤ (1 - θ) * ((1 + δ) * ‖b - a‖) := mul_le_mul_of_nonneg_left hLd_lt.le h1θ.le
        _ = r * (1 + δ) := by rw [hr_eq]; ring
    have hpos_lt : ‖uHat + seq k‖ ≤ 1 + δ := by
      rw [hadd_id, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_le_iff₀ hr_pos]
      have h12θ : 0 ≤ 1 - 2 * θ := by linarith
      have hθ_pos : 0 < θ := by linarith
      calc
        ‖(1 - 2 * θ) • (b - a) + (y k - a)‖
            ≤ ‖(1 - 2 * θ) • (b - a)‖ + ‖y k - a‖ := norm_add_le _ _
        _ = (1 - 2 * θ) * ‖b - a‖ + ‖y k - a‖ := by
            rw [norm_smul, Real.norm_of_nonneg h12θ]
        _ ≤ (1 - 2 * θ) * ‖b - a‖ + θ * (L * d) := by
            linarith [(hy_ends k).1]
        _ ≤ (1 - 2 * θ) * ‖b - a‖ + θ * ((1 + δ) * ‖b - a‖) := by gcongr
        _ = ((1 - θ) + θ * δ) * ‖b - a‖ := by ring
        _ ≤ ((1 - θ) + (1 - θ) * δ) * ‖b - a‖ := by
            have hθ1 : θ ≤ 1 - θ := by linarith
            gcongr
        _ = r * (1 + δ) := by rw [hr_eq]; ring
    exact max_le hpos_lt hneg_lt
  · have hD_pos : 0 < D := by linarith
    have hseq_diff : seq j - seq k = r⁻¹ • (y j - y k) := by
      dsimp only [seq]
      rw [← smul_sub]
      congr 1
      abel
    rw [hseq_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      le_inv_mul_iff₀ hr_pos]
    calc
      r * (1 / (4 * D)) = (1 / (4 * D)) * ((1 - θ) * ‖b - a‖) := by rw [hr_eq]; ring
      _ ≤ (1 / (4 * D)) * ((1 - θ) * (D * d)) := by gcongr
      _ = ((1 - θ) / 4) * d := by field_simp
      _ ≤ (2 * θ) * d := by
          have : (1 - θ) / 4 ≤ 2 * θ := by linarith
          gcongr
      _ ≤ ‖y j - y k‖ := hy_sep j k hjk

end AsymptoticConvexity

namespace SimpleGraph

namespace BundleGraph

private def vertCast {G₁ G₂ : BundleGraph} (h : G₁ = G₂) (u : G₁.Vert) : G₂.Vert :=
  h ▸ u

@[simp]
private lemma vertCast_rfl {G : BundleGraph} (u : G.Vert) : vertCast rfl u = u := rfl

private lemma vertCast_bot {G₁ G₂ : BundleGraph} (h : G₁ = G₂) :
    vertCast h G₁.bot = G₂.bot := by
  subst h; rfl

private lemma vertCast_top {G₁ G₂ : BundleGraph} (h : G₁ = G₂) :
    vertCast h G₁.top = G₂.top := by
  subst h; rfl

private lemma level_vertCast {G₁ G₂ : BundleGraph} (h : G₁ = G₂) (u : G₁.Vert) :
    G₂.level (vertCast h u) = G₁.level u := by
  subst h; rfl

private lemma dist_vertCast {G₁ G₂ : BundleGraph} (h : G₁ = G₂) (u v : G₁.Vert) :
    Dist.dist (vertCast h u) (vertCast h v) = Dist.dist u v := by
  subst h; rfl

private lemma isometry_vertCast {G₁ G₂ : BundleGraph} (h : G₁ = G₂) :
    Isometry (vertCast h) := by
  subst h; exact isometry_id

private lemma vertCast_comp {G₁ G₂ G₃ : BundleGraph} (h₁ : G₁ = G₂) (h₂ : G₂ = G₃) :
    vertCast h₂ ∘ vertCast h₁ = vertCast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

private lemma vertCast_vertCast_apply {G₁ G₂ G₃ : BundleGraph} (h₁ : G₁ = G₂) (h₂ : G₂ = G₃)
    (u : G₁.Vert) : vertCast h₂ (vertCast h₁ u) = vertCast (h₁.trans h₂) u := by
  subst h₁; subst h₂; rfl

private lemma vertCast_comp_apply {G₁ G₂ G₃ : BundleGraph} (h₁ : G₁ = G₂) (h₂ : G₂ = G₃)
    {α : Type*} (f : α → G₁.Vert) :
    vertCast h₂ ∘ vertCast h₁ ∘ f = vertCast (h₁.trans h₂) ∘ f := by
  subst h₁; subst h₂; rfl

private lemma vertCast_seriesLeftHom_apply {A₁ A₂ B₁ B₂ : BundleGraph} (h₁ : A₁ = B₁)
    (h₂ : A₂ = B₂) {α : Type*} (f : α → A₁.Vert) :
    vertCast (congrArg₂ series h₁ h₂) ∘ seriesLeftHom A₁ A₂ ∘ f =
      seriesLeftHom B₁ B₂ ∘ vertCast h₁ ∘ f := by
  subst h₁; subst h₂; rfl

private lemma vertCast_seriesRightHom_apply {A₁ A₂ B₁ B₂ : BundleGraph} (h₁ : A₁ = B₁)
    (h₂ : A₂ = B₂) {α : Type*} (f : α → A₂.Vert) :
    vertCast (congrArg₂ series h₁ h₂) ∘ seriesRightHom A₁ A₂ ∘ f =
      seriesRightHom B₁ B₂ ∘ vertCast h₂ ∘ f := by
  subst h₁; subst h₂; rfl

private lemma vertCast_parallelBranchHom_apply {A B : BundleGraph} (h : A = B) (n : ℕ)
    {α : Type*} (f : α → A.Vert) :
    vertCast (congrArg parallel h) ∘ parallelBranchHom A n ∘ f =
      parallelBranchHom B n ∘ vertCast h ∘ f := by
  subst h; rfl

/-- Canonical vertex embedding of `G` into `G.replace H` mapping poles to poles and internal
junctions/branches into the replaced subgraphs. -/
def replaceLeftVert : (G H : BundleGraph) → G.Vert → (G.replace H).Vert
  | edge, H, .bot => vertCast (edge_replace H).symm H.bot
  | edge, H, .top => vertCast (edge_replace H).symm H.top
  | edge, _, .intern x => Empty.elim x
  | series A B, H, .bot =>
      vertCast (series_replace A B H).symm (series (A.replace H) (B.replace H)).bot
  | series A B, H, .top =>
      vertCast (series_replace A B H).symm (series (A.replace H) (B.replace H)).top
  | series A B, H, .intern (Sum.inl x) =>
      vertCast (series_replace A B H).symm
        (seriesLeftHom (A.replace H) (B.replace H) (replaceLeftVert A H (.intern x)))
  | series A B, H, .intern (Sum.inr (Sum.inl ())) =>
      vertCast (series_replace A B H).symm (mid (A.replace H) (B.replace H))
  | series A B, H, .intern (Sum.inr (Sum.inr y)) =>
      vertCast (series_replace A B H).symm
        (seriesRightHom (A.replace H) (B.replace H) (replaceLeftVert B H (.intern y)))
  | parallel A, H, .bot =>
      vertCast (parallel_replace A H).symm (parallel (A.replace H)).bot
  | parallel A, H, .top =>
      vertCast (parallel_replace A H).symm (parallel (A.replace H)).top
  | parallel A, H, .intern (n, x) =>
      vertCast (parallel_replace A H).symm
        (parallelBranchHom (A.replace H) n (replaceLeftVert A H (.intern x)))

/-- `replaceLeftVert G H` sends `G.bot` to `(G.replace H).bot`. -/
@[simp]
theorem replaceLeftVert_bot (G H : BundleGraph) :
    replaceLeftVert G H G.bot = (G.replace H).bot := by
  rw [bot_eq]
  cases G with
  | edge => exact vertCast_bot (edge_replace H).symm
  | series A B => exact vertCast_bot (series_replace A B H).symm
  | parallel A => exact vertCast_bot (parallel_replace A H).symm

/-- `replaceLeftVert G H` sends `G.top` to `(G.replace H).top`. -/
@[simp]
theorem replaceLeftVert_top (G H : BundleGraph) :
    replaceLeftVert G H G.top = (G.replace H).top := by
  rw [top_eq]
  cases G with
  | edge => exact vertCast_top (edge_replace H).symm
  | series A B => exact vertCast_top (series_replace A B H).symm
  | parallel A => exact vertCast_top (parallel_replace A H).symm

private lemma replaceLeftVert_seriesLeftHom (A B H : BundleGraph) (u : A.Vert) :
    replaceLeftVert (series A B) H (seriesLeftHom A B u) =
      vertCast (series_replace A B H).symm
        (seriesLeftHom (A.replace H) (B.replace H) (replaceLeftVert A H u)) := by
  rcases u with _ | _ | x
  · rw [← bot_eq A, seriesLeftHom_bot, replaceLeftVert_bot, replaceLeftVert_bot,
      seriesLeftHom_bot, vertCast_bot]
  · rw [← top_eq A, seriesLeftHom_top, mid_eq, replaceLeftVert_top, seriesLeftHom_top]; rfl
  · rw [seriesLeftHom_intern]; rfl

private lemma replaceLeftVert_seriesRightHom (A B H : BundleGraph) (v : B.Vert) :
    replaceLeftVert (series A B) H (seriesRightHom A B v) =
      vertCast (series_replace A B H).symm
        (seriesRightHom (A.replace H) (B.replace H) (replaceLeftVert B H v)) := by
  rcases v with _ | _ | y
  · rw [← bot_eq B, seriesRightHom_bot, mid_eq, replaceLeftVert_bot, seriesRightHom_bot]; rfl
  · rw [← top_eq B, seriesRightHom_top, replaceLeftVert_top, replaceLeftVert_top,
      seriesRightHom_top, vertCast_top]
  · rw [seriesRightHom_intern]; rfl

private lemma replaceLeftVert_parallelBranchHom (A H : BundleGraph) (n : ℕ) (u : A.Vert) :
    replaceLeftVert (parallel A) H (parallelBranchHom A n u) =
      vertCast (parallel_replace A H).symm
        (parallelBranchHom (A.replace H) n (replaceLeftVert A H u)) := by
  rcases u with _ | _ | x
  · rw [← bot_eq A, parallelBranchHom_bot, replaceLeftVert_bot, replaceLeftVert_bot,
      parallelBranchHom_bot, vertCast_bot]
  · rw [← top_eq A, parallelBranchHom_top, replaceLeftVert_top, replaceLeftVert_top,
      parallelBranchHom_top, vertCast_top]
  · rw [parallelBranchHom_intern]; rfl

private lemma level_replaceLeftVert :
    (G H : BundleGraph) → (u : G.Vert) →
      (G.replace H).level (replaceLeftVert G H u) = G.level u * H.height
  | edge, H, u => by
      rcases u with _ | _ | x
      · rw [← bot_eq edge, replaceLeftVert_bot, level_bot, level_bot, zero_mul]
      · rw [← top_eq edge, replaceLeftVert_top, level_top, level_top, height_replace,
          height_edge, one_mul]
      · exact Empty.elim x
  | series A B, H, u => by
      rcases series_vert_cases A B u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [replaceLeftVert_seriesLeftHom, level_vertCast, level_seriesLeftHom,
          level_seriesLeftHom, level_replaceLeftVert A H x]
      · rw [replaceLeftVert_seriesRightHom, level_vertCast, level_seriesRightHom,
          level_seriesRightHom, height_replace, level_replaceLeftVert B H y, Nat.add_mul]
  | parallel A, H, u => by
      rcases parallel_vert_exists A u with ⟨n, x, rfl⟩
      rw [replaceLeftVert_parallelBranchHom, level_vertCast, level_parallelBranchHom,
        level_parallelBranchHom, level_replaceLeftVert A H x]

private lemma replaceLeftVert_intern_ne_poles {G H : BundleGraph} (x : G.InternalVert) :
    replaceLeftVert G H (.intern x) ≠ (G.replace H).bot ∧
      replaceLeftVert G H (.intern x) ≠ (G.replace H).top := by
  let u : G.Vert := .intern x
  change replaceLeftVert G H u ≠ (G.replace H).bot ∧ replaceLeftVert G H u ≠ (G.replace H).top
  have hne_bot : u ≠ G.bot := by
    rw [bot_eq]; intro h; dsimp only [u] at h; cases h
  have hne_top : u ≠ G.top := by
    rw [top_eq]; intro h; dsimp only [u] at h; cases h
  have hlev_pos : 0 < G.level u := by
    have h1 : 1 ≤ Dist.dist G.bot u := dist_ge_one_of_ne hne_bot.symm
    rw [dist_bot_right] at h1
    exact_mod_cast h1
  have hlev_lt : G.level u < G.height := by
    have h1 : 1 ≤ G.toSimpleGraph.dist u G.top :=
      G.connected.pos_dist_of_ne hne_top
    rw [simpleGraph_dist_top_left] at h1
    omega
  have hlev := level_replaceLeftVert G H u
  have hH : 0 < H.height := H.height_pos
  constructor
  · intro hbot
    rw [hbot, level_bot] at hlev
    nlinarith
  · intro htop
    rw [htop, level_top, height_replace] at hlev
    nlinarith

/-- Replacing edges of `G` by copies of `H` scales all shortest-path distances in `G` by
`H.height`. -/
theorem dist_replaceLeftVert :
    (G H : BundleGraph) → (u v : G.Vert) →
      Dist.dist (replaceLeftVert G H u) (replaceLeftVert G H v) =
        Dist.dist u v * (H.height : ℝ)
  | edge, H, u, v => by
      rcases u with _ | _ | x
      · rcases v with _ | _ | y
        · simp [← bot_eq edge]
        · rw [← bot_eq edge, ← top_eq edge, replaceLeftVert_bot, replaceLeftVert_top,
            dist_bot_top, dist_bot_top, height_replace, height_edge, Nat.cast_one, one_mul,
            one_mul]
        · exact Empty.elim y
      · rcases v with _ | _ | y
        · rw [← bot_eq edge, ← top_eq edge, replaceLeftVert_bot, replaceLeftVert_top,
            _root_.dist_comm, dist_bot_top, _root_.dist_comm, dist_bot_top, height_replace,
            height_edge, Nat.cast_one, one_mul, one_mul]
        · simp [← top_eq edge]
        · exact Empty.elim y
      · exact Empty.elim x
  | series A B, H, u, v => by
      rcases series_vert_cases A B u with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
        rcases series_vert_cases A B v with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · rw [replaceLeftVert_seriesLeftHom, replaceLeftVert_seriesLeftHom, dist_vertCast,
          (isometry_seriesLeftHom (A.replace H) (B.replace H)).dist_eq,
          (isometry_seriesLeftHom A B).dist_eq, dist_replaceLeftVert A H x x']
      · rw [replaceLeftVert_seriesLeftHom, replaceLeftVert_seriesRightHom, dist_vertCast,
          dist_series_left_right, dist_series_left_right, level_seriesLeftHom,
          level_seriesRightHom, level_seriesLeftHom, level_seriesRightHom,
          height_replace, level_replaceLeftVert A H x, level_replaceLeftVert B H y']
        push_cast
        have hH : (0 : ℝ) ≤ H.height := Nat.cast_nonneg _
        rw [show (A.level x : ℝ) * H.height - (A.height * H.height + B.level y' * H.height) =
            ((A.level x : ℝ) - (A.height + B.level y')) * H.height by ring,
          abs_mul, abs_of_nonneg hH]
      · rw [_root_.dist_comm, _root_.dist_comm (seriesRightHom A B y),
          replaceLeftVert_seriesLeftHom, replaceLeftVert_seriesRightHom, dist_vertCast,
          dist_series_left_right, dist_series_left_right, level_seriesLeftHom,
          level_seriesRightHom, level_seriesLeftHom, level_seriesRightHom,
          height_replace, level_replaceLeftVert A H x', level_replaceLeftVert B H y]
        push_cast
        have hH : (0 : ℝ) ≤ H.height := Nat.cast_nonneg _
        rw [show (A.level x' : ℝ) * H.height - (A.height * H.height + B.level y * H.height) =
            ((A.level x' : ℝ) - (A.height + B.level y)) * H.height by ring,
          abs_mul, abs_of_nonneg hH]
      · rw [replaceLeftVert_seriesRightHom, replaceLeftVert_seriesRightHom, dist_vertCast,
          (isometry_seriesRightHom (A.replace H) (B.replace H)).dist_eq,
          (isometry_seriesRightHom A B).dist_eq, dist_replaceLeftVert B H y y']
  | parallel A, H, u, v => by
      rcases parallel_vert_exists A u with ⟨j, x, rfl⟩
      rcases parallel_vert_exists A v with ⟨k, y, rfl⟩
      by_cases hjk : j = k
      · subst hjk
        rw [replaceLeftVert_parallelBranchHom, replaceLeftVert_parallelBranchHom, dist_vertCast,
          (isometry_parallelBranchHom (A.replace H) j).dist_eq,
          (isometry_parallelBranchHom A j).dist_eq, dist_replaceLeftVert A H x y]
      · rcases x with _ | _ | x'
        · rw [← bot_eq A, parallelBranchHom_bot, replaceLeftVert_bot,
            dist_bot_right, dist_bot_right, level_replaceLeftVert]
          push_cast; rfl
        · rw [← top_eq A, parallelBranchHom_top, replaceLeftVert_top,
            _root_.dist_comm, _root_.dist_comm (parallel A).top, dist_eq, dist_eq,
            simpleGraph_dist_top_left, simpleGraph_dist_top_left,
            level_replaceLeftVert, height_replace, ← Nat.sub_mul]
          push_cast; rfl
        · rcases y with _ | _ | y'
          · rw [← bot_eq A, parallelBranchHom_bot, replaceLeftVert_bot,
              _root_.dist_comm, _root_.dist_comm _ (parallel A).bot, dist_bot_right,
              dist_bot_right, level_replaceLeftVert]
            push_cast; rfl
          · rw [← top_eq A, parallelBranchHom_top, replaceLeftVert_top,
              dist_eq, dist_eq, simpleGraph_dist_top_left, simpleGraph_dist_top_left,
              level_replaceLeftVert, height_replace, ← Nat.sub_mul]
            push_cast; rfl
          · obtain ⟨hne_bot₁, hne_top₁⟩ := replaceLeftVert_intern_ne_poles (H := H) x'
            obtain ⟨hne_bot₂, hne_top₂⟩ := replaceLeftVert_intern_ne_poles (H := H) y'
            obtain ⟨x'', hx''⟩ : ∃ x'' : (A.replace H).InternalVert,
                replaceLeftVert A H (.intern x') = .intern x'' := by
              cases hval : replaceLeftVert A H (.intern x') with
              | bot => exact absurd (hval.trans (bot_eq _).symm) hne_bot₁
              | top => exact absurd (hval.trans (top_eq _).symm) hne_top₁
              | intern x'' => exact ⟨x'', rfl⟩
            obtain ⟨y'', hy''⟩ : ∃ y'' : (A.replace H).InternalVert,
                replaceLeftVert A H (.intern y') = .intern y'' := by
              cases hval : replaceLeftVert A H (.intern y') with
              | bot => exact absurd (hval.trans (bot_eq _).symm) hne_bot₂
              | top => exact absurd (hval.trans (top_eq _).symm) hne_top₂
              | intern y'' => exact ⟨y'', rfl⟩
            have hrep₁ := replaceLeftVert_parallelBranchHom A H j (.intern x')
            have hrep₂ := replaceLeftVert_parallelBranchHom A H k (.intern y')
            rw [hrep₁, hrep₂, dist_vertCast, hx'', hy'',
              dist_parallel_intern_ne (A.replace H) j k hjk x'' y'']
            have hrhs := dist_parallel_intern_ne A j k hjk x' y'
            change Dist.dist (parallelBranchHom A j (.intern x'))
                (parallelBranchHom A k (.intern y')) = _ at hrhs
            rw [hrhs]
            have hlx : (A.replace H).level (.intern x'') = A.level (.intern x') * H.height := by
              rw [← hx'']; exact level_replaceLeftVert A H (.intern x')
            have hly : (A.replace H).level (.intern y'') = A.level (.intern y') * H.height := by
              rw [← hy'']; exact level_replaceLeftVert A H (.intern y')
            rw [hlx, hly, height_replace, ← Nat.add_mul, ← Nat.sub_mul, ← Nat.sub_mul,
              ← Nat.add_mul]
            rcases le_total (A.level (.intern x') + A.level (.intern y'))
                ((A.height - A.level (.intern x')) + (A.height - A.level (.intern y'))) with
              hmin | hmin
            · rw [min_eq_left hmin, min_eq_left (Nat.mul_le_mul_right H.height hmin)]
              push_cast; rfl
            · rw [min_eq_right hmin, min_eq_right (Nat.mul_le_mul_right H.height hmin)]
              push_cast; rfl

/-- Predicate characterizing canonical edge-copy maps `H.Vert → (G.replace H).Vert` produced by
replacing a single edge of `G` with `H`. -/
def IsEdgeCopyMap : (G H : BundleGraph) → (H.Vert → (G.replace H).Vert) → Prop
  | edge, H, φ => φ = vertCast (edge_replace H).symm
  | series A B, H, φ =>
      (∃ ψ : H.Vert → (A.replace H).Vert, IsEdgeCopyMap A H ψ ∧
        φ = vertCast (series_replace A B H).symm ∘
          seriesLeftHom (A.replace H) (B.replace H) ∘ ψ) ∨
      (∃ ψ : H.Vert → (B.replace H).Vert, IsEdgeCopyMap B H ψ ∧
        φ = vertCast (series_replace A B H).symm ∘
          seriesRightHom (A.replace H) (B.replace H) ∘ ψ)
  | parallel A, H, φ =>
      ∃ (n : ℕ) (ψ : H.Vert → (A.replace H).Vert), IsEdgeCopyMap A H ψ ∧
        φ = vertCast (parallel_replace A H).symm ∘ parallelBranchHom (A.replace H) n ∘ ψ

/-- Characterization of canonical edge-copy maps into `edge.replace H`. -/
@[simp]
theorem isEdgeCopyMap_edge_iff (H : BundleGraph) (φ : H.Vert → (edge.replace H).Vert) :
    IsEdgeCopyMap edge H φ ↔ φ = fun u ↦ (edge_replace H).symm ▸ u :=
  Iff.rfl

/-- Characterization of canonical edge-copy maps into `(series A B).replace H`. -/
@[simp]
theorem isEdgeCopyMap_series_iff (A B H : BundleGraph)
    (φ : H.Vert → ((series A B).replace H).Vert) :
    IsEdgeCopyMap (series A B) H φ ↔
      (∃ ψ : H.Vert → (A.replace H).Vert, IsEdgeCopyMap A H ψ ∧
        φ = fun u ↦ (series_replace A B H).symm ▸
          seriesLeftHom (A.replace H) (B.replace H) (ψ u)) ∨
      (∃ ψ : H.Vert → (B.replace H).Vert, IsEdgeCopyMap B H ψ ∧
        φ = fun u ↦ (series_replace A B H).symm ▸
          seriesRightHom (A.replace H) (B.replace H) (ψ u)) :=
  Iff.rfl

/-- Characterization of canonical edge-copy maps into `(parallel A).replace H`. -/
@[simp]
theorem isEdgeCopyMap_parallel_iff (A H : BundleGraph)
    (φ : H.Vert → ((parallel A).replace H).Vert) :
    IsEdgeCopyMap (parallel A) H φ ↔
      ∃ (n : ℕ) (ψ : H.Vert → (A.replace H).Vert), IsEdgeCopyMap A H ψ ∧
        φ = fun u ↦ (parallel_replace A H).symm ▸
          parallelBranchHom (A.replace H) n (ψ u) :=
  Iff.rfl

/-- Every canonical edge-copy map `H.Vert → (G.replace H).Vert` is a metric isometry. -/
theorem IsEdgeCopyMap.isometry :
    {G H : BundleGraph} → {φ : H.Vert → (G.replace H).Vert} →
      IsEdgeCopyMap G H φ → Isometry φ
  | edge, H, _, rfl => isometry_vertCast (edge_replace H).symm
  | series A B, H, _, Or.inl ⟨_, hψ, rfl⟩ =>
      (isometry_vertCast (series_replace A B H).symm).comp
        ((isometry_seriesLeftHom (A.replace H) (B.replace H)).comp (IsEdgeCopyMap.isometry hψ))
  | series A B, H, _, Or.inr ⟨_, hψ, rfl⟩ =>
      (isometry_vertCast (series_replace A B H).symm).comp
        ((isometry_seriesRightHom (A.replace H) (B.replace H)).comp (IsEdgeCopyMap.isometry hψ))
  | parallel A, H, _, ⟨n, _, hψ, rfl⟩ =>
      (isometry_vertCast (parallel_replace A H).symm).comp
        ((isometry_parallelBranchHom (A.replace H) n).comp (IsEdgeCopyMap.isometry hψ))

private lemma replaceLeftVert_adj_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (G : BundleGraph) → {H : BundleGraph} → (f : (G.replace H).Vert → X) → {L : ℝ} →
      (∀ φ : H.Vert → (G.replace H).Vert, IsEdgeCopyMap G H φ →
        ‖f (φ H.bot) - f (φ H.top)‖ ≤ L * (H.height : ℝ)) →
      ∀ {u v : G.Vert}, G.toSimpleGraph.Adj u v →
        ‖f (replaceLeftVert G H u) - f (replaceLeftVert G H v)‖ ≤ L * (H.height : ℝ)
  | edge, H, f, L, hcopy, u, v, huv => by
      have hφ := hcopy (vertCast (edge_replace H).symm) rfl
      rw [vertCast_bot (edge_replace H).symm, vertCast_top (edge_replace H).symm,
        ← replaceLeftVert_bot edge H, ← replaceLeftVert_top edge H] at hφ
      rcases (adj_edge_iff u v).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hφ
      · rw [norm_sub_rev]
        exact hφ
  | series A B, H, f, L, hcopy, u, v, huv => by
      rcases (adj_series_iff A B u v).mp huv with
        ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
      · let fA : (A.replace H).Vert → X :=
          f ∘ vertCast (series_replace A B H).symm ∘ seriesLeftHom (A.replace H) (B.replace H)
        have hcopyA : ∀ ψ : H.Vert → (A.replace H).Vert, IsEdgeCopyMap A H ψ →
            ‖fA (ψ H.bot) - fA (ψ H.top)‖ ≤ L * (H.height : ℝ) := fun ψ hψ ↦
          hcopy _ (Or.inl ⟨ψ, hψ, rfl⟩)
        rw [replaceLeftVert_seriesLeftHom, replaceLeftVert_seriesLeftHom]
        exact replaceLeftVert_adj_le A fA hcopyA hab
      · let fB : (B.replace H).Vert → X :=
          f ∘ vertCast (series_replace A B H).symm ∘ seriesRightHom (A.replace H) (B.replace H)
        have hcopyB : ∀ ψ : H.Vert → (B.replace H).Vert, IsEdgeCopyMap B H ψ →
            ‖fB (ψ H.bot) - fB (ψ H.top)‖ ≤ L * (H.height : ℝ) := fun ψ hψ ↦
          hcopy _ (Or.inr ⟨ψ, hψ, rfl⟩)
        rw [replaceLeftVert_seriesRightHom, replaceLeftVert_seriesRightHom]
        exact replaceLeftVert_adj_le B fB hcopyB hab
  | parallel A, H, f, L, hcopy, u, v, huv => by
      rcases (adj_parallel_iff A u v).mp huv with ⟨n, a, b, rfl, rfl, hab⟩
      let fA : (A.replace H).Vert → X :=
        f ∘ vertCast (parallel_replace A H).symm ∘ parallelBranchHom (A.replace H) n
      have hcopyA : ∀ ψ : H.Vert → (A.replace H).Vert, IsEdgeCopyMap A H ψ →
          ‖fA (ψ H.bot) - fA (ψ H.top)‖ ≤ L * (H.height : ℝ) := fun ψ hψ ↦
        hcopy _ ⟨n, ψ, hψ, rfl⟩
      rw [replaceLeftVert_parallelBranchHom, replaceLeftVert_parallelBranchHom]
      exact replaceLeftVert_adj_le A fA hcopyA hab

private lemma replaceLeftVert_walk_stretch {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G H : BundleGraph} (f : (G.replace H).Vert → X) {L : ℝ}
    (hcopy : ∀ φ : H.Vert → (G.replace H).Vert, IsEdgeCopyMap G H φ →
      ‖f (φ H.bot) - f (φ H.top)‖ ≤ L * (H.height : ℝ)) :
    ∀ {u v : G.Vert} (w : G.toSimpleGraph.Walk u v),
      ‖f (replaceLeftVert G H u) - f (replaceLeftVert G H v)‖ ≤
        L * (w.length : ℝ) * (H.height : ℝ)
  | _, _, .nil => by simp
  | a, c, @Walk.cons _ _ _ b _ hab w' => by
      have hstep := replaceLeftVert_adj_le G f hcopy hab
      have ih := replaceLeftVert_walk_stretch f hcopy w'
      have htri : ‖f (replaceLeftVert G H a) - f (replaceLeftVert G H c)‖ ≤
          ‖f (replaceLeftVert G H a) - f (replaceLeftVert G H b)‖ +
            ‖f (replaceLeftVert G H b) - f (replaceLeftVert G H c)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma replaceLeftVert_adj_stretch {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : BundleGraph) {H : BundleGraph} (f : (G.replace H).Vert → X) {L : ℝ}
    (hcopy : ∀ φ : H.Vert → (G.replace H).Vert, IsEdgeCopyMap G H φ →
      ‖f (φ H.bot) - f (φ H.top)‖ ≤ L * (H.height : ℝ)) (u v : G.Vert) :
    ‖f (replaceLeftVert G H u) - f (replaceLeftVert G H v)‖ ≤
      L * Dist.dist u v * (H.height : ℝ) := by
  obtain ⟨w, hw⟩ := G.connected.exists_walk_length_eq_dist u v
  rw [dist_eq, ← hw]
  exact replaceLeftVert_walk_stretch f hcopy w

private noncomputable def contractionFactor (G : BundleGraph) (δ : ℝ) : ℝ :=
  match G with
  | edge => 1
  | series A B =>
      @ite ℝ A.HasInternalBranching (Classical.propDecidable _)
        ((contractionFactor A δ * A.height + B.height) / (A.height + B.height))
        ((A.height + contractionFactor B δ * B.height) / (A.height + B.height))
  | parallel _ => (1 + δ)⁻¹

private lemma contractionFactor_series_of_left (A B : BundleGraph) (δ : ℝ)
    (hA : A.HasInternalBranching) :
    contractionFactor (series A B) δ =
      (contractionFactor A δ * A.height + B.height) / (A.height + B.height) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hA)

private lemma contractionFactor_series_of_not_left (A B : BundleGraph) (δ : ℝ)
    (hA : ¬ A.HasInternalBranching) :
    contractionFactor (series A B) δ =
      (A.height + contractionFactor B δ * B.height) / (A.height + B.height) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hA h)

private lemma contractionFactor_pos_and_lt_one {δ : ℝ} (hδ : 0 < δ) :
    (G : BundleGraph) → G.HasInternalBranching →
      0 < contractionFactor G δ ∧ contractionFactor G δ < 1
  | edge, hG => False.elim (not_hasInternalBranching_edge hG)
  | series A B, hG => by
      have hA_h : (0 : ℝ) < A.height := by exact_mod_cast A.height_pos
      have hB_h : (0 : ℝ) < B.height := by exact_mod_cast B.height_pos
      have hsum : (0 : ℝ) < A.height + B.height := add_pos hA_h hB_h
      by_cases hA : A.HasInternalBranching
      · obtain ⟨hc_pos, hc_lt⟩ := contractionFactor_pos_and_lt_one hδ A hA
        rw [contractionFactor_series_of_left A B δ hA]
        refine ⟨div_pos (add_pos (mul_pos hc_pos hA_h) hB_h) hsum, ?_⟩
        rw [div_lt_one hsum]
        nlinarith
      · have hB : B.HasInternalBranching :=
          (hasInternalBranching_series A B).mp hG |>.resolve_left hA
        obtain ⟨hc_pos, hc_lt⟩ := contractionFactor_pos_and_lt_one hδ B hB
        rw [contractionFactor_series_of_not_left A B δ hA]
        refine ⟨div_pos (add_pos hA_h (mul_pos hc_pos hB_h)) hsum, ?_⟩
        rw [div_lt_one hsum]
        nlinarith
  | parallel G₀, _ => by
      have hc_eq : contractionFactor (parallel G₀) δ = (1 + δ)⁻¹ := rfl
      rw [hc_eq]
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma poleStretch_replace_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    (hsep : ∀ x : X, ‖x‖ = 1 → ¬ ∃ seq : ℕ → X,
      (∀ k : ℕ, max ‖x + seq k‖ ‖x - seq k‖ ≤ 1 + δ) ∧
      (∀ j k : ℕ, j ≠ k → (1 / (4 * D)) ≤ ‖seq j - seq k‖)) :
    (G : BundleGraph) → G.HasInternalBranching → (H : BundleGraph) →
      (f : (G.replace H).Vert → X) →
      (∀ x y : (G.replace H).Vert,
        Dist.dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ D * Dist.dist x y) →
      ∀ {L : ℝ}, 0 < L →
        (∀ φ : H.Vert → (G.replace H).Vert, IsEdgeCopyMap G H φ →
          ‖f (φ H.bot) - f (φ H.top)‖ ≤ L * (H.height : ℝ)) →
        ‖f (G.replace H).bot - f (G.replace H).top‖ ≤
          contractionFactor G δ * L * ((G.replace H).height : ℝ)
  | edge, hG, _, _, _, _, _, _ => False.elim (not_hasInternalBranching_edge hG)
  | series A B, hG, H, f, hf, L, hL, hcopy => by
      let fA : (A.replace H).Vert → X :=
        f ∘ vertCast (series_replace A B H).symm ∘ seriesLeftHom (A.replace H) (B.replace H)
      let fB : (B.replace H).Vert → X :=
        f ∘ vertCast (series_replace A B H).symm ∘ seriesRightHom (A.replace H) (B.replace H)
      have hisoA : Isometry
          (vertCast (series_replace A B H).symm ∘ seriesLeftHom (A.replace H) (B.replace H)) :=
        (isometry_vertCast (series_replace A B H).symm).comp
          (isometry_seriesLeftHom (A.replace H) (B.replace H))
      have hisoB : Isometry
          (vertCast (series_replace A B H).symm ∘ seriesRightHom (A.replace H) (B.replace H)) :=
        (isometry_vertCast (series_replace A B H).symm).comp
          (isometry_seriesRightHom (A.replace H) (B.replace H))
      have hfA : ∀ x y : (A.replace H).Vert,
          Dist.dist x y ≤ ‖fA x - fA y‖ ∧ ‖fA x - fA y‖ ≤ D * Dist.dist x y := fun x y ↦ by
        have hxy := hf (vertCast (series_replace A B H).symm
            (seriesLeftHom (A.replace H) (B.replace H) x))
          (vertCast (series_replace A B H).symm
            (seriesLeftHom (A.replace H) (B.replace H) y))
        have hdist := hisoA.dist_eq x y
        dsimp only [Function.comp_apply] at hdist
        rw [hdist] at hxy
        exact hxy
      have hfB : ∀ x y : (B.replace H).Vert,
          Dist.dist x y ≤ ‖fB x - fB y‖ ∧ ‖fB x - fB y‖ ≤ D * Dist.dist x y := fun x y ↦ by
        have hxy := hf (vertCast (series_replace A B H).symm
            (seriesRightHom (A.replace H) (B.replace H) x))
          (vertCast (series_replace A B H).symm
            (seriesRightHom (A.replace H) (B.replace H) y))
        have hdist := hisoB.dist_eq x y
        dsimp only [Function.comp_apply] at hdist
        rw [hdist] at hxy
        exact hxy
      have hcopyA : ∀ ψ : H.Vert → (A.replace H).Vert, IsEdgeCopyMap A H ψ →
          ‖fA (ψ H.bot) - fA (ψ H.top)‖ ≤ L * (H.height : ℝ) := fun ψ hψ ↦
        hcopy _ (Or.inl ⟨ψ, hψ, rfl⟩)
      have hcopyB : ∀ ψ : H.Vert → (B.replace H).Vert, IsEdgeCopyMap B H ψ →
          ‖fB (ψ H.bot) - fB (ψ H.top)‖ ≤ L * (H.height : ℝ) := fun ψ hψ ↦
        hcopy _ (Or.inr ⟨ψ, hψ, rfl⟩)
      have hbot_eq : f ((series A B).replace H).bot = fA (A.replace H).bot := by
        dsimp only [fA, Function.comp_apply]
        rw [seriesLeftHom_bot, vertCast_bot]
      have htop_eq : f ((series A B).replace H).top = fB (B.replace H).top := by
        dsimp only [fB, Function.comp_apply]
        rw [seriesRightHom_top, vertCast_top]
      have hmid_eq : fA (A.replace H).top = fB (B.replace H).bot := by
        dsimp only [fA, fB, Function.comp_apply]
        rw [seriesLeftHom_top, seriesRightHom_bot]
      have htri : ‖f ((series A B).replace H).bot - f ((series A B).replace H).top‖ ≤
          ‖fA (A.replace H).bot - fA (A.replace H).top‖ +
            ‖fB (B.replace H).bot - fB (B.replace H).top‖ := by
        rw [hbot_eq, htop_eq, ← hmid_eq]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hstretchA : ‖fA (A.replace H).bot - fA (A.replace H).top‖ ≤
          L * (A.height : ℝ) * (H.height : ℝ) := by
        simpa [replaceLeftVert_bot, replaceLeftVert_top, dist_bot_top] using
          replaceLeftVert_adj_stretch A fA hcopyA A.bot A.top
      have hstretchB : ‖fB (B.replace H).bot - fB (B.replace H).top‖ ≤
          L * (B.height : ℝ) * (H.height : ℝ) := by
        simpa [replaceLeftVert_bot, replaceLeftVert_top, dist_bot_top] using
          replaceLeftVert_adj_stretch B fB hcopyB B.bot B.top
      have hsum_pos : (0 : ℝ) < (A.height : ℝ) + (B.height : ℝ) := by
        have := A.height_pos; have := B.height_pos; positivity
      by_cases hA : A.HasInternalBranching
      · have ihA := poleStretch_replace_le hD hδ hsep A hA H fA hfA hL hcopyA
        rw [height_replace] at ihA
        rw [contractionFactor_series_of_left A B δ hA, height_replace, height_series,
          Nat.cast_mul, Nat.cast_add]
        have hcalc : contractionFactor A δ * L * ((A.height * H.height : ℕ) : ℝ) +
            L * (B.height : ℝ) * (H.height : ℝ) =
            ((contractionFactor A δ * A.height + B.height) / (A.height + B.height)) * L *
              (((A.height : ℝ) + B.height) * H.height) := by
          rw [Nat.cast_mul]
          field_simp
        nlinarith [ihA, hstretchB, htri]
      · have hB : B.HasInternalBranching :=
          (hasInternalBranching_series A B).mp hG |>.resolve_left hA
        have ihB := poleStretch_replace_le hD hδ hsep B hB H fB hfB hL hcopyB
        rw [height_replace] at ihB
        rw [contractionFactor_series_of_not_left A B δ hA, height_replace, height_series,
          Nat.cast_mul, Nat.cast_add]
        have hcalc : L * (A.height : ℝ) * (H.height : ℝ) +
            contractionFactor B δ * L * ((B.height * H.height : ℕ) : ℝ) =
            ((A.height + contractionFactor B δ * B.height) / (A.height + B.height)) * L *
              (((A.height : ℝ) + B.height) * H.height) := by
          rw [Nat.cast_mul]
          field_simp
        nlinarith [hstretchA, ihB, htri]
  | parallel G₀, hG, H, f, hf, L, hL, hcopy => by
      have hh₀ : 2 ≤ G₀.height := (hasInternalBranching_parallel G₀).mp hG
      let h₀ : ℕ := G₀.height
      let m : ℕ := h₀ / 2
      have hm_ge : 1 ≤ m := by omega
      have hm_le : m ≤ h₀ := by omega
      have h2m : 2 * m ≤ h₀ := by omega
      have h3m : h₀ ≤ 3 * m := by omega
      let θ : ℝ := (m : ℝ) / (h₀ : ℝ)
      have hh₀_pos : (0 : ℝ) < (h₀ : ℝ) := by exact_mod_cast G₀.height_pos
      have hθ_lo : (1 / 3 : ℝ) ≤ θ := by
        dsimp only [θ]
        rw [div_le_div_iff₀ (by norm_num) hh₀_pos]
        have h3mR : (h₀ : ℝ) ≤ ((3 * m : ℕ) : ℝ) := Nat.cast_le.mpr h3m
        push_cast at h3mR
        linarith
      have hθ_hi : θ ≤ 1 / 2 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ hh₀_pos (by norm_num)]
        have h2mR : ((2 * m : ℕ) : ℝ) ≤ (h₀ : ℝ) := Nat.cast_le.mpr h2m
        push_cast at h2mR
        linarith
      let v₀ : G₀.Vert := G₀.poleWalk.getVert m
      have hv₀_lev : G₀.level v₀ = m := G₀.level_poleWalk_getVert hm_le
      have hv₀_ne_bot : v₀ ≠ G₀.bot := by
        intro hbot
        rw [hbot, level_bot] at hv₀_lev
        omega
      have hv₀_ne_top : v₀ ≠ G₀.top := by
        intro htop
        rw [htop, level_top] at hv₀_lev
        change h₀ = m at hv₀_lev
        omega
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G₀.InternalVert, v₀ = .intern x₀ := by
        cases hval : v₀ with
        | bot => exact absurd (hval.trans (bot_eq _).symm) hv₀_ne_bot
        | top => exact absurd (hval.trans (top_eq _).symm) hv₀_ne_top
        | intern x₀ => exact ⟨x₀, rfl⟩
      let z : ℕ → ((parallel G₀).replace H).Vert :=
        fun k ↦ replaceLeftVert (parallel G₀) H (parallelBranchHom G₀ k v₀)
      let y : ℕ → X := fun k ↦ f (z k)
      let a : X := f ((parallel G₀).replace H).bot
      let b : X := f ((parallel G₀).replace H).top
      let d : ℝ := (((parallel G₀).replace H).height : ℝ)
      have hd_eq : d = (h₀ : ℝ) * (H.height : ℝ) := by
        dsimp only [d, h₀]
        rw [height_replace, height_parallel, Nat.cast_mul]
      have hd_pos : 0 < d := by
        dsimp only [d]
        exact_mod_cast ((parallel G₀).replace H).height_pos
      have hba_bounds := hf ((parallel G₀).replace H).top ((parallel G₀).replace H).bot
      rw [_root_.dist_comm, dist_bot_top] at hba_bounds
      have hy_sep : ∀ j k : ℕ, j ≠ k → 2 * θ * d ≤ ‖y j - y k‖ := fun j k hjk ↦ by
        have hlo := (hf (z j) (z k)).1
        have hdist_z : Dist.dist (z j) (z k) = 2 * θ * d := by
          dsimp only [z]
          rw [dist_replaceLeftVert, hx₀, dist_parallel_intern_ne G₀ j k hjk x₀ x₀, ← hx₀, hv₀_lev]
          have hmin : min (m + m) ((h₀ - m) + (h₀ - m)) = 2 * m := by omega
          rw [hmin, Nat.cast_mul, Nat.cast_ofNat, hd_eq]
          dsimp only [θ]
          field_simp
        linarith
      have hy_ends : ∀ k : ℕ, ‖y k - a‖ ≤ θ * L * d ∧ ‖b - y k‖ ≤ (1 - θ) * L * d := fun k ↦ by
        have hstretch := replaceLeftVert_adj_stretch (parallel G₀) f hcopy
        constructor
        · have h1 := hstretch (parallelBranchHom G₀ k v₀) (parallel G₀).bot
          rw [replaceLeftVert_bot, _root_.dist_comm, dist_bot_right, level_parallelBranchHom,
            hv₀_lev] at h1
          have hcalc : L * (m : ℝ) * (H.height : ℝ) = θ * L * d := by
            rw [hd_eq]; dsimp only [θ]; field_simp
          linarith
        · have h2 := hstretch (parallelBranchHom G₀ k v₀) (parallel G₀).top
          rw [replaceLeftVert_top, norm_sub_rev, dist_eq, simpleGraph_dist_top_left,
            level_parallelBranchHom, height_parallel, hv₀_lev, Nat.cast_sub hm_le] at h2
          have hcalc : L * ((h₀ : ℝ) - (m : ℝ)) * (H.height : ℝ) = (1 - θ) * L * d := by
            rw [hd_eq]; dsimp only [θ]; field_simp
          linarith
      have hba_le := AsymptoticConvexity.asymmetric_midpoint_contraction hD hδ hsep hθ_lo hθ_hi
        hd_pos hL hba_bounds.1 hba_bounds.2 hy_sep hy_ends
      have hc_eq : contractionFactor (parallel G₀) δ = (1 + δ)⁻¹ := rfl
      rw [hc_eq, norm_sub_rev]
      exact hba_le

private lemma isEdgeCopyMap_congr_left {G₁ G₂ H : BundleGraph} (h : G₁ = G₂)
    {φ : H.Vert → (G₁.replace H).Vert} (hφ : IsEdgeCopyMap G₁ H φ) :
    IsEdgeCopyMap G₂ H (vertCast (congrArg (·.replace H) h) ∘ φ) := by
  subst h
  exact hφ

private lemma isEdgeCopyMap_congr_right {A H₁ H₂ : BundleGraph} (h : H₁ = H₂)
    {ψ : H₂.Vert → (A.replace H₂).Vert} (hψ : IsEdgeCopyMap A H₂ ψ) :
    IsEdgeCopyMap A H₁ (vertCast (congrArg (A.replace ·) h.symm) ∘ ψ ∘ vertCast h) := by
  subst h
  exact hψ

private lemma isEdgeCopyMap_comp_replace :
    (A : BundleGraph) → {G H : BundleGraph} →
      {ψ : (G.replace H).Vert → (A.replace (G.replace H)).Vert} →
      {φ : H.Vert → (G.replace H).Vert} →
      IsEdgeCopyMap A (G.replace H) ψ → IsEdgeCopyMap G H φ →
      IsEdgeCopyMap (A.replace G) H (vertCast (replace_assoc A G H).symm ∘ ψ ∘ φ)
  | edge, G, H, _, φ, rfl, hφ => by
      have hcongr := isEdgeCopyMap_congr_left (edge_replace G).symm hφ
      have heq : vertCast (replace_assoc edge G H).symm ∘
          vertCast (edge_replace (G.replace H)).symm ∘ φ =
          vertCast (congrArg (·.replace H) (edge_replace G).symm) ∘ φ := by
        rw [← Function.comp_assoc, vertCast_comp]
      rwa [heq]
  | series A₁ A₂, G, H, _, φ, Or.inl ⟨ψ₁, hψ₁, rfl⟩, hφ => by
      have ih := isEdgeCopyMap_comp_replace A₁ hψ₁ hφ
      have hleft : IsEdgeCopyMap (series (A₁.replace G) (A₂.replace G)) H
          (vertCast (series_replace (A₁.replace G) (A₂.replace G) H).symm ∘
            seriesLeftHom ((A₁.replace G).replace H) ((A₂.replace G).replace H) ∘
            (vertCast (replace_assoc A₁ G H).symm ∘ ψ₁ ∘ φ)) :=
        Or.inl ⟨_, ih, rfl⟩
      have hres := isEdgeCopyMap_congr_left (series_replace A₁ A₂ G).symm hleft
      have heq : vertCast (congrArg (·.replace H) (series_replace A₁ A₂ G).symm) ∘
          vertCast (series_replace (A₁.replace G) (A₂.replace G) H).symm ∘
          seriesLeftHom ((A₁.replace G).replace H) ((A₂.replace G).replace H) ∘
          vertCast (replace_assoc A₁ G H).symm ∘ ψ₁ ∘ φ =
          vertCast (replace_assoc (series A₁ A₂) G H).symm ∘
          (vertCast (series_replace A₁ A₂ (G.replace H)).symm ∘
          seriesLeftHom (A₁.replace (G.replace H)) (A₂.replace (G.replace H)) ∘ ψ₁) ∘ φ := by
        simp only [Function.comp_assoc]
        rw [vertCast_comp_apply,
          ← vertCast_seriesLeftHom_apply (replace_assoc A₁ G H).symm
            (replace_assoc A₂ G H).symm,
          vertCast_comp_apply, vertCast_comp_apply]
      rwa [← heq]
  | series A₁ A₂, G, H, _, φ, Or.inr ⟨ψ₂, hψ₂, rfl⟩, hφ => by
      have ih := isEdgeCopyMap_comp_replace A₂ hψ₂ hφ
      have hright : IsEdgeCopyMap (series (A₁.replace G) (A₂.replace G)) H
          (vertCast (series_replace (A₁.replace G) (A₂.replace G) H).symm ∘
            seriesRightHom ((A₁.replace G).replace H) ((A₂.replace G).replace H) ∘
            (vertCast (replace_assoc A₂ G H).symm ∘ ψ₂ ∘ φ)) :=
        Or.inr ⟨_, ih, rfl⟩
      have hres := isEdgeCopyMap_congr_left (series_replace A₁ A₂ G).symm hright
      have heq : vertCast (congrArg (·.replace H) (series_replace A₁ A₂ G).symm) ∘
          vertCast (series_replace (A₁.replace G) (A₂.replace G) H).symm ∘
          seriesRightHom ((A₁.replace G).replace H) ((A₂.replace G).replace H) ∘
          vertCast (replace_assoc A₂ G H).symm ∘ ψ₂ ∘ φ =
          vertCast (replace_assoc (series A₁ A₂) G H).symm ∘
          (vertCast (series_replace A₁ A₂ (G.replace H)).symm ∘
          seriesRightHom (A₁.replace (G.replace H)) (A₂.replace (G.replace H)) ∘ ψ₂) ∘ φ := by
        simp only [Function.comp_assoc]
        rw [vertCast_comp_apply,
          ← vertCast_seriesRightHom_apply (replace_assoc A₁ G H).symm
            (replace_assoc A₂ G H).symm,
          vertCast_comp_apply, vertCast_comp_apply]
      rwa [← heq]
  | parallel A₀, G, H, _, φ, ⟨n, ψ₀, hψ₀, rfl⟩, hφ => by
      have ih := isEdgeCopyMap_comp_replace A₀ hψ₀ hφ
      have hpar : IsEdgeCopyMap (parallel (A₀.replace G)) H
          (vertCast (parallel_replace (A₀.replace G) H).symm ∘
            parallelBranchHom ((A₀.replace G).replace H) n ∘
            (vertCast (replace_assoc A₀ G H).symm ∘ ψ₀ ∘ φ)) :=
        ⟨n, _, ih, rfl⟩
      have hres := isEdgeCopyMap_congr_left (parallel_replace A₀ G).symm hpar
      have heq : vertCast (congrArg (·.replace H) (parallel_replace A₀ G).symm) ∘
          vertCast (parallel_replace (A₀.replace G) H).symm ∘
          parallelBranchHom ((A₀.replace G).replace H) n ∘
          vertCast (replace_assoc A₀ G H).symm ∘ ψ₀ ∘ φ =
          vertCast (replace_assoc (parallel A₀) G H).symm ∘
          (vertCast (parallel_replace A₀ (G.replace H)).symm ∘
          parallelBranchHom (A₀.replace (G.replace H)) n ∘ ψ₀) ∘ φ := by
        simp only [Function.comp_assoc]
        rw [vertCast_comp_apply,
          ← vertCast_parallelBranchHom_apply (replace_assoc A₀ G H).symm n,
          vertCast_comp_apply, vertCast_comp_apply]
      rwa [← heq]

/-- Decomposition of iterated bundle graphs: `G.iterated (b + 1 + k)` equals
`(G.iterated b).replace (G.iterated k)`. -/
theorem iterated_add_one_add (G : BundleGraph) (b : ℕ) :
    (k : ℕ) → G.iterated (b + 1 + k) = (G.iterated b).replace (G.iterated k)
  | 0 => by
      simpa using iterated_succ' G b
  | k + 1 => by
      have ih := iterated_add_one_add G b k
      rw [show b + 1 + (k + 1) = (b + 1 + k) + 1 by omega,
        iterated_succ' G (b + 1 + k), ih, iterated_succ' G k, replace_assoc]

private def iteratedPrefix (G : BundleGraph) : Option ℕ → BundleGraph
  | none => edge
  | some b => G.iterated b

private def iteratedPrefixShift : Option ℕ → ℕ
  | none => 0
  | some b => b + 1

private lemma iteratedPrefix_replace (G : BundleGraph) (o : Option ℕ) (k : ℕ) :
    (iteratedPrefix G o).replace (G.iterated k) = G.iterated (iteratedPrefixShift o + k) := by
  cases o with
  | none => simp [iteratedPrefix, iteratedPrefixShift]
  | some b => simpa [iteratedPrefix, iteratedPrefixShift] using (iterated_add_one_add G b k).symm

private lemma iteratedPrefix_replace_self (G : BundleGraph) (o : Option ℕ) :
    (iteratedPrefix G o).replace G = iteratedPrefix G (some (iteratedPrefixShift o)) := by
  cases o with
  | none => simp [iteratedPrefix, iteratedPrefixShift]
  | some b => simpa [iteratedPrefix, iteratedPrefixShift] using (iterated_succ' G b).symm

private lemma iterated_block_poleStretch_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : BundleGraph} (hG : G.HasInternalBranching) {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    (hsep : ∀ x : X, ‖x‖ = 1 → ¬ ∃ seq : ℕ → X,
      (∀ k : ℕ, max ‖x + seq k‖ ‖x - seq k‖ ≤ 1 + δ) ∧
      (∀ j k : ℕ, j ≠ k → (1 / (4 * D)) ≤ ‖seq j - seq k‖)) :
    (k : ℕ) → ∀ {n : ℕ} (f : (G.iterated n).Vert → X),
      (∀ x y : (G.iterated n).Vert,
        Dist.dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ D * Dist.dist x y) →
      ∀ (o : Option ℕ) (hn : iteratedPrefixShift o + k = n)
        (ψ : (G.iterated k).Vert → ((iteratedPrefix G o).replace (G.iterated k)).Vert),
        IsEdgeCopyMap (iteratedPrefix G o) (G.iterated k) ψ →
        ‖f (vertCast ((iteratedPrefix_replace G o k).trans (congrArg G.iterated hn))
              (ψ (G.iterated k).bot)) -
          f (vertCast ((iteratedPrefix_replace G o k).trans (congrArg G.iterated hn))
              (ψ (G.iterated k).top))‖ ≤
          (contractionFactor G δ) ^ (k + 1) * D * ((G.iterated k).height : ℝ)
  | 0, n, f, hf, o, hn, ψ, hψ => by
      have h0 : G.replace edge = G.iterated 0 := (replace_edge G).trans (iterated_zero G).symm
      have hn' : (iteratedPrefix G o).replace (G.iterated 0) = G.iterated n :=
        (iteratedPrefix_replace G o 0).trans (congrArg G.iterated hn)
      let f0 : (G.replace edge).Vert → X := f ∘ vertCast hn' ∘ ψ ∘ vertCast h0
      have hiso0 : Isometry (vertCast hn' ∘ ψ ∘ vertCast h0) :=
        (isometry_vertCast hn').comp ((IsEdgeCopyMap.isometry hψ).comp (isometry_vertCast h0))
      have hf0 : ∀ x y : (G.replace edge).Vert,
          Dist.dist x y ≤ ‖f0 x - f0 y‖ ∧ ‖f0 x - f0 y‖ ≤ D * Dist.dist x y := fun x y ↦ by
        have hxy := hf (vertCast hn' (ψ (vertCast h0 x))) (vertCast hn' (ψ (vertCast h0 y)))
        have hdist := hiso0.dist_eq x y
        dsimp only [Function.comp_apply] at hdist
        rw [hdist] at hxy
        exact hxy
      have hcopy0 : ∀ φ : edge.Vert → (G.replace edge).Vert, IsEdgeCopyMap G edge φ →
          ‖f0 (φ edge.bot) - f0 (φ edge.top)‖ ≤ D * (edge.height : ℝ) := fun φ hφ ↦ by
        have hdist : Dist.dist (φ edge.bot) (φ edge.top) = (edge.height : ℝ) := by
          rw [(IsEdgeCopyMap.isometry hφ).dist_eq, dist_bot_top]
        simpa [hdist] using (hf0 (φ edge.bot) (φ edge.top)).2
      have hD_pos : 0 < D := by linarith
      have hstretch := poleStretch_replace_le hD hδ hsep G hG edge f0 hf0 hD_pos hcopy0
      have hbot : f0 (G.replace edge).bot = f (vertCast hn' (ψ (G.iterated 0).bot)) := by
        dsimp only [f0, Function.comp_apply]; rw [vertCast_bot h0]
      have htop : f0 (G.replace edge).top = f (vertCast hn' (ψ (G.iterated 0).top)) := by
        dsimp only [f0, Function.comp_apply]; rw [vertCast_top h0]
      rw [hbot, htop, congrArg BundleGraph.height h0] at hstretch
      simpa [pow_one] using hstretch
  | k + 1, n, f, hf, o, hn, ψ, hψ => by
      have hk1 : G.replace (G.iterated k) = G.iterated (k + 1) := (iterated_succ G k).symm
      have hn' : (iteratedPrefix G o).replace (G.iterated (k + 1)) = G.iterated n :=
        (iteratedPrefix_replace G o (k + 1)).trans (congrArg G.iterated hn)
      let fk : (G.replace (G.iterated k)).Vert → X := f ∘ vertCast hn' ∘ ψ ∘ vertCast hk1
      have hisok : Isometry (vertCast hn' ∘ ψ ∘ vertCast hk1) :=
        (isometry_vertCast hn').comp ((IsEdgeCopyMap.isometry hψ).comp (isometry_vertCast hk1))
      have hfk : ∀ x y : (G.replace (G.iterated k)).Vert,
          Dist.dist x y ≤ ‖fk x - fk y‖ ∧ ‖fk x - fk y‖ ≤ D * Dist.dist x y := fun x y ↦ by
        have hxy := hf (vertCast hn' (ψ (vertCast hk1 x))) (vertCast hn' (ψ (vertCast hk1 y)))
        have hdist := hisok.dist_eq x y
        dsimp only [Function.comp_apply] at hdist
        rw [hdist] at hxy
        exact hxy
      have hcopyk : ∀ φ : (G.iterated k).Vert → (G.replace (G.iterated k)).Vert,
          IsEdgeCopyMap G (G.iterated k) φ →
          ‖fk (φ (G.iterated k).bot) - fk (φ (G.iterated k).top)‖ ≤
            (contractionFactor G δ) ^ (k + 1) * D * ((G.iterated k).height : ℝ) := by
        intro φ hφ
        let ψ₀ : (G.replace (G.iterated k)).Vert →
            ((iteratedPrefix G o).replace (G.replace (G.iterated k))).Vert :=
          vertCast (congrArg ((iteratedPrefix G o).replace ·) hk1.symm) ∘ ψ ∘ vertCast hk1
        have hψ₀ : IsEdgeCopyMap (iteratedPrefix G o) (G.replace (G.iterated k)) ψ₀ :=
          isEdgeCopyMap_congr_right hk1 hψ
        let ψ_next : (G.iterated k).Vert →
            ((iteratedPrefix G (some (iteratedPrefixShift o))).replace (G.iterated k)).Vert :=
          vertCast (congrArg (·.replace (G.iterated k)) (iteratedPrefix_replace_self G o)) ∘
            (vertCast (replace_assoc (iteratedPrefix G o) G (G.iterated k)).symm ∘ ψ₀ ∘ φ)
        have hψ_next :
            IsEdgeCopyMap (iteratedPrefix G (some (iteratedPrefixShift o))) (G.iterated k) ψ_next :=
          isEdgeCopyMap_congr_left (iteratedPrefix_replace_self G o)
            (isEdgeCopyMap_comp_replace (iteratedPrefix G o) hψ₀ hφ)
        have hn_next : iteratedPrefixShift (some (iteratedPrefixShift o)) + k = n := by
          dsimp only [iteratedPrefixShift] at hn ⊢; omega
        have ih := iterated_block_poleStretch_le hG hD hδ hsep k f hf
          (some (iteratedPrefixShift o)) hn_next ψ_next hψ_next
        have heq_apply : ∀ u : (G.iterated k).Vert,
            vertCast ((iteratedPrefix_replace G (some (iteratedPrefixShift o)) k).trans
                (congrArg G.iterated hn_next)) (ψ_next u) =
              vertCast hn' (ψ (vertCast hk1 (φ u))) := by
          intro u
          dsimp only [ψ_next, ψ₀, Function.comp_apply]
          rw [vertCast_vertCast_apply, vertCast_vertCast_apply, vertCast_vertCast_apply]
        simpa [fk, heq_apply] using ih
      obtain ⟨hc_pos, _⟩ := contractionFactor_pos_and_lt_one hδ G hG
      have hL_pos : 0 < (contractionFactor G δ) ^ (k + 1) * D :=
        mul_pos (pow_pos hc_pos _) (by linarith)
      have hstretch := poleStretch_replace_le hD hδ hsep G hG (G.iterated k) fk hfk hL_pos hcopyk
      have hbot : fk (G.replace (G.iterated k)).bot =
          f (vertCast hn' (ψ (G.iterated (k + 1)).bot)) := by
        dsimp only [fk, Function.comp_apply]; rw [vertCast_bot hk1]
      have htop : fk (G.replace (G.iterated k)).top =
          f (vertCast hn' (ψ (G.iterated (k + 1)).top)) := by
        dsimp only [fk, Function.comp_apply]; rw [vertCast_top hk1]
      rw [hbot, htop, congrArg BundleGraph.height hk1] at hstretch
      simpa [pow_succ', mul_assoc] using hstretch

/-- No real `AMUC` normed space can admit uniformly bounded bi-Lipschitz embeddings of all
iterates `(G.iterated n)` of a non-trivial countably branching bundle graph `G`. -/
theorem not_forall_biLipschitzDistortion_iterated_of_isAMUC {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : AsymptoticConvexity.IsAMUC ℝ X) (G : SimpleGraph.BundleGraph)
    (hG : G.IsNonTrivial) (D : ℝ) :
    ¬ ∀ n : ℕ, ∃ f : (G.iterated n).Vert → X, Metric.IsBiLipschitzDistortion D f := by
  intro hall
  obtain ⟨f₀, hf₀⟩ := hall 0
  have hD : 1 ≤ D := hf₀.one_le
  have hε : 0 < (1 / (4 * D) : ℝ) := by positivity
  obtain ⟨δ, hδ, hsep⟩ := AsymptoticConvexity.IsAMUC.exists_midpoint_separation_bound hX hε
  have hG_branch : G.HasInternalBranching := isNonTrivial_iff_hasInternalBranching.mp hG
  obtain ⟨hc_pos, hc_lt⟩ := contractionFactor_pos_and_lt_one hδ G hG_branch
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (contractionFactor G δ * D))
    hc_lt
  obtain ⟨fn, hfn⟩ := hall n
  obtain ⟨g, hg⟩ := hfn.exists_normalized
  have hg' : ∀ x y : (G.iterated n).Vert,
      Dist.dist x y ≤ ‖g x - g y‖ ∧ ‖g x - g y‖ ≤ D * Dist.dist x y := fun x y ↦ by
    simpa [dist_eq_norm] using hg x y
  have hψ : IsEdgeCopyMap (iteratedPrefix G none) (G.iterated n)
      (vertCast (edge_replace (G.iterated n)).symm) := rfl
  have hn_none : iteratedPrefixShift none + n = n := zero_add n
  have hstretch := iterated_block_poleStretch_le hG_branch hD hδ hsep n g hg' none
    hn_none (vertCast (edge_replace (G.iterated n)).symm) hψ
  have hbot_cast : vertCast ((iteratedPrefix_replace G none n).trans (congrArg G.iterated hn_none))
      (vertCast (edge_replace (G.iterated n)).symm (G.iterated n).bot) = (G.iterated n).bot :=
    vertCast_vertCast_apply (G₁ := G.iterated n) (G₂ := edge.replace (G.iterated n))
      (G₃ := G.iterated n) (edge_replace (G.iterated n)).symm
      ((iteratedPrefix_replace G none n).trans (congrArg G.iterated hn_none))
      (G.iterated n).bot
  have htop_cast : vertCast ((iteratedPrefix_replace G none n).trans (congrArg G.iterated hn_none))
      (vertCast (edge_replace (G.iterated n)).symm (G.iterated n).top) = (G.iterated n).top :=
    vertCast_vertCast_apply (G₁ := G.iterated n) (G₂ := edge.replace (G.iterated n))
      (G₃ := G.iterated n) (edge_replace (G.iterated n)).symm
      ((iteratedPrefix_replace G none n).trans (congrArg G.iterated hn_none))
      (G.iterated n).top
  rw [hbot_cast, htop_cast] at hstretch
  have hbot_top_lo : ((G.iterated n).height : ℝ) ≤
      ‖g (G.iterated n).bot - g (G.iterated n).top‖ := by
    simpa [dist_bot_top] using (hg' (G.iterated n).bot (G.iterated n).top).1
  have hh_pos : (0 : ℝ) < ((G.iterated n).height : ℝ) := by
    exact_mod_cast (G.iterated n).height_pos
  have hcontr : 1 ≤ (contractionFactor G δ) ^ (n + 1) * D := by
    nlinarith [hbot_top_lo, hstretch]
  have hlt : (contractionFactor G δ) ^ (n + 1) * D < 1 := by
    have hcD : 0 < contractionFactor G δ * D := by positivity
    calc
      (contractionFactor G δ) ^ (n + 1) * D =
        (contractionFactor G δ) ^ n * (contractionFactor G δ * D) := by
          rw [pow_succ]; ring
      _ < (1 / (contractionFactor G δ * D)) * (contractionFactor G δ * D) :=
          mul_lt_mul_of_pos_right hn hcD
      _ = 1 := by field_simp
  linarith

end BundleGraph

end SimpleGraph
