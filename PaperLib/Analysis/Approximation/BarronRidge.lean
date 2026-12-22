module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.MeasureTheory.Function.CurveAction.Polygonal

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Maurey–Barron Convex-Hull Rates and ReLU Ridge Approximation

Develops dimension-free Hilbert-space convex-hull approximation rates (the Maurey–Jones–Barron
theorem), scalar ReLU (`Real.relu`, bridged to `TauCeti.Neuromanifold.reluActivation`), shallow
ReLU ridge networks (`Real.reluRidgeNet`, `Real.reluNet1D`), explicit uniform-grid piecewise-linear
ReLU interpolation (`Real.reluInterp1D`, bridged to `TauCeti.polygonalInterpolation`) with sharp
$O(N^{-1})$ Lipschitz, $C^1$, and $L^2(\mu)$ rates, direct $O(N^{-1})$ approximation of finite
ridge superpositions, universal uniform approximation on compact subsets of arbitrary real inner
product spaces via exponential-ridge Stone–Weierstrass, and non-vacuity/sharpness witnesses.

## Main declarations

* Maurey–Jones–Barron (`InnerProductSpace`, `MeasureTheory`):
  `exists_avg_dist_sq_le_of_mem_convexHull`, `exists_avg_dist_le_sqrt_div_of_mem_convexHull`,
  `exists_avg_dist_le_div_sqrt_of_mem_convexHull`,
  `exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull`,
  `exists_avg_dist_sq_le_add_of_mem_closure_convexHull`,
  `exists_avg_dist_le_div_sqrt_of_lt_of_mem_closure_convexHull`,
  `exists_avg_dist_sq_le_of_mem_convexHull_L2`,
  `exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull_L2`.
* Scalar ReLU & networks (`Real`): `relu`, `relu_eq_reluActivation`, `abs_relu_sub_relu_le`,
  `lipschitzWith_relu`, `continuous_relu`, `relu_smul_of_nonneg`, `relu_sub_relu_neg`,
  `relu_add_relu_neg`, `reluRidgeNet`, `reluNet1D`, `reluNet1D_eq_reluRidgeNet`,
  `reluRidgeNet_add`, `reluRidgeNet_smul`, `reluRidgeNet_sum`, `reluNet1D_comp_inner`.
* Uniform-grid `O(N⁻¹)` interpolation (`Real`): `gridKnot`, `gridSlope`, `gridSlopeDiff`,
  `reluInterp1D`, `reluInterp1D_eq_reluNet1D`, `reluInterp1D_eq_add_sum_Ico`,
  `reluInterp1D_eq_affine_on_cell`, `reluInterp1D_apply_gridKnot`,
  `reluInterp1D_eqOn_polygonalInterpolation`, `abs_sub_reluInterp1D_le_of_lipschitzOnWith`,
  `abs_sub_reluInterp1D_le_div_of_lipschitzOnWith`, `abs_sub_reluInterp1D_le_of_derivWithin_le`,
  `exists_bound_abs_sub_reluInterp1D_of_contDiffOn`,
  `integral_sq_sub_reluInterp1D_le_of_lipschitzOnWith`.
* Ridge superpositions & UAT (`Real`): `exists_reluRidgeNet_sum_abs_sub_le`,
  `exists_reluRidgeNet_sum_abs_sub_le_of_ball`, `exists_reluRidgeNet_sum_integral_sq_le`,
  `exists_reluRidgeNet_abs_sub_lt_of_isCompact`,
  `exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact`,
  `exists_reluRidgeNet_integral_sq_lt_of_isCompact`.
* Witnesses: `InnerProductSpace.maureyBarron_finTwo_sharp_witness`, `Real.reluInterp1D_sq_witness`,
  `Real.reluInterp1D_abs_sharp_witness`, `Real.not_exists_affine_abs_lt_half`,
  `Real.abs_eq_reluNet1D`.

## References

* Thiago Serra, Christian Tjandraatmadja, Srikumar Ramalingam, *Bounding and Counting Linear
  Regions of Deep Neural Networks*, arXiv:1711.02114 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### 1. Maurey–Jones–Barron Hilbert-Space Convex-Hull Theorem -/

namespace InnerProductSpace

section MaureyBarron
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_le_of_weighted_sum_le {ι : Type*} [Fintype ι] {w c : ι → ℝ} {M : ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hsum : ∑ i, w i * c i ≤ M) : ∃ i, c i ≤ M := by
  by_contra h; push Not at h
  have hpos : ∃ i₀, 0 < w i₀ := by
    by_contra h0; push Not at h0
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (hw₀ i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos
  have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (hw₀ i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
  linarith [show ∑ i, w i * M = M by rw [← Finset.sum_mul, hw₁, one_mul]]

private lemma sum_weighted_norm_sq_step {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → H}
    {f u : H} {b : ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hzb : ∀ i, ‖z i‖ ≤ b) (hf : ∑ i, w i • z i = f) :
    ∑ i, w i * ‖u + (f - z i)‖ ^ 2 ≤ ‖u‖ ^ 2 + (b ^ 2 - ‖f‖ ^ 2) := by
  have hexp : ∀ i, ‖u + (f - z i)‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, f - z i⟫ + (‖z i‖ ^ 2 - 2 * ⟪z i, f⟫ + ‖f‖ ^ 2) := fun i ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm f (z i)]; ring
  have hmean : ∑ i, w i • (f - z i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul, hf, sub_self]
  have hcross1 : ∑ i, w i * ⟪u, f - z i⟫ = 0 := by
    rw [show ∑ i, w i * ⟪u, f - z i⟫ = ⟪u, ∑ i, w i • (f - z i)⟫ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm,
      hmean, inner_zero_right]
  have hcross2 : ∑ i, w i * ⟪z i, f⟫ = ‖f‖ ^ 2 := by
    rw [show ∑ i, w i * ⟪z i, f⟫ = ⟪∑ i, w i • z i, f⟫ by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm,
      hf, real_inner_self_eq_norm_sq]
  have hsplit : ∑ i, w i * ‖u + (f - z i)‖ ^ 2 =
      (∑ i, w i) * ‖u‖ ^ 2 + 2 * (∑ i, w i * ⟪u, f - z i⟫) + (∑ i, w i * ‖z i‖ ^ 2) -
        2 * (∑ i, w i * ⟪z i, f⟫) + (∑ i, w i) * ‖f‖ ^ 2 := by
    simp_rw [hexp]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_le : ∑ i, w i * ‖z i‖ ^ 2 ≤ b ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (z i), hzb i]) (hzb i)) (hw₀ i)).trans_eq
      (by rw [← Finset.sum_mul, hw₁, one_mul])
  rw [hsplit, hw₁, hcross1, hcross2]; linarith

private lemma norm_le_of_mem_closure_convexHull {G : Set H} {b : ℝ} {f : H}
    (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ closure (convexHull ℝ G)) : ‖f‖ ≤ b := by
  have hsub : closure (convexHull ℝ G) ⊆ Metric.closedBall (0 : H) b := closure_minimal
    (convexHull_min (fun g hg ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hb g hg)
      (convex_closedBall 0 b)) Metric.isClosed_closedBall
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hf

private lemma exists_sum_norm_sq_le_of_convex_comb {G : Set H} {b : ℝ} {f : H}
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → H} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (hz : ∀ i, z i ∈ G) (hb : ∀ g ∈ G, ‖g‖ ≤ b)
    (hf : ∑ i, w i • z i = f) :
    ∀ k : ℕ, ∃ g : Fin k → H, (∀ i, g i ∈ G) ∧
      ‖(k : ℝ) • f - ∑ i : Fin k, g i‖ ^ 2 ≤ (k : ℝ) * (b ^ 2 - ‖f‖ ^ 2) := by
  intro k; induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨g, hgG, hgk⟩ := ih
    set u : H := (k : ℝ) • f - ∑ i : Fin k, g i
    obtain ⟨i₀, hi₀⟩ := exists_le_of_weighted_sum_le hw₀ hw₁
      (sum_weighted_norm_sq_step (u := u) hw₀ hw₁ (fun i ↦ hb (z i) (hz i)) hf)
    refine ⟨Fin.snoc g (z i₀), fun j ↦
      Fin.lastCases (by simpa using hz i₀) (fun j' ↦ by simpa using hgG j') j, ?_⟩
    rw [show ((k + 1 : ℕ) : ℝ) • f - ∑ j : Fin (k + 1), Fin.snoc g (z i₀) j = u + (f - z i₀) by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_succ,
        add_smul, one_smul, u]; abel]
    push_cast; linarith

/-- **Maurey–Jones–Barron theorem** (exact squared-norm form on `convexHull ℝ G`): if
`∀ g ∈ G, ‖g‖ ≤ b`, `f ∈ convexHull ℝ G`, and `0 < N`, then there exist `g : Fin N → H` in `G`
satisfying `‖f - N⁻¹ • ∑ i, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / N`. -/
theorem exists_avg_dist_sq_le_of_mem_convexHull {G : Set H} {b : ℝ} {f : H} {N : ℕ}
    (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ convexHull ℝ G) (hN : 0 < N) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / N := by
  classical
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := (mem_convexHull_iff_exists_fintype).mp hf
  obtain ⟨g, hgG, hbd⟩ := exists_sum_norm_sq_le_of_convex_comb hw₀ hw₁ hz hb hsum N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨g, hgG, ?_⟩
  rw [show f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i = (N : ℝ)⁻¹ • ((N : ℝ) • f - ∑ i : Fin N, g i) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos), mul_pow, inv_pow]
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [hNpos.ne'])

/-- **Maurey–Jones–Barron theorem** (sharp norm form on `convexHull ℝ G`):
`‖f - N⁻¹ • ∑ i, g i‖ ≤ Real.sqrt (b ^ 2 - ‖f‖ ^ 2) / Real.sqrt N`. -/
theorem exists_avg_dist_le_sqrt_div_of_mem_convexHull {G : Set H} {b : ℝ} {f : H} {N : ℕ}
    (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ convexHull ℝ G) (hN : 0 < N) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ Real.sqrt (b ^ 2 - ‖f‖ ^ 2) / Real.sqrt N := by
  obtain ⟨g, hgG, hsq⟩ := exists_avg_dist_sq_le_of_mem_convexHull hb hf hN
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div' _ (Nat.cast_nonneg N)] at h1
  exact ⟨g, hgG, h1⟩

/-- **Maurey–Jones–Barron theorem** (`b / √N` norm form on `convexHull ℝ G`). -/
theorem exists_avg_dist_le_div_sqrt_of_mem_convexHull {G : Set H} {b : ℝ} {f : H} {N : ℕ}
    (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ convexHull ℝ G) (hN : 0 < N) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ b / Real.sqrt N := by
  obtain ⟨g, hgG, hbd⟩ := exists_avg_dist_le_sqrt_div_of_mem_convexHull hb hf hN
  have hb0 : 0 ≤ b :=
    (norm_nonneg f).trans (norm_le_of_mem_closure_convexHull hb (subset_closure hf))
  have hsqrt : Real.sqrt (b ^ 2 - ‖f‖ ^ 2) ≤ b :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖f‖])).trans_eq (Real.sqrt_sq hb0)
  exact ⟨g, hgG, hbd.trans (div_le_div_of_nonneg_right hsqrt (Real.sqrt_nonneg _))⟩

/-- **Maurey–Jones–Barron theorem on `closure (convexHull ℝ G)`** (norm form with slack `ε > 0`). -/
theorem exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull {G : Set H} {b : ℝ} {f : H}
    {N : ℕ} {ε : ℝ} (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ closure (convexHull ℝ G))
    (hN : 0 < N) (hε : 0 < ε) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ b / Real.sqrt N + ε := by
  obtain ⟨h, hh_mem, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨g, hgG, hbd⟩ := exists_avg_dist_le_div_sqrt_of_mem_convexHull hb hh_mem hN
  rw [dist_eq_norm] at hdist
  have htri := norm_sub_le_norm_sub_add_norm_sub f h ((N : ℝ)⁻¹ • ∑ i : Fin N, g i)
  exact ⟨g, hgG, by linarith⟩

/-- **Maurey–Jones–Barron theorem on `closure (convexHull ℝ G)`** (squared-norm form with slack
`ε > 0`): `‖f - N⁻¹ • ∑ i, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / N + ε`. -/
theorem exists_avg_dist_sq_le_add_of_mem_closure_convexHull {G : Set H} {b : ℝ} {f : H}
    {N : ℕ} {ε : ℝ} (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ closure (convexHull ℝ G))
    (hN : 0 < N) (hε : 0 < ε) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / N + ε := by
  have hf_le : ‖f‖ ≤ b := norm_le_of_mem_closure_convexHull hb hf
  have hb0 : 0 ≤ b := (norm_nonneg f).trans hf_le
  set δ : ℝ := min 1 (ε / (2 + 4 * b))
  obtain ⟨h, hh_mem, hdist⟩ :=
    Metric.mem_closure_iff.mp hf δ (lt_min zero_lt_one (div_pos hε (by linarith)))
  obtain ⟨g, hgG, hsq⟩ := exists_avg_dist_sq_le_of_mem_convexHull hb hh_mem hN
  rw [dist_eq_norm] at hdist
  have hh_le : ‖h‖ ≤ b := norm_le_of_mem_closure_convexHull hb (subset_closure hh_mem)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have havg_le : ‖h - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ b := le_of_sq_le_sq
    (hsq.trans <| (div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖h‖]) hNpos.le).trans <|
      (div_le_div_of_nonneg_left (sq_nonneg b) zero_lt_one hN1).trans (by rw [div_one])) hb0
  have htri := norm_sub_le_norm_sub_add_norm_sub f h ((N : ℝ)⁻¹ • ∑ i : Fin N, g i)
  have hdiff_sq : ‖f‖ ^ 2 - ‖h‖ ^ 2 ≤ 2 * b * ‖f - h‖ := by
    have h1 := mul_le_mul_of_nonneg_right (norm_sub_norm_le f h)
      (add_nonneg (norm_nonneg f) (norm_nonneg h))
    have h2 := mul_le_mul_of_nonneg_left (show ‖f‖ + ‖h‖ ≤ 2 * b by linarith) (norm_nonneg (f - h))
    linarith [show ‖f‖ ^ 2 - ‖h‖ ^ 2 = (‖f‖ - ‖h‖) * (‖f‖ + ‖h‖) by ring]
  have hdiv_diff : (b ^ 2 - ‖h‖ ^ 2) / N - (b ^ 2 - ‖f‖ ^ 2) / N ≤ 2 * b * ‖f - h‖ := by
    rw [show (b ^ 2 - ‖h‖ ^ 2) / N - (b ^ 2 - ‖f‖ ^ 2) / N = (‖f‖ ^ 2 - ‖h‖ ^ 2) / N by ring]
    exact (div_le_div_of_nonneg_right hdiff_sq hNpos.le).trans <|
      (div_le_div_of_nonneg_left (by positivity) zero_lt_one hN1).trans (by rw [div_one])
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 + 4 * b) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact ⟨g, hgG, by nlinarith [norm_nonneg (f - h)]⟩

/-- **Maurey–Jones–Barron theorem on `closure (convexHull ℝ G)` with strict radius slack**: if
`b < c`, there exist `g : Fin N → H` in `G` with `‖f - N⁻¹ • ∑ i, g i‖ ≤ c / √N`. -/
theorem exists_avg_dist_le_div_sqrt_of_lt_of_mem_closure_convexHull {G : Set H} {b c : ℝ} {f : H}
    {N : ℕ} (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hbc : b < c) (hf : f ∈ closure (convexHull ℝ G))
    (hN : 0 < N) :
    ∃ g : Fin N → H, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ c / Real.sqrt N := by
  have hε : 0 < (c - b) / Real.sqrt N :=
    div_pos (sub_pos.mpr hbc) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  obtain ⟨g, hgG, hbd⟩ := exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull hb hf hN hε
  have hsum : b / Real.sqrt N + (c - b) / Real.sqrt N = c / Real.sqrt N := by rw [← add_div]; ring
  exact ⟨g, hgG, by linarith⟩

end MaureyBarron
end InnerProductSpace

namespace MeasureTheory
section MaureyBarronL2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **`L²(μ)` Maurey–Jones–Barron theorem** (convex hull, both `Lp` norm and integral forms). -/
theorem exists_avg_dist_sq_le_of_mem_convexHull_L2 {G : Set (Lp ℝ 2 μ)} {b : ℝ}
    {f : Lp ℝ 2 μ} {N : ℕ} (hb : ∀ g ∈ G, ‖g‖ ≤ b) (hf : f ∈ convexHull ℝ G) (hN : 0 < N) :
    ∃ g : Fin N → Lp ℝ 2 μ, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ^ 2 ≤ (b ^ 2 - ‖f‖ ^ 2) / N ∧
      ∫ x, ((f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i) x) ^ 2 ∂μ ≤ (b ^ 2 - ∫ x, (f x) ^ 2 ∂μ) / N := by
  obtain ⟨g, hgG, hbd⟩ := InnerProductSpace.exists_avg_dist_sq_le_of_mem_convexHull hb hf hN
  refine ⟨g, hgG, hbd, ?_⟩
  have hnorm_sq : ∀ u : Lp ℝ 2 μ, ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  rwa [← hnorm_sq, ← hnorm_sq]

/-- **`L²(μ)` Maurey–Jones–Barron theorem** (closure of convex hull). -/
theorem exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull_L2 {G : Set (Lp ℝ 2 μ)}
    {b : ℝ} {f : Lp ℝ 2 μ} {N : ℕ} {ε : ℝ} (hb : ∀ g ∈ G, ‖g‖ ≤ b)
    (hf : f ∈ closure (convexHull ℝ G)) (hN : 0 < N) (hε : 0 < ε) :
    ∃ g : Fin N → Lp ℝ 2 μ, (∀ i, g i ∈ G) ∧
      ‖f - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ≤ b / Real.sqrt N + ε :=
  InnerProductSpace.exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull hb hf hN hε
end MaureyBarronL2
end MeasureTheory

/-! ### 2. Scalar ReLU Activation and Shallow ReLU Ridge Networks -/

namespace Real

private lemma integral_sq_sub_le_of_ae_abs_le {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {K : Set α} {f g : α → ℝ} {C : ℝ}
    (hKm : MeasurableSet K) (hsupp : μ Kᶜ = 0) (hf : ContinuousOn f K) (hg : Continuous g)
    (hbd : ∀ x ∈ K, |f x - g x| ≤ C) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤ C ^ 2 * μ.real Set.univ := by
  have hae : ∀ᵐ x ∂μ, x ∈ K := MeasureTheory.ae_iff.mpr hsupp
  have hpt : ∀ᵐ x ∂μ, (f x - g x) ^ 2 ≤ C ^ 2 := by
    filter_upwards [hae] with x hx
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
  have hmeas_f : MeasureTheory.AEStronglyMeasurable f μ := by
    rw [← MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae]; exact hf.aestronglyMeasurable hKm
  have hmeas_sq := (continuous_pow 2).comp_aestronglyMeasurable
    (hmeas_f.sub hg.aestronglyMeasurable)
  have hint : MeasureTheory.Integrable (fun x ↦ (f x - g x) ^ 2) μ :=
    (MeasureTheory.integrable_const (C ^ 2)).mono' hmeas_sq <| by
      filter_upwards [hpt] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact (MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const (C ^ 2)) hpt).trans_eq
    (by rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm])

section ReLU

/-- The scalar rectified linear unit (ReLU) activation `x ↦ max 0 x` on `ℝ`. -/
def relu (x : ℝ) : ℝ := max 0 x

theorem relu_def (x : ℝ) : relu x = max 0 x := rfl

/-- `Real.relu` agrees with the single-coordinate specialization of
`TauCeti.Neuromanifold.reluActivation`. -/
theorem relu_eq_reluActivation (x : ℝ) :
    relu x = TauCeti.Neuromanifold.reluActivation () (fun _ : Unit ↦ x) () := by
  rw [relu_def, TauCeti.Neuromanifold.reluActivation_apply]

@[simp, grind =] theorem relu_zero : relu 0 = 0 := by rw [relu_def, max_self]

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

theorem le_relu (x : ℝ) : x ≤ relu x := le_max_right 0 x

theorem relu_le_abs (x : ℝ) : relu x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)

theorem relu_mono : Monotone relu := fun _ _ hxy ↦ max_le_max_left 0 hxy

/-- `Real.relu` is `1`-Lipschitz: `|relu x - relu y| ≤ |x - y|`. -/
theorem abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  rw [relu_def, relu_def, max_comm 0 x, max_comm 0 y]; exact abs_max_sub_max_le_abs x y 0

/-- `Real.relu` satisfies `LipschitzWith 1`. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using abs_relu_sub_relu_le x y

@[fun_prop] theorem continuous_relu : Continuous relu := lipschitzWith_relu.continuous

/-- Nonnegative homogeneity of `Real.relu`: `relu (c * x) = c * relu x` for `0 ≤ c`. -/
theorem relu_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rw [relu_def, relu_def, mul_max_of_nonneg _ _ hc, mul_zero]

@[simp, grind =] theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring

@[simp, grind =] theorem relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonneg hx, add_zero]
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonpos hx, zero_add]

end ReLU

section RidgeNet
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shallow one-hidden-layer ReLU ridge network of width `N` on a real inner product space `H`
(specializing directly to `EuclideanSpace ℝ (Fin d)`). -/
def reluRidgeNet {N : ℕ} (c : Fin N → ℝ) (w : Fin N → H) (b : Fin N → ℝ) (bias : ℝ) (x : H) : ℝ :=
  bias + ∑ i : Fin N, c i * relu (⟪w i, x⟫ + b i)

theorem reluRidgeNet_def {N : ℕ} (c : Fin N → ℝ) (w : Fin N → H) (b : Fin N → ℝ) (bias : ℝ)
    (x : H) : reluRidgeNet c w b bias x = bias + ∑ i : Fin N, c i * relu (⟪w i, x⟫ + b i) := rfl

@[simp, grind =] theorem reluRidgeNet_zero (c : Fin 0 → ℝ) (w : Fin 0 → H) (b : Fin 0 → ℝ)
    (bias : ℝ) (x : H) : reluRidgeNet c w b bias x = bias := by simp [reluRidgeNet_def]

@[fun_prop] theorem continuous_reluRidgeNet {N : ℕ} (c : Fin N → ℝ) (w : Fin N → H)
    (b : Fin N → ℝ) (bias : ℝ) : Continuous (reluRidgeNet c w b bias) := by
  rw [show reluRidgeNet c w b bias = _ from funext (reluRidgeNet_def c w b bias)]; fun_prop

/-- Scalar multiplication of a shallow ReLU ridge network preserves width. -/
theorem reluRidgeNet_smul {N : ℕ} (α : ℝ) (c : Fin N → ℝ) (w : Fin N → H) (b : Fin N → ℝ)
    (bias : ℝ) (x : H) :
    α * reluRidgeNet c w b bias x = reluRidgeNet (fun i ↦ α * c i) w b (α * bias) x := by
  simp only [reluRidgeNet_def, mul_add, Finset.mul_sum, mul_assoc]

/-- Sum of two shallow ReLU ridge networks of widths `N₁` and `N₂` as width `N₁ + N₂`. -/
theorem reluRidgeNet_add {N₁ N₂ : ℕ}
    (c₁ : Fin N₁ → ℝ) (w₁ : Fin N₁ → H) (b₁ : Fin N₁ → ℝ) (bias₁ : ℝ)
    (c₂ : Fin N₂ → ℝ) (w₂ : Fin N₂ → H) (b₂ : Fin N₂ → ℝ) (bias₂ : ℝ) (x : H) :
    reluRidgeNet c₁ w₁ b₁ bias₁ x + reluRidgeNet c₂ w₂ b₂ bias₂ x =
      reluRidgeNet (Fin.append c₁ c₂) (Fin.append w₁ w₂) (Fin.append b₁ b₂)
        (bias₁ + bias₂) x := by
  simp only [reluRidgeNet_def]; rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]; ring

/-- Sum of `m` shallow ReLU ridge networks of width `N` as a single width-`(m * N)` network. -/
theorem reluRidgeNet_sum {m N : ℕ} (c : Fin m → Fin N → ℝ) (w : Fin m → Fin N → H)
    (b : Fin m → Fin N → ℝ) (bias : Fin m → ℝ) (x : H) :
    (∑ j : Fin m, reluRidgeNet (c j) (w j) (b j) (bias j) x) =
      reluRidgeNet (fun k : Fin (m * N) ↦ c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (fun k : Fin (m * N) ↦ w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (fun k : Fin (m * N) ↦ b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (∑ j : Fin m, bias j) x := by
  simp only [reluRidgeNet_def, Finset.sum_add_distrib]; congr 1
  rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ by simp

/-- One-dimensional specialization of `Real.reluRidgeNet`. -/
def reluNet1D {N : ℕ} (c w b : Fin N → ℝ) (bias : ℝ) (x : ℝ) : ℝ :=
  bias + ∑ i : Fin N, c i * relu (w i * x + b i)

theorem reluNet1D_def {N : ℕ} (c w b : Fin N → ℝ) (bias : ℝ) (x : ℝ) :
    reluNet1D c w b bias x = bias + ∑ i : Fin N, c i * relu (w i * x + b i) := rfl

/-- `reluNet1D` coincides pointwise with `reluRidgeNet` on the 1D inner product space `ℝ`. -/
theorem reluNet1D_eq_reluRidgeNet {N : ℕ} (c w b : Fin N → ℝ) (bias : ℝ) (x : ℝ) :
    reluNet1D c w b bias x = reluRidgeNet c w b bias x := by
  simp [reluNet1D_def, reluRidgeNet_def, mul_comm]

@[fun_prop] theorem continuous_reluNet1D {N : ℕ} (c w b : Fin N → ℝ) (bias : ℝ) :
    Continuous (reluNet1D c w b bias) := by
  rw [show reluNet1D c w b bias = reluRidgeNet c w b bias from
    funext fun x ↦ reluNet1D_eq_reluRidgeNet c w b bias x]
  exact continuous_reluRidgeNet c w b bias

/-- Composing a 1D ReLU network with `x ↦ ⟪a, x⟫` produces a width-`N` ReLU ridge network. -/
theorem reluNet1D_comp_inner {N : ℕ} (c w b : Fin N → ℝ) (bias : ℝ) (a x : H) :
    reluNet1D c w b bias ⟪a, x⟫ = reluRidgeNet c (fun i ↦ w i • a) b bias x := by
  simp only [reluNet1D_def, reluRidgeNet_def, real_inner_smul_left]

end RidgeNet

/-! ### 3. Explicit `O(N⁻¹)` Uniform-Grid Piecewise-Linear ReLU Interpolation on `[a, b]` -/

section Interp1D

/-- The `k`-th uniform grid knot on `[a, b]` with `N` subintervals: `a + k * (b - a) / N`. -/
def gridKnot (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * (b - a) / (N : ℝ)

theorem gridKnot_def (a b : ℝ) (N k : ℕ) :
    gridKnot a b N k = a + (k : ℝ) * (b - a) / (N : ℝ) := rfl

@[simp, grind =] theorem gridKnot_zero (a b : ℝ) (N : ℕ) : gridKnot a b N 0 = a := by
  simp [gridKnot_def]

@[simp, grind =] theorem gridKnot_self {a b : ℝ} {N : ℕ} (hN : N ≠ 0) :
    gridKnot a b N N = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridKnot_def]; field_simp [hN']; ring

theorem gridKnot_succ_sub (a b : ℝ) (N k : ℕ) :
    gridKnot a b N (k + 1) - gridKnot a b N k = (b - a) / (N : ℝ) := by
  rw [gridKnot_def, gridKnot_def]; push_cast; ring

/-- Uniform grid knots lie in `Set.Icc a b` for `k ≤ N`, `a ≤ b`, and `0 < N`. -/
theorem gridKnot_mem_Icc {a b : ℝ} {N k : ℕ} (hab : a ≤ b) (hN : 0 < N) (hk : k ≤ N) :
    gridKnot a b N k ∈ Set.Icc a b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [gridKnot_def]
  refine ⟨by linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hab)) hNpos.le],
    ?_⟩
  have hle : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := (div_le_iff₀ hNpos).mpr <|
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)
  linarith

/-- Uniform grid knots are strictly increasing in `k` when `a < b` and `0 < N`. -/
theorem strictMono_gridKnot {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    StrictMono (gridKnot a b N) := fun _ _ hij ↦ by
  rw [gridKnot_def, gridKnot_def]
  have : 0 < b - a := sub_pos.mpr hab; have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : (_ : ℝ) < _ := Nat.cast_lt.mpr hij; gcongr

/-- Secant slope of `φ` on the `k`-th subinterval `[t_k, t_{k+1}]` of `[a, b]`. -/
def gridSlope (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (k : ℕ) : ℝ :=
  (φ (gridKnot a b N (k + 1)) - φ (gridKnot a b N k)) / ((b - a) / (N : ℝ))

theorem gridSlope_def (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (k : ℕ) :
    gridSlope a b N φ k =
      (φ (gridKnot a b N (k + 1)) - φ (gridKnot a b N k)) / ((b - a) / (N : ℝ)) := rfl

/-- Slope jump at the `k`-th uniform knot: `s_0` at `k = 0`, and `s_k - s_{k-1}` for `k ≥ 1`. -/
def gridSlopeDiff (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then gridSlope a b N φ 0 else gridSlope a b N φ k - gridSlope a b N φ (k - 1)

theorem gridSlopeDiff_def (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (k : ℕ) :
    gridSlopeDiff a b N φ k =
      if k = 0 then gridSlope a b N φ 0 else gridSlope a b N φ k - gridSlope a b N φ (k - 1) := rfl

@[simp, grind =] theorem gridSlopeDiff_zero (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) :
    gridSlopeDiff a b N φ 0 = gridSlope a b N φ 0 := rfl

@[simp, grind =] theorem gridSlopeDiff_succ (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (k : ℕ) :
    gridSlopeDiff a b N φ (k + 1) = gridSlope a b N φ (k + 1) - gridSlope a b N φ k := rfl

/-- Explicit width-`N` uniform-grid piecewise-linear ReLU interpolant of `φ` on `[a, b]`. -/
def reluInterp1D (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ a + ∑ k : Fin N, gridSlopeDiff a b N φ k * relu (x - gridKnot a b N k)

theorem reluInterp1D_def (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    reluInterp1D a b N φ x =
      φ a + ∑ k : Fin N, gridSlopeDiff a b N φ k * relu (x - gridKnot a b N k) := rfl

/-- `reluInterp1D a b N φ` is explicitly a width-`N` 1D shallow ReLU network `reluNet1D`. -/
theorem reluInterp1D_eq_reluNet1D (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    reluInterp1D a b N φ x =
      reluNet1D (fun k : Fin N ↦ gridSlopeDiff a b N φ k) (fun _ ↦ 1)
        (fun k : Fin N ↦ -gridKnot a b N k) (φ a) x := by
  simp only [reluInterp1D_def, reluNet1D_def, one_mul, sub_eq_add_neg]

@[fun_prop] theorem continuous_reluInterp1D (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) :
    Continuous (reluInterp1D a b N φ) := by
  rw [show reluInterp1D a b N φ = reluNet1D (fun k : Fin N ↦ gridSlopeDiff a b N φ k) (fun _ ↦ 1)
    (fun k : Fin N ↦ -gridKnot a b N k) (φ a) from
    funext fun x ↦ reluInterp1D_eq_reluNet1D a b N φ x]
  exact continuous_reluNet1D _ _ _ _

/-- Equivalent `Finset.Ico 1 N` expansion of `reluInterp1D a b N φ` for `0 < N`. -/
theorem reluInterp1D_eq_add_sum_Ico {a b : ℝ} {N : ℕ} (hN : 0 < N) (φ : ℝ → ℝ) (x : ℝ) :
    reluInterp1D a b N φ x =
      φ a + gridSlope a b N φ 0 * relu (x - a) +
        ∑ k ∈ Finset.Ico 1 N,
          (gridSlope a b N φ k - gridSlope a b N φ (k - 1)) * relu (x - gridKnot a b N k) := by
  rw [reluInterp1D_def, Fin.sum_univ_eq_sum_range (fun k ↦ gridSlopeDiff a b N φ k *
    relu (x - gridKnot a b N k)) N]
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), gridSlopeDiff_zero, gridKnot_zero, add_assoc]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simp only [Finset.mem_Ico] at hk; omega
  simp [gridSlopeDiff, hk0]

private lemma telescoping_slope_sum {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (φ : ℝ → ℝ)
    (y : ℝ) : ∀ k : ℕ, φ a + ∑ j ∈ Finset.range (k + 1),
        gridSlopeDiff a b N φ j * (y - gridKnot a b N j) =
      φ (gridKnot a b N k) + gridSlope a b N φ k * (y - gridKnot a b N k) := by
  have hhne : (b - a) / (N : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'
  intro k; induction k with
  | zero => simp [gridSlopeDiff_zero, gridKnot_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, gridSlopeDiff_succ]
    linarith [show gridSlope a b N φ k * (gridKnot a b N (k + 1) - gridKnot a b N k) =
      φ (gridKnot a b N (k + 1)) - φ (gridKnot a b N k) by
        rw [gridSlope_def, gridKnot_succ_sub, div_mul_cancel₀ _ hhne]]

/-- **Exact cellwise affine formula**: for `a < b`, `k < N`, and `x ∈ [t_k, t_{k+1}]`,
`reluInterp1D a b N φ x = φ(t_k) + gridSlope a b N φ k * (x - t_k)`. -/
theorem reluInterp1D_eq_affine_on_cell {a b : ℝ} {N k : ℕ} (hab : a < b) (hk : k < N)
    (φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (gridKnot a b N k) (gridKnot a b N (k + 1))) :
    reluInterp1D a b N φ x =
      φ (gridKnot a b N k) + gridSlope a b N φ k * (x - gridKnot a b N k) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hmono : StrictMono (gridKnot a b N) := strictMono_gridKnot hab hN
  rw [reluInterp1D_def, Fin.sum_univ_eq_sum_range (fun j ↦ gridSlopeDiff a b N φ j *
    relu (x - gridKnot a b N j)) N]
  have htrunc : ∑ j ∈ Finset.range N, gridSlopeDiff a b N φ j * relu (x - gridKnot a b N j) =
      ∑ j ∈ Finset.range (k + 1), gridSlopeDiff a b N φ j * (x - gridKnot a b N j) := by
    rw [← Finset.sum_subset (Finset.range_mono hk)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [relu_of_nonneg (sub_nonneg.mpr <|
          (hmono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hx.1)]
    · intro j _ hjnot
      have hkj : k + 1 ≤ j := by simp only [Finset.mem_range, not_lt] at hjnot; exact hjnot
      rw [relu_of_nonpos (sub_nonpos.mpr <| hx.2.trans (hmono.monotone hkj)), mul_zero]
  rw [htrunc]; exact telescoping_slope_sum hab hN φ x k

private lemma exists_cell_of_mem_Icc {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ k < N, x ∈ Set.Icc (gridKnot a b N k) (gridKnot a b N (k + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hNpos
  set s : ℝ := (x - a) / ((b - a) / (N : ℝ))
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) hhpos.le
  by_cases htop : x = b
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_⟩
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [htop, hsucc, gridKnot_self hN.ne']
    exact ⟨(gridKnot_mem_Icc hab.le hN (Nat.sub_le N 1)).2, le_rfl⟩
  · have hs_lt : s < N := (div_lt_iff₀ hhpos).mpr <| by
      linarith [lt_of_le_of_ne hx.2 htop, mul_div_cancel₀ (b - a) hNpos.ne']
    refine ⟨Nat.floor s, (Nat.floor_lt hs0).mpr hs_lt, ?_, ?_⟩
    · rw [gridKnot_def]
      have h1 : (Nat.floor s : ℝ) * ((b - a) / (N : ℝ)) ≤ x - a :=
        (le_div_iff₀ hhpos).mp (Nat.floor_le hs0)
      linarith [show (Nat.floor s : ℝ) * (b - a) / (N : ℝ) =
        (Nat.floor s : ℝ) * ((b - a) / (N : ℝ)) by ring]
    · rw [gridKnot_def]
      have h2 : x - a < ((Nat.floor s : ℝ) + 1) * ((b - a) / (N : ℝ)) :=
        (div_lt_iff₀ hhpos).mp (Nat.lt_floor_add_one s)
      linarith [show ((Nat.floor s + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ) =
        ((Nat.floor s : ℝ) + 1) * ((b - a) / (N : ℝ)) by push_cast; ring]

/-- **Bridge to `TauCeti.polygonalInterpolation`**: on `Set.Icc a b`, `reluInterp1D a b N φ` agrees
pointwise with `TauCeti.polygonalInterpolation` with uniform step `h = (b - a) / N`. -/
theorem reluInterp1D_eqOn_polygonalInterpolation {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (φ : ℝ → ℝ) :
    Set.EqOn (reluInterp1D a b N φ)
      (TauCeti.polygonalInterpolation a ((b - a) / (N : ℝ)) N
        (fun k ↦ φ (gridKnot a b N k))) (Set.Icc a b) := by
  intro x hx
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  obtain ⟨k, hk, hxk⟩ := exists_cell_of_mem_Icc hab hN hx
  have hknot : ∀ j : ℕ, gridKnot a b N j = a + (j : ℝ) * ((b - a) / (N : ℝ)) := fun j ↦ by
    rw [gridKnot_def]; ring
  have hmem : x ∈ Set.Icc (a + (k : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((k : ℝ) + 1) * ((b - a) / (N : ℝ))) := by
    have := hxk; rw [hknot k, hknot (k + 1)] at this; push_cast at this; exact this
  rw [reluInterp1D_eq_affine_on_cell hab hk φ hxk,
    TauCeti.polygonalInterpolation_eq_of_mem_Icc (fun j ↦ φ (gridKnot a b N j)) hhpos hk hmem,
    gridSlope_def, hknot k]
  simp only [smul_eq_mul]; ring

/-- **Exact knot interpolation**: `reluInterp1D a b N φ` agrees with `φ` at every uniform grid
knot `gridKnot a b N k` for `k ≤ N` (`a < b`, `0 < N`). -/
@[simp] theorem reluInterp1D_apply_gridKnot {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N)
    (hk : k ≤ N) (φ : ℝ → ℝ) :
    reluInterp1D a b N φ (gridKnot a b N k) = φ (gridKnot a b N k) := by
  rw [reluInterp1D_eqOn_polygonalInterpolation hab hN φ (gridKnot_mem_Icc hab.le hN hk)]
  have hknot : gridKnot a b N k = a + (k : ℝ) * ((b - a) / (N : ℝ)) := by rw [gridKnot_def]; ring
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  conv_lhs => rw [hknot]
  exact TauCeti.polygonalInterpolation_apply_grid (fun j ↦ φ (gridKnot a b N j)) hhpos hk

/-- **Sharp `O(N⁻¹)` uniform error for Lipschitz functions**: if `a < b`, `0 < N`, and
`LipschitzOnWith L φ (Set.Icc a b)`, then for all `x ∈ Set.Icc a b`,
`|φ x - reluInterp1D a b N φ x| ≤ L * (b - a) / (2 * N)`. The constant `1 / 2` is sharp. -/
theorem abs_sub_reluInterp1D_le_of_lipschitzOnWith {a b : ℝ} {N : ℕ} {L : ℝ≥0} {φ : ℝ → ℝ}
    (hab : a < b) (hN : 0 < N) (hL : LipschitzOnWith L φ (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |φ x - reluInterp1D a b N φ x| ≤ (L : ℝ) * (b - a) / (2 * (N : ℝ)) := by
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  set h : ℝ := (b - a) / (N : ℝ)
  obtain ⟨k, hk, hxk⟩ := exists_cell_of_mem_Icc hab hN hx
  rw [reluInterp1D_eq_affine_on_cell hab hk φ hxk, gridSlope_def]
  set t₀ : ℝ := gridKnot a b N k; set t₁ : ℝ := gridKnot a b N (k + 1)
  have ht_diff : t₁ - t₀ = h := gridKnot_succ_sub a b N k
  set θ : ℝ := (x - t₀) / h
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxk.1) hhpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hhpos).mpr (by linarith [hxk.2, ht_diff])
  have hxt₀ : x - t₀ = θ * h := (div_mul_cancel₀ (x - t₀) hhpos.ne').symm
  have ht₁x : t₁ - x = (1 - θ) * h := by linarith [ht_diff, hxt₀]
  have hlip0 : |φ x - φ t₀| ≤ (L : ℝ) * (θ * h) := by
    have hd := hL.dist_le_mul x hx t₀ (gridKnot_mem_Icc hab.le hN hk.le)
    rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.1), hxt₀] at hd
  have hlip1 : |φ x - φ t₁| ≤ (L : ℝ) * ((1 - θ) * h) := by
    have hd := hL.dist_le_mul x hx t₁ (gridKnot_mem_Icc hab.le hN hk)
    rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm x t₁, abs_of_nonneg (sub_nonneg.mpr hxk.2),
      ht₁x] at hd
  rw [show φ x - (φ t₀ + (φ t₁ - φ t₀) / h * (x - t₀)) =
      (1 - θ) * (φ x - φ t₀) + θ * (φ x - φ t₁) by
    have : (φ t₁ - φ t₀) / h * (x - t₀) = θ * (φ t₁ - φ t₀) := by rw [hxt₀]; field_simp [hhpos.ne']
    linarith]
  calc |(1 - θ) * (φ x - φ t₀) + θ * (φ x - φ t₁)|
      ≤ |(1 - θ) * (φ x - φ t₀)| + |θ * (φ x - φ t₁)| := abs_add_le _ _
    _ = (1 - θ) * |φ x - φ t₀| + θ * |φ x - φ t₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * ((L : ℝ) * (θ * h)) + θ * ((L : ℝ) * ((1 - θ) * h)) := by gcongr
    _ = (2 * θ * (1 - θ)) * ((L : ℝ) * h) := by ring
    _ ≤ (1 / 2) * ((L : ℝ) * h) := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (2 * θ - 1)]) (mul_nonneg L.coe_nonneg hhpos.le)
    _ = (L : ℝ) * (b - a) / (2 * (N : ℝ)) := by simp only [h]; ring

/-- Simple unhalved `O(N⁻¹)` uniform error corollary for `LipschitzOnWith L φ (Set.Icc a b)`. -/
theorem abs_sub_reluInterp1D_le_div_of_lipschitzOnWith {a b : ℝ} {N : ℕ} {L : ℝ≥0} {φ : ℝ → ℝ}
    (hab : a < b) (hN : 0 < N) (hL : LipschitzOnWith L φ (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |φ x - reluInterp1D a b N φ x| ≤ (L : ℝ) * (b - a) / (N : ℝ) := by
  have h1 := abs_sub_reluInterp1D_le_of_lipschitzOnWith hab hN hL hx
  have hnonneg : 0 ≤ (L : ℝ) * (b - a) / (N : ℝ) :=
    div_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N)
  linarith [show (L : ℝ) * (b - a) / (2 * (N : ℝ)) = ((L : ℝ) * (b - a) / (N : ℝ)) / 2 by ring]

/-- **`DifferentiableOn` `O(N⁻¹)` corollary**: bounded derivative on `Set.Icc a b` yields
`|φ x - reluInterp1D a b N φ x| ≤ M * (b - a) / (2 * N)`. -/
theorem abs_sub_reluInterp1D_le_of_derivWithin_le {a b M : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    (hab : a < b) (hN : 0 < N) (hM : 0 ≤ M) (hdiff : DifferentiableOn ℝ φ (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, |derivWithin φ (Set.Icc a b) x| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |φ x - reluInterp1D a b N φ x| ≤ M * (b - a) / (2 * (N : ℝ)) := by
  have hlip : LipschitzOnWith M.toNNReal φ (Set.Icc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc a b) hdiff fun y hy ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal M hM]
      exact hbd y hy
  simpa [Real.coe_toNNReal M hM] using abs_sub_reluInterp1D_le_of_lipschitzOnWith hab hN hlip hx

/-- **`C¹` `O(N⁻¹)` corollary**: every `φ` with `ContDiffOn ℝ 1 φ (Set.Icc a b)` (`a < b`) admits
an `N`-independent constant `M ≥ 0` bounding `|φ x - reluInterp1D a b N φ x|`. -/
theorem exists_bound_abs_sub_reluInterp1D_of_contDiffOn {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 1 φ (Set.Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {N : ℕ}, 0 < N → ∀ x ∈ Set.Icc a b,
      |φ x - reluInterp1D a b N φ x| ≤ M * (b - a) / (2 * (N : ℝ)) := by
  have hdiff : DifferentiableOn ℝ φ (Set.Icc a b) := hφ.differentiableOn (by simp)
  have hcont : ContinuousOn (fun x ↦ |derivWithin φ (Set.Icc a b) x|) (Set.Icc a b) :=
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).abs
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hcont
  exact ⟨|derivWithin φ (Set.Icc a b) x₀|, abs_nonneg _, fun hN x hx ↦
    abs_sub_reluInterp1D_le_of_derivWithin_le hab hN (abs_nonneg _) hdiff
      (fun y hy ↦ hmax hy) hx⟩

/-- **`L²(μ)` `O(N⁻¹)` corollary** for any finite measure `μ` supported on `Set.Icc a b`. -/
theorem integral_sq_sub_reluInterp1D_le_of_lipschitzOnWith {a b : ℝ} {N : ℕ} {L : ℝ≥0}
    {φ : ℝ → ℝ} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    (hab : a < b) (hN : 0 < N) (hL : LipschitzOnWith L φ (Set.Icc a b))
    (hsupp : μ (Set.Icc a b)ᶜ = 0) :
    ∫ x, (φ x - reluInterp1D a b N φ x) ^ 2 ∂μ ≤
      ((L : ℝ) * (b - a) / (2 * (N : ℝ))) ^ 2 * μ.real Set.univ :=
  integral_sq_sub_le_of_ae_abs_le measurableSet_Icc hsupp hL.continuousOn
    (continuous_reluInterp1D a b N φ)
    (fun _ hx ↦ abs_sub_reluInterp1D_le_of_lipschitzOnWith hab hN hL hx)

end Interp1D

/-! ### 4. Finite Ridge Superpositions — Direct `O(N⁻¹)` Approximation -/

section RidgeSuperposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Direct `O(N⁻¹)` uniform approximation for finite ridge superpositions**: explicit
width-`(m * N)` shallow ReLU ridge network approximating `x ↦ ∑ j, φ j ⟪a j, x⟫` on `K`. -/
theorem exists_reluRidgeNet_sum_abs_sub_le {m N : ℕ} (a : Fin m → H) (φ : Fin m → ℝ → ℝ)
    (lo hi : Fin m → ℝ) (L : Fin m → ℝ≥0) {K : Set H} (hN : 0 < N)
    (hlohi : ∀ j, lo j < hi j) (hmem : ∀ j, ∀ x ∈ K, ⟪a j, x⟫ ∈ Set.Icc (lo j) (hi j))
    (hL : ∀ j, LipschitzOnWith (L j) (φ j) (Set.Icc (lo j) (hi j))) :
    ∃ (c : Fin (m * N) → ℝ) (w : Fin (m * N) → H) (b : Fin (m * N) → ℝ) (bias : ℝ),
      ∀ x ∈ K, |(∑ j : Fin m, φ j ⟪a j, x⟫) - reluRidgeNet c w b bias x| ≤
        (∑ j : Fin m, (L j : ℝ) * (hi j - lo j)) / (2 * (N : ℝ)) := by
  let cj : Fin m → Fin N → ℝ := fun j k ↦ gridSlopeDiff (lo j) (hi j) N (φ j) k
  let wj : Fin m → Fin N → H := fun j _ ↦ (1 : ℝ) • a j
  let bj : Fin m → Fin N → ℝ := fun j k ↦ -gridKnot (lo j) (hi j) N k
  let biasj : Fin m → ℝ := fun j ↦ φ j (lo j)
  refine ⟨fun k ↦ cj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ wj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ bj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    ∑ j : Fin m, biasj j, fun x hx ↦ ?_⟩
  rw [← reluRidgeNet_sum cj wj bj biasj x]
  have hterm : ∀ j : Fin m, reluRidgeNet (cj j) (wj j) (bj j) (biasj j) x =
      reluInterp1D (lo j) (hi j) N (φ j) ⟪a j, x⟫ := fun j ↦ by
    rw [reluInterp1D_eq_reluNet1D, reluNet1D_comp_inner]
  simp_rw [hterm, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ abs_sub_reluInterp1D_le_of_lipschitzOnWith (hlohi j) hN (hL j)
      (hmem j x hx)).trans_eq (Finset.sum_div _ _ _).symm

/-- **Symmetric-ball specialization**: if `K ⊆ {x | ‖x‖ ≤ R}` and `0 < B j` with `R * ‖a j‖ ≤ B j`,
there is a width-`(m * N)` ReLU ridge network approximating `∑ j, φ j ⟪a j, x⟫` on `K` within
`(∑ j, L j * B j) / N`. -/
theorem exists_reluRidgeNet_sum_abs_sub_le_of_ball {m N : ℕ} (a : Fin m → H)
    (φ : Fin m → ℝ → ℝ) (B : Fin m → ℝ) (L : Fin m → ℝ≥0) {K : Set H} {R : ℝ}
    (hN : 0 < N) (hBpos : ∀ j, 0 < B j) (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hRB : ∀ j, R * ‖a j‖ ≤ B j)
    (hL : ∀ j, LipschitzOnWith (L j) (φ j) (Set.Icc (-B j) (B j))) :
    ∃ (c : Fin (m * N) → ℝ) (w : Fin (m * N) → H) (b : Fin (m * N) → ℝ) (bias : ℝ),
      ∀ x ∈ K, |(∑ j : Fin m, φ j ⟪a j, x⟫) - reluRidgeNet c w b bias x| ≤
        (∑ j : Fin m, (L j : ℝ) * B j) / (N : ℝ) := by
  have hmem : ∀ j, ∀ x ∈ K, ⟪a j, x⟫ ∈ Set.Icc (-B j) (B j) := fun j x hx ↦ abs_le.mp <|
    (abs_real_inner_le_norm (a j) x).trans <|
      (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg _)).trans <|
        (mul_comm _ _).trans_le (hRB j)
  obtain ⟨c, w, b, bias, hbd⟩ := exists_reluRidgeNet_sum_abs_sub_le a φ (fun j ↦ -B j) B L hN
    (fun j ↦ by linarith [hBpos j]) hmem hL
  refine ⟨c, w, b, bias, fun x hx ↦ (hbd x hx).trans_eq ?_⟩
  rw [show (∑ j : Fin m, (L j : ℝ) * (B j - -B j)) = 2 * ∑ j : Fin m, (L j : ℝ) * B j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- **`L²(μ)` `O(N⁻¹)` approximation for finite ridge superpositions** on any measurable set `K`
carrying a finite measure `μ` (`μ Kᶜ = 0`). -/
theorem exists_reluRidgeNet_sum_integral_sq_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {m N : ℕ} (a : Fin m → H) (φ : Fin m → ℝ → ℝ) (lo hi : Fin m → ℝ) (L : Fin m → ℝ≥0)
    {K : Set H} {μ : MeasureTheory.Measure H} [MeasureTheory.IsFiniteMeasure μ]
    (hN : 0 < N) (hKm : MeasurableSet K) (hsupp : μ Kᶜ = 0)
    (hlohi : ∀ j, lo j < hi j) (hmem : ∀ j, ∀ x ∈ K, ⟪a j, x⟫ ∈ Set.Icc (lo j) (hi j))
    (hL : ∀ j, LipschitzOnWith (L j) (φ j) (Set.Icc (lo j) (hi j))) :
    ∃ (c : Fin (m * N) → ℝ) (w : Fin (m * N) → H) (b : Fin (m * N) → ℝ) (bias : ℝ),
      ∫ x, ((∑ j : Fin m, φ j ⟪a j, x⟫) - reluRidgeNet c w b bias x) ^ 2 ∂μ ≤
        ((∑ j : Fin m, (L j : ℝ) * (hi j - lo j)) / (2 * (N : ℝ))) ^ 2 * μ.real Set.univ := by
  obtain ⟨c, w, b, bias, hbd⟩ := exists_reluRidgeNet_sum_abs_sub_le a φ lo hi L hN hlohi hmem hL
  have hterm : ∀ j : Fin m, ContinuousOn (fun x ↦ φ j ⟪a j, x⟫) K := fun j ↦
    (hL j).continuousOn.comp (continuous_const.inner continuous_id).continuousOn (hmem j)
  have hcont : ContinuousOn (fun x ↦ ∑ j : Fin m, φ j ⟪a j, x⟫) K :=
    Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuousOn_const)
      fun j s hjs ih ↦ by simp_rw [Finset.sum_insert hjs]; exact (hterm j).add ih
  exact ⟨c, w, b, bias,
    integral_sq_sub_le_of_ae_abs_le hKm hsupp hcont (continuous_reluRidgeNet c w b bias) hbd⟩

end RidgeSuperposition

/-! ### 5. Universal Approximation Theorem on Compact Subsets via Stone–Weierstrass -/

section UniversalApproximation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def expRidgeAtom (K : Set H) (w : H) : C(K, ℝ) :=
  ⟨fun x ↦ Real.exp ⟪w, (x : H)⟫, by fun_prop⟩

private lemma expRidgeAtom_zero (K : Set H) : expRidgeAtom K 0 = 1 := by
  ext x; simp [expRidgeAtom]

private lemma expRidgeAtom_mul (K : Set H) (w₁ w₂ : H) :
    expRidgeAtom K w₁ * expRidgeAtom K w₂ = expRidgeAtom K (w₁ + w₂) := by
  ext x; simp [expRidgeAtom, inner_add_left, Real.exp_add]

private def expRidgeSubalgebra (K : Set H) : Subalgebra ℝ C(K, ℝ) where
  carrier := (Submodule.span ℝ (Set.range (expRidgeAtom K)) : Set C(K, ℝ))
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  one_mem' := by
    change (1 : C(K, ℝ)) ∈ Submodule.span ℝ (Set.range (expRidgeAtom K))
    rw [← expRidgeAtom_zero K]; exact Submodule.subset_span ⟨0, rfl⟩
  algebraMap_mem' r := by
    change algebraMap ℝ C(K, ℝ) r ∈ Submodule.span ℝ (Set.range (expRidgeAtom K))
    rw [Algebra.algebraMap_eq_smul_one, ← expRidgeAtom_zero K]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  mul_mem' {u v} hu hv := by
    change u * v ∈ Submodule.span ℝ (Set.range (expRidgeAtom K))
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hu
    rintro _ ⟨w₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hv
    rintro _ ⟨w₂, rfl⟩; rw [expRidgeAtom_mul]; exact Submodule.subset_span ⟨w₁ + w₂, rfl⟩

private lemma expRidgeSubalgebra_separatesPoints (K : Set H) :
    (expRidgeSubalgebra K).SeparatesPoints := by
  intro x y hxy
  let w : H := (x : H) - (y : H)
  refine ⟨expRidgeAtom K w, ⟨expRidgeAtom K w, Submodule.subset_span ⟨w, rfl⟩, rfl⟩, fun heq ↦ ?_⟩
  have hsub : ⟪w, w⟫ = 0 := by
    rw [show w = (x : H) - (y : H) from rfl, inner_sub_right, Real.exp_injective heq, sub_self]
  exact Subtype.coe_ne_coe.mpr hxy (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rwa [real_inner_self_eq_norm_sq] at hsub)))

/-- **Universal approximation theorem for shallow ReLU ridge networks** on any compact subset `K` of
an arbitrary real inner product space `H`. -/
theorem exists_reluRidgeNet_abs_sub_lt_of_isCompact {K : Set H} (hK : IsCompact K) {f : H → ℝ}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → H) (b : Fin N → ℝ) (bias : ℝ),
      ∀ x ∈ K, |f x - reluRidgeNet c w b bias x| < ε := by
  classical
  by_cases hKne : K.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let fK : C(K, ℝ) := ⟨fun x : K ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨⟨g, hg⟩, hgf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (expRidgeSubalgebra K) (expRidgeSubalgebra_separatesPoints K) fK (ε / 2) (half_pos hε)
    obtain ⟨coeff, hcoeff⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
      (show g ∈ Submodule.span ℝ (Set.range (expRidgeAtom K)) from hg)
    let supp : Finset H := coeff.support; let m : ℕ := supp.card
    let e : Fin m ≃ supp := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let a : Fin m → H := fun j ↦ (e j : H); let α : Fin m → ℝ := fun j ↦ coeff (a j)
    have hg_eq : ∀ x : K, g x = ∑ j : Fin m, α j * Real.exp ⟪a j, (x : H)⟫ := fun x ↦ by
      rw [show g x = (coeff.sum fun w r ↦ r • expRidgeAtom K w) x by rw [hcoeff],
        Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort supp,
        show ∑ w : supp, (coeff w • expRidgeAtom K w) x =
          ∑ w : supp, coeff w * Real.exp ⟪(w : H), (x : H)⟫ from
          Finset.sum_congr rfl fun _ _ ↦ by simp [expRidgeAtom]]
      exact (Fintype.sum_equiv e (fun j ↦ α j * Real.exp ⟪a j, (x : H)⟫)
        (fun w ↦ coeff w * Real.exp ⟪(w : H), (x : H)⟫) (fun _ ↦ rfl)).symm
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : H)
    set R₀ : ℝ := max 0 R
    have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R₀ := fun x hx ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
        (le_max_right 0 R)
    let B : Fin m → ℝ := fun j ↦ R₀ * ‖a j‖ + 1
    have hBpos : ∀ j, 0 < B j := fun j ↦ by
      linarith [mul_nonneg (le_max_left 0 R) (norm_nonneg (a j))]
    let φ : Fin m → ℝ → ℝ := fun j t ↦ α j * Real.exp t
    let L : Fin m → ℝ≥0 := fun j ↦ (|α j| * Real.exp (B j)).toNNReal
    have hL : ∀ j, LipschitzOnWith (L j) (φ j) (Set.Icc (-B j) (B j)) := fun j ↦
      Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun t _ ↦ Real.differentiableAt_exp.const_mul (α j))
        (fun t ht ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ (by positivity), ((Real.hasDerivAt_exp t).const_mul (α j)).deriv,
            abs_mul, abs_of_pos (Real.exp_pos t)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) (abs_nonneg _))
        (convex_Icc (-B j) (B j))
    set S : ℝ := ∑ j : Fin m, (L j : ℝ) * B j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (L j).coe_nonneg (hBpos j).le
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * S / ε)
    have hN : 0 < N := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN_gt
      linarith [div_nonneg (by linarith : 0 ≤ 2 * S) hε.le]
    obtain ⟨c, w, b, bias, hbd⟩ := exists_reluRidgeNet_sum_abs_sub_le_of_ball a φ B L hN
      hBpos hK_norm (fun j ↦ by simp [B]) hL
    refine ⟨m * N, c, w, b, bias, fun x hx ↦ ?_⟩
    have h1 : |g ⟨x, hx⟩ - f x| < ε / 2 := by
      have h := (ContinuousMap.norm_lt_iff _ (half_pos hε)).mp hgf ⟨x, hx⟩
      rwa [sub_apply, Real.norm_eq_abs] at h
    have h2 : |g ⟨x, hx⟩ - reluRidgeNet c w b bias x| ≤ S / (N : ℝ) := by
      simpa [hg_eq ⟨x, hx⟩, φ, S] using hbd x hx
    have hSN : S / (N : ℝ) < ε / 2 := (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr <| by
      linarith [(div_lt_iff₀ hε).mp hN_gt]
    have htri := abs_sub_le (f x) (g ⟨x, hx⟩) (reluRidgeNet c w b bias x)
    rw [abs_sub_comm (f x) (g ⟨x, hx⟩)] at htri; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 0, fun x hx ↦ by simp [hKne] at hx⟩

/-- **Euclidean universal approximation theorem for ReLU ridge networks**. -/
theorem exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ),
      ∀ x ∈ K, |f x - reluRidgeNet c w b bias x| < ε :=
  exists_reluRidgeNet_abs_sub_lt_of_isCompact hK hf hε

/-- **`L²(μ)` universal approximation corollary** on compact `K ⊆ H` with finite measure `μ`
(`μ Kᶜ = 0`). -/
theorem exists_reluRidgeNet_integral_sq_lt_of_isCompact [MeasurableSpace H]
    [OpensMeasurableSpace H] {K : Set H} (hK : IsCompact K) {f : H → ℝ}
    (hf : ContinuousOn f K) {μ : MeasureTheory.Measure H} [MeasureTheory.IsFiniteMeasure μ]
    (hsupp : μ Kᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → H) (b : Fin N → ℝ) (bias : ℝ),
      ∫ x, (f x - reluRidgeNet c w b bias x) ^ 2 ∂μ < ε := by
  set M : ℝ := μ.real Set.univ; have hM : 0 ≤ M := MeasureTheory.measureReal_nonneg
  set δ : ℝ := Real.sqrt (ε / (M + 1))
  have hδpos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  obtain ⟨N, c, w, b, bias, hbd⟩ := exists_reluRidgeNet_abs_sub_lt_of_isCompact hK hf hδpos
  refine ⟨N, c, w, b, bias, ?_⟩
  calc ∫ x, (f x - reluRidgeNet c w b bias x) ^ 2 ∂μ
      ≤ δ ^ 2 * M := integral_sq_sub_le_of_ae_abs_le hK.isClosed.measurableSet hsupp hf
        (continuous_reluRidgeNet c w b bias) (fun x hx ↦ (hbd x hx).le)
    _ = (ε / (M + 1)) * M := by rw [Real.sq_sqrt (div_pos hε (by linarith)).le]
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

end UniversalApproximation
end Real

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

namespace InnerProductSpace

/-- **Non-vacuity & sharpness witness for Maurey–Jones–Barron** on `EuclideanSpace ℝ (Fin 2)`:
for `G = {e₀, e₁}` and `f = (1/2) • e₀ + (1/2) • e₁`, every single-atom choice `g ∈ G` attains
EXACT equality `‖f - g‖ ^ 2 = 1 / 2 = (1 ^ 2 - ‖f‖ ^ 2) / 1`. -/
theorem maureyBarron_finTwo_sharp_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let G : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    let f : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
    (∀ g ∈ G, ‖g‖ ≤ 1) ∧ f ∈ convexHull ℝ G ∧ f ∉ G ∧
      ‖f‖ ^ 2 = 1 / 2 ∧ ∀ g ∈ G, ‖f - g‖ ^ 2 = (1 ^ 2 - ‖f‖ ^ 2) / 1 := by
  intro e₀ e₁ G f
  have hfnorm : ‖f‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, e₀, e₁]; norm_num
  refine ⟨by rintro g (rfl | rfl) <;> simp [e₀, e₁],
    convex_convexHull ℝ G (subset_convexHull ℝ G (by simp [G]))
      (subset_convexHull ℝ G (by simp [G])) (by norm_num) (by norm_num) (by norm_num),
    by rintro (h | h) <;> {
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [f, e₀, e₁] at this },
    hfnorm, by rintro g (rfl | rfl) <;> {
      rw [hfnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, e₀, e₁]; norm_num }⟩

end InnerProductSpace

namespace Real

/-- **Concrete 1D `[0, 1]` ReLU interpolant witness** for `x ↦ x ^ 2` with `N = 2`. -/
theorem reluInterp1D_sq_witness :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    reluInterp1D 0 1 2 φ 0 = 0 ∧ reluInterp1D 0 1 2 φ (1 / 2) = 1 / 4 ∧
    reluInterp1D 0 1 2 φ 1 = 1 ∧ reluInterp1D 0 1 2 φ (1 / 4) = 1 / 8 ∧
    |φ (1 / 4) - reluInterp1D 0 1 2 φ (1 / 4)| = 1 / 16 := by
  intro φ
  have hknot : ∀ k ≤ 2, reluInterp1D 0 1 2 φ (gridKnot 0 1 2 k) = φ (gridKnot 0 1 2 k) :=
    fun k hk ↦ reluInterp1D_apply_gridKnot (by norm_num) (by omega) hk φ
  have h0 : reluInterp1D 0 1 2 φ 0 = 0 := by simpa [φ, gridKnot_def] using hknot 0 (by omega)
  have h1 : reluInterp1D 0 1 2 φ (1 / 2) = 1 / 4 := by
    have hk := hknot 1 (by omega)
    rw [show gridKnot 0 1 2 1 = 1 / 2 by rw [gridKnot_def]; norm_num] at hk
    simpa [φ] using hk.trans (by norm_num)
  have h2 : reluInterp1D 0 1 2 φ 1 = 1 := by
    have hk := hknot 2 (by omega)
    rw [show gridKnot 0 1 2 2 = 1 by rw [gridKnot_def]; norm_num] at hk
    simpa [φ] using hk.trans (by norm_num)
  have hq : reluInterp1D 0 1 2 φ (1 / 4) = 1 / 8 := by
    rw [reluInterp1D_eq_affine_on_cell (by norm_num) (by omega) φ
      (by rw [gridKnot_def, gridKnot_def]; norm_num :
        (1 / 4 : ℝ) ∈ Set.Icc (gridKnot 0 1 2 0) (gridKnot 0 1 2 1))]
    simp only [φ, gridSlope_def, gridKnot_def]; norm_num
  exact ⟨h0, h1, h2, hq, by rw [hq]; simp only [φ]; norm_num⟩

/-- **Sharpness witness for the `1 / 2` constant** in `abs_sub_reluInterp1D_le_of_lipschitzOnWith`:
for `φ x = |x - 1/2|` (`1`-Lipschitz on `[0, 1]`) and `N = 1`, the error at `x = 1/2` is `1/2`. -/
theorem reluInterp1D_abs_sharp_witness :
    let φ : ℝ → ℝ := fun x ↦ |x - 1 / 2|
    LipschitzOnWith 1 φ (Set.Icc 0 1) ∧
      |φ (1 / 2) - reluInterp1D 0 1 1 φ (1 / 2)| = (1 : ℝ) * (1 - 0) / (2 * (1 : ℝ)) := by
  intro φ
  have hlip : LipschitzOnWith 1 φ (Set.Icc 0 1) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [φ, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)
      ).lipschitzOnWith
  have hval : reluInterp1D 0 1 1 φ (1 / 2) = 1 / 2 := by
    rw [reluInterp1D_eq_affine_on_cell (by norm_num) (by omega) φ
      (by rw [gridKnot_def, gridKnot_def]; norm_num :
        (1 / 2 : ℝ) ∈ Set.Icc (gridKnot 0 1 1 0) (gridKnot 0 1 1 1))]
    simp only [φ, gridSlope_def, gridKnot_def]; norm_num
  exact ⟨hlip, by rw [hval]; simp only [φ]; norm_num⟩

/-- **Negative affine-approximation sharpness witness**: on `[-1, 1]`, no affine function
`x ↦ c * x + d` uniformly approximates `|x|` strictly closer than `1 / 2`. -/
theorem not_exists_affine_abs_lt_half :
    ¬ ∃ c d : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - (c * x + d)| < 1 / 2 := by
  rintro ⟨c, d, h⟩
  have hm := h (-1) (by norm_num); have h0 := h 0 (by norm_num); have hp := h 1 (by norm_num)
  norm_num at hm h0 hp; rw [abs_lt] at hm h0 hp; linarith

/-- **Contrast witness**: `|x|` is represented with ZERO error everywhere on `ℝ` by a width-2
shallow ReLU network (`|x| = relu x + relu (-x)`). -/
theorem abs_eq_reluNet1D (x : ℝ) : |x| = reluNet1D ![1, 1] ![1, -1] ![0, 0] 0 x := by
  simp [reluNet1D_def, Fin.sum_univ_two, relu_add_relu_neg]

end Real
