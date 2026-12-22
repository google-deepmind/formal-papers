/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.MeasureTheory.Covering.VolumetricCovering
import Mathlib.Analysis.Matrix.PosDef

/-!
# Covering Numbers for Euclidean Balls, Boxes, and Low-Rank Matrices

Finite-net covering bounds for metric spaces, finite-dimensional real normed balls, $\ell^1$
hypercubes, and rank-constrained Frobenius balls of real matrices (Candès and Plan 2011,
Lemma 3.1).

Starting from the volumetric Minkowski-thickening bound
`MeasureTheory.normedSpace_volumetric_covering_minkowski`, we construct explicit internal finite
$\varepsilon$-nets of closed balls in any finite-dimensional real normed space of cardinality at
most $(1 + 2R/\varepsilon)^d$, together with an elementary midpoint-grid covering of $[-B, B]^3$
in the $\ell^1$ metric and the general external-to-internal net conversion lemma at twice the
radius. For real matrices $A$ of rank at most $k$, spectral diagonalization of the symmetric
positive semidefinite Gram matrix $A^\top A$ yields an orthogonal rank-$k$ factorization
$A = \sum_{j=1}^k s_j u_j w_j^\top$ preserving the squared Frobenius norm. Covering the singular
value vector and the orthogonal factor tuples separately produces an internal Frobenius
$\varepsilon$-net for any subset of rank-at-most-$k$ matrices of Frobenius norm at most $R$ with
cardinality at most $(18 R / \varepsilon)^{k(N + T + 1)}$.

## Main declarations

- `Metric.exists_internal_finset_net_of_external`: converts an external $(\varepsilon / 2)$-net to
  an internal $\varepsilon$-net of no larger cardinality.
- `Metric.exists_closedBall_finset_net`, `Metric.exists_euclidean_closedBall_finset_net`:
  internal finite $\varepsilon$-nets of closed balls of radius $R \ge 0$ of size at most
  $(1 + 2 R / \varepsilon)^d$.
- `Metric.exists_symmetric_Icc_finset_net`, `Metric.exists_box_l1_finset_net`: midpoint-grid
  internal finite nets for $[-B, B]$ and $[-B, B]^3$ under the $\ell^1$ metric.
- `Matrix.sum_sq_outer_le_of_left_orthogonal`, `Matrix.sum_sq_outer_le_of_right_orthogonal`:
  Parseval-type Frobenius bounds for sums of outer products with one orthogonal factor.
- `Matrix.exists_lowRank_orthogonal_factorization`: rank-$k$ orthogonal factorization from the
  eigendecomposition of $A^\top A$.
- `Matrix.exists_lowRank_frobenius_net_card`, `Matrix.exists_lowRank_frobenius_net`: internal
  Frobenius $\varepsilon$-net of size at most $(18 R / \varepsilon)^{k(N + T + 1)}$ for subsets of
  rank-at-most-$k$ matrices in a Frobenius ball of radius $R$.
- `Matrix.lowRank_frobenius_net_witness`: non-degenerate witness for $2 \times 2$ matrices of
  rank at most $1$ and Frobenius norm at most $2$.

## References

* Phevos Paschalidis, Constantinos Daskalakis, Devavrat Shah, *Causal Inference for Sequential
  Settings under Interference and Latent Confounding*, arXiv:2607.14940 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Metric

/-! ### External-to-Internal Net Conversion and Euclidean Ball Covering -/

/-- **External-to-internal finite net conversion.** In any pseudometric space `X`, if a finite
external set `F` covers `S` at radius `ε / 2`, then there exists an internal finite subset
`𝒩 ⊆ S` of cardinality at most `F.card` covering `S` at radius `ε`. -/
theorem exists_internal_finset_net_of_external {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {F : Finset X} {ε : ℝ}
    (hcov : ∀ x ∈ S, ∃ y ∈ F, dist x y ≤ ε / 2) :
    ∃ 𝒩 : Finset X, (𝒩 : Set X) ⊆ S ∧ 𝒩.card ≤ F.card ∧
      ∀ x ∈ S, ∃ y ∈ 𝒩, dist x y ≤ ε := by
  classical
  let F' : Finset X := F.filter fun y ↦ ∃ x ∈ S, dist x y ≤ ε / 2
  let pick : X → X := fun y ↦ if h : ∃ x ∈ S, dist x y ≤ ε / 2 then h.choose else y
  refine ⟨F'.image pick, ?_, (Finset.card_image_le).trans (Finset.card_filter_le F _), ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hyF', rfl⟩
    have hy : ∃ x ∈ S, dist x y ≤ ε / 2 := (Finset.mem_filter.mp hyF').2
    simpa only [pick, dite_eq_left hy] using hy.choose_spec.1
  · intro x hx
    obtain ⟨y, hyF, hxy⟩ := hcov x hx
    have hy : ∃ x' ∈ S, dist x' y ≤ ε / 2 := ⟨x, hx, hxy⟩
    refine ⟨pick y, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hyF, hy⟩), ?_⟩
    have hpy : dist (pick y) y ≤ ε / 2 := by
      simpa only [pick, dite_eq_left hy] using hy.choose_spec.2
    linarith [dist_triangle x y (pick y), dist_comm (pick y) y]

private lemma cthickening_closedBall_subset {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    Metric.cthickening r (Metric.closedBall x₀ R) ⊆ Metric.closedBall x₀ (R + r) := by
  intro y hy
  have hinf : Metric.infDist y (Metric.closedBall x₀ R) ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr (Metric.mem_cthickening_iff.mp hy)
  rw [Metric.mem_closedBall]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨w, hw, hyw⟩ :=
    (Metric.infDist_lt_iff ⟨x₀, Metric.mem_closedBall_self hR⟩).mp (lt_add_of_le_of_pos hinf hη)
  linarith [dist_triangle y w x₀, Metric.mem_closedBall.mp hw]

/-- **Volumetric internal finite net of a closed ball in a finite-dimensional real normed space.**
For every center `x₀ : E`, radius `R ≥ 0`, and accuracy `ε > 0`, there exists an internal finite
`ε`-net `𝒩 ⊆ closedBall x₀ R` with `(𝒩.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E`. -/
theorem exists_closedBall_finset_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ 𝒩 : Finset E, (𝒩 : Set E) ⊆ Metric.closedBall x₀ R ∧
      (∀ x ∈ Metric.closedBall x₀ R, ∃ y ∈ 𝒩, dist x y ≤ ε) ∧
      (𝒩.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  set δ : ℝ≥0 := Real.toNNReal ε
  have hδ_coe : (δ : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hδ_pos : 0 < δ := Real.toNNReal_pos.mpr hε
  set d : ℕ := Module.finrank ℝ E
  have hB₀ : μ (Metric.closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 zero_lt_one).ne'
  have hB_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := MeasureTheory.measure_closedBall_lt_top.ne
  have hcov_le : (Metric.coveringNumber δ (Metric.closedBall x₀ R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * R / ε) ^ d) := by
    calc (Metric.coveringNumber δ (Metric.closedBall x₀ R) : ℝ≥0∞)
        ≤ ENNReal.ofReal ((2 / (δ : ℝ)) ^ d) *
            (μ (Metric.cthickening ((δ : ℝ) / 2) (Metric.closedBall x₀ R)) /
              μ (Metric.closedBall 0 1)) :=
          MeasureTheory.normedSpace_volumetric_covering_minkowski μ (Metric.closedBall x₀ R) hδ_pos
      _ ≤ ENNReal.ofReal ((2 / ε) ^ d) *
            (μ (Metric.closedBall x₀ (R + ε / 2)) / μ (Metric.closedBall 0 1)) := by
          rw [hδ_coe]; gcongr
          exact cthickening_closedBall_subset x₀ hR (half_pos hε).le
      _ = ENNReal.ofReal ((2 / ε) ^ d) * ENNReal.ofReal ((R + ε / 2) ^ d) := by
          rw [MeasureTheory.addHaar_closedBall_scaling μ x₀ (by linarith),
            ENNReal.mul_div_cancel_right hB₀ hB_top]
      _ = ENNReal.ofReal ((1 + 2 * R / ε) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            show (2 / ε) * (R + ε / 2) = 1 + 2 * R / ε by field_simp; ring]
  have hfin : Metric.coveringNumber δ (Metric.closedBall x₀ R) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hcov_le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hcov_le)
  obtain ⟨C, hCA, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hfin
  refine ⟨hCfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hCA, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp hCcov) hx) with
      ⟨y, hyC, hxy⟩
    exact ⟨y, hCfin.mem_toFinset.mpr hyC, by simpa only [Metric.mem_closedBall, hδ_coe] using hxy⟩
  · have hcard_enn : ENNReal.ofReal (hCfin.toFinset.card : ℝ) ≤
        ENNReal.ofReal ((1 + 2 * R / ε) ^ d) := by
      rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ← hCfin.encard_eq_coe_toFinset_card,
        hCcard]
      exact hcov_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcard_enn

/-- **Internal finite net of a closed Euclidean ball.** For every dimension `d : ℕ`, radius
`R ≥ 0`, and accuracy `ε > 0`, there exists a finite set `𝒩 ⊆ closedBall 0 R` in
`EuclideanSpace ℝ (Fin d)` covering `closedBall 0 R` to accuracy `ε` in `ℓ²` norm with
`(𝒩.card : ℝ) ≤ (1 + 2 * R / ε) ^ d`. -/
theorem exists_euclidean_closedBall_finset_net (d : ℕ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ y ∈ 𝒩, ‖y‖ ≤ R) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∃ y ∈ 𝒩, ‖x - y‖ ≤ ε) ∧
      (𝒩.card : ℝ) ≤ (1 + 2 * R / ε) ^ d := by
  obtain ⟨𝒩, hsub, hcov, hcard⟩ :=
    exists_closedBall_finset_net (0 : EuclideanSpace ℝ (Fin d)) hR hε
  refine ⟨𝒩, fun y hy ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hy,
    fun x hx ↦ ?_, by simpa only [finrank_euclideanSpace_fin] using hcard⟩
  obtain ⟨y, hy, hxy⟩ := hcov x hx
  exact ⟨y, hy, by rwa [← dist_eq_norm]⟩

/-! ### Midpoint-Grid Nets for Symmetric Intervals and Three-Dimensional $\ell^1$ Boxes -/

/-- **One-dimensional midpoint-grid net on `[-B, B]`.** For `B ≥ 0` and `ε > 0`, there exists a
finite set `𝒩 ⊆ [-B, B]` covering `[-B, B]` within distance `ε` and satisfying
`(𝒩.card : ℝ) ≤ B / ε + 1`. -/
theorem exists_symmetric_Icc_finset_net {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ 𝒩 : Finset ℝ, (∀ y ∈ 𝒩, |y| ≤ B) ∧
      (∀ x : ℝ, |x| ≤ B → ∃ y ∈ 𝒩, |x - y| ≤ ε) ∧
      (𝒩.card : ℝ) ≤ B / ε + 1 := by
  classical
  set M : ℕ := Nat.floor (B / ε) + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hBM : B / M < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hlt : B / ε < (M : ℝ) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B / ε)
    linarith [(div_lt_iff₀ hε).mp hlt]
  let c : ℕ → ℝ := fun i ↦ -B + (2 * (i : ℝ) + 1) * B / M
  refine ⟨(Finset.range M).image c, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hi
    have hlo : (0 : ℝ) ≤ (2 * (i : ℝ) + 1) * B / M := by positivity
    have hhi : (2 * (i : ℝ) + 1) * B / M ≤ 2 * B := (div_le_iff₀ hM_pos).mpr (by nlinarith)
    rw [abs_le]; constructor <;> dsimp [c] <;> linarith
  · intro x hx
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have hx0 : x = 0 := by simpa using hx
      refine ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.succ_pos _)), ?_⟩
      simp [hx0, c, hε.le]
    · set t : ℝ := (x + B) * M / (2 * B)
      have hx_le : -B ≤ x ∧ x ≤ B := abs_le.mp hx
      have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) hM_pos.le) (by positivity)
      have ht_le : t ≤ M := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mpr (by nlinarith)
      set i : ℕ := min (Nat.floor t) (M - 1)
      have hi_lt : i < M :=
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)
      have hi_le : (i : ℝ) ≤ t := by
        have h1 : (i : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast min_le_left _ _
        exact h1.trans (Nat.floor_le ht_nn)
      have ht_le_i1 : t ≤ (i : ℝ) + 1 := by
        by_cases hle : Nat.floor t ≤ M - 1
        · rw [show i = Nat.floor t from min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
        · have hcast : ((M - 1 : ℕ) : ℝ) + 1 = M := by
            exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))
          rw [show i = M - 1 from min_eq_right (by omega), hcast]; exact ht_le
      refine ⟨c i, Finset.mem_image_of_mem c (Finset.mem_range.mpr hi_lt), ?_⟩
      have h1 : (i : ℝ) * (2 * B) ≤ (x + B) * M := (le_div_iff₀ (by positivity)).mp hi_le
      have h2 : (x + B) * M ≤ ((i : ℝ) + 1) * (2 * B) := (div_le_iff₀ (by positivity)).mp ht_le_i1
      have hx_lo : -B + 2 * (i : ℝ) * B / M ≤ x := by
        linarith [(div_le_iff₀ hM_pos).mpr (by linarith : 2 * (i : ℝ) * B ≤ (x + B) * M)]
      have hx_hi : x ≤ -B + 2 * ((i : ℝ) + 1) * B / M := by
        linarith [(le_div_iff₀ hM_pos).mpr (by linarith : (x + B) * M ≤ 2 * ((i : ℝ) + 1) * B)]
      have hdiff : |x - c i| ≤ B / M := by
        rw [abs_le]; constructor <;> dsimp [c]
        · linarith [show 2 * (i : ℝ) * B / M - (2 * (i : ℝ) + 1) * B / M = -(B / M) by
            field_simp [hM_pos.ne']; ring]
        · linarith [show 2 * ((i : ℝ) + 1) * B / M - (2 * (i : ℝ) + 1) * B / M = B / M by
            field_simp [hM_pos.ne']; ring]
      exact hdiff.trans hBM.le
  · calc (((Finset.range M).image c).card : ℝ)
        ≤ (M : ℝ) := by exact_mod_cast (Finset.card_image_le).trans_eq (Finset.card_range M)
      _ = (Nat.floor (B / ε) : ℝ) + 1 := by simp only [M, Nat.cast_add, Nat.cast_one]
      _ ≤ B / ε + 1 := by linarith [Nat.floor_le (div_nonneg hB hε.le)]

/-- **Internal `ℓ¹` finite net of the cube `[-B, B]^3`.** For `B ≥ 0` and `ε > 0`, taking the
threefold product of a 1D midpoint grid at accuracy `ε / 3` gives an internal finite set
`𝒩 ⊆ [-B, B]^3` covering every point within `ℓ¹` distance `ε` with
`(𝒩.card : ℝ) ≤ (3 * B / ε + 1) ^ 3` (hence also `≤ (6 * B / ε + 1) ^ 3`). -/
theorem exists_box_l1_finset_net {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ 𝒩 : Finset (ℝ × ℝ × ℝ),
      (∀ p ∈ 𝒩, |p.1| ≤ B ∧ |p.2.1| ≤ B ∧ |p.2.2| ≤ B) ∧
      (∀ p : ℝ × ℝ × ℝ, |p.1| ≤ B → |p.2.1| ≤ B → |p.2.2| ≤ B →
        ∃ q ∈ 𝒩, |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| ≤ ε) ∧
      (𝒩.card : ℝ) ≤ (3 * B / ε + 1) ^ 3 := by
  obtain ⟨G, hG_mem, hG_cov, hG_card⟩ :=
    exists_symmetric_Icc_finset_net hB (by positivity : 0 < ε / 3)
  refine ⟨G ×ˢ (G ×ˢ G), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    exact ⟨hG_mem _ h1, hG_mem _ h2, hG_mem _ h3⟩
  · intro p hp1 hp2 hp3
    obtain ⟨q1, hq1, hd1⟩ := hG_cov p.1 hp1
    obtain ⟨q2, hq2, hd2⟩ := hG_cov p.2.1 hp2
    obtain ⟨q3, hq3, hd3⟩ := hG_cov p.2.2 hp3
    refine ⟨(q1, q2, q3), Finset.mem_product.mpr ⟨hq1, Finset.mem_product.mpr ⟨hq2, hq3⟩⟩, ?_⟩
    linarith
  · have hG_card' : (G.card : ℝ) ≤ 3 * B / ε + 1 := by
      linarith [show B / (ε / 3) = 3 * B / ε by field_simp]
    calc ((G ×ˢ (G ×ˢ G)).card : ℝ)
        = (G.card : ℝ) ^ 3 := by simp only [Finset.card_product, Nat.cast_mul]; ring
      _ ≤ (3 * B / ε + 1) ^ 3 := by gcongr

end Metric

namespace Matrix

/-! ### Parseval Outer-Product Bounds and Low-Rank Orthogonal Factorization -/

/-- **Left-orthogonal Parseval bound for sums of outer products.** If `u_j ∈ EuclideanSpace ℝ m`
are pairwise orthogonal with `‖u_j‖ ≤ 1`, then for any vectors `y_j ∈ EuclideanSpace ℝ n`,
`∑ i, ∑ t, (∑ j, u j i * y j t) ^ 2 ≤ ∑ j, ‖y j‖ ^ 2`. -/
theorem sum_sq_outer_le_of_left_orthogonal {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (u : ι → EuclideanSpace ℝ m) (y : ι → EuclideanSpace ℝ n)
    (hu_norm : ∀ j, ‖u j‖ ≤ 1)
    (hu_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ⟪u j₁, u j₂⟫_ℝ = 0) :
    ∑ i : m, ∑ t : n, (∑ j : ι, u j i * y j t) ^ 2 ≤ ∑ j : ι, ‖y j‖ ^ 2 := by
  classical
  rw [Finset.sum_comm]
  have hterm : ∀ t : n,
      ∑ i : m, (∑ j : ι, u j i * y j t) ^ 2 ≤ ∑ j : ι, (y j t) ^ 2 := fun t ↦ by
    have hnorm : ∑ i : m, (∑ j : ι, u j i * y j t) ^ 2 = ‖∑ j : ι, y j t • u j‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    rw [hnorm, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hdiag : ∀ j₁ : ι,
        ∑ j₂ : ι, y j₁ t * (y j₂ t * ⟪u j₁, u j₂⟫_ℝ) = (y j₁ t) ^ 2 * ‖u j₁‖ ^ 2 := fun j₁ ↦ by
      rw [Finset.sum_eq_single j₁]
      · rw [real_inner_self_eq_norm_sq]; ring
      · intro j₂ _ hj; rw [hu_orth j₁ j₂ hj.symm, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hdiag]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hu2 : ‖u j‖ ^ 2 ≤ 1 := by nlinarith [hu_norm j, norm_nonneg (u j)]
    nlinarith [sq_nonneg (y j t)]
  calc ∑ t : n, ∑ i : m, (∑ j : ι, u j i * y j t) ^ 2
      ≤ ∑ t : n, ∑ j : ι, (y j t) ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ∑ j : ι, ∑ t : n, (y j t) ^ 2 := Finset.sum_comm
    _ = ∑ j : ι, ‖y j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.real_norm_sq_eq (y j)).symm

/-- **Right-orthogonal Parseval bound for sums of outer products.** If `w_j ∈ EuclideanSpace ℝ n`
are pairwise orthogonal with `‖w_j‖ ≤ 1`, then for any vectors `x_j ∈ EuclideanSpace ℝ m`,
`∑ i, ∑ t, (∑ j, x j i * w j t) ^ 2 ≤ ∑ j, ‖x j‖ ^ 2`. -/
theorem sum_sq_outer_le_of_right_orthogonal {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (x : ι → EuclideanSpace ℝ m) (w : ι → EuclideanSpace ℝ n)
    (hw_norm : ∀ j, ‖w j‖ ≤ 1)
    (hw_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ⟪w j₁, w j₂⟫_ℝ = 0) :
    ∑ i : m, ∑ t : n, (∑ j : ι, x j i * w j t) ^ 2 ≤ ∑ j : ι, ‖x j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simpa only [mul_comm] using sum_sq_outer_le_of_left_orthogonal w x hw_norm hw_orth

private lemma sum_fin_dite_eq_sum_finset {n : Type*} {k : ℕ} (S : Finset n) (hk : S.card ≤ k)
    (e : Fin S.card ≃ S) (f : n → ℝ) :
    ∑ j : Fin k, (if hj : j.val < S.card then f (e ⟨j.val, hj⟩).val else 0) = ∑ t ∈ S, f t := by
  have h1 : ∑ j : Fin k, (if hj : j.val < S.card then f (e ⟨j.val, hj⟩).val else 0) =
      ∑ a : Fin S.card, f (e a).val := by
    let emb : Fin S.card ↪ Fin k := Fin.castLEEmb hk
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [emb, Fin.eta]
    · intro j _ hj
      have hnot : ¬ j.val < S.card := fun hlt ↦ hj <| Finset.mem_map.mpr
        ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [dite_eq_right hnot]
  rw [h1, Fintype.sum_equiv e (fun a ↦ f (e a).val) (fun x : S ↦ f x.val) (fun _ ↦ rfl),
    Finset.sum_coe_sort]

/-- **Rank-`k` orthogonal factorization of a real matrix.** Every real matrix `A : Matrix m n ℝ`
of rank at most `k` admits nonnegative weights `s : EuclideanSpace ℝ (Fin k)` and pairwise
orthogonal families `u : Fin k → EuclideanSpace ℝ m`, `w : Fin k → EuclideanSpace ℝ n` with
`‖u j‖ ≤ 1`, `‖w j‖ ≤ 1`, `∑ j, (s j) ^ 2 = ∑ i, ∑ t, (A i t) ^ 2`, and
`A i t = ∑ j, s j * u j i * w j t` for all `i, t`. -/
theorem exists_lowRank_orthogonal_factorization {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} (A : Matrix m n ℝ) (hA : A.rank ≤ k) :
    ∃ (s : EuclideanSpace ℝ (Fin k))
      (u : Fin k → EuclideanSpace ℝ m)
      (w : Fin k → EuclideanSpace ℝ n),
      (∀ j, 0 ≤ s j) ∧
      (∑ j : Fin k, (s j) ^ 2 = ∑ i : m, ∑ t : n, (A i t) ^ 2) ∧
      (∀ j, ‖u j‖ ≤ 1) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ⟪u j₁, u j₂⟫_ℝ = 0) ∧
      (∀ j, ‖w j‖ ≤ 1) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ⟪w j₁, w j₂⟫_ℝ = 0) ∧
      (∀ i t, A i t = ∑ j : Fin k, s j * u j i * w j t) := by
  classical
  have hGt : Aᴴ * A = Aᵀ * A := by simp [conjTranspose_eq_transpose_of_trivial]
  set G : Matrix n n ℝ := Aᴴ * A
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let v : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := hG.eigenvectorBasis
  let lam : n → ℝ := hG.eigenvalues
  have hlam_nn : ∀ t : n, 0 ≤ lam t := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A
  let y : n → EuclideanSpace ℝ m := fun t ↦ A.toEuclideanLin (v t)
  have hy_inner : ∀ t₁ t₂ : n, ⟪y t₁, y t₂⟫_ℝ = lam t₂ * ⟪v t₁, v t₂⟫_ℝ := fun t₁ t₂ ↦ by
    have hv_eig : (Aᵀ * A) *ᵥ ⇑(v t₂) = lam t₂ • ⇑(v t₂) := by
      rw [← hGt]; exact hG.mulVec_eigenvectorBasis t₂
    have hdot : (A *ᵥ ⇑(v t₁)) ⬝ᵥ (A *ᵥ ⇑(v t₂)) = ⇑(v t₁) ⬝ᵥ ((Aᵀ * A) *ᵥ ⇑(v t₂)) := by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hL : ⟪y t₁, y t₂⟫_ℝ = (A *ᵥ ⇑(v t₁)) ⬝ᵥ (A *ᵥ ⇑(v t₂)) := by
      rw [PiLp.inner_apply]
      simp only [y, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    have hR : ⟪v t₁, v t₂⟫_ℝ = ⇑(v t₁) ⬝ᵥ ⇑(v t₂) := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    rw [hL, hdot, hv_eig, dotProduct_smul, smul_eq_mul, hR]
  have hy_norm_sq : ∀ t : n, ‖y t‖ ^ 2 = lam t := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq, hy_inner, v.inner_eq_one, mul_one]
  have hy_orth : ∀ t₁ t₂ : n, t₁ ≠ t₂ → ⟪y t₁, y t₂⟫_ℝ = 0 := fun t₁ t₂ hne ↦ by
    rw [hy_inner, v.inner_eq_zero hne, mul_zero]
  have hy_zero : ∀ t : n, lam t = 0 → y t = 0 := fun t ht ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hy_norm_sq, ht]))
  set S_nz : Finset n := Finset.univ.filter fun t ↦ lam t ≠ 0
  have hcard_le : S_nz.card ≤ k := by
    have h1 : S_nz.card = Fintype.card {t : n // lam t ≠ 0} := by simp [S_nz, Fintype.card_subtype]
    have h2 : Fintype.card {t : n // lam t ≠ 0} = G.rank := hG.rank_eq_card_non_zero_eigs.symm
    have h3 : G.rank = A.rank := by rw [show G = Aᵀ * A from hGt]; exact rank_transpose_mul_self A
    omega
  let e : Fin S_nz.card ≃ S_nz := S_nz.equivFin.symm
  let s : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j : Fin k ↦
    if hj : j.val < S_nz.card then Real.sqrt (lam (e ⟨j.val, hj⟩).val) else 0
  let u : Fin k → EuclideanSpace ℝ m := fun j ↦
    if hj : j.val < S_nz.card then (Real.sqrt (lam (e ⟨j.val, hj⟩).val))⁻¹ • y
        (e ⟨j.val, hj⟩).val else 0
  let w : Fin k → EuclideanSpace ℝ n := fun j ↦
    if hj : j.val < S_nz.card then v (e ⟨j.val, hj⟩).val else 0
  have hlam_pos : ∀ (j : Fin k) (hj : j.val < S_nz.card), 0 < lam (e ⟨j.val, hj⟩).val := fun j hj ↦
    lt_of_le_of_ne (hlam_nn _) (Ne.symm (Finset.mem_filter.mp (e ⟨j.val, hj⟩).property).2)
  have he_ne : ∀ {j₁ j₂ : Fin k} (h₁ : j₁.val < S_nz.card) (h₂ : j₂.val < S_nz.card),
      j₁ ≠ j₂ → (e ⟨j₁.val, h₁⟩).val ≠ (e ⟨j₂.val, h₂⟩).val := fun h₁ h₂ hj heq ↦
    hj (Fin.ext (congrArg (Fin.val : Fin S_nz.card → ℕ) (e.injective (Subtype.ext heq))))
  refine ⟨s, u, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp [s]; split_ifs; exacts [Real.sqrt_nonneg _, le_rfl]
  · have hsum_s : ∑ j : Fin k, (s j) ^ 2 = ∑ t ∈ S_nz, lam t := by
      calc ∑ j : Fin k, (s j) ^ 2
          = ∑ j : Fin k, if hj : j.val < S_nz.card then lam (e ⟨j.val, hj⟩).val else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp [s]; split_ifs with hj
              · exact Real.sq_sqrt (hlam_nn _)
              · simp
        _ = ∑ t ∈ S_nz, lam t := sum_fin_dite_eq_sum_finset S_nz hcard_le e lam
    have hsum_all : ∑ t ∈ S_nz, lam t = ∑ t : n, lam t :=
      Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦
        not_not.mp (mt (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩) ht)
    have htr : ∑ t : n, lam t = ∑ i : m, ∑ t : n, (A i t) ^ 2 := by
      have hte : G.trace = ∑ t : n, lam t := by
        simpa [lam] using hG.trace_eq_sum_eigenvalues
      rw [← hte, show G = Aᵀ * A from hGt]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_comm
    exact hsum_s.trans (hsum_all.trans htr)
  · intro j; dsimp [u]; split_ifs with hj
    · have hsq : Real.sqrt (lam (e ⟨j.val, hj⟩).val) > 0 := Real.sqrt_pos.mpr (hlam_pos j hj)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq),
        show ‖y (e ⟨j.val, hj⟩).val‖ = Real.sqrt (lam (e ⟨j.val, hj⟩).val) by
          rw [← Real.sqrt_sq (norm_nonneg _), hy_norm_sq], inv_mul_cancel₀ hsq.ne']
    · simp
  · intro j₁ j₂ hj; dsimp [u]; split_ifs with h₁ h₂
    · rw [inner_smul_left, inner_smul_right, hy_orth _ _ (he_ne h₁ h₂ hj), mul_zero, mul_zero]
    · simp
    · simp
    · simp
  · intro j; dsimp [w]; split_ifs with hj
    · rw [v.norm_eq_one]
    · simp
  · intro j₁ j₂ hj; dsimp [w]; split_ifs with h₁ h₂
    · exact v.inner_eq_zero (he_ne h₁ h₂ hj)
    · simp
    · simp
    · simp
  · intro i t
    have hbasis : A i t = ∑ r : n, y r i * v r t := by
      let et : EuclideanSpace ℝ n := EuclideanSpace.single t (1 : ℝ)
      have hexp : et = ∑ r : n, v r t • v r := by
        conv_lhs => rw [← v.sum_repr' et]
        exact Finset.sum_congr rfl fun r _ ↦ by
          congr 1; simp [et, EuclideanSpace.inner_single_right]
      have happ := congrArg (fun z ↦ (A.toEuclideanLin z) i) hexp
      have hL : (A.toEuclideanLin et) i = A i t := by
        simp [et, toLpLin_apply, EuclideanSpace.single]
      have hR : (A.toEuclideanLin (∑ r : n, v r t • v r)) i = ∑ r : n, y r i * v r t := by
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [y, mul_comm]
      linarith
    have hnz : ∑ r : n, y r i * v r t = ∑ r ∈ S_nz, y r i * v r t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      have h0 : lam r = 0 :=
        not_not.mp (mt (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩) hr)
      simp [hy_zero r h0]
    rw [hbasis, hnz]
    symm
    calc ∑ j : Fin k, s j * u j i * w j t
        = ∑ j : Fin k, if hj : j.val < S_nz.card then
            y (e ⟨j.val, hj⟩).val i * v (e ⟨j.val, hj⟩).val t else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [s, u, w]; split_ifs with hj
            · have hsq : Real.sqrt (lam (e ⟨j.val, hj⟩).val) ≠ 0 :=
                (Real.sqrt_pos.mpr (hlam_pos j hj)).ne'
              simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hsq]
            · simp
      _ = ∑ r ∈ S_nz, y r i * v r t :=
          sum_fin_dite_eq_sum_finset S_nz hcard_le e fun r ↦ y r i * v r t

/-! ### Low-Rank Matrix Frobenius Covering Bound -/

private noncomputable def matrixToProdEuc {m n : Type*} (A : Matrix m n ℝ) :
    EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 fun p : m × n ↦ A p.1 p.2

private def prodEucToMatrix {m n : Type*} (z : EuclideanSpace ℝ (m × n)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ z (i, j)

private lemma matrixToProdEuc_dist {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    dist (matrixToProdEuc A) (matrixToProdEuc B) =
      Real.sqrt (∑ i : m, ∑ j : n, (A i j - B i j) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [matrixToProdEuc, Real.dist_eq]

private lemma matrixToProdEuc_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖matrixToProdEuc A‖ = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [matrixToProdEuc]

private lemma exists_unit_pi_finset_net {α : Type*} [Fintype α] (k : ℕ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ F : Finset (Fin k → EuclideanSpace ℝ α),
      (∀ u : Fin k → EuclideanSpace ℝ α, (∀ j, ‖u j‖ ≤ 1) →
        ∃ u' ∈ F, dist u u' ≤ ε / (8 * R)) ∧
      (F.card : ℝ) ≤ (18 * R / ε) ^ (k * Fintype.card α) := by
  classical
  have h18_ge : 1 + 16 * R / ε ≤ 18 * R / ε := by
    have h1 : 1 ≤ R / ε := (one_le_div hε).mpr hεR
    linarith [show 18 * R / ε = 18 * (R / ε) by ring, show 16 * R / ε = 16 * (R / ε) by ring]
  obtain ⟨M, _, hM_cov, hM_card⟩ := Metric.exists_closedBall_finset_net
    (0 : EuclideanSpace ℝ α) zero_le_one (by positivity : 0 < ε / (8 * R))
  have hM_card' : (M.card : ℝ) ≤ (18 * R / ε) ^ Fintype.card α := by
    rw [finrank_euclideanSpace, show 1 + 2 * 1 / (ε / (8 * R)) = 1 + 16 * R / ε by
      field_simp; ring] at hM_card
    exact hM_card.trans (pow_le_pow_left₀ (by positivity) h18_ge _)
  refine ⟨Fintype.piFinset fun _ : Fin k ↦ M, ?_, ?_⟩
  · intro u hu
    have hex : ∀ j : Fin k, ∃ y ∈ M, dist (u j) y ≤ ε / (8 * R) := fun j ↦
      hM_cov (u j) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu j)
    refine ⟨fun j ↦ (hex j).choose, Fintype.mem_piFinset.mpr fun j ↦ (hex j).choose_spec.1, ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    exact fun j ↦ (hex j).choose_spec.2
  · calc ((Fintype.piFinset fun _ : Fin k ↦ M).card : ℝ)
        = (M.card : ℝ) ^ k := by simp [Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
      _ ≤ ((18 * R / ε) ^ Fintype.card α) ^ k := pow_le_pow_left₀ (by positivity) hM_card' k
      _ = (18 * R / ε) ^ (k * Fintype.card α) := by rw [← pow_mul, mul_comm (Fintype.card α) k]

private lemma frobenius_recon_dist_le {m n : Type*} [Fintype m] [Fintype n] {k : ℕ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {A B : Matrix m n ℝ}
    {s s' : EuclideanSpace ℝ (Fin k)}
    {u u' : Fin k → EuclideanSpace ℝ m} {w w' : Fin k → EuclideanSpace ℝ n}
    (hA : ∀ i t, A i t = ∑ j : Fin k, s j * u j i * w j t)
    (hB : ∀ i t, B i t = ∑ j : Fin k, s' j * u' j i * w' j t)
    (hs'_norm : ‖s'‖ ≤ R) (hs_dist : ‖s - s'‖ ≤ ε / 8)
    (hu_norm : ∀ j, ‖u j‖ ≤ 1)
    (hu'_norm : ∀ j, ‖u' j‖ ≤ 1) (hu'_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ⟪u' j₁, u' j₂⟫_ℝ = 0)
    (hw_norm : ∀ j, ‖w j‖ ≤ 1) (hw_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ⟪w j₁, w j₂⟫_ℝ = 0)
    (hu_dist : ∀ j, ‖u j - u' j‖ ≤ ε / (4 * R))
    (hw_dist : ∀ j, ‖w j - w' j‖ ≤ ε / (8 * R)) :
    dist (matrixToProdEuc A) (matrixToProdEuc B) ≤ ε / 2 := by
  let D₁ : Matrix m n ℝ := Matrix.of fun i t ↦ ∑ j : Fin k, (s j - s' j) * u j i * w j t
  let D₂ : Matrix m n ℝ := Matrix.of fun i t ↦ ∑ j : Fin k, s' j * (u j i - u' j i) * w j t
  let D₃ : Matrix m n ℝ := Matrix.of fun i t ↦ ∑ j : Fin k, s' j * u' j i * (w j t - w' j t)
  have hsplit : matrixToProdEuc A - matrixToProdEuc B =
      matrixToProdEuc D₁ + matrixToProdEuc D₂ + matrixToProdEuc D₃ := by
    ext ⟨i, t⟩
    simp only [matrixToProdEuc, PiLp.sub_apply, PiLp.add_apply, D₁, D₂, D₃, Matrix.of_apply,
      hA i t, hB i t, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hD₁ : ‖matrixToProdEuc D₁‖ ≤ ε / 8 := by
    rw [matrixToProdEuc_norm]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hEq : ∑ i : m, ∑ t : n, (D₁ i t) ^ 2 =
        ∑ i : m, ∑ t : n, (∑ j : Fin k, ((s j - s' j) • u j) i * w j t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        simp [D₁, PiLp.smul_apply, smul_eq_mul]
    rw [hEq]
    calc ∑ i : m, ∑ t : n, (∑ j : Fin k, ((s j - s' j) • u j) i * w j t) ^ 2
        ≤ ∑ j : Fin k, ‖(s j - s' j) • u j‖ ^ 2 :=
          sum_sq_outer_le_of_right_orthogonal (fun j ↦ (s j - s' j) • u j) w hw_norm hw_orth
      _ ≤ ∑ j : Fin k, (s j - s' j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hu2 : ‖u j‖ ^ 2 ≤ 1 := by nlinarith [hu_norm j, norm_nonneg (u j)]
          nlinarith [sq_nonneg (s j - s' j)]
      _ = ‖s - s'‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.sub_apply]
      _ ≤ (ε / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_dist 2
  have hD₂ : ‖matrixToProdEuc D₂‖ ≤ ε / 4 := by
    rw [matrixToProdEuc_norm]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hEq : ∑ i : m, ∑ t : n, (D₂ i t) ^ 2 =
        ∑ i : m, ∑ t : n, (∑ j : Fin k, (s' j • (u j - u' j)) i * w j t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        simp [D₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hEq]
    calc ∑ i : m, ∑ t : n, (∑ j : Fin k, (s' j • (u j - u' j)) i * w j t) ^ 2
        ≤ ∑ j : Fin k, ‖s' j • (u j - u' j)‖ ^ 2 :=
          sum_sq_outer_le_of_right_orthogonal (fun j ↦ s' j • (u j - u' j)) w hw_norm hw_orth
      _ ≤ ∑ j : Fin k, (s' j) ^ 2 * (ε / (4 * R)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hu_dist j) 2) (sq_nonneg _)
      _ = ‖s'‖ ^ 2 * (ε / (4 * R)) ^ 2 := by
          rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
      _ ≤ R ^ 2 * (ε / (4 * R)) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs'_norm 2) (by positivity)
      _ = (ε / 4) ^ 2 := by field_simp [hR.ne']
  have hD₃ : ‖matrixToProdEuc D₃‖ ≤ ε / 8 := by
    rw [matrixToProdEuc_norm]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hEq : ∑ i : m, ∑ t : n, (D₃ i t) ^ 2 =
        ∑ i : m, ∑ t : n, (∑ j : Fin k, u' j i * (s' j • (w j - w' j)) t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        simp only [D₃, Matrix.of_apply]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hEq]
    calc ∑ i : m, ∑ t : n, (∑ j : Fin k, u' j i * (s' j • (w j - w' j)) t) ^ 2
        ≤ ∑ j : Fin k, ‖s' j • (w j - w' j)‖ ^ 2 :=
          sum_sq_outer_le_of_left_orthogonal u' (fun j ↦ s' j • (w j - w' j)) hu'_norm hu'_orth
      _ ≤ ∑ j : Fin k, (s' j) ^ 2 * (ε / (8 * R)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hw_dist j) 2) (sq_nonneg _)
      _ = ‖s'‖ ^ 2 * (ε / (8 * R)) ^ 2 := by
          rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
      _ ≤ R ^ 2 * (ε / (8 * R)) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs'_norm 2) (by positivity)
      _ = (ε / 8) ^ 2 := by field_simp [hR.ne']
  rw [dist_eq_norm, hsplit]
  linarith [norm_add_le (matrixToProdEuc D₁ + matrixToProdEuc D₂) (matrixToProdEuc D₃),
    norm_add_le (matrixToProdEuc D₁) (matrixToProdEuc D₂)]

/-- **Frobenius covering number for low-rank real matrices (general finite index types).**
For any finite index types `m, n`, rank bound `k : ℕ`, radius `R > 0`, accuracy `0 < ε ≤ R`,
and any subset `S` of real `m × n` matrices of rank at most `k` and squared Frobenius norm at most
`R ^ 2`, there exists an internal finite `ε`-net `𝒩 ⊆ S` in Frobenius distance of cardinality at
most `(18 * R / ε) ^ (k * (Fintype.card m + Fintype.card n + 1))`. -/
theorem exists_lowRank_frobenius_net_card {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (S : Set (Matrix m n ℝ))
    (hS : ∀ A ∈ S, A.rank ≤ k ∧ ∑ i : m, ∑ j : n, (A i j) ^ 2 ≤ R ^ 2) :
    ∃ 𝒩 : Finset (Matrix m n ℝ),
      (𝒩 : Set (Matrix m n ℝ)) ⊆ S ∧
      (∀ A ∈ S, ∃ A' ∈ 𝒩, Real.sqrt (∑ i : m, ∑ j : n, (A i j - A' i j) ^ 2) ≤ ε) ∧
      (𝒩.card : ℝ) ≤ (18 * R / ε) ^ (k * (Fintype.card m + Fintype.card n + 1)) := by
  classical
  have h18_ge : 1 + 16 * R / ε ≤ 18 * R / ε := by
    have h1 : 1 ≤ R / ε := (one_le_div hε).mpr hεR
    linarith [show 18 * R / ε = 18 * (R / ε) by ring, show 16 * R / ε = 16 * (R / ε) by ring]
  obtain ⟨𝒩_s, h𝒩s_mem, h𝒩s_cov, h𝒩s_card⟩ :=
    Metric.exists_euclidean_closedBall_finset_net k hR.le (by positivity : 0 < ε / 8)
  have h𝒩s_card' : (𝒩_s.card : ℝ) ≤ (18 * R / ε) ^ k := by
    rw [show 1 + 2 * R / (ε / 8) = 1 + 16 * R / ε by field_simp; ring] at h𝒩s_card
    exact h𝒩s_card.trans (pow_le_pow_left₀ (by positivity) h18_ge k)
  obtain ⟨F_U, hFU_cov_all, hFU_card⟩ := exists_unit_pi_finset_net (α := m) k hR hε hεR
  let O_m : Set (Fin k → EuclideanSpace ℝ m) :=
    {u | (∀ j, ‖u j‖ ≤ 1) ∧ ∀ j₁ j₂, j₁ ≠ j₂ → ⟪u j₁, u j₂⟫_ℝ = 0}
  obtain ⟨𝒩_U, h𝒩U_sub, h𝒩U_card_le, h𝒩U_cov⟩ :=
    Metric.exists_internal_finset_net_of_external (S := O_m) (F := F_U) (ε := ε / (4 * R))
      fun u hu ↦ by
        obtain ⟨u', hu', hd⟩ := hFU_cov_all u hu.1
        exact ⟨u', hu', by linarith [show (ε / (4 * R)) / 2 = ε / (8 * R) by ring]⟩
  have h𝒩U_card' : (𝒩_U.card : ℝ) ≤ (18 * R / ε) ^ (k * Fintype.card m) :=
    (Nat.cast_le.mpr h𝒩U_card_le).trans hFU_card
  obtain ⟨𝒩_W, h𝒩W_cov, h𝒩W_card'⟩ := exists_unit_pi_finset_net (α := n) k hR hε hεR
  let recon : EuclideanSpace ℝ (Fin k) × (Fin k → EuclideanSpace ℝ m) ×
      (Fin k → EuclideanSpace ℝ n) → Matrix m n ℝ := fun p ↦
    Matrix.of fun i t ↦ ∑ j : Fin k, p.1 j * p.2.1 j i * p.2.2 j t
  let F_euc : Finset (EuclideanSpace ℝ (m × n)) :=
    (𝒩_s ×ˢ (𝒩_U ×ˢ 𝒩_W)).image (fun p ↦ matrixToProdEuc (recon p))
  have hF_cov : ∀ z ∈ matrixToProdEuc '' S, ∃ z' ∈ F_euc, dist z z' ≤ ε / 2 := by
    rintro z ⟨A, hAS, rfl⟩
    obtain ⟨hrank, hfrob⟩ := hS A hAS
    obtain ⟨s, u, w, _, hs_sq, hu_norm, hu_orth, hw_norm, hw_orth, hA_eq⟩ :=
      exists_lowRank_orthogonal_factorization A hrank
    have hs_ball : s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_sq_le_sq (by rw [EuclideanSpace.real_norm_sq_eq, hs_sq]; exact hfrob) hR.le
    obtain ⟨s', hs'_mem, hs'_dist⟩ := h𝒩s_cov s hs_ball
    obtain ⟨u', hu'_mem, hu'_dist⟩ := h𝒩U_cov u ⟨hu_norm, hu_orth⟩
    obtain ⟨w', hw'_mem, hw'_dist⟩ := h𝒩W_cov w hw_norm
    refine ⟨matrixToProdEuc (recon (s', u', w')), Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨hs'_mem, Finset.mem_product.mpr ⟨hu'_mem, hw'_mem⟩⟩), ?_⟩
    exact frobenius_recon_dist_le hR hε hA_eq (fun _ _ ↦ rfl) (h𝒩s_mem s' hs'_mem) hs'_dist
      hu_norm (h𝒩U_sub hu'_mem).1 (h𝒩U_sub hu'_mem).2 hw_norm hw_orth
      (fun j ↦ by rw [← dist_eq_norm]; exact (dist_pi_le_iff (by positivity)).mp hu'_dist j)
      (fun j ↦ by rw [← dist_eq_norm]; exact (dist_pi_le_iff (by positivity)).mp hw'_dist j)
  obtain ⟨𝒩_euc, h𝒩euc_sub, h𝒩euc_card, h𝒩euc_cov⟩ :=
    Metric.exists_internal_finset_net_of_external hF_cov
  refine ⟨𝒩_euc.image prodEucToMatrix, ?_, ?_, ?_⟩
  · intro A' hA'
    rcases Finset.mem_image.mp hA' with ⟨z, hz, rfl⟩
    rcases h𝒩euc_sub hz with ⟨A, hAS, rfl⟩
    rwa [show prodEucToMatrix (matrixToProdEuc A) = A by ext i j; rfl]
  · intro A hAS
    obtain ⟨z', hz', hdist⟩ := h𝒩euc_cov (matrixToProdEuc A) ⟨A, hAS, rfl⟩
    refine ⟨prodEucToMatrix z', Finset.mem_image_of_mem _ hz', ?_⟩
    rwa [← matrixToProdEuc_dist, show matrixToProdEuc (prodEucToMatrix z') = z' by ext ⟨i, j⟩; rfl]
  · have hF_card : (F_euc.card : ℝ) ≤
        (18 * R / ε) ^ (k * (Fintype.card m + Fintype.card n + 1)) := by
      calc (F_euc.card : ℝ)
          ≤ ((𝒩_s ×ˢ (𝒩_U ×ˢ 𝒩_W)).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = (𝒩_s.card : ℝ) * ((𝒩_U.card : ℝ) * (𝒩_W.card : ℝ)) := by
            simp only [Finset.card_product, Nat.cast_mul]
        _ ≤ (18 * R / ε) ^ k *
              ((18 * R / ε) ^ (k * Fintype.card m) * (18 * R / ε) ^ (k * Fintype.card n)) := by
            gcongr
        _ = (18 * R / ε) ^ (k * (Fintype.card m + Fintype.card n + 1)) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    exact (Nat.cast_le.mpr ((Finset.card_image_le).trans h𝒩euc_card)).trans hF_card

/-- **Frobenius covering number for low-rank real `N × T` matrices.** For any dimensions
`N T : ℕ`, rank bound `k : ℕ`, radius `R > 0`, accuracy `0 < ε ≤ R`, and subset `S` of real
`N × T` matrices of rank at most `k` and squared Frobenius norm at most `R ^ 2`, there exists an
internal finite `ε`-net `𝒩 ⊆ S` with `(𝒩.card : ℝ) ≤ (18 * R / ε) ^ (k * (N + T + 1))`. -/
theorem exists_lowRank_frobenius_net (N T k : ℕ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (S : Set (Matrix (Fin N) (Fin T) ℝ))
    (hS : ∀ A ∈ S, A.rank ≤ k ∧ ∑ i : Fin N, ∑ j : Fin T, (A i j) ^ 2 ≤ R ^ 2) :
    ∃ 𝒩 : Finset (Matrix (Fin N) (Fin T) ℝ),
      (𝒩 : Set (Matrix (Fin N) (Fin T) ℝ)) ⊆ S ∧
      (∀ A ∈ S, ∃ A' ∈ 𝒩, Real.sqrt (∑ i : Fin N, ∑ j : Fin T, (A i j - A' i j) ^ 2) ≤ ε) ∧
      (𝒩.card : ℝ) ≤ (18 * R / ε) ^ (k * (N + T + 1)) := by
  simpa only [Fintype.card_fin] using
    exists_lowRank_frobenius_net_card (m := Fin N) (n := Fin T) (k := k) hR hε hεR S hS

/-- **Non-degenerate low-rank matrix covering witness (`N = 2`, `T = 2`, `k = 1`, `R = 2`,
`ε = 1`).** The rank-at-most-1 Frobenius ball of radius `2` in `ℝ^{2 × 2}` contains a nonzero
rank-1 matrix of squared Frobenius norm `2`, and admits a nonempty internal `1`-net of cardinality
at most `36 ^ 5`. -/
theorem lowRank_frobenius_net_witness :
    let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      {A | A.rank ≤ 1 ∧ ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2 ≤ (2 : ℝ) ^ 2}
    (∃ A₀ ∈ S, A₀ ≠ 0 ∧ A₀.rank = 1) ∧
    (∃ 𝒩 : Finset (Matrix (Fin 2) (Fin 2) ℝ),
      𝒩.Nonempty ∧
      (𝒩 : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ S ∧
      (∀ A ∈ S, ∃ A' ∈ 𝒩, Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A i j - A' i j) ^ 2) ≤ 1) ∧
      (𝒩.card : ℝ) ≤ (36 : ℝ) ^ 5) := by
  intro S
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 0] ![1, 1]
  have hA₀_ne : A₀ ≠ 0 := by
    intro h
    have h00 : A₀ 0 0 = 0 := by rw [h]; rfl
    simp [A₀] at h00
  have hA₀_rank_le : A₀.rank ≤ 1 := Matrix.rank_vecMulVec_le ![1, 0] ![1, 1]
  have hA₀_rank_pos : 0 < A₀.rank := by
    by_contra h0
    have hr0 : A₀.rank = 0 := by omega
    obtain ⟨_, _, _, _, _, _, _, _, _, hrec⟩ :=
      exists_lowRank_orthogonal_factorization (k := 0) A₀ hr0.le
    exact hA₀_ne (by ext i j; simpa using hrec i j)
  have hA₀_frob : ∑ i : Fin 2, ∑ j : Fin 2, (A₀ i j) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    simp [A₀, Fin.sum_univ_two]; norm_num
  have hA₀_mem : A₀ ∈ S := ⟨hA₀_rank_le, hA₀_frob⟩
  obtain ⟨𝒩, hsub, hcov, hcard⟩ := exists_lowRank_frobenius_net 2 2 1
    (R := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num) S fun _ hA ↦ hA
  obtain ⟨A', hA'_mem, _⟩ := hcov A₀ hA₀_mem
  refine ⟨⟨A₀, hA₀_mem, hA₀_ne, by omega⟩, ⟨𝒩, ⟨A', hA'_mem⟩, hsub, hcov, ?_⟩⟩
  linarith [show (18 * (2 : ℝ) / 1) ^ (1 * (2 + 2 + 1)) = (36 : ℝ) ^ 5 by norm_num]

end Matrix
