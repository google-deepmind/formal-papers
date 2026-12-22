/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Poláčik–Quittner–Souplet Metric Doubling Lemma

This module formalizes the Poláčik–Quittner–Souplet (2007) Metric Doubling Lemma in complete and
compact metric spaces, together with its specializations to open subsets of Banach spaces, the
segment-connectedness equality between complement and frontier distances, and concrete positive and
sharpness witnesses on $\mathbb{R}$ and $\mathbb{R}^1$. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Unlike classical formulations requiring $M > 0$ globally on $D$, the hypotheses require only
nonnegativity $0 \le M(x)$ on $D$; the threshold condition $2k < M(y)\,\mathrm{infDist}(y, \Gamma)$
with $0 < k$ automatically forces $0 < M(y)$, $0 < \mathrm{infDist}(y, \Gamma)$, and nonemptiness
of $\Gamma$ (guarding Mathlib's totalized convention $\mathrm{infDist}(y, \emptyset) = 0$).

## Main declarations

* `Metric.pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist`: extraction of $0 < M(x)$,
  $0 < \mathrm{infDist}(x, \Gamma)$, $\Gamma \ne \emptyset$, and closed-ball disjointness from
  $2k < M(x)\,\mathrm{infDist}(x, \Gamma)$.
* `Metric.exists_doubling_point_of_completeSpace`: Poláčik–Quittner–Souplet metric doubling lemma
  in a complete metric space for a closed set $S$ and subset $D \subseteq S$ with
  $\Gamma = S \setminus D$.
* `Metric.exists_doubling_point_of_compactSpace`: specialization to compact metric spaces.
* `Metric.exists_doubling_point_of_compl`: specialization with $S = \mathrm{univ}$ and
  $\Gamma = D^c$, yielding $\overline{B}(x, k / M(x)) \subseteq D$.
* `Metric.infDist_compl_eq_infDist_frontier_of_mem`: equality $\mathrm{infDist}(y, D^c) =
  \mathrm{infDist}(y, \partial D)$ for $y \in D$ in a real seminormed space.
* `Metric.exists_doubling_point_of_isOpen_frontier_metric`,
  `Metric.exists_doubling_point_of_isOpen_frontier`,
  `Metric.exists_doubling_point_of_isOpen`,
  `Metric.exists_doubling_point_of_isOpen_continuousOn`: open-domain specializations in complete
  metric and Banach spaces using $\mathrm{infDist}(\cdot, D^c)$ and
  $\mathrm{infDist}(\cdot, \partial D)$.
* `Metric.exists_doubling_point_Ioi_inv`,
  `Metric.exists_doubling_point_Ioi_with_zeros`,
  `Metric.exists_doubling_point_Icc_compact`,
  `Metric.exists_doubling_point_euclidean_one`: positive non-vacuity witnesses on $(0, \infty)$,
  the compact interval $[0, 2]$, and $\mathbb{R}^1$ (including critical zeros $M(z) = 0$ and
  strict jump $x \ne y$).
* `Metric.not_exists_doubling_point_of_not_bddAbove_compact`,
  `Metric.not_exists_doubling_point_of_not_completeSpace`: sharpness counterexamples showing
  failure when boundedness on compact subsets of $D$ or completeness of the ambient space is
  dropped.

## References

* P. Poláčik, P. Quittner, and P. Souplet, *Singularity and decay estimates in superlinear
  problems via Liouville-type theorems. I. Elliptic equations and systems*, Duke Math. J.
  **139** (2007), no. 3, 555–579, `doi:10.1215/s0012-7094-07-13935-8`, Lemma 5.1.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, Amer. Math. Soc., Providence, RI, 2001, `doi:10.1090/gsm/033`.
* Xiaoqiang Sun, Jiguang Bao, *Pointwise A Priori Estimates for Solutions to Some p-Laplacian
  Equations*, arXiv:2107.12767 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### 1. Threshold positivity and complete/compact metric doubling -/

section CompleteMetric

/-- From `0 < k`, `0 ≤ M x`, and `2 * k < M x * infDist x Γ`, deduce `0 < M x`,
`0 < infDist x Γ`, `Γ.Nonempty`, and `Disjoint (closedBall x (k / M x)) Γ`. -/
theorem pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist
    {X : Type*} [PseudoMetricSpace X] {Γ : Set X} {M : X → ℝ} {k : ℝ} {x : X}
    (hk : 0 < k) (hMx : 0 ≤ M x) (hx : 2 * k < M x * infDist x Γ) :
    0 < M x ∧ 0 < infDist x Γ ∧ Γ.Nonempty ∧ Disjoint (closedBall x (k / M x)) Γ := by
  have hprod_pos : 0 < M x * infDist x Γ := lt_trans (by linarith) hx
  have hM_pos : 0 < M x := pos_of_mul_pos_left hprod_pos infDist_nonneg
  have hinf_pos : 0 < infDist x Γ := pos_of_mul_pos_right hprod_pos hMx
  have hΓ_ne : Γ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, infDist_empty] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  have hrad : k / M x < infDist x Γ := (div_lt_iff₀ hM_pos).mpr (by linarith)
  exact ⟨hM_pos, hinf_pos, hΓ_ne, disjoint_closedBall_of_lt_infDist hrad⟩

/-- The Poláčik–Quittner–Souplet metric doubling lemma in a complete metric space `X`: given a
closed set `S`, a subset `D ⊆ S`, a function `M : X → ℝ` that is nonnegative on `D` and bounded
above on compact subsets of `D`, and `y ∈ D` satisfying `2 * k < M y * infDist y (S \ D)` for
`0 < k`, there exists `x ∈ D` with `2 * k < M x * infDist x (S \ D)`, `M y ≤ M x`, and
`M z ≤ 2 * M x` for every `z ∈ D ∩ closedBall x (k / M x)`. -/
theorem exists_doubling_point_of_completeSpace
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S D : Set X} (hS : IsClosed S) (hDS : D ⊆ S)
    {M : X → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y (S \ D)) :
    ∃ x ∈ D, 2 * k < M x * infDist x (S \ D) ∧ M y ≤ M x ∧
      ∀ z ∈ D ∩ closedBall x (k / M x), M z ≤ 2 * M x := by
  classical
  obtain ⟨hMy_pos, -, -, -⟩ :=
    pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist hk (hM_nonneg y hyD) hy
  by_contra hno
  let Q (n : ℕ) (u : X) : Prop :=
    u ∈ D ∧ 2 * k < M u * infDist u (S \ D) ∧ 2 ^ n * M y ≤ M u
  have hQ0 : Q 0 y := ⟨hyD, hy, by simp⟩
  have hstep : ∀ n u, Q n u → ∃ v, Q (n + 1) v ∧ dist u v ≤ k / M u := by
    intro n u ⟨huD, hu_cond, hu_pow⟩
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hMyu : M y ≤ M u := le_trans (le_mul_of_one_le_left hMy_pos.le hpow_ge) hu_pow
    have hMu_pos : 0 < M u := lt_of_lt_of_le hMy_pos hMyu
    have hnot_all : ¬ ∀ z ∈ D ∩ closedBall u (k / M u), M z ≤ 2 * M u := fun hall ↦
      hno ⟨u, huD, hu_cond, hMyu, hall⟩
    push Not at hnot_all
    obtain ⟨v, ⟨hvD, hv_ball⟩, hMv_gt⟩ := hnot_all
    have huv : dist u v ≤ k / M u := by rwa [mem_closedBall, dist_comm] at hv_ball
    have htri : infDist u (S \ D) ≤ infDist v (S \ D) + dist u v := infDist_le_infDist_add_dist
    have hk_lt : k < M u * infDist v (S \ D) := by
      calc
        k = 2 * k - k := by ring
        _ < M u * infDist u (S \ D) - M u * (k / M u) := by
          rw [mul_div_cancel₀ k hMu_pos.ne']
          linarith
        _ ≤ M u * (infDist v (S \ D) + dist u v) - M u * dist u v := by gcongr
        _ = M u * infDist v (S \ D) := by ring
    have hv_inf_pos : 0 < infDist v (S \ D) :=
      pos_of_mul_pos_right (lt_trans hk hk_lt) hMu_pos.le
    have hv_cond : 2 * k < M v * infDist v (S \ D) := by
      calc
        2 * k < 2 * (M u * infDist v (S \ D)) := by linarith
        _ = (2 * M u) * infDist v (S \ D) := by ring
        _ < M v * infDist v (S \ D) := mul_lt_mul_of_pos_right hMv_gt hv_inf_pos
    have hv_pow : 2 ^ (n + 1) * M y ≤ M v := by
      calc
        2 ^ (n + 1) * M y = 2 * (2 ^ n * M y) := by ring
        _ ≤ 2 * M u := by linarith
        _ ≤ M v := hMv_gt.le
    exact ⟨v, ⟨hvD, hv_cond, hv_pow⟩, huv⟩
  let seq : (n : ℕ) → { u : X // Q n u } :=
    Nat.rec ⟨y, hQ0⟩ fun n prev ↦
      ⟨(hstep n prev.val prev.property).choose, (hstep n prev.val prev.property).choose_spec.1⟩
  let x : ℕ → X := fun n ↦ (seq n).val
  have hxD : ∀ n, x n ∈ D := fun n ↦ (seq n).property.1
  have hx_pow : ∀ n, 2 ^ n * M y ≤ M (x n) := fun n ↦ (seq n).property.2.2
  have hx_dist : ∀ n, dist (x n) (x (n + 1)) ≤ (2 * k / M y) / 2 / (2 : ℝ) ^ n := by
    intro n
    have hstep_dist : dist (x n) (x (n + 1)) ≤ k / M (x n) :=
      (hstep n (seq n).val (seq n).property).choose_spec.2
    have hpow_pos : 0 < (2 : ℝ) ^ n * M y := by positivity
    have hdiv_le : k / M (x n) ≤ k / ((2 : ℝ) ^ n * M y) :=
      div_le_div_of_nonneg_left hk.le hpow_pos (hx_pow n)
    have h_eq : k / ((2 : ℝ) ^ n * M y) = (2 * k / M y) / 2 / (2 : ℝ) ^ n := by field_simp
    exact hstep_dist.trans (hdiv_le.trans_eq h_eq)
  have hx_cauchy : CauchySeq x := cauchySeq_of_le_geometric_two hx_dist
  obtain ⟨x_inf, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hdist_lim : dist y x_inf ≤ 2 * k / M y := by
    simpa [x, seq] using dist_le_of_le_geometric_two_of_tendsto₀ hx_dist hx_lim
  have hlt_inf : dist y x_inf < infDist y (S \ D) :=
    hdist_lim.trans_lt ((div_lt_iff₀ hMy_pos).mpr (by linarith))
  have hx_not_sdiff : x_inf ∉ S \ D := notMem_of_dist_lt_infDist hlt_inf
  have hx_mem_S : x_inf ∈ S :=
    hS.mem_of_tendsto hx_lim (Eventually.of_forall fun n ↦ hDS (hxD n))
  have hx_mem_D : x_inf ∈ D := by
    by_contra hnot
    exact hx_not_sdiff ⟨hx_mem_S, hnot⟩
  have hK_cpt : IsCompact (insert x_inf (Set.range x)) := hx_lim.isCompact_insert_range
  have hK_sub : insert x_inf (Set.range x) ⊆ D := by
    rintro z (rfl | ⟨n, rfl⟩)
    · exact hx_mem_D
    · exact hxD n
  obtain ⟨B, hB⟩ := hM_bdd (insert x_inf (Set.range x)) hK_sub hK_cpt
  have h_unbdd :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * M y) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hMy_pos
  obtain ⟨n, hn⟩ := (h_unbdd.eventually_gt_atTop B).exists
  have hx_mem_img : M (x n) ∈ M '' insert x_inf (Set.range x) :=
    ⟨x n, Set.mem_insert_of_mem _ (Set.mem_range_self n), rfl⟩
  linarith [hx_pow n, hB hx_mem_img]

/-- Specialization of the Poláčik–Quittner–Souplet metric doubling lemma to a compact metric
space `X` (completeness holds automatically via `complete_of_compact`). -/
theorem exists_doubling_point_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {S D : Set X} (hS : IsClosed S) (hDS : D ⊆ S)
    {M : X → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y (S \ D)) :
    ∃ x ∈ D, 2 * k < M x * infDist x (S \ D) ∧ M y ≤ M x ∧
      ∀ z ∈ D ∩ closedBall x (k / M x), M z ≤ 2 * M x :=
  exists_doubling_point_of_completeSpace hS hDS hM_nonneg hM_bdd hk hyD hy

/-- Specialization of `exists_doubling_point_of_completeSpace` to `S = univ` and `Γ = Dᶜ`,
giving the whole closed ball `closedBall x (k / M x) ⊆ D`. -/
theorem exists_doubling_point_of_compl
    {X : Type*} [MetricSpace X] [CompleteSpace X] {D : Set X}
    {M : X → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y Dᶜ) :
    ∃ x ∈ D, 2 * k < M x * infDist x Dᶜ ∧ M y ≤ M x ∧
      closedBall x (k / M x) ⊆ D ∧ ∀ z ∈ closedBall x (k / M x), M z ≤ 2 * M x := by
  have hy' : 2 * k < M y * infDist y (Set.univ \ D) := by
    simpa only [← Set.compl_eq_univ_sdiff] using hy
  obtain ⟨x, hxD, hx, hMyx, hball⟩ :=
    exists_doubling_point_of_completeSpace isClosed_univ (Set.subset_univ D)
      hM_nonneg hM_bdd hk hyD hy'
  rw [← Set.compl_eq_univ_sdiff] at hx
  obtain ⟨-, -, -, hdisj⟩ :=
    pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist hk (hM_nonneg x hxD) hx
  have hsub : closedBall x (k / M x) ⊆ D := by
    simpa [Set.disjoint_compl_right_iff_subset] using hdisj
  exact ⟨x, hxD, hx, hMyx, hsub, fun z hz ↦ hball z ⟨hsub hz, hz⟩⟩

end CompleteMetric

/-! ### 2. Frontier distance identity and open-domain specializations -/

section OpenDomain

/-- In a real seminormed space `E`, for any subset `D : Set E` and any point `y ∈ D`, the
distance from `y` to `Dᶜ` equals the distance from `y` to `frontier D`, proved via segment
connectedness along `[y, z]` for `z ∈ Dᶜ`. -/
theorem infDist_compl_eq_infDist_frontier_of_mem
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {y : E} (hy : y ∈ D) :
    infDist y Dᶜ = infDist y (frontier D) := by
  by_cases hDc : Dᶜ.Nonempty
  · have hseg : ∀ z ∈ Dᶜ, ∃ w ∈ frontier D, dist y w ≤ dist y z := by
      intro z hz
      let γ : Set.Icc (0 : ℝ) 1 → E := fun t ↦ (1 - (t : ℝ)) • y + (t : ℝ) • z
      have hγ : Continuous γ := by fun_prop
      have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      let S : Set (Set.Icc (0 : ℝ) 1) := γ ⁻¹' D
      have h0 : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
        simpa [S, γ] using hy
      have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∉ S := by
        simpa [S, γ] using hz
      have hS_ne_univ : S ≠ Set.univ := fun h ↦ h1 (h ▸ Set.mem_univ _)
      obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨⟨_, h0⟩, hS_ne_univ⟩
      refine ⟨γ t, hγ.frontier_preimage_subset D ht, ?_⟩
      have hsub : y - γ t = (t : ℝ) • (y - z) := by
        simp only [γ, sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
    have hDc_ne : Dᶜ.Nonempty := hDc
    obtain ⟨z₀, hz₀⟩ := hDc
    obtain ⟨w₀, hw₀, -⟩ := hseg z₀ hz₀
    have hfr_sub : frontier D ⊆ closure Dᶜ := by
      rw [frontier_eq_closure_inter_closure]
      exact Set.inter_subset_right
    refine le_antisymm ?_ ?_
    · rw [← infDist_closure (x := y) (s := Dᶜ)]
      exact infDist_le_infDist_of_subset hfr_sub ⟨w₀, hw₀⟩
    · refine (le_infDist hDc_ne).mpr fun z hz ↦ ?_
      obtain ⟨w, hw, hdw⟩ := hseg z hz
      exact (infDist_le_dist_of_mem hw).trans hdw
  · have hD_univ : D = Set.univ :=
      Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hDc)
    subst hD_univ
    simp

/-- Open-domain metric doubling in a general complete metric space `X` using `frontier D`
(`S = closure D`, `S \ D = frontier D`). -/
theorem exists_doubling_point_of_isOpen_frontier_metric
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {D : Set X} (hD : IsOpen D)
    {M : X → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y (frontier D)) :
    ∃ x ∈ D, 2 * k < M x * infDist x (frontier D) ∧ M y ≤ M x ∧
      ∀ z ∈ D ∩ closedBall x (k / M x), M z ≤ 2 * M x := by
  have hy' : 2 * k < M y * infDist y (closure D \ D) := by rwa [← hD.frontier_eq]
  obtain ⟨x, hxD, hx, hMyx, hball⟩ :=
    exists_doubling_point_of_completeSpace isClosed_closure subset_closure
      hM_nonneg hM_bdd hk hyD hy'
  rw [← hD.frontier_eq] at hx
  exact ⟨x, hxD, hx, hMyx, hball⟩

/-- Open-domain metric doubling in a real Banach space `E` using `frontier D`, ensuring the
full doubling ball `closedBall x (k / M x)` stays inside `D`. -/
theorem exists_doubling_point_of_isOpen_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D)
    {M : E → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : E} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y (frontier D)) :
    ∃ x ∈ D, 2 * k < M x * infDist x (frontier D) ∧ M y ≤ M x ∧
      closedBall x (k / M x) ⊆ D ∧ ∀ z ∈ closedBall x (k / M x), M z ≤ 2 * M x := by
  obtain ⟨x, hxD, hx, hMyx, hball⟩ :=
    exists_doubling_point_of_isOpen_frontier_metric hD hM_nonneg hM_bdd hk hyD hy
  have hx_compl : 2 * k < M x * infDist x Dᶜ := by
    rwa [infDist_compl_eq_infDist_frontier_of_mem hxD]
  obtain ⟨-, -, -, hdisj⟩ :=
    pos_and_disjoint_closedBall_of_two_mul_lt_mul_infDist hk (hM_nonneg x hxD) hx_compl
  have hsub : closedBall x (k / M x) ⊆ D := by
    simpa [Set.disjoint_compl_right_iff_subset] using hdisj
  exact ⟨x, hxD, hx, hMyx, hsub, fun z hz ↦ hball z ⟨hsub hz, hz⟩⟩

/-- Open-domain metric doubling in a real Banach space `E` using `infDist · Dᶜ`. -/
theorem exists_doubling_point_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D)
    {M : E → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x)
    (hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K))
    {k : ℝ} (hk : 0 < k) {y : E} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y Dᶜ) :
    ∃ x ∈ D, 2 * k < M x * infDist x Dᶜ ∧ M y ≤ M x ∧
      closedBall x (k / M x) ⊆ D ∧ ∀ z ∈ closedBall x (k / M x), M z ≤ 2 * M x := by
  rw [infDist_compl_eq_infDist_frontier_of_mem hyD] at hy
  obtain ⟨x, hxD, hx, hMyx, hsub, hball⟩ :=
    exists_doubling_point_of_isOpen_frontier hD hM_nonneg hM_bdd hk hyD hy
  rw [← infDist_compl_eq_infDist_frontier_of_mem hxD] at hx
  exact ⟨x, hxD, hx, hMyx, hsub, hball⟩

/-- Continuous-function specialization of `exists_doubling_point_of_isOpen_frontier`: continuity
on `D` automatically implies boundedness above on compact subsets of `D`. -/
theorem exists_doubling_point_of_isOpen_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D)
    {M : E → ℝ} (hM_nonneg : ∀ x ∈ D, 0 ≤ M x) (hM_cont : ContinuousOn M D)
    {k : ℝ} (hk : 0 < k) {y : E} (hyD : y ∈ D)
    (hy : 2 * k < M y * infDist y (frontier D)) :
    ∃ x ∈ D, 2 * k < M x * infDist x (frontier D) ∧ M y ≤ M x ∧
      closedBall x (k / M x) ⊆ D ∧ ∀ z ∈ closedBall x (k / M x), M z ≤ 2 * M x :=
  exists_doubling_point_of_isOpen_frontier hD hM_nonneg
    (fun _ hKD hK ↦ hK.bddAbove_image (hM_cont.mono hKD)) hk hyD hy

end OpenDomain

/-! ### 3. Concrete positive witnesses and sharpness counterexamples -/

section Witnesses

private lemma infDist_Iic_zero_eq {y : ℝ} (hy : 0 < y) :
    infDist y (Set.Iic (0 : ℝ)) = y := by
  refine le_antisymm ?_ ?_
  · calc
      infDist y (Set.Iic (0 : ℝ)) ≤ dist y (0 : ℝ) := infDist_le_dist_of_mem (le_refl 0)
      _ = y := by simp [abs_of_pos hy]
  · refine (le_infDist ⟨0, le_refl 0⟩).mpr fun z hz ↦ ?_
    have hz_le : z ≤ 0 := Set.mem_Iic.mp hz
    have hz_lt : z < y := lt_of_le_of_lt hz_le hy
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_lt)]
    linarith

/-- Positive non-vacuity witness on `D = Ioi (0 : ℝ)` with `M x = x⁻¹`: for any `0 < k < 1 / 2`
and `y > 0`, `M y * infDist y Dᶜ = 1 > 2 * k`, yielding a doubling point `x ∈ Ioi 0`. -/
theorem exists_doubling_point_Ioi_inv
    {k y : ℝ} (hk : 0 < k) (hk_half : k < 1 / 2) (hy : 0 < y) :
    ∃ x ∈ Set.Ioi (0 : ℝ),
      2 * k < x⁻¹ * infDist x (Set.Ioi (0 : ℝ))ᶜ ∧ y⁻¹ ≤ x⁻¹ ∧
        closedBall x (k / x⁻¹) ⊆ Set.Ioi (0 : ℝ) ∧
        ∀ z ∈ closedBall x (k / x⁻¹), z⁻¹ ≤ 2 * x⁻¹ := by
  have hM_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x⁻¹ := fun x hx ↦ inv_nonneg.mpr hx.le
  have hM_bdd : ∀ K ⊆ Set.Ioi (0 : ℝ), IsCompact K → BddAbove ((fun x : ℝ ↦ x⁻¹) '' K) := by
    intro K hKD hK
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) K :=
      continuousOn_inv₀.mono fun x hx hx0 ↦ (hKD hx).ne' hx0
    exact hK.bddAbove_image hcont
  have hy_cond : 2 * k < y⁻¹ * infDist y (Set.Ioi (0 : ℝ))ᶜ := by
    rw [Set.compl_Ioi, infDist_Iic_zero_eq hy, inv_mul_cancel₀ hy.ne']
    linarith
  exact exists_doubling_point_of_isOpen isOpen_Ioi hM_nonneg hM_bdd hk hy hy_cond

/-- Positive non-vacuity witness with critical zeros (`M z = 0` on `(0, 9/10]`) and a strict
jump (`y = 1` fails the doubling property, forcing `x ≠ 1`): on `D = Ioi (0 : ℝ)` with
`M x = max 0 (10 * x - 9)` and `k = 1 / 4`, a doubling point exists even though `y = 1` fails. -/
theorem exists_doubling_point_Ioi_with_zeros :
    let M : ℝ → ℝ := fun x ↦ max 0 (10 * x - 9)
    (∀ z ∈ Set.Icc (0 : ℝ) (9 / 10), M z = 0) ∧
      (∃ z ∈ Set.Ioi (0 : ℝ) ∩ closedBall (1 : ℝ) ((1 / 4) / M 1), 2 * M 1 < M z) ∧
      (∃ x ∈ Set.Ioi (0 : ℝ),
        2 * (1 / 4 : ℝ) < M x * infDist x (Set.Ioi (0 : ℝ))ᶜ ∧ M 1 ≤ M x ∧
          closedBall x ((1 / 4) / M x) ⊆ Set.Ioi (0 : ℝ) ∧
          ∀ z ∈ closedBall x ((1 / 4) / M x), M z ≤ 2 * M x) := by
  intro M
  refine ⟨fun z hz ↦ max_eq_left (by linarith [hz.2]), ?_, ?_⟩
  · refine ⟨5 / 4, ⟨by norm_num, ?_⟩, ?_⟩
    · have hM1 : M 1 = 1 := by norm_num [M]
      rw [hM1, mem_closedBall, Real.dist_eq]
      norm_num
    · norm_num [M]
  · have hM_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ M x := fun _ _ ↦ le_max_left _ _
    have hM_cont : Continuous M := by fun_prop
    have hM_bdd : ∀ K ⊆ Set.Ioi (0 : ℝ), IsCompact K → BddAbove (M '' K) :=
      fun _ _ hK ↦ hK.bddAbove_image hM_cont.continuousOn
    have hy_cond : 2 * (1 / 4 : ℝ) < M 1 * infDist (1 : ℝ) (Set.Ioi (0 : ℝ))ᶜ := by
      have hM1 : M 1 = 1 := by norm_num [M]
      rw [hM1, Set.compl_Ioi, infDist_Iic_zero_eq zero_lt_one]
      norm_num
    exact exists_doubling_point_of_isOpen isOpen_Ioi hM_nonneg hM_bdd (by norm_num)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hy_cond

/-- Positive non-vacuity witness on the compact metric space `X = Icc (0 : ℝ) 2` with
`S = univ`, `D = {x : X | 0 < (x : ℝ)}`, `M x = (x : ℝ)⁻¹`, `k = 1 / 4`, and `y = ⟨1, ...⟩`,
directly exercising `exists_doubling_point_of_compactSpace`. -/
theorem exists_doubling_point_Icc_compact :
    let X := Set.Icc (0 : ℝ) 2
    let D : Set X := {x | 0 < (x : ℝ)}
    let M : X → ℝ := fun x ↦ (x : ℝ)⁻¹
    let y : X := ⟨1, show (1 : ℝ) ∈ Set.Icc 0 2 by norm_num⟩
    ∃ x ∈ D,
      2 * (1 / 4 : ℝ) < M x * infDist x (Set.univ \ D) ∧ M y ≤ M x ∧
        ∀ z ∈ D ∩ closedBall x ((1 / 4) / M x), M z ≤ 2 * M x := by
  intro X D M y
  have hM_nonneg : ∀ x ∈ D, 0 ≤ M x := fun x hx ↦ inv_nonneg.mpr hx.le
  have hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K) := by
    intro K hKD hK
    have hcont : ContinuousOn M K :=
      continuous_subtypeVal.continuousOn.inv₀ fun x hx ↦ (hKD hx).ne'
    exact hK.bddAbove_image hcont
  have hyD : y ∈ D := by norm_num [D, y]
  have h0X : (0 : ℝ) ∈ X := by norm_num [X]
  have hSD_ne : (Set.univ \ D).Nonempty := ⟨⟨0, h0X⟩, by simp [D]⟩
  have hinf : infDist y (Set.univ \ D) = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        infDist y (Set.univ \ D) ≤ dist y ⟨0, h0X⟩ :=
          infDist_le_dist_of_mem (by simp [D])
        _ = 1 := by change dist (1 : ℝ) 0 = 1; norm_num
    · refine (le_infDist hSD_ne).mpr fun w hw ↦ ?_
      simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hw
      have hw_le : (w : ℝ) ≤ 0 := not_lt.mp hw
      have hw0 : (w : ℝ) = 0 := le_antisymm hw_le w.property.1
      change 1 ≤ dist (y : ℝ) (w : ℝ)
      rw [hw0]
      norm_num [y]
  have hy_cond : 2 * (1 / 4 : ℝ) < M y * infDist y (Set.univ \ D) := by
    rw [hinf]
    norm_num [M, y]
  exact exists_doubling_point_of_compactSpace isClosed_univ (Set.subset_univ D)
    hM_nonneg hM_bdd (by norm_num) hyD hy_cond

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` over the open half-line
`D = {x | 0 < x 0}` with `M x = (x 0)⁻¹` and `k = 1 / 4`, using `frontier D`. -/
theorem exists_doubling_point_euclidean_one :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
    let M : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0)⁻¹
    let y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
    ∃ x ∈ D,
      2 * (1 / 4 : ℝ) < M x * infDist x (frontier D) ∧ M y ≤ M x ∧
        closedBall x ((1 / 4) / M x) ⊆ D ∧
        ∀ z ∈ closedBall x ((1 / 4) / M x), M z ≤ 2 * M x := by
  intro D M y
  have hD_open : IsOpen D :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hM_nonneg : ∀ x ∈ D, 0 ≤ M x := fun x hx ↦ inv_nonneg.mpr hx.le
  have hM_cont : ContinuousOn M D := by
    refine ContinuousOn.inv₀ (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn ?_
    intro x hx
    exact hx.ne'
  have hyD : y ∈ D := by simp [D, y]
  have hy_inf : 1 ≤ infDist y (frontier D) := by
    rw [← infDist_compl_eq_infDist_frontier_of_mem hyD]
    have hDc : Dᶜ.Nonempty := ⟨0, by simp [D]⟩
    refine (le_infDist hDc).mpr fun z hz ↦ ?_
    have hz_le : z 0 ≤ 0 := not_lt.mp hz
    have hcoord : |y 0 - z 0| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 0
    have hy0 : y 0 = 1 := rfl
    have h1 : 1 - z 0 ≤ |y 0 - z 0| := by
      rw [hy0]
      exact le_abs_self (1 - z 0)
    rw [dist_eq_norm]
    linarith
  have hy_cond : 2 * (1 / 4 : ℝ) < M y * infDist y (frontier D) := by
    have hMy : M y = 1 := by simp [M, y]
    rw [hMy, one_mul]
    linarith
  exact exists_doubling_point_of_isOpen_continuousOn hD_open hM_nonneg hM_cont (by norm_num)
    hyD hy_cond

private lemma infDist_compl_Ioo_zero_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    infDist x (Set.Ioo (0 : ℝ) 2)ᶜ ≤ 1 := by
  by_cases hx1 : x ≤ 1
  · calc
      infDist x (Set.Ioo (0 : ℝ) 2)ᶜ ≤ dist x (0 : ℝ) := infDist_le_dist_of_mem (by simp)
      _ = x := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      _ ≤ 1 := hx1
  · push Not at hx1
    calc
      infDist x (Set.Ioo (0 : ℝ) 2)ᶜ ≤ dist x (2 : ℝ) := infDist_le_dist_of_mem (by simp)
      _ = 2 - x := by rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]; ring
      _ ≤ 1 := by linarith

private lemma infDist_compl_Ioo_zero_two_nine_tenths :
    infDist (9 / 10 : ℝ) (Set.Ioo (0 : ℝ) 2)ᶜ = 9 / 10 := by
  refine le_antisymm ?_ ?_
  · calc
      infDist (9 / 10 : ℝ) (Set.Ioo (0 : ℝ) 2)ᶜ ≤ dist (9 / 10 : ℝ) 0 :=
        infDist_le_dist_of_mem (by simp)
      _ = 9 / 10 := by norm_num [Real.dist_eq]
  · refine (le_infDist ⟨0, by simp⟩).mpr fun z hz ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz0 | hz2
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    · rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith

private lemma inv_pole_step_in_Ioo_closedBall {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2)
    (hx1 : x ≠ 1) :
    let m := |x - 1|⁻¹
    let z := 1 + (3 * m)⁻¹
    0 < m ∧ z ∈ Set.Ioo (0 : ℝ) 2 ∧ |z - x| ≤ 2 / m ∧ |z - 1|⁻¹ = 3 * m := by
  intro m z
  have hdiff_pos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
  have hdiff_lt : |x - 1| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hm_gt : 1 < m := (one_lt_inv₀ hdiff_pos).mpr hdiff_lt
  have hm_pos : 0 < m := lt_trans zero_lt_one hm_gt
  have hinv_pos : 0 < (3 * m)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_lt : (3 * m)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr (by linarith))
  have hz1 : |z - 1| = (3 * m)⁻¹ := by
    simp only [z, add_sub_cancel_left]
    exact abs_of_pos hinv_pos
  have hle : |z - x| ≤ 2 / m := by
    have hxz : |z - x| ≤ |z - 1| + |1 - x| := abs_sub_le z 1 x
    have hx1_eq : |1 - x| = m⁻¹ := by rw [abs_sub_comm, inv_inv]
    have hsum : (3 * m)⁻¹ + m⁻¹ ≤ 2 / m := by
      calc
        (3 * m)⁻¹ + m⁻¹ = (4 / 3) / m := by field_simp; ring
        _ ≤ 2 / m := by gcongr; norm_num
    exact hxz.trans ((add_le_add hz1.le hx1_eq.le).trans hsum)
  exact ⟨hm_pos, ⟨by linarith, by linarith⟩, hle, by rw [hz1, inv_inv]⟩

/-- Sharpness counterexample for boundedness on compact subsets (`hM_bdd`): on `ℝ` with
`D = Ioo (0 : ℝ) 2`, `S = univ`, `M x = if x = 1 then 1 else |x - 1|⁻¹`, `k = 2`, and
`y = 9 / 10`, all other hypotheses of `exists_doubling_point_of_completeSpace` hold (`0 < M x`
everywhere, `0 < k`, `y ∈ D`, and `2 * k < M y * infDist y Dᶜ`), yet no doubling point exists in
`D`. -/
theorem not_exists_doubling_point_of_not_bddAbove_compact :
    let D : Set ℝ := Set.Ioo (0 : ℝ) 2
    let M : ℝ → ℝ := fun x ↦ if x = 1 then 1 else |x - 1|⁻¹
    let k : ℝ := 2
    let y : ℝ := 9 / 10
    (∀ x ∈ D, 0 ≤ M x) ∧ 0 < k ∧ y ∈ D ∧ 2 * k < M y * infDist y (Set.univ \ D) ∧
      ¬ ∃ x ∈ D, 2 * k < M x * infDist x (Set.univ \ D) ∧ M y ≤ M x ∧
        ∀ z ∈ D ∩ closedBall x (k / M x), M z ≤ 2 * M x := by
  intro D M k y
  have hM_nonneg : ∀ x, 0 ≤ M x := fun x ↦ by
    by_cases hx : x = 1
    · simp [M, hx]
    · simp [M, hx, inv_nonneg.mpr (abs_nonneg (x - 1))]
  have hyD : y ∈ D := by norm_num [D, y]
  have hy_cond : 2 * k < M y * infDist y (Set.univ \ D) := by
    rw [← Set.compl_eq_univ_sdiff, infDist_compl_Ioo_zero_two_nine_tenths]
    have hMy : M y = 10 := by norm_num [M, y]
    rw [hMy]
    norm_num [k]
  refine ⟨fun x _ ↦ hM_nonneg x, by norm_num [k], hyD, hy_cond, ?_⟩
  rintro ⟨x, hxD, hx_cond, -, hball⟩
  rw [← Set.compl_eq_univ_sdiff] at hx_cond
  by_cases hx1 : x = 1
  · have hM1 : M x = 1 := by simp [M, hx1]
    have hinf : infDist x Dᶜ ≤ 1 := infDist_compl_Ioo_zero_two hxD
    have : M x * infDist x Dᶜ ≤ 1 := by
      rw [hM1, one_mul]
      exact hinf
    linarith [hx_cond]
  · have hMx : M x = |x - 1|⁻¹ := by simp [M, hx1]
    obtain ⟨hm_pos, hzD, hz_dist, hz_val⟩ := inv_pole_step_in_Ioo_closedBall hxD hx1
    let z : ℝ := 1 + (3 * |x - 1|⁻¹)⁻¹
    have hz_ne1 : z ≠ 1 := by
      have : 0 < (3 * |x - 1|⁻¹)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have hz_ball : z ∈ closedBall x (k / M x) := by
      rw [mem_closedBall, Real.dist_eq, hMx]
      exact hz_dist
    have hz_le := hball z ⟨hzD, hz_ball⟩
    have hMz : M z = 3 * M x := by
      simp only [M, hz_ne1, ↓reduceIte, hMx]
      exact hz_val
    linarith

/-- Sharpness counterexample for completeness (`CompleteSpace X`): on the incomplete subtype
`X := {x : ℝ // x ≠ 1}`, with `D := {x : X | (x : ℝ) ∈ Ioo 0 2}`, `S = univ`, and
`M x := |(x : ℝ) - 1|⁻¹`, `M` is continuous on `X` (hence bounded above on every compact subset
of `D`), `y := ⟨9 / 10, ...⟩` satisfies `2 * 2 < M y * infDist y (univ \ D)`, yet no doubling point
exists in `D`. -/
theorem not_exists_doubling_point_of_not_completeSpace :
    let X := {x : ℝ // x ≠ 1}
    let D : Set X := {x | (x : ℝ) ∈ Set.Ioo (0 : ℝ) 2}
    let M : X → ℝ := fun x ↦ |(x : ℝ) - 1|⁻¹
    let k : ℝ := 2
    let y : X := ⟨9 / 10, by norm_num⟩
    (∀ x ∈ D, 0 ≤ M x) ∧ (∀ K ⊆ D, IsCompact K → BddAbove (M '' K)) ∧
      0 < k ∧ y ∈ D ∧ 2 * k < M y * infDist y (Set.univ \ D) ∧
      ¬ ∃ x ∈ D, 2 * k < M x * infDist x (Set.univ \ D) ∧ M y ≤ M x ∧
        ∀ z ∈ D ∩ closedBall x (k / M x), M z ≤ 2 * M x := by
  intro X D M k y
  have hM_nonneg : ∀ x : X, 0 ≤ M x := fun x ↦ inv_nonneg.mpr (abs_nonneg _)
  have hM_cont : Continuous M := by
    refine Continuous.inv₀ (continuous_subtypeVal.sub continuous_const).abs fun x ↦ ?_
    exact abs_ne_zero.mpr (sub_ne_zero.mpr x.property)
  have hM_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M '' K) :=
    fun _ _ hK ↦ hK.bddAbove_image hM_cont.continuousOn
  have hyD : y ∈ D := by norm_num [D, y]
  have hDc : (Set.univ \ D).Nonempty := ⟨⟨0, by norm_num⟩, by simp [D]⟩
  have hinf_y : 9 / 10 ≤ infDist y (Set.univ \ D) := by
    refine (le_infDist hDc).mpr fun w hw ↦ ?_
    simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hw
    have hw_not : ¬ ((w : ℝ) ∈ Set.Ioo (0 : ℝ) 2) := hw
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hw_not
    change 9 / 10 ≤ dist (y : ℝ) (w : ℝ)
    rcases hw_not with hw0 | hw2
    · rw [Real.dist_eq, abs_of_nonneg (by norm_num [y]; linarith)]
      norm_num [y]
      linarith
    · rw [Real.dist_eq, abs_of_nonpos (by norm_num [y]; linarith)]
      norm_num [y]
      linarith
  have hy_cond : 2 * k < M y * infDist y (Set.univ \ D) := by
    have hMy : M y = 10 := by norm_num [M, y]
    rw [hMy]
    linarith [hinf_y]
  refine ⟨fun x _ ↦ hM_nonneg x, hM_bdd, by norm_num [k], hyD, hy_cond, ?_⟩
  rintro ⟨x, hxD, -, -, hball⟩
  obtain ⟨hm_pos, hzD, hz_dist, hz_val⟩ := inv_pole_step_in_Ioo_closedBall hxD x.property
  have hz_ne1 : 1 + (3 * M x)⁻¹ ≠ 1 := by
    have : 0 < (3 * M x)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  let z : X := ⟨1 + (3 * M x)⁻¹, hz_ne1⟩
  have hz_ball : z ∈ closedBall x (k / M x) := by
    change dist (z : ℝ) (x : ℝ) ≤ k / M x
    rw [Real.dist_eq]
    exact hz_dist
  have hz_le := hball z ⟨hzD, hz_ball⟩
  have hMz : M z = 3 * M x := hz_val
  have hMx_pos : 0 < M x := hm_pos
  linarith

end Witnesses

end Metric
