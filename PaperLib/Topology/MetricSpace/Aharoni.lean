module

public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Topology.Coarse.NormedDimension

/-!
# Aharoni's Embedding Theorem into $c_0^+$

Every separable pseudometric space $(X, d)$ admits a $(10, 1)$-bi-Lipschitz map into the positive
cone $c_0^+ = \{g \in C_0(\mathbb{N}, \mathbb{R}) \mid \forall n,\; 0 \le g(n)\}$ of the separable
Banach space $C_0(\mathbb{N}, \mathbb{R})$ of real sequences vanishing at infinity. Following the
elementary Assouad--Kalton--Lancien--Pelant coordinate formula, for a dense sequence
$a : \mathbb{N} \to X$ and indices $(k, n) \in \mathbb{Z} \times \mathbb{N}$ we set
\[
  \psi_{k, n}(x) := \max\Bigl(0,\; \min\Bigl(3 \cdot 2^k - d(x, a_{n+1}),\;
    \min_{0 \le m \le n} d(x, a_m) - 2^k\Bigr)\Bigr).
\]
Each coordinate $\psi_{k, n}$ is nonnegative and $1$-Lipschitz, the family $(\psi_{k, n}(x))$
vanishes at infinity on $\mathbb{Z} \times \mathbb{N}$, and for any $x, y \in X$ with $d(x, y) > 0$
choosing the dyadic scale $2^k \le d(x, y)/5 < 2^{k+1}$ and the first index $n + 1$ approximating
the farther point from $a_0$ within $2 \cdot 2^k$ separates $\psi_{k, n}(x)$ and $\psi_{k, n}(y)$
by at least $2^k > d(x, y)/10$. Reindexing $\mathbb{Z} \times \mathbb{N}$ by $\mathbb{N}$ yields
the $(10, 1)$-bi-Lipschitz embedding into $C_0(\mathbb{N}, \mathbb{R})$, proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Metric.aharoniCoord`: Assouad--Kalton--Lancien--Pelant coordinate functionals.
- `PaperLib.Metric.aharoniEmbedding`: explicit `(10, 1)`-bi-Lipschitz embedding into `C₀(ℕ, ℝ)`.
- `PaperLib.Metric.zeroOneMetricSpace`: discrete `{0, 1}`-valued metric space structure on a type.

## Main results

- `PaperLib.ZeroAtInftyContinuousMap.separableSpace`,
  `PaperLib.ZeroAtInftyContinuousMap.separableSpace_nat_real`,
  `PaperLib.ZeroAtInftyContinuousMap.instSeparableSpaceNatReal`: separability of `C₀(I, E)` on
  countable discrete index types and scoped `SeparableSpace C₀(ℕ, ℝ)` instance in
  `PaperLib.ZeroAtInftyContinuousMap`.
- `PaperLib.Metric.aharoniCoord_nonneg`, `PaperLib.Metric.abs_aharoniCoord_sub_le`,
  `PaperLib.Metric.tendsto_aharoniCoord_cofinite`, `PaperLib.Metric.aharoniEmbedding_apply`,
  `PaperLib.Metric.aharoniEmbedding_nonneg`, `PaperLib.Metric.biLipschitzWith_aharoniEmbedding`:
  coordinate bounds, cofinite vanishing, and `(10, 1)`-bi-Lipschitz verification.
- `PaperLib.Metric.exists_biLipschitzWith_zeroAtInfty_nonneg`,
  `PaperLib.Metric.exists_biLipschitzWith_zeroAtInfty`: Aharoni's `(10, 1)`-bi-Lipschitz embedding
  theorem into `c₀⁺` and `C₀(ℕ, ℝ)`.
- `PaperLib.Metric.exists_isBiLipschitzDistortion_zeroAtInfty`,
  `PaperLib.Metric.exists_isCoarseEmbedding_zeroAtInfty`,
  `PaperLib.Metric.exists_isUniformEmbedding_zeroAtInfty`,
  `PaperLib.Metric.exists_isEmbedding_zeroAtInfty`: distortion `10`, coarse, uniform, and
  topological embedding corollaries.
- `PaperLib.Metric.exists_biLipschitzWith_real_zeroAtInfty`,
  `PaperLib.Metric.not_exists_biLipschitzWith_zeroAtInfty_of_not_separable`,
  `PaperLib.Metric.zeroOneMetricSpace_dist`, `PaperLib.Metric.zeroOneMetricSpace_discreteTopology`,
  `PaperLib.Metric.not_exists_biLipschitzWith_zeroAtInfty_of_discrete_of_uncountable`,
  `PaperLib.Metric.not_exists_biLipschitzWith_discreteReal_zeroAtInfty`: non-vacuity witness on
  `ℝ` and sharpness counterexamples showing separability cannot be dropped.

## References

- I. Aharoni, *Every separable metric space is Lipschitz equivalent to a subset of $c_0^+$*,
  Israel J. Math. **19** (1974), 284–291, `doi:10.1007/bf02757727`.
- N. J. Kalton and G. Lancien, *Best constants for Lipschitz embeddings of metric spaces into
  $c_0$*, Fund. Math. **199** (2008), 249–272, `doi:10.4064/fm199-3-4`.
- Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, Vol. 1,
  Amer. Math. Soc. Colloq. Publ. **48**, AMS, Providence, RI, 2000, `doi:10.1090/coll/048`.
* Florent P. Baudier, Christian Rosendal, *Abstract embeddability ranks*, arXiv:2305.13505
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace
open scoped NNReal Topology ZeroAtInfty

namespace PaperLib

/-! ### Separability of `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- For a countable discrete index type `I` and a separable seminormed group `E`, the function
space `C₀(I, E)` is separable. -/
theorem separableSpace {I E : Type*} [Countable I] [TopologicalSpace I] [DiscreteTopology I]
    [SeminormedAddCommGroup E] [SeparableSpace E] : SeparableSpace C₀(I, E) := by
  classical
  set S : Set C₀(I, E) := ⋃ i : I, Set.range (_root_.ZeroAtInftyContinuousMap.single i)
  have hcont (i : I) :
      Continuous (_root_.ZeroAtInftyContinuousMap.single i : E → C₀(I, E)) :=
    (Isometry.of_dist_eq fun x y ↦ by
      simp [dist_eq_norm, ← _root_.ZeroAtInftyContinuousMap.single_sub,
        _root_.ZeroAtInftyContinuousMap.norm_single]).continuous
  have hS : IsSeparable S := .iUnion fun i ↦ isSeparable_range (hcont i)
  rw [← isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (_root_.ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨i, f i, rfl⟩)

/-- The space `C₀(ℕ, ℝ)` of real sequences vanishing at infinity is separable. -/
theorem separableSpace_nat_real : SeparableSpace C₀(ℕ, ℝ) :=
  separableSpace

/-- Scoped `SeparableSpace` instance for `C₀(ℕ, ℝ)` in `PaperLib.ZeroAtInftyContinuousMap`. -/
scoped instance instSeparableSpaceNatReal : SeparableSpace C₀(ℕ, ℝ) :=
  separableSpace_nat_real

end ZeroAtInftyContinuousMap

/-! ### Assouad--Kalton--Lancien--Pelant Coordinate Formula and Aharoni's Theorem -/

namespace Metric

section RealInfHelpers

private lemma abs_finset_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g h : ι → ℝ} {d : ℝ} (hbd : ∀ m ∈ s, |g m - h m| ≤ d) :
    |s.inf' hs g - s.inf' hs h| ≤ d := by
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := Finset.exists_mem_eq_inf' hs h
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := Finset.exists_mem_eq_inf' hs g
  have h1 : s.inf' hs g - s.inf' hs h ≤ d := by
    rw [hm₂_eq]
    have hg : s.inf' hs g ≤ g m₂ := Finset.inf'_le g hm₂
    linarith [(abs_le.mp (hbd m₂ hm₂)).2]
  have h2 : s.inf' hs h - s.inf' hs g ≤ d := by
    rw [hm₁_eq]
    have hh : s.inf' hs h ≤ h m₁ := Finset.inf'_le h hm₁
    linarith [(abs_le.mp (hbd m₁ hm₁)).1]
  exact abs_le.mpr ⟨by linarith, h1⟩

end RealInfHelpers

section AharoniConstruction

variable {X : Type*} [PseudoMetricSpace X]

/-- The Assouad--Kalton--Lancien--Pelant coordinate function at scale index `k : ℤ` and dense-net
index `n : ℕ` associated to a sequence `a : ℕ → X`. -/
@[expose]
noncomputable def aharoniCoord (a : ℕ → X) (k : ℤ) (n : ℕ) (x : X) : ℝ :=
  max 0 (min (3 * (2 : ℝ) ^ k - dist x (a (n + 1)))
    ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k))

/-- Definitional unfolding of `PaperLib.Metric.aharoniCoord`. -/
theorem aharoniCoord_def (a : ℕ → X) (k : ℤ) (n : ℕ) (x : X) :
    aharoniCoord a k n x =
      max 0 (min (3 * (2 : ℝ) ^ k - dist x (a (n + 1)))
        ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
          (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k)) :=
  rfl

/-- Every coordinate `PaperLib.Metric.aharoniCoord a k n x` is nonnegative. -/
theorem aharoniCoord_nonneg (a : ℕ → X) (k : ℤ) (n : ℕ) (x : X) : 0 ≤ aharoniCoord a k n x :=
  le_max_left _ _

/-- Each coordinate function `x ↦ PaperLib.Metric.aharoniCoord a k n x` is `1`-Lipschitz. -/
theorem abs_aharoniCoord_sub_le (a : ℕ → X) (k : ℤ) (n : ℕ) (x y : X) :
    |aharoniCoord a k n x - aharoniCoord a k n y| ≤ dist x y := by
  let s := Finset.range (n + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have h1 : |(3 * (2 : ℝ) ^ k - dist x (a (n + 1))) -
      (3 * (2 : ℝ) ^ k - dist y (a (n + 1)))| ≤ dist x y := by
    rw [show (3 * (2 : ℝ) ^ k - dist x (a (n + 1))) -
        (3 * (2 : ℝ) ^ k - dist y (a (n + 1))) =
        dist y (a (n + 1)) - dist x (a (n + 1)) by ring]
    simpa only [dist_comm y x] using abs_dist_sub_le y x (a (n + 1))
  have h2 : |(s.inf' hs (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k) -
      (s.inf' hs (fun m ↦ dist y (a m)) - (2 : ℝ) ^ k)| ≤ dist x y := by
    rw [show (s.inf' hs (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k) -
        (s.inf' hs (fun m ↦ dist y (a m)) - (2 : ℝ) ^ k) =
        s.inf' hs (fun m ↦ dist x (a m)) - s.inf' hs (fun m ↦ dist y (a m)) by ring]
    exact abs_finset_inf'_sub_inf'_le s hs fun m _ ↦ abs_dist_sub_le x y (a m)
  have hmax : |aharoniCoord a k n x - aharoniCoord a k n y| ≤
      |min (3 * (2 : ℝ) ^ k - dist x (a (n + 1))) (s.inf' hs (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k) -
        min (3 * (2 : ℝ) ^ k - dist y (a (n + 1)))
          (s.inf' hs (fun m ↦ dist y (a m)) - (2 : ℝ) ^ k)| := by
    have h0 := abs_max_sub_max_le_max (0 : ℝ)
      (min (3 * (2 : ℝ) ^ k - dist x (a (n + 1)))
        (s.inf' hs (fun m ↦ dist x (a m)) - (2 : ℝ) ^ k))
      0
      (min (3 * (2 : ℝ) ^ k - dist y (a (n + 1)))
        (s.inf' hs (fun m ↦ dist y (a m)) - (2 : ℝ) ^ k))
    simp only [sub_self, abs_zero, abs_nonneg, max_eq_right] at h0
    exact h0
  exact hmax.trans ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2))

private lemma finite_setOf_le_aharoniCoord (a : ℕ → X) (ha : DenseRange a) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    {p : ℤ × ℕ | ε ≤ aharoniCoord a p.1 p.2 x}.Finite := by
  classical
  -- Step 1: Bound the scale index `k` from below by `ε / 3` and from above by `dist x (a 0)`.
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt (3 / ε) one_lt_two
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (dist x (a 0)) one_lt_two
  have hm_ex : ∀ k : ℤ, ∃ m : ℕ, dist x (a m) < (2 : ℝ) ^ k := fun k ↦
    _root_.Metric.denseRange_iff.mp ha x ((2 : ℝ) ^ k) (by positivity)
  choose m hm_lt using hm_ex
  let K : Finset ℤ := Finset.Ico (-(k₁ : ℤ) + 1) (k₂ : ℤ)
  let N : ℕ := K.sup m + 1
  refine (K ×ˢ Finset.range N).finite_toSet.subset ?_
  rintro ⟨k, n⟩ hk_mem
  simp only [Set.mem_ofPred_eq, aharoniCoord_def] at hk_mem
  have hmin_le : ε ≤ min (3 * (2 : ℝ) ^ k - dist x (a (n + 1)))
      ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun j ↦ dist x (a j)) - (2 : ℝ) ^ k) := by
    by_contra! hlt
    have hmax0 : max 0 (min (3 * (2 : ℝ) ^ k - dist x (a (n + 1)))
        ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
          (fun j ↦ dist x (a j)) - (2 : ℝ) ^ k)) < ε := max_lt hε hlt
    linarith
  have hle_left : ε ≤ 3 * (2 : ℝ) ^ k - dist x (a (n + 1)) :=
    hmin_le.trans (min_le_left _ _)
  have hle_right : ε ≤ (Finset.range (n + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j ↦ dist x (a j)) - (2 : ℝ) ^ k :=
    hmin_le.trans (min_le_right _ _)
  have hk_lo : -(k₁ : ℤ) < k := by
    by_contra! hle
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(k₁ : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two hle
    have hinv : (2 : ℝ) ^ (-(k₁ : ℤ)) < ε / 3 := by
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) (div_pos hε (by norm_num))]
      simpa [div_div_eq_mul_div] using hk₁
    have h3 : 3 * (2 : ℝ) ^ k < ε := by linarith
    linarith [h3, dist_nonneg (x := x) (y := a (n + 1))]
  have hk_hi : k < (k₂ : ℤ) := by
    have h0 : (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun j ↦ dist x (a j)) ≤ dist x (a 0) :=
      Finset.inf'_le (fun j ↦ dist x (a j)) (Finset.mem_range.mpr (Nat.succ_pos n))
    have h2k_le : (2 : ℝ) ^ k < dist x (a 0) := by linarith
    by_contra! hle
    have hpow : (2 : ℝ) ^ (k₂ : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hle
    rw [zpow_natCast] at hpow
    linarith [h2k_le]
  have hkK : k ∈ K := Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩
  -- Step 2: Bound the dense-net index `n` above by the first approximation index `m k`.
  have hn_lt_m : n < m k := by
    by_contra! hle
    have hm_mem : m k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hinf_le : (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun j ↦ dist x (a j)) ≤ dist x (a (m k)) :=
      Finset.inf'_le (fun j ↦ dist x (a j)) hm_mem
    linarith [hm_lt k]
  have hn_lt_N : n < N := lt_of_lt_of_le hn_lt_m ((Finset.le_sup hkK).trans (Nat.le_succ _))
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hkK, Finset.mem_range.mpr hn_lt_N⟩)

/-- Along any dense sequence `a : ℕ → X` and bijection `e : ℕ ≃ ℤ × ℕ`, the coordinate sequence
`i ↦ PaperLib.Metric.aharoniCoord a (e i).1 (e i).2 x` tends to `0` along `cofinite`. -/
theorem tendsto_aharoniCoord_cofinite (a : ℕ → X) (ha : DenseRange a)
    (e : ℕ ≃ ℤ × ℕ) (x : X) :
    Tendsto (fun i : ℕ ↦ aharoniCoord a (e i).1 (e i).2 x) cofinite (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ eventually_cofinite.2 ?_
  have hfin : {p : ℤ × ℕ | ε ≤ aharoniCoord a p.1 p.2 x}.Finite :=
    finite_setOf_le_aharoniCoord a ha x hε
  refine (hfin.preimage e.injective.injOn).subset fun i hi ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs,
    abs_of_nonneg (aharoniCoord_nonneg a (e i).1 (e i).2 x), not_lt] at hi ⊢
  exact hi

/-- The explicit Aharoni embedding `X → C₀(ℕ, ℝ)` induced by a dense sequence `a : ℕ → X` and an
equivalence `e : ℕ ≃ ℤ × ℕ`. -/
@[expose]
noncomputable def aharoniEmbedding (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ)
    (x : X) : C₀(ℕ, ℝ) :=
  _root_.ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ aharoniCoord a (e i).1 (e i).2 x)
    (tendsto_aharoniCoord_cofinite a ha e x)

/-- Definitional unfolding of `PaperLib.Metric.aharoniEmbedding`. -/
theorem aharoniEmbedding_def (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ) (x : X) :
    aharoniEmbedding a ha e x =
      _root_.ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ aharoniCoord a (e i).1 (e i).2 x)
        (tendsto_aharoniCoord_cofinite a ha e x) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Metric.aharoniEmbedding`. -/
@[simp, grind =]
theorem aharoniEmbedding_apply (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ)
    (x : X) (i : ℕ) :
    aharoniEmbedding a ha e x i = aharoniCoord a (e i).1 (e i).2 x := by
  rw [aharoniEmbedding_def, _root_.ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Every value `PaperLib.Metric.aharoniEmbedding a ha e x` lies in the positive cone `c₀⁺`. -/
theorem aharoniEmbedding_nonneg (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ)
    (x : X) (i : ℕ) : 0 ≤ aharoniEmbedding a ha e x i := by
  rw [aharoniEmbedding_apply]
  exact aharoniCoord_nonneg a (e i).1 (e i).2 x

private lemma lipschitzWith_aharoniEmbedding (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ) :
    LipschitzWith 1 (aharoniEmbedding a ha e) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (_root_.ZeroAtInftyContinuousMap.norm_le dist_nonneg).mpr fun i ↦ ?_
  simpa only [sub_apply, Real.norm_eq_abs, aharoniEmbedding_apply] using
    abs_aharoniCoord_sub_le a (e i).1 (e i).2 x y

private lemma dist_le_ten_mul_aharoniEmbedding_of_le (a : ℕ → X) (ha : DenseRange a)
    (e : ℕ ≃ ℤ × ℕ) {x y : X} (hxy : 0 < dist x y) (h0 : dist y (a 0) ≤ dist x (a 0)) :
    dist x y ≤ 10 * dist (aharoniEmbedding a ha e x) (aharoniEmbedding a ha e y) := by
  classical
  -- Step 1: Select the dyadic scale `k` with `5 * 2 ^ k ≤ dist x y < 10 * 2 ^ k`.
  let t : ℝ := dist x y
  have ht5 : 0 < t / 5 := by positivity
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Ico_zpow ht5 one_lt_two
  have hk_pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_lt_t : t < 10 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hk_hi
    linarith
  have h5k_le_t : 5 * (2 : ℝ) ^ k ≤ t := by linarith
  have hhalf : t / 2 ≤ dist x (a 0) := by
    have htri := dist_triangle_right x y (a 0)
    linarith
  have h2k_lt_a0 : 2 * (2 : ℝ) ^ k < dist x (a 0) := by linarith
  -- Step 2: Take the first index `M = n + 1` with `dist x (a M) < 2 * 2 ^ k`.
  have hex : ∃ m : ℕ, dist x (a m) < 2 * (2 : ℝ) ^ k :=
    _root_.Metric.denseRange_iff.mp ha x (2 * (2 : ℝ) ^ k) (by positivity)
  let M : ℕ := Nat.find hex
  have hM_spec : dist x (a M) < 2 * (2 : ℝ) ^ k := Nat.find_spec hex
  have hM_ne : M ≠ 0 := by
    intro h0_eq
    rw [h0_eq] at hM_spec
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM_ne
  have hx_next : dist x (a (n + 1)) < 2 * (2 : ℝ) ^ k := by simpa [hn] using hM_spec
  have hx_prev : ∀ m ∈ Finset.range (n + 1), 2 * (2 : ℝ) ^ k ≤ dist x (a m) := by
    intro m hm
    have hm_lt : m < M := by
      rw [hn]
      exact Finset.mem_range.mp hm
    exact not_lt.mp (Nat.find_min hex hm_lt)
  have hinf_ge : 2 * (2 : ℝ) ^ k ≤ (Finset.range (n + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun m ↦ dist x (a m)) :=
    Finset.le_inf' _ _ hx_prev
  -- Step 3: Separate `x` and `y` at coordinate `(k, n)`.
  have hcoord_x : (2 : ℝ) ^ k ≤ aharoniCoord a k n x := by
    rw [aharoniCoord_def]
    exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
  have hy_next : 3 * (2 : ℝ) ^ k < dist y (a (n + 1)) := by
    have htri := dist_triangle x (a (n + 1)) y
    rw [dist_comm (a (n + 1)) y] at htri
    linarith [h5k_le_t]
  have hcoord_y : aharoniCoord a k n y = 0 := by
    rw [aharoniCoord_def]
    refine max_eq_left ?_
    exact (min_le_left _ _).trans (by linarith)
  let i : ℕ := e.symm (k, n)
  have he_i : e i = (k, n) := e.apply_symm_apply (k, n)
  have hcoord_le : (2 : ℝ) ^ k ≤ dist (aharoniEmbedding a ha e x) (aharoniEmbedding a ha e y) := by
    rw [dist_eq_norm]
    have hnorm := _root_.ZeroAtInftyContinuousMap.norm_coe_le_norm
      (aharoniEmbedding a ha e x - aharoniEmbedding a ha e y) i
    simp only [sub_apply, Real.norm_eq_abs, aharoniEmbedding_apply,
      he_i, hcoord_y, sub_zero, abs_of_nonneg (aharoniCoord_nonneg a k n x)] at hnorm
    exact hcoord_x.trans hnorm
  linarith

private lemma antilipschitzWith_aharoniEmbedding (a : ℕ → X) (ha : DenseRange a)
    (e : ℕ ≃ ℤ × ℕ) : AntilipschitzWith 10 (aharoniEmbedding a ha e) := by
  refine antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ ?_
  rw [NNReal.coe_ofNat]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0]
    positivity
  · rcases le_total (dist y (a 0)) (dist x (a 0)) with hle | hle
    · exact dist_le_ten_mul_aharoniEmbedding_of_le a ha e hdpos hle
    · rw [dist_comm x y, dist_comm (aharoniEmbedding a ha e x)]
      exact dist_le_ten_mul_aharoniEmbedding_of_le a ha e (dist_comm x y ▸ hdpos) hle

/-- The explicit map `PaperLib.Metric.aharoniEmbedding a ha e` is `(10, 1)`-bi-Lipschitz. -/
theorem biLipschitzWith_aharoniEmbedding (a : ℕ → X) (ha : DenseRange a) (e : ℕ ≃ ℤ × ℕ) :
    BiLipschitzWith 10 1 (aharoniEmbedding a ha e) :=
  ⟨antilipschitzWith_aharoniEmbedding a ha e, lipschitzWith_aharoniEmbedding a ha e⟩

end AharoniConstruction

section MainTheorems

/-- **Aharoni's embedding theorem into $c_0^+$**: every separable pseudometric space `X` admits a
`(10, 1)`-bi-Lipschitz map into the positive cone `{g : C₀(ℕ, ℝ) | ∀ n, 0 ≤ g n}`. -/
theorem exists_biLipschitzWith_zeroAtInfty_nonneg (X : Type*) [PseudoMetricSpace X]
    [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ), BiLipschitzWith 10 1 f ∧ ∀ x n, 0 ≤ f x n := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact ⟨isEmptyElim,
      ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩
  · obtain ⟨a, ha⟩ := exists_dense_seq X
    let e : ℕ ≃ ℤ × ℕ := (Denumerable.eqv (ℤ × ℕ)).symm
    exact ⟨aharoniEmbedding a ha e, biLipschitzWith_aharoniEmbedding a ha e,
      aharoniEmbedding_nonneg a ha e⟩

/-- **Aharoni's embedding theorem**: every separable pseudometric space `X` admits a
`(10, 1)`-bi-Lipschitz map into `C₀(ℕ, ℝ)`. -/
theorem exists_biLipschitzWith_zeroAtInfty (X : Type*) [PseudoMetricSpace X]
    [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ), BiLipschitzWith 10 1 f :=
  let ⟨f, hf, _⟩ := exists_biLipschitzWith_zeroAtInfty_nonneg X
  ⟨f, hf⟩

/-- Every separable pseudometric space admits a map into `C₀(ℕ, ℝ)` with bi-Lipschitz distortion
at most `10`. -/
theorem exists_isBiLipschitzDistortion_zeroAtInfty (X : Type*) [PseudoMetricSpace X]
    [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ), _root_.Metric.IsBiLipschitzDistortion 10 f := by
  obtain ⟨f, hf⟩ := exists_biLipschitzWith_zeroAtInfty X
  refine ⟨f, ?_⟩
  simpa using hf.isBiLipschitzDistortion

/-- Every separable pseudometric space admits a coarse embedding into `C₀(ℕ, ℝ)` with respect to
the metric coarse structures `CoarseSpace.ofPseudoMetricSpace`. -/
theorem exists_isCoarseEmbedding_zeroAtInfty (X : Type*) [PseudoMetricSpace X]
    [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ),
      @CoarseSpace.IsCoarseEmbedding X C₀(ℕ, ℝ) (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace C₀(ℕ, ℝ)) f :=
  let ⟨f, hf⟩ := exists_biLipschitzWith_zeroAtInfty X
  ⟨f, hf.isCoarseEmbedding⟩

/-- Every separable metric space admits a uniform embedding into `C₀(ℕ, ℝ)`. -/
theorem exists_isUniformEmbedding_zeroAtInfty (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ), IsUniformEmbedding f :=
  let ⟨f, hf⟩ := exists_biLipschitzWith_zeroAtInfty X
  ⟨f, hf.isUniformEmbedding⟩

/-- Every separable metric space admits a topological embedding into `C₀(ℕ, ℝ)`. -/
theorem exists_isEmbedding_zeroAtInfty (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → C₀(ℕ, ℝ), Topology.IsEmbedding f :=
  let ⟨f, hf⟩ := exists_biLipschitzWith_zeroAtInfty X
  ⟨f, hf.isEmbedding⟩

end MainTheorems

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

open scoped PaperLib.ZeroAtInftyContinuousMap

/-- Positive non-vacuity witness: `ℝ` admits a `(10, 1)`-bi-Lipschitz embedding into
`C₀(ℕ, ℝ)`. -/
theorem exists_biLipschitzWith_real_zeroAtInfty :
    ∃ f : ℝ → C₀(ℕ, ℝ), BiLipschitzWith 10 1 f :=
  exists_biLipschitzWith_zeroAtInfty ℝ

/-- Sharpness (necessity of separability): no non-separable pseudometric space admits a
`(K₁, K₂)`-bi-Lipschitz map into `C₀(ℕ, ℝ)` for any constants `K₁, K₂ : ℝ≥0`. -/
theorem not_exists_biLipschitzWith_zeroAtInfty_of_not_separable {X : Type*}
    [PseudoMetricSpace X] (hX : ¬ SeparableSpace X) :
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : X → C₀(ℕ, ℝ)), BiLipschitzWith K₁ K₂ f := by
  rintro ⟨K₁, K₂, f, hf⟩
  have hsec : SecondCountableTopology C₀(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  have hsecX : SecondCountableTopology X :=
    hf.isUniformInducing.isInducing.secondCountableTopology
  exact hX SecondCountableTopology.to_separableSpace

/-- The discrete `{0, 1}`-valued metric space structure on a type `α`, inducing the discrete
topology `⊥`. -/
@[expose, instance_reducible]
noncomputable def zeroOneMetricSpace (α : Type*) : MetricSpace α :=
  @MetricSpace.ofDistTopology α ⊥
    (fun a b ↦ @ite ℝ (a = b) (Classical.propDecidable _) 0 1)
    (fun a ↦ by simp)
    (fun a b ↦ by
      classical
      split_ifs <;> simp_all [eq_comm])
    (fun a b c ↦ by
      classical
      split_ifs <;> norm_num; simp_all)
    (fun s ↦ by
      classical
      refine ⟨fun _ a ha ↦ ⟨1 / 2, by norm_num, fun b hb ↦ ?_⟩, fun _ ↦ trivial⟩
      by_cases hab : a = b
      · exact hab ▸ ha
      · rw [ite_eq_right hab] at hb
        linarith)
    (fun a b h ↦ by
      classical
      by_contra hne
      rw [ite_eq_right hne] at h
      norm_num at h)

/-- Pointwise distance formula for `PaperLib.Metric.zeroOneMetricSpace`. -/
@[simp]
theorem zeroOneMetricSpace_dist (α : Type*) (x y : α) :
    @dist α (zeroOneMetricSpace α).toDist x y =
      @ite ℝ (x = y) (Classical.propDecidable _) 0 1 :=
  rfl

/-- The metric space `PaperLib.Metric.zeroOneMetricSpace α` carries the discrete topology. -/
theorem zeroOneMetricSpace_discreteTopology (α : Type*) :
    @DiscreteTopology α (zeroOneMetricSpace α).toUniformSpace.toTopologicalSpace := by
  let m := zeroOneMetricSpace α
  refine @DiscreteTopology.of_forall_le_dist α m.toPseudoMetricSpace 1 zero_lt_one fun a b hab ↦ ?_
  change @dist α m.toDist a b ≥ 1
  rw [zeroOneMetricSpace_dist, ite_eq_right hab]

/-- No uncountable discrete metric space admits a `(K₁, K₂)`-bi-Lipschitz map into `C₀(ℕ, ℝ)`
for any constants `K₁, K₂ : ℝ≥0`. -/
theorem not_exists_biLipschitzWith_zeroAtInfty_of_discrete_of_uncountable {α : Type*}
    (m : MetricSpace α) (hm : @DiscreteTopology α m.toUniformSpace.toTopologicalSpace)
    (hunc : ¬ Countable α) :
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : α → C₀(ℕ, ℝ)),
      @BiLipschitzWith α C₀(ℕ, ℝ) m.toPseudoEMetricSpace inferInstance K₁ K₂ f := by
  refine @not_exists_biLipschitzWith_zeroAtInfty_of_not_separable α m.toPseudoMetricSpace ?_
  intro hsep
  exact hunc ((@TopologicalSpace.separableSpace_iff_countable α
    m.toUniformSpace.toTopologicalSpace hm).mp hsep)

/-- Concrete negative witness on an uncountable discrete metric space: equipping `ℝ` with
`PaperLib.Metric.zeroOneMetricSpace ℝ` yields a metric space admitting no `(K₁, K₂)`-bi-Lipschitz
embedding into `C₀(ℕ, ℝ)` for any constants `K₁, K₂ : ℝ≥0`. -/
theorem not_exists_biLipschitzWith_discreteReal_zeroAtInfty :
    let m := zeroOneMetricSpace ℝ
    ¬ ∃ (K₁ K₂ : ℝ≥0) (f : ℝ → C₀(ℕ, ℝ)),
      @BiLipschitzWith ℝ C₀(ℕ, ℝ) m.toPseudoEMetricSpace inferInstance K₁ K₂ f :=
  not_exists_biLipschitzWith_zeroAtInfty_of_discrete_of_uncountable
    (zeroOneMetricSpace ℝ) (zeroOneMetricSpace_discreteTopology ℝ)
    fun _ ↦ Cardinal.not_countable_real Set.countable_univ

end Witnesses

end Metric

end PaperLib
