module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.FixedPoint.KyFanEquilibrium

/-!
# Metric Mesh Criteria, Staggered Coverings, and Lebesgue's Brick Covering Theorem

Continuous distance-to-complement partitions of unity and compact metric mesh characterizations of
Lebesgue covering dimension on pseudometric spaces, Alexandroff's $\varepsilon$-mapping criterion
on compact subsets, staggered interval coverings and the compact pseudometric interval product
bound, and Lebesgue's brick covering theorem via the Knaster–Kuratowski–Mazurkiewicz simplex
intersection theorem ($\dim([0, 1]^k) = \dim(\mathbb{R}^k) = k$).

## Main declarations

- `Metric.openIndicatorDist`, `Metric.openCoverPartition`, `Metric.openCoverPartition_pos_iff`,
  `Metric.sum_openCoverPartition`, `Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover`,
  `Metric.hasCoveringDimLT_of_forall_pos_exists_continuous_dist_lt`.
- `staggeredInterval`, `HasCoveringDimLE.prod_Icc`, `hasCoveringDimLE_euclideanSpace`,
  `not_hasCoveringDimLT_unitCube`, `coveringDim_unitCube`, `coveringDim_euclideanSpace`.

## References

* Dmitry Kerner, Rodrigo Mendes, *Fast vanishing cycles on perturbations of complex
  weighted-homogeneous complete intersection germs*, arXiv:2311.13423 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter Metric Topology

section OpenCoverPartitionOfUnity

namespace Metric

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- The open indicator distance $\delta_s : X \to \mathbb{R}$ associated to $s \subseteq X$, equal
to $1$ when $s = X$ and to $\mathrm{infDist}(x, X \setminus s)$ when $s \neq X$. -/
noncomputable def openIndicatorDist (s : Set X) (x : X) : ℝ :=
  @ite _ (s = univ) (Classical.propDecidable _) 1 (Metric.infDist x sᶜ)

/-- Definitional formula for `Metric.openIndicatorDist`. -/
theorem openIndicatorDist_def (s : Set X) (x : X) :
    openIndicatorDist s x = @ite _ (s = univ) (Classical.propDecidable _) 1 (Metric.infDist x sᶜ) :=
  rfl

/-- On the full space `univ`, `Metric.openIndicatorDist` evaluates to `1`. -/
@[simp, grind =] theorem openIndicatorDist_univ (x : X) : openIndicatorDist (univ : Set X) x = 1 :=
  by simp [openIndicatorDist]

/-- For $s \neq X$, `Metric.openIndicatorDist s x` equals `Metric.infDist x sᶜ`. -/
theorem openIndicatorDist_of_ne_univ {s : Set X} (hs : s ≠ univ) (x : X) :
    openIndicatorDist s x = Metric.infDist x sᶜ := by simp [openIndicatorDist, hs]

/-- The normalized open-cover partition weight
$\varphi_{U, i}(x) = \delta_{U_i}(x) / \sum_{j=0}^{k-1} \delta_{U_j}(x)$. -/
noncomputable def openCoverPartition {k : ℕ} (U : Fin k → Set X) (i : Fin k) (x : X) : ℝ :=
  openIndicatorDist (U i) x / ∑ j : Fin k, openIndicatorDist (U j) x

/-- Definitional formula for `Metric.openCoverPartition` as a function. -/
theorem openCoverPartition_def {k : ℕ} (U : Fin k → Set X) (i : Fin k) :
    openCoverPartition U i =
      fun x ↦ openIndicatorDist (U i) x / ∑ j : Fin k, openIndicatorDist (U j) x := rfl

/-- Pointwise evaluation of `Metric.openCoverPartition`. -/
@[simp, grind =] theorem openCoverPartition_apply {k : ℕ} (U : Fin k → Set X) (i : Fin k) (x : X) :
    openCoverPartition U i x = openIndicatorDist (U i) x / ∑ j : Fin k, openIndicatorDist (U j) x :=
  rfl

/-- For every subset $s \subseteq X$, `Metric.openIndicatorDist s` is continuous. -/
theorem continuous_openIndicatorDist (s : Set X) : Continuous (openIndicatorDist s) := by
  by_cases hs : s = univ
  · subst hs; simpa [funext openIndicatorDist_univ] using continuous_const
  · simpa [funext (openIndicatorDist_of_ne_univ hs)] using Metric.continuous_infDist_pt sᶜ

/-- For every subset $s \subseteq X$ and $x \in X$, `0 ≤ Metric.openIndicatorDist s x`. -/
theorem openIndicatorDist_nonneg (s : Set X) (x : X) : 0 ≤ openIndicatorDist s x := by
  by_cases hs : s = univ
  · subst hs; simp
  · rw [openIndicatorDist_of_ne_univ hs]; exact Metric.infDist_nonneg

/-- If $s \subseteq X$ is open, then `0 < Metric.openIndicatorDist s x` iff $x \in s$. -/
theorem _root_.IsOpen.openIndicatorDist_pos_iff {s : Set X} (hs : IsOpen s) {x : X} :
    0 < openIndicatorDist s x ↔ x ∈ s := by
  by_cases hsu : s = univ
  · subst hsu; simp
  · rw [openIndicatorDist_of_ne_univ hsu,
      ← hs.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hsu), notMem_compl_iff]

/-- If $s \subseteq X$ is open, then `Metric.openIndicatorDist s x = 0` iff $x \notin s$. -/
theorem _root_.IsOpen.openIndicatorDist_eq_zero_iff {s : Set X} (hs : IsOpen s) {x : X} :
    openIndicatorDist s x = 0 ↔ x ∉ s := by
  rw [← hs.openIndicatorDist_pos_iff]
  exact ⟨fun h hpos ↦ hpos.ne' h,
    fun h ↦ le_antisymm (not_lt.mp h) (openIndicatorDist_nonneg s x)⟩

/-- For any finite open cover $U : \mathrm{Fin}\,k \to \mathcal{P}(X)$ of $X$ and any $x \in X$,
$\sum_{j=0}^{k-1} \delta_{U_j}(x) > 0$. -/
theorem sum_openIndicatorDist_pos {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : (⋃ i, U i) = univ) (x : X) : 0 < ∑ j : Fin k, openIndicatorDist (U j) x := by
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ x)
  exact Finset.sum_pos' (fun i _ ↦ openIndicatorDist_nonneg (U i) x)
    ⟨j, Finset.mem_univ j, (hU_open j).openIndicatorDist_pos_iff.mpr hxj⟩

/-- Each normalized weight `Metric.openCoverPartition U i` of a finite open cover $U$ of $X$ is
continuous. -/
theorem continuous_openCoverPartition {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ j, IsOpen (U j))
    (hU_cov : (⋃ j, U j) = univ) (i : Fin k) : Continuous (openCoverPartition U i) :=
  (continuous_openIndicatorDist (U i)).div
    (continuous_finsetSum _ fun j _ ↦ continuous_openIndicatorDist (U j))
    fun x ↦ (sum_openIndicatorDist_pos hU_open hU_cov x).ne'

/-- Every weight `Metric.openCoverPartition U i x` is nonnegative (for any family $U$). -/
theorem openCoverPartition_nonneg {k : ℕ} (U : Fin k → Set X) (i : Fin k) (x : X) :
    0 ≤ openCoverPartition U i x :=
  div_nonneg (openIndicatorDist_nonneg (U i) x)
    (Finset.sum_nonneg fun j _ ↦ openIndicatorDist_nonneg (U j) x)

/-- Every weight `Metric.openCoverPartition U i x` is at most $1$ (for any family $U$). -/
theorem openCoverPartition_le_one {k : ℕ} (U : Fin k → Set X) (i : Fin k) (x : X) :
    openCoverPartition U i x ≤ 1 := by
  rw [openCoverPartition_apply]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      openIndicatorDist_nonneg (U j) x) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact Finset.single_le_sum (fun j _ ↦ openIndicatorDist_nonneg (U j) x) (Finset.mem_univ i)

/-- On a finite open cover $U$ of $X$, `0 < Metric.openCoverPartition U i x` iff $x \in U_i$. -/
theorem openCoverPartition_pos_iff {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ j, IsOpen (U j))
    (hU_cov : (⋃ j, U j) = univ) {i : Fin k} {x : X} :
    0 < openCoverPartition U i x ↔ x ∈ U i := by
  rw [openCoverPartition_apply,
    div_pos_iff_of_pos_right (sum_openIndicatorDist_pos hU_open hU_cov x),
    (hU_open i).openIndicatorDist_pos_iff]

/-- On a finite open cover $U$ of $X$, `{x | 0 < Metric.openCoverPartition U i x} = U i`. -/
theorem setOf_openCoverPartition_pos {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ j, IsOpen (U j))
    (hU_cov : (⋃ j, U j) = univ) (i : Fin k) :
    {x : X | 0 < openCoverPartition U i x} = U i :=
  Set.ext fun _ ↦ openCoverPartition_pos_iff hU_open hU_cov

/-- On a finite open cover $U$ of $X$, `Metric.openCoverPartition U i x = 0` iff $x \notin U_i$. -/
theorem openCoverPartition_eq_zero_iff {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ j, IsOpen (U j))
    (hU_cov : (⋃ j, U j) = univ) {i : Fin k} {x : X} :
    openCoverPartition U i x = 0 ↔ x ∉ U i := by
  rw [← openCoverPartition_pos_iff hU_open hU_cov]
  exact ⟨fun h hpos ↦ hpos.ne' h,
    fun h ↦ le_antisymm (not_lt.mp h) (openCoverPartition_nonneg U i x)⟩

/-- On a finite open cover $U$ of $X$, the weights `Metric.openCoverPartition U i x` sum to $1$. -/
theorem sum_openCoverPartition {k : ℕ} {U : Fin k → Set X} (hU_open : ∀ j, IsOpen (U j))
    (hU_cov : (⋃ j, U j) = univ) (x : X) : ∑ i : Fin k, openCoverPartition U i x = 1 := by
  simp_rw [openCoverPartition_apply, ← Finset.sum_div]
  exact div_self (sum_openIndicatorDist_pos hU_open hU_cov x).ne'

end PseudoMetric

private lemma isOpen_and_cov_real_Iio_Ioi :
    (∀ j : Fin 2, IsOpen ((![Iio (1 : ℝ), Ioi 0] : Fin 2 → Set ℝ) j)) ∧
      (⋃ j : Fin 2, (![Iio (1 : ℝ), Ioi 0] : Fin 2 → Set ℝ) j) = univ :=
  ⟨fun j ↦ by fin_cases j <;> [exact isOpen_Iio; exact isOpen_Ioi], eq_univ_of_forall fun x ↦
    (lt_or_ge x 1).elim (fun h ↦ mem_iUnion.mpr ⟨0, h⟩)
      fun hx ↦ mem_iUnion.mpr ⟨1, mem_Ioi.mpr (by linarith)⟩⟩

/-- Nontrivial positive witness on $\mathbb{R}$: for $U = ((-\infty, 1), (0, \infty))$, the $0$-th
partition weight is strictly positive at $1 / 2 \in (-\infty, 1)$. -/
theorem openCoverPartition_real_Iio_Ioi_pos :
    0 < openCoverPartition (![Iio (1 : ℝ), Ioi 0] : Fin 2 → Set ℝ) 0 (1 / 2 : ℝ) :=
  (openCoverPartition_pos_iff isOpen_and_cov_real_Iio_Ioi.1 isOpen_and_cov_real_Iio_Ioi.2).mpr
    (by norm_num)

/-- Nontrivial negative witness on $\mathbb{R}$: for $U = ((-\infty, 1), (0, \infty))$, the $0$-th
partition weight vanishes at $2 \notin (-\infty, 1)$. -/
theorem openCoverPartition_real_Iio_Ioi_eq_zero :
    openCoverPartition (![Iio (1 : ℝ), Ioi 0] : Fin 2 → Set ℝ) 0 (2 : ℝ) = 0 :=
  (openCoverPartition_eq_zero_iff isOpen_and_cov_real_Iio_Ioi.1 isOpen_and_cov_real_Iio_Ioi.2).mpr
    (by norm_num)

end Metric
end OpenCoverPartitionOfUnity

section CompactMetricMeshAndAlexandroff
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- **Compact metric mesh criterion** (`HasCoveringDimLT` form): a compact pseudometric space $X$
satisfies `HasCoveringDimLT X m` iff for every $\delta > 0$ there exists a finite open cover
$V : \mathrm{Fin}\,r \to \mathcal{P}(X)$ of $X$ of pointwise multiplicity at most $m$ with
$\mathrm{dist}(x, y) < \delta$ on each $V_i$. -/
theorem hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover [CompactSpace X] {m : ℕ} :
    HasCoveringDimLT X m ↔
      ∀ δ > 0, ∃ (r : ℕ) (V : Fin r → Set X), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
        (∀ x : X, {i : Fin r | x ∈ V i}.ncard ≤ m) ∧
        ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < δ := by
  refine ⟨fun hX δ hδ ↦ ?_, fun hmesh k U hU_open hU_cov ↦ ?_⟩
  · obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ball x (δ / 2))
      (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (half_pos hδ)⟩)
    let e := t.equivFin
    let B : Fin t.card → Set X := fun i ↦ ball (e.symm i).val (δ / 2)
    have hB_cov : (⋃ i, B i) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy_mem, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
      exact mem_iUnion.mpr ⟨e ⟨y, hy_mem⟩, by simpa [B] using hxy⟩
    obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ := hX t.card B (fun _ ↦ isOpen_ball) hB_cov
    refine ⟨t.card, V, hV_open, hV_cov, hV_card, fun i x hx y hy ↦ ?_⟩
    have hxB : dist x (e.symm i).val < δ / 2 := mem_ball.mp (hV_sub i hx)
    have hyB : dist (e.symm i).val y < δ / 2 := by rw [dist_comm]; exact mem_ball.mp (hV_sub i hy)
    linarith [dist_triangle x (e.symm i).val y]
  · by_cases hX_emp : IsEmpty X
    · exact ⟨U, hU_open, fun _ ↦ Subset.rfl, hU_cov, hX_emp.elim⟩
    · obtain ⟨x₁⟩ := not_isEmpty_iff.mp hX_emp
      obtain ⟨i₀, -⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ x₁)
      obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open
        (hU_cov ▸ Subset.rfl)
      obtain ⟨r, W, hW_open, hW_cov, hW_card, hW_diam⟩ := hmesh δ hδ_pos
      have href : ∀ j : Fin r, ∃ i : Fin k, W j ⊆ U i := fun j ↦ by
        rcases (W j).eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
        · exact ⟨i₀, h_emp ▸ empty_subset _⟩
        · obtain ⟨i, hi⟩ := hleb x₀ (mem_univ x₀)
          exact ⟨i, fun y hy ↦ hi (mem_ball.mpr (by rw [dist_comm]; exact hW_diam j x₀ hx₀ y hy))⟩
      exact exists_open_shrinking_of_refinement hW_open href hW_cov hW_card

/-- **Compact metric mesh criterion** (`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover [CompactSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔
      ∀ δ > 0, ∃ (r : ℕ) (V : Fin r → Set X), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
        (∀ x : X, {i : Fin r | x ∈ V i}.ncard ≤ n + 1) ∧
        ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < δ :=
  hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover

/-- Bounded-diameter variant of `Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover` with
explicit `Bornology.IsBounded (V i)` guards on `Metric.diam (V i) < δ`. -/
theorem hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover_diam_lt [CompactSpace X] {m : ℕ} :
    HasCoveringDimLT X m ↔
      ∀ δ > 0, ∃ (r : ℕ) (V : Fin r → Set X), (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
        (∀ x : X, {i : Fin r | x ∈ V i}.ncard ≤ m) ∧
        (∀ i, Bornology.IsBounded (V i)) ∧ ∀ i, Metric.diam (V i) < δ := by
  rw [hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover]
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨r, V, hVo, hVc, hVcard, hVdist⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨r, V, hVo, hVc, hVcard, fun _ ↦ isCompact_univ.isBounded.subset (subset_univ _),
      fun i ↦ (Metric.diam_le_of_forall_dist_le (half_pos hδ).le
        fun x hx y hy ↦ (hVdist i x hx y hy).le).trans_lt (half_lt_self hδ)⟩
  · obtain ⟨r, V, hVo, hVc, hVcard, hVbdd, hVdiam⟩ := h δ hδ
    exact ⟨r, V, hVo, hVc, hVcard, fun i _ hx _ hy ↦
      (Metric.dist_le_diam_of_mem (hVbdd i) hx hy).trans_lt (hVdiam i)⟩

/-- **Alexandroff's $\varepsilon$-mapping criterion** for a compact subset $K \subseteq X$
(`HasCoveringDimLT` form): if for every $\varepsilon > 0$ there exist a compact subset
$S_0 \subseteq X$ with `HasCoveringDimLT S₀ m` and a continuous map $\rho : K \to S_0$ satisfying
$\mathrm{dist}(x, \rho(x)) < \varepsilon$ for all $x \in K$, then `HasCoveringDimLT K m` holds. -/
theorem hasCoveringDimLT_of_forall_pos_exists_continuous_dist_lt {K : Set X} (hK : IsCompact K)
    {m : ℕ} (happrox : ∀ ε > 0, ∃ S₀ : Set X, IsCompact S₀ ∧ HasCoveringDimLT S₀ m ∧
      ∃ ρ : K → S₀, Continuous ρ ∧ ∀ x : K, dist x.val (ρ x).val < ε) :
    HasCoveringDimLT K m := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨S₀, hS₀_comp, hS₀_dim, ρ, hρ_cont, hρ_dist⟩ := happrox (δ / 3) hδ3
  have : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀_comp
  obtain ⟨r, V, hVo, hVc, hVcard, hVdiam⟩ :=
    hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mp hS₀_dim (δ / 3) hδ3
  refine ⟨r, fun i ↦ ρ ⁻¹' V i, fun i ↦ (hVo i).preimage hρ_cont,
    by rw [← preimage_iUnion, hVc, preimage_univ], fun x ↦ hVcard (ρ x), fun i x hx y hy ↦ ?_⟩
  have hxy_ρ : dist (ρ x).val (ρ y).val < δ / 3 := hVdiam i (ρ x) hx (ρ y) hy
  have h1 := dist_triangle x.val (ρ x).val y.val
  have h2 := dist_triangle (ρ x).val (ρ y).val y.val
  rw [dist_comm (ρ y).val y.val] at h2
  change dist x.val y.val < δ; linarith [hρ_dist x, hρ_dist y]

/-- **Alexandroff's $\varepsilon$-mapping criterion** for a compact subset $K \subseteq X$
(`HasCoveringDimLE` form). -/
theorem hasCoveringDimLE_of_forall_pos_exists_continuous_dist_lt {K : Set X} (hK : IsCompact K)
    {n : ℕ} (happrox : ∀ ε > 0, ∃ S₀ : Set X, IsCompact S₀ ∧ HasCoveringDimLE S₀ n ∧
      ∃ ρ : K → S₀, Continuous ρ ∧ ∀ x : K, dist x.val (ρ x).val < ε) : HasCoveringDimLE K n :=
  hasCoveringDimLT_of_forall_pos_exists_continuous_dist_lt hK happrox

/-- Whole-space form of Alexandroff's $\varepsilon$-mapping criterion (`HasCoveringDimLT` form) on
a compact pseudometric space $X$. -/
theorem hasCoveringDimLT_of_forall_pos_exists_compact_continuous_dist_lt [CompactSpace X] {m : ℕ}
    (happrox : ∀ ε > 0, ∃ S₀ : Set X, IsCompact S₀ ∧ HasCoveringDimLT S₀ m ∧
      ∃ ρ : X → S₀, Continuous ρ ∧ ∀ x : X, dist x (ρ x).val < ε) :
    HasCoveringDimLT X m := by
  refine ((Homeomorph.Set.univ X).hasCoveringDimLT m).mp
    (hasCoveringDimLT_of_forall_pos_exists_continuous_dist_lt isCompact_univ fun ε hε ↦ ?_)
  obtain ⟨S₀, hS₀c, hS₀d, ρ, hρc, hρd⟩ := happrox ε hε
  exact ⟨S₀, hS₀c, hS₀d, fun x ↦ ρ x.val, hρc.comp continuous_subtypeVal, fun x ↦ hρd x.val⟩

/-- Whole-space form of Alexandroff's $\varepsilon$-mapping criterion (`HasCoveringDimLE` form) on
a compact pseudometric space $X$. -/
theorem hasCoveringDimLE_of_forall_pos_exists_compact_continuous_dist_lt [CompactSpace X] {n : ℕ}
    (happrox : ∀ ε > 0, ∃ S₀ : Set X, IsCompact S₀ ∧ HasCoveringDimLE S₀ n ∧
      ∃ ρ : X → S₀, Continuous ρ ∧ ∀ x : X, dist x (ρ x).val < ε) : HasCoveringDimLE X n :=
  hasCoveringDimLT_of_forall_pos_exists_compact_continuous_dist_lt happrox

end Metric
end CompactMetricMeshAndAlexandroff
section StaggeredCoveringsAndUpperBounds

/-- Staggered open interval $I_{i, q} = (s_i + q L - L - \eta,\, s_i + q L + \eta)$ with
$s_i = a + \frac{i + 1}{r + 1} L$ and $\eta = \frac{L}{4(r + 1)}$. -/
noncomputable def staggeredInterval (a L : ℝ) (r : ℕ) (i : Fin r) (q : ℕ) : Set ℝ :=
  Ioo (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L - L - L / (4 * (r + 1 : ℝ)))
    (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L + L / (4 * (r + 1 : ℝ)))

/-- Definitional formula for `staggeredInterval`. -/
theorem staggeredInterval_def (a L : ℝ) (r : ℕ) (i : Fin r) (q : ℕ) :
    staggeredInterval a L r i q =
      Ioo (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L - L - L / (4 * (r + 1 : ℝ)))
        (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L + L / (4 * (r + 1 : ℝ))) := rfl

/-- Membership characterization of `staggeredInterval`. -/
@[simp, grind =] theorem mem_staggeredInterval_iff {a L : ℝ} {r : ℕ} {i : Fin r} {q : ℕ} {t : ℝ} :
    t ∈ staggeredInterval a L r i q ↔
      a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L - L - L / (4 * (r + 1 : ℝ)) < t ∧
        t < a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L + L / (4 * (r + 1 : ℝ)) := Iff.rfl

/-- Every staggered interval `staggeredInterval a L r i q` is open in $\mathbb{R}$. -/
theorem isOpen_staggeredInterval (a L : ℝ) (r : ℕ) (i : Fin r) (q : ℕ) :
    IsOpen (staggeredInterval a L r i q) := isOpen_Ioo

private lemma two_mul_staggered_eta_le {L : ℝ} (hL : 0 < L) (r : ℕ) :
    2 * (L / (4 * (r + 1 : ℝ))) ≤ L / 2 := by
  have h4 : (0 : ℝ) < 4 * (r + 1 : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h4 two_pos]
  nlinarith [show (0 : ℝ) ≤ r by positivity]

/-- If $t \in I_{i, q_1} \cap I_{i, q_2}$ with $q_1 < q_2$ and $L > 0$, then $q_2 = q_1 + 1$ and
$|t - (s_i + q_1 L)| < \eta$. -/
theorem staggeredInterval_overlap {a L : ℝ} (hL : 0 < L) {r : ℕ} (i : Fin r) {q₁ q₂ : ℕ}
    (hq : q₁ < q₂) {t : ℝ} (ht₁ : t ∈ staggeredInterval a L r i q₁)
    (ht₂ : t ∈ staggeredInterval a L r i q₂) :
    q₂ = q₁ + 1 ∧
      |t - (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q₁ * L)| < L / (4 * (r + 1 : ℝ)) := by
  rw [mem_staggeredInterval_iff] at ht₁ ht₂
  have h2η := two_mul_staggered_eta_le hL r
  have hlt : ((q₂ : ℝ) - (q₁ : ℝ) - 1) * L < L := by linarith [ht₁.2, ht₂.1]
  have hq_le : q₂ ≤ q₁ + 1 := by
    by_contra! hgt
    have hcast : ((q₁ + 2 : ℕ) : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr hgt
    push_cast at hcast; nlinarith
  have hq_eq : q₂ = q₁ + 1 := le_antisymm hq_le hq
  refine ⟨hq_eq, abs_lt.mpr ⟨?_, by linarith [ht₁.2]⟩⟩
  subst hq_eq; push_cast at ht₂; linarith [ht₂.1]

/-- For fixed $i \in \mathrm{Fin}\,r$ and $L > 0$, the family $(I_{i, q})_{q \in \mathbb{N}}$ has
pointwise multiplicity at most $2$ at every $t \in \mathbb{R}$. -/
theorem staggeredInterval_ncard_le_two {a L : ℝ} (hL : 0 < L) {r : ℕ} (i : Fin r) (t : ℝ) :
    {q : ℕ | t ∈ staggeredInterval a L r i q}.ncard ≤ 2 := by
  by_cases hne : {q : ℕ | t ∈ staggeredInterval a L r i q}.Nonempty
  · let q₀ := sInf {q : ℕ | t ∈ staggeredInterval a L r i q}
    have hq₀ : t ∈ staggeredInterval a L r i q₀ := Nat.sInf_mem hne
    have hsub : {q : ℕ | t ∈ staggeredInterval a L r i q} ⊆ {q₀, q₀ + 1} := fun q hq ↦ by
      rcases lt_or_eq_of_le (Nat.sInf_le hq) with hlt | rfl
      · exact Or.inr (staggeredInterval_overlap hL i hlt hq₀ hq).1
      · left; rfl
    exact (Set.ncard_le_ncard hsub ((finite_singleton _).insert _)).trans
      (Set.ncard_pair (by omega)).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- At most one index $i \in \mathrm{Fin}\,r$ can satisfy $|t - (s_i + q L)| < \eta$ at any
$t \in \mathbb{R}$ when $L > 0$. -/
theorem staggeredInterval_double_overlap_unique {a L : ℝ} (hL : 0 < L) {r : ℕ}
    {u v : Fin r} {q_u q_v : ℕ} {t : ℝ}
    (hu : |t - (a + ((u.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_u * L)| < L / (4 * (r + 1 : ℝ)))
    (hv : |t - (a + ((v.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_v * L)| < L / (4 * (r + 1 : ℝ))) :
    u = v := by
  by_contra hne
  wlog hlt : v < u generalizing u v q_u q_v
  · exact this hv hu (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) hne)
  have hr_pos : (0 : ℝ) < r + 1 := by positivity
  have hdiff : |(a + ((u.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_u * L) -
      (a + ((v.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_v * L)| < 2 * (L / (4 * (r + 1 : ℝ))) := by
    rw [abs_lt] at hu hv ⊢; constructor <;> linarith
  set m : ℤ := (u.val : ℤ) - (v.val : ℤ) + ((q_u : ℤ) - (q_v : ℤ)) * (r + 1 : ℤ)
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    have hmod : m % (r + 1 : ℤ) = 0 := by rw [hm0]; simp
    dsimp only [m] at hmod
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)] at hmod; omega
  have hm_ge_one : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
  have hEq : (a + ((u.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_u * L) -
      (a + ((v.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q_v * L) =
      ((m : ℝ) / (r + 1 : ℝ)) * L := by dsimp only [m]; push_cast; field_simp; ring
  rw [hEq, abs_mul, abs_div, abs_of_pos hr_pos, abs_of_pos hL] at hdiff
  have h2 := mul_lt_mul_of_pos_right hdiff hr_pos
  field_simp at h2; nlinarith

private lemma exists_mem_staggeredInterval {a L : ℝ} (hL : 0 < L) {r : ℕ} (i : Fin r) {t : ℝ}
    (hat : a ≤ t) {M : ℕ} (htM : t ≤ a + M * L) :
    ∃ q : Fin (M + 1), t ∈ staggeredInterval a L r i q.val := by
  simp_rw [mem_staggeredInterval_iff]
  set s := a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L
  have hr_pos : (0 : ℝ) < r + 1 := by positivity
  have hη_pos : 0 < L / (4 * (r + 1 : ℝ)) := div_pos hL (by positivity)
  have hi_le : ((i.val + 1 : ℝ) / (r + 1 : ℝ)) ≤ 1 := by
    rw [div_le_one hr_pos]; linarith [show (i.val : ℝ) < r from Nat.cast_lt.mpr i.isLt]
  have hs_gt : a < s := by
    have : 0 < ((i.val + 1 : ℝ) / (r + 1 : ℝ)) := by positivity
    dsimp [s]; nlinarith
  have hs_le : s ≤ a + L := by dsimp [s]; nlinarith
  by_cases hts : t ≤ s
  · exact ⟨⟨0, Nat.zero_lt_succ M⟩, by push_cast; linarith, by push_cast; linarith⟩
  · push Not at hts
    let x := (t - s) / L
    have hx_pos : 0 < x := div_pos (by linarith) hL
    have hfl : Nat.floor x < M := (Nat.floor_lt hx_pos.le).mpr (by rw [div_lt_iff₀ hL]; linarith)
    refine ⟨⟨Nat.floor x + 1, by omega⟩, ?_, ?_⟩
    · have h1 : (Nat.floor x : ℝ) * L ≤ t - s := (le_div_iff₀ hL).mp (Nat.floor_le hx_pos.le)
      push_cast; linarith
    · have h2 := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one x)
      push_cast; linarith

private lemma staggeredInterval_dist_lt {a L : ℝ} (hL : 0 < L) {r : ℕ} (i : Fin r) (q : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ staggeredInterval a L r i q)
    (ht₂ : t₂ ∈ staggeredInterval a L r i q) : dist t₁ t₂ < 2 * L := by
  rw [mem_staggeredInterval_iff] at ht₁ ht₂
  have h2η := two_mul_staggered_eta_le hL r
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

private lemma card_staggered_prod_le {α : Type*} {a L : ℝ} (hL : 0 < L) {r M n : ℕ}
    {V : Fin r → Set α} {x : α} (hV_card : {i : Fin r | x ∈ V i}.ncard ≤ n + 1) (t : ℝ) :
    {p : Fin r × Fin (M + 1) | x ∈ V p.1 ∧ t ∈ staggeredInterval a L r p.1 p.2.val}.ncard ≤
      n + 2 := by
  classical
  let A : Finset (Fin r) := Finset.univ.filter fun i ↦ x ∈ V i
  let B : Fin r → Finset (Fin (M + 1)) := fun i ↦
    Finset.univ.filter fun q ↦ t ∈ staggeredInterval a L r i q.val
  have hA_card : A.card ≤ n + 1 := by
    rwa [Set.ncard_eq_toFinset_card', show {i | x ∈ V i}.toFinset = A by ext; simp [A]] at hV_card
  have hB_le_two : ∀ i : Fin r, (B i).card ≤ 2 := fun i ↦ by
    by_cases hne : (B i).Nonempty
    · let q₀ : Fin (M + 1) := (B i).min' hne
      have hq₀ := (Finset.mem_filter.mp (Finset.min'_mem (B i) hne)).2
      rw [← Finset.card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h ↦ Fin.ext h)]
      refine (Finset.card_le_card (t :=
          {q₀.val, q₀.val + 1}) fun m hm ↦ ?_).trans Finset.card_le_two
      rcases Finset.mem_image.mp hm with ⟨q, hqB, rfl⟩
      rcases lt_or_eq_of_le (Fin.val_le_of_le (Finset.min'_le (B i) q hqB)) with hlt | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (staggeredInterval_overlap hL i hlt hq₀ (Finset.mem_filter.mp hqB).2).1)
      · exact Finset.mem_insert.mpr (Or.inl heq.symm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hB_ov : ∀ i : Fin r, 2 ≤ (B i).card → ∃ q : ℕ,
      |t - (a + ((i.val + 1 : ℝ) / (r + 1 : ℝ)) * L + q * L)| < L / (4 * (r + 1 : ℝ)) :=
          fun i hi ↦ by
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (B i).card)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨q₁.val, (staggeredInterval_overlap hL i hlt (Finset.mem_filter.mp hq₁).2
        (Finset.mem_filter.mp hq₂).2).2⟩
    · exact ⟨q₂.val, (staggeredInterval_overlap hL i hgt (Finset.mem_filter.mp hq₂).2
        (Finset.mem_filter.mp hq₁).2).2⟩
  have hncard : {p : Fin r × Fin (M + 1) |
      x ∈ V p.1 ∧ t ∈ staggeredInterval a L r p.1 p.2.val}.ncard = ∑ i ∈ A, (B i).card := by
    rw [Set.ncard_eq_toFinset_card']
    have hfin_eq : {p : Fin r × Fin (M + 1) |
        x ∈ V p.1 ∧ t ∈ staggeredInterval a L r p.1 p.2.val}.toFinset =
        (A.sigma B).image (fun s ↦ (s.1, s.2)) := by
      ext ⟨i, q⟩
      simp only [Set.mem_toFinset, mem_ofPred_eq, Finset.mem_image, Finset.mem_sigma, A, B,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨⟨i, q⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [hfin_eq, Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl), Finset.card_sigma]
  rw [hncard]
  by_cases hex : ∃ i₀ ∈ A, 2 ≤ (B i₀).card
  · rcases hex with ⟨i₀, hi₀A, hi₀2⟩
    rw [← Finset.add_sum_erase A _ hi₀A]
    have hsum_er : ∑ i ∈ A.erase i₀, (B i).card ≤ (A.erase i₀).card :=
      (Finset.sum_le_sum (s := A.erase i₀) (g := fun _ ↦ 1) fun i hi ↦
        Nat.le_of_not_lt fun hgt ↦ by
          rcases hB_ov i hgt with ⟨q, hq⟩; rcases hB_ov i₀ hi₀2 with ⟨q₀, hq₀⟩
          exact (Finset.ne_of_mem_erase hi)
            (staggeredInterval_double_overlap_unique hL hq hq₀)).trans_eq (by simp)
    have := Finset.card_erase_add_one hi₀A; have := hB_le_two i₀; omega
  · push Not at hex
    have hsum : ∑ i ∈ A, (B i).card ≤ A.card := by
      simpa using Finset.sum_le_sum fun i hi ↦ Nat.lt_succ_iff.mp (hex i hi)
    omega

/-- **Compact pseudometric interval product theorem**: if $X$ is a compact pseudometric space with
`HasCoveringDimLE X n`, then `HasCoveringDimLE (X × Icc a b) (n + 1)` holds for all
$a, b \in \mathbb{R}$. -/
theorem HasCoveringDimLE.prod_Icc {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) (a b : ℝ) : HasCoveringDimLE (X × Icc a b) (n + 1) := by
  by_cases hab : a ≤ b
  · rw [Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover]
    intro δ hδ
    obtain ⟨r, V, hVo, hVc, hVcard, hVdiam⟩ :=
      Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hX (δ / 2) (half_pos hδ)
    let L : ℝ := δ / 4
    have hL : 0 < L := by dsimp [L]; linarith
    obtain ⟨M, hM⟩ := exists_nat_ge ((b - a) / L)
    have hbM : b ≤ a + M * L := by have := (div_le_iff₀ hL).mp hM; linarith
    let e := (Fintype.equivFin (Fin r × Fin (M + 1))).symm
    let W : Fin (Fintype.card (Fin r × Fin (M + 1))) → Set (X × Icc a b) := fun k ↦
      (V (e k).1) ×ˢ ((Subtype.val : Icc a b → ℝ) ⁻¹' staggeredInterval a L r (e k).1 (e k).2.val)
    refine ⟨Fintype.card (Fin r × Fin (M + 1)), W, fun k ↦ (hVo (e k).1).prod
      ((isOpen_staggeredInterval a L r (e k).1 (e k).2.val).preimage continuous_subtypeVal),
      eq_univ_of_forall fun ⟨x, t⟩ ↦ ?_, fun ⟨x, t⟩ ↦ ?_, fun k ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ ↦ ?_⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ x)
      obtain ⟨q, htq⟩ := exists_mem_staggeredInterval hL i t.property.1 (t.property.2.trans hbM)
      exact mem_iUnion.mpr ⟨e.symm (i, q), by simp [W, hxi, htq]⟩
    · rw [← Set.ncard_image_of_injective _ e.injective]
      have himg : e '' {k | (x, t) ∈ W k} =
          {p : Fin r × Fin (M + 1) | x ∈ V p.1 ∧ t.val ∈ staggeredInterval a L r p.1 p.2.val} := by
        ext p; simp only [mem_image, mem_ofPred_eq, W, mem_prod, mem_preimage]
        exact ⟨fun ⟨k, hk, he⟩ ↦ he ▸ hk,
          fun hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩
      rw [himg]; exact card_staggered_prod_le hL (hVcard x) t.val
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨(hVdiam (e k).1 x₁ h₁.1 x₂ h₂.1).trans (half_lt_self hδ), ?_⟩
      exact (staggeredInterval_dist_lt hL (e k).1 (e k).2.val h₁.2 h₂.2).trans
        (by dsimp [L]; linarith)
  · push Not at hab
    have : IsEmpty (Icc a b) := ⟨fun t ↦ not_le_of_gt hab (t.property.1.trans t.property.2)⟩
    exact hasCoveringDimLT_of_isEmpty _ _

private noncomputable def piIccSuccHomeomorph (k : ℕ) (a b : Fin (k + 1) → ℝ) :
    ((univ.pi fun j : Fin k ↦ Icc (a j.castSucc) (b j.castSucc)) ×
      Icc (a (Fin.last k)) (b (Fin.last k))) ≃ₜ
      (univ.pi fun j : Fin (k + 1) ↦ Icc (a j) (b j)) where
  toFun p := ⟨@Fin.snoc k (fun _ ↦ ℝ) p.1.val p.2.val, fun j _ ↦
    Fin.lastCases (by simp [Fin.snoc_last])
      (fun i ↦ by simpa [Fin.snoc_castSucc] using p.1.property i trivial) j⟩
  invFun x := (⟨fun j ↦ x.val j.castSucc, fun j _ ↦ x.property j.castSucc trivial⟩,
    ⟨x.val (Fin.last k), x.property (Fin.last k) trivial⟩)
  left_inv p := Prod.ext
    (Subtype.ext (funext fun j ↦ @Fin.snoc_castSucc k (fun _ ↦ ℝ) p.2.val p.1.val j))
    (Subtype.ext (@Fin.snoc_last k (fun _ ↦ ℝ) p.2.val p.1.val))
  right_inv x := Subtype.ext (Fin.snoc_init_self x.val)
  continuous_toFun := ((continuous_pi fun j ↦
    Fin.lastCases ((continuous_subtypeVal.comp continuous_snd).congr
      fun p ↦ (@Fin.snoc_last k (fun _ ↦ ℝ) p.2.val p.1.val).symm)
      (fun i ↦ (((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).congr
        fun p ↦ (@Fin.snoc_castSucc k (fun _ ↦ ℝ) p.2.val p.1.val i).symm)) j)).subtype_mk _
  continuous_invFun := Continuous.prodMk
    ((continuous_pi fun j ↦ (continuous_apply j.castSucc).comp continuous_subtypeVal).subtype_mk _)
    (((continuous_apply (Fin.last k)).comp continuous_subtypeVal).subtype_mk _)

/-- Every compact coordinate box $\prod_{j=0}^{k-1} [a_j, b_j] \subseteq \mathbb{R}^k$ (as
`Set.pi univ`) has Lebesgue covering dimension at most $k$. -/
theorem hasCoveringDimLE_pi_Icc : ∀ (k : ℕ) (a b : Fin k → ℝ),
    HasCoveringDimLE (univ.pi fun j : Fin k ↦ Icc (a j) (b j)) k
  | 0, a, b => by
    have : Subsingleton (univ.pi fun j : Fin 0 ↦ Icc (a j) (b j)) :=
      ⟨fun x y ↦ Subtype.ext (funext fun j ↦ j.elim0)⟩
    exact hasCoveringDimLE_zero_of_subsingleton _
  | k + 1, a, b => by
    have : CompactSpace (univ.pi fun j : Fin k ↦ Icc (a j.castSucc) (b j.castSucc)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    exact ((piIccSuccHomeomorph k a b).hasCoveringDimLE (k + 1)).mp
      ((hasCoveringDimLE_pi_Icc k (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)).prod_Icc
        (a (Fin.last k)) (b (Fin.last k)))

/-- Every compact coordinate box `Icc a b` in `Fin k → ℝ` satisfies
`HasCoveringDimLE (Icc a b) k`. -/
theorem hasCoveringDimLE_Icc_pi (k : ℕ) (a b : Fin k → ℝ) : HasCoveringDimLE (Icc a b) k := by
  have heq : Icc a b = univ.pi fun j : Fin k ↦ Icc (a j) (b j) := by
    ext x; simp [Icc, Pi.le_def, forall_and]
  exact heq ▸ hasCoveringDimLE_pi_Icc k a b

private noncomputable def euclideanBoxHomeomorphPi (k : ℕ) (a b : Fin k → ℝ) :
    {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (a j) (b j)} ≃ₜ
      (univ.pi fun j : Fin k ↦ Icc (a j) (b j)) where
  toFun x := ⟨(EuclideanSpace.equiv (Fin k) ℝ) x.val, fun j _ ↦ x.property j⟩
  invFun y := ⟨(EuclideanSpace.equiv (Fin k) ℝ).symm y.val, fun j ↦ y.property j trivial⟩
  left_inv x := Subtype.ext ((EuclideanSpace.equiv (Fin k) ℝ).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((EuclideanSpace.equiv (Fin k) ℝ).apply_symm_apply y.val)
  continuous_toFun :=
    ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Every compact coordinate box $\{x \in \mathbb{R}^k \mid \forall j,\, x_j \in [a_j, b_j]\}$ in
`EuclideanSpace ℝ (Fin k)` has Lebesgue covering dimension at most $k$. -/
theorem hasCoveringDimLE_euclidean_box (k : ℕ) (a b : Fin k → ℝ) :
    HasCoveringDimLE {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (a j) (b j)} k :=
  ((euclideanBoxHomeomorphPi k a b).hasCoveringDimLE k).mpr (hasCoveringDimLE_pi_Icc k a b)

/-- The unit cube `Icc (0 : Fin k → ℝ) 1` has Lebesgue covering dimension at most $k$. -/
theorem hasCoveringDimLE_unitCube_pi (k : ℕ) : HasCoveringDimLE (Icc (0 : Fin k → ℝ) 1) k :=
  hasCoveringDimLE_Icc_pi k 0 1

/-- The Euclidean unit cube $\{x \in \mathbb{R}^k \mid \forall j,\, x_j \in [0, 1]\}$ has Lebesgue
covering dimension at most $k$. -/
theorem hasCoveringDimLE_unitCube (k : ℕ) :
    HasCoveringDimLE {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (0 : ℝ) 1} k :=
  hasCoveringDimLE_euclidean_box k 0 1

/-- The product space `Fin k → ℝ` satisfies `HasCoveringDimLE (Fin k → ℝ) k`. -/
theorem hasCoveringDimLE_pi_real (k : ℕ) : HasCoveringDimLE (Fin k → ℝ) k := by
  refine hasCoveringDimLE_of_closed_shells continuous_norm (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have hclosed : IsClosed {x : Fin k → ℝ | (N : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (N : ℝ) + 1} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : {x : Fin k → ℝ | (N : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (N : ℝ) + 1} ⊆
      Icc (fun _ ↦ -((N : ℝ) + 1)) (fun _ ↦ (N : ℝ) + 1) := fun x hx ↦
    ⟨fun j ↦ by linarith [(abs_le.mp ((norm_le_pi_norm x j).trans hx.2)).1],
     fun j ↦ (le_abs_self (x j)).trans ((norm_le_pi_norm x j).trans hx.2)⟩
  exact hclosed.hasCoveringDimLE_of_subset hsub (hasCoveringDimLE_Icc_pi k _ _)

/-- Euclidean $k$-space `EuclideanSpace ℝ (Fin k)` satisfies
`HasCoveringDimLE (EuclideanSpace ℝ (Fin k)) k`. -/
theorem hasCoveringDimLE_euclideanSpace (k : ℕ) :
    HasCoveringDimLE (EuclideanSpace ℝ (Fin k)) k :=
  ((EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.hasCoveringDimLE k).mpr
    (hasCoveringDimLE_pi_real k)

/-- Every coordinate box `Icc a b` in `Fin k → ℝ` has covering dimension at most $k$. -/
theorem coveringDim_Icc_pi_le (k : ℕ) (a b : Fin k → ℝ) : coveringDim (Icc a b) ≤ k :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_Icc_pi k a b)

/-- Every cube $[a, b]^k$ in `Fin k → ℝ` has covering dimension at most $k$. -/
theorem coveringDim_Icc_const_le (k : ℕ) (a b : ℝ) :
    coveringDim (Icc (fun _ : Fin k ↦ a) (fun _ ↦ b)) ≤ k := coveringDim_Icc_pi_le k _ _

/-- Every Euclidean coordinate box in `EuclideanSpace ℝ (Fin k)` has $\dim \le k$. -/
theorem coveringDim_euclidean_box_le (k : ℕ) (a b : Fin k → ℝ) :
    coveringDim {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (a j) (b j)} ≤ k :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_euclidean_box k a b)

/-- The covering dimension of `Fin k → ℝ` is at most $k$. -/
theorem coveringDim_pi_real_le (k : ℕ) : coveringDim (Fin k → ℝ) ≤ k :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_pi_real k)

/-- The covering dimension of `EuclideanSpace ℝ (Fin k)` is at most $k$. -/
theorem coveringDim_euclideanSpace_le (k : ℕ) : coveringDim (EuclideanSpace ℝ (Fin k)) ≤ k :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_euclideanSpace k)

end StaggeredCoveringsAndUpperBounds
section LebesgueBrickCoveringTheorem

/-- **Lebesgue's brick covering theorem** (`Fin k → ℝ` unit cube form): `[0, 1]^k` does not have
Lebesgue covering dimension strictly less than $k$. -/
theorem not_hasCoveringDimLT_unitCube_pi (k : ℕ) :
    ¬ HasCoveringDimLT (Icc (0 : Fin k → ℝ) 1) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hasCoveringDimLT_zero_iff, not_isEmpty_iff]
    exact ⟨⟨0, le_rfl, fun i ↦ i.elim0⟩⟩
  · intro hdim
    let Δ := kkmSimplex (Fin (k + 1))
    let f : Δ → Icc (0 : Fin k → ℝ) 1 := fun w ↦
      ⟨fun i ↦ w.val i.succ, fun i ↦ w.property.1 i.succ, fun i ↦
        (Finset.single_le_sum (fun j _ ↦ w.property.1 j)
            (Finset.mem_univ i.succ)).trans_eq w.property.2⟩
    have hf_cont : Continuous f :=
      (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_subtypeVal).subtype_mk _
    have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ Subtype.ext <| funext fun j ↦ by
      cases j using Fin.cases with
      | zero =>
        have h1 := w₁.property.2; have h2 := w₂.property.2
        rw [Fin.sum_univ_succ] at h1 h2
        have htail : ∑ i : Fin k, w₁.val i.succ = ∑ i : Fin k, w₂.val i.succ :=
          Finset.sum_congr rfl fun i _ ↦ congr_fun (congr_arg Subtype.val h) i
        linarith
      | succ i => exact congr_fun (congr_arg Subtype.val h) i
    have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (k + 1)))
    have hΔ_dim : HasCoveringDimLT Δ k := (hf_cont.isClosedEmbedding hf_inj).hasCoveringDimLT hdim
    let U : Fin (k + 1) → Set Δ := fun i ↦ {w : Δ | 0 < w.val i}
    have hU_open : ∀ i, IsOpen (U i) := fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtypeVal)
    have hU_cov : (⋃ i, U i) = univ := eq_univ_of_forall fun w ↦ by
      by_contra hnot
      simp only [mem_iUnion, U, mem_ofPred_eq, not_exists, not_lt] at hnot
      have h0 : ∑ i : Fin (k + 1), w.val i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i) (w.property.1 i)
      linarith [w.property.2]
    obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ := hΔ_dim (k + 1) U hU_open hU_cov
    obtain ⟨W, -, -, hW_cov, -, hW_cl⟩ :=
      exists_pointFinite_open_closure_subset hV_open (pointFinite_of_finite V) hV_cov
    have hW_ne : ∀ i : Fin (k + 1), (closure (W i)).Nonempty := fun i ↦ by
      let v : Δ := ⟨fun j ↦ if j = i then 1 else 0, by
        rw [mem_kkmSimplex_iff]
        refine ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji], by simp⟩⟩
      obtain ⟨j, hvj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ v)
      have hvU : 0 < v.val j := hV_sub j (hW_cl j (subset_closure hvj))
      have hji : j = i := by by_contra hne; simp [v, hne] at hvU
      subst hji; exact ⟨v, subset_closure hvj⟩
    have hΔ_closed : IsClosed Δ := (isCompact_kkmSimplex (Fin (k + 1))).isClosed
    let C : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun i ↦ (Subtype.val : Δ → _) '' closure (W i)
    have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
      hΔ_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
    have hcov : ∀ w ∈ Δ, ∃ i, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
      obtain ⟨i, hwi⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨w, hw⟩ : Δ))
      exact ⟨i, hV_sub i (hW_cl i (subset_closure hwi)), ⟨w, hw⟩, subset_closure hwi, rfl⟩
    obtain ⟨w, hw, hall⟩ :=
      exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed (fun i ↦ (hW_ne i).image _) hcov
    have hwV : ∀ i : Fin (k + 1), (⟨w, hw⟩ : Δ) ∈ V i := fun i ↦ by
      rcases hall i with ⟨w', hw', heq⟩
      have hww' : w' = ⟨w, hw⟩ := Subtype.ext heq
      exact hW_cl i (hww' ▸ hw')
    have hcard := hV_card ⟨w, hw⟩
    rw [show {i : Fin (k + 1) | (⟨w, hw⟩ : Δ) ∈ V i} = univ from eq_univ_of_forall hwV,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

/-- **Lebesgue's brick covering theorem** (Euclidean unit cube form):
$\{x \in \mathbb{R}^k \mid \forall j,\, x_j \in [0, 1]\}$ does not satisfy `HasCoveringDimLT` at
$k$. -/
theorem not_hasCoveringDimLT_unitCube (k : ℕ) :
    ¬ HasCoveringDimLT {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (0 : ℝ) 1} k := by
  have heq : (univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) = Icc (0 : Fin k → ℝ) 1 := by
    ext x; simp [Icc, Pi.le_def, forall_and]
  intro h
  exact not_hasCoveringDimLT_unitCube_pi k
    (heq ▸ ((euclideanBoxHomeomorphPi k 0 1).hasCoveringDimLT k).mp h)

/-- The product space `Fin k → ℝ` does not satisfy `HasCoveringDimLT (Fin k → ℝ) k`. -/
theorem not_hasCoveringDimLT_pi_real (k : ℕ) : ¬ HasCoveringDimLT (Fin k → ℝ) k :=
  fun h ↦ not_hasCoveringDimLT_unitCube_pi k (isClosed_Icc.hasCoveringDimLT h)

/-- Euclidean $k$-space `EuclideanSpace ℝ (Fin k)` does not satisfy
`HasCoveringDimLT (EuclideanSpace ℝ (Fin k)) k`. -/
theorem not_hasCoveringDimLT_euclideanSpace (k : ℕ) :
    ¬ HasCoveringDimLT (EuclideanSpace ℝ (Fin k)) k :=
  fun h ↦ not_hasCoveringDimLT_pi_real k
    (((EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.hasCoveringDimLT k).mp h)

/-- Exact covering dimension of the unit cube `Icc (0 : Fin k → ℝ) 1`: $\dim([0, 1]^k) = k$. -/
@[simp, grind =_] theorem coveringDim_unitCube_pi (k : ℕ) :
    coveringDim (Icc (0 : Fin k → ℝ) 1) = k :=
  coveringDim_eq k (hasCoveringDimLE_unitCube_pi k) (not_hasCoveringDimLT_unitCube_pi k)

/-- Exact covering dimension of the Euclidean unit cube: $\dim([0, 1]^k) = k$. -/
@[simp, grind =_] theorem coveringDim_unitCube (k : ℕ) :
    coveringDim {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Icc (0 : ℝ) 1} = k :=
  coveringDim_eq k (hasCoveringDimLE_unitCube k) (not_hasCoveringDimLT_unitCube k)

/-- Exact covering dimension of `Fin k → ℝ`: $\dim(\mathbb{R}^k) = k$. -/
@[simp, grind =_] theorem coveringDim_pi_real (k : ℕ) : coveringDim (Fin k → ℝ) = k :=
  coveringDim_eq k (hasCoveringDimLE_pi_real k) (not_hasCoveringDimLT_pi_real k)

/-- Exact covering dimension of `EuclideanSpace ℝ (Fin k)`: $\dim(\mathbb{R}^k) = k$. -/
@[simp, grind =_] theorem coveringDim_euclideanSpace (k : ℕ) :
    coveringDim (EuclideanSpace ℝ (Fin k)) = k :=
  coveringDim_eq k (hasCoveringDimLE_euclideanSpace k) (not_hasCoveringDimLT_euclideanSpace k)

end LebesgueBrickCoveringTheorem
