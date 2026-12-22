module

public import PaperLib.Topology.Dimension.EuclideanDimension
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Topology.TietzeExtension

import PaperLib.Topology.Dimension.MetricCompactification
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Nöbeling–Pontryagin and Finite-Group Mostow Embedding Theorems

Barycentric open-cover nerve maps, the compact and general Nöbeling–Pontryagin topological
embedding theorems into $\mathbb{R}^{2k+1}$, inverse stereographic projection and embeddings into
$S^{2k+1}$, exact dimension $\dim(S^k) = k$ and sharpness at $k = 0$, and the finite-group Mostow
equivariant embedding and Mostow–Tietze extension theorems via left-regular coinduction:
1. **Nerve maps and $\delta$-injective sets**: `Metric.openCoverNerveMap`, continuity, convex-hull
   membership, norm bounds, general-position $\delta$-separation, and openness and Baire density of
   `Metric.deltaInjectiveSet`.
2. **Nöbeling–Pontryagin and sphere embeddings**: $\varepsilon$-approximation of continuous maps
   on compact metrizable spaces by closed embeddings into `EuclideanSpace ℝ (Fin (2 * k + 1))`,
   general separable metrizable embeddings, inverse stereographic projection `invStereographic`,
   sphere embeddings, and $\dim(S^k) = k$.
3. **Finite-group Mostow embedding**: the orthogonal left-regular Hilbert space
   `MostowRegularSpace G α`, isometric action `mostowRegularActionEquiv`, Tietze extension, orbit
   coinduction `mostowCoinducedMap`, and equivariant embeddings and ambient continuous extensions.

## Main declarations

- `Metric.openCoverNerveMap`, `Metric.continuous_openCoverNerveMap`,
  `Metric.norm_openCoverNerveMap_sub_le`, `Metric.openCoverNerveMap_ne_of_dist_ge`,
  `Metric.deltaInjectiveSet`, `Metric.isOpen_deltaInjectiveSet`, `Metric.dense_deltaInjectiveSet`.
- `HasCoveringDimLE.exists_isClosedEmbedding_norm_sub_lt`,
  `HasCoveringDimLE.exists_isClosedEmbedding_euclideanSpace`,
  `HasCoveringDimLE.exists_isEmbedding_euclideanSpace`.
- `sphereNorthPole`, `invStereographic`, `invStereographicHomeomorph`,
  `isOpenEmbedding_invStereographic`, `range_invStereographic`,
  `HasCoveringDimLE.exists_isClosedEmbedding_sphere`, `HasCoveringDimLE.exists_isEmbedding_sphere`,
  `hasCoveringDimLE_sphere`, `not_hasCoveringDimLT_sphere`, `coveringDim_sphere`,
  `coveringDim_sphere_zero`, `not_exists_isEmbedding_sphere_zero_euclideanZero`.
- `MostowRegularSpace`, `mostowRegularActionEquiv`, `mostowRegularSpaceEquivEuclidean`,
  `mostowCoinducedMap`, `mostowCoinducedMap_smul`, `isEmbedding_mostowCoinducedMap`,
  `isClosedEmbedding_mostowCoinducedMap`, `HasCoveringDimLE.exists_equivariant_isEmbedding`,
  `HasCoveringDimLE.exists_equivariant_isClosedEmbedding`,
  `HasCoveringDimLE.exists_continuous_extension_equivariant_isEmbedding`.
-/

public section

open Function Set Filter Metric Topology TopologicalSpace
open scoped BoundedContinuousFunction

universe u v w

section OpenCoverNerveMapAndDeltaInjective
namespace Metric

section NerveMap
variable {X E : Type*} [PseudoMetricSpace X]

/-- The barycentric open-cover nerve map $\nu_{U, p} : X \to E$ associated to a finite family
$U : \mathrm{Fin}\,r \to \mathcal{P}(X)$ and vertices $p : \mathrm{Fin}\,r \to E$, defined by
$\nu_{U, p}(x) = \sum_{i=0}^{r-1} \varphi_{U, i}(x) p_i$. -/
@[expose] noncomputable def openCoverNerveMap [AddCommMonoid E] [Module ℝ E] {r : ℕ}
    (U : Fin r → Set X) (p : Fin r → E) (x : X) : E :=
  ∑ i : Fin r, openCoverPartition U i x • p i

/-- Definitional formula for `Metric.openCoverNerveMap` as a function. -/
theorem openCoverNerveMap_def [AddCommMonoid E] [Module ℝ E] {r : ℕ}
    (U : Fin r → Set X) (p : Fin r → E) :
    openCoverNerveMap U p = fun x ↦ ∑ i : Fin r, openCoverPartition U i x • p i := rfl

/-- Pointwise evaluation of `Metric.openCoverNerveMap`. -/
@[simp, grind =] theorem openCoverNerveMap_apply [AddCommMonoid E] [Module ℝ E] {r : ℕ}
    (U : Fin r → Set X) (p : Fin r → E) (x : X) :
    openCoverNerveMap U p x = ∑ i : Fin r, openCoverPartition U i x • p i := rfl

/-- For a finite open cover $U$ of $X$, the barycentric nerve map `Metric.openCoverNerveMap U p`
into a real normed space $E$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_openCoverNerveMap [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {U : Fin r → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ)
    (p : Fin r → E) : Continuous (openCoverNerveMap U p) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_openCoverPartition hU_open hU_cov i).smul
    continuous_const

/-- Convex-combination error bound for `Metric.openCoverNerveMap`: if $\|p_i - f(y)\| \le M$ for
every $i$ and $y \in U_i$, then $\|\nu_{U, p}(x) - f(x)\| \le M$ for every $x \in X$. -/
theorem norm_openCoverNerveMap_sub_le [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {U : Fin r → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ)
    {p : Fin r → E} {f : X → E} {M : ℝ} (hp : ∀ i, ∀ y ∈ U i, ‖p i - f y‖ ≤ M)
    (x : X) :
    ‖openCoverNerveMap U p x - f x‖ ≤ M := by
  have hsum := sum_openCoverPartition hU_open hU_cov x
  have hdiff : openCoverNerveMap U p x - f x =
      ∑ i : Fin r, openCoverPartition U i x • (p i - f x) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
      openCoverNerveMap_apply]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hsum, one_mul]))
  by_cases hxi : x ∈ U i
  · rw [norm_smul, Real.norm_of_nonneg (openCoverPartition_nonneg U i x)]
    exact mul_le_mul_of_nonneg_left (hp i x hxi) (openCoverPartition_nonneg U i x)
  · rw [(openCoverPartition_eq_zero_iff hU_open hU_cov).mpr hxi, zero_smul, norm_zero, zero_mul]

/-- At every $x \in X$, `Metric.openCoverNerveMap U p x` lies in the convex hull of the active
vertices $\{p_i \mid x \in U_i\}$. -/
theorem openCoverNerveMap_mem_convexHull [AddCommGroup E] [Module ℝ E] {r : ℕ}
    {U : Fin r → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ)
    (p : Fin r → E) (x : X) :
    openCoverNerveMap U p x ∈ convexHull ℝ (p '' {i : Fin r | x ∈ U i}) := by
  classical
  let s : Finset (Fin r) := Finset.univ.filter (fun i ↦ x ∈ U i)
  have hzero : ∀ i : Fin r, i ∉ s → openCoverPartition U i x = 0 := fun i hi ↦
    (openCoverPartition_eq_zero_iff hU_open hU_cov).mpr
      (fun hx ↦ hi ((Finset.mem_filter_univ i).mpr hx))
  have hsum_s : ∑ i ∈ s, openCoverPartition U i x = 1 := by
    rw [← sum_openCoverPartition hU_open hU_cov x]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi
  have hval_s : openCoverNerveMap U p x = ∑ i ∈ s, openCoverPartition U i x • p i := by
    rw [openCoverNerveMap_apply]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
      rw [hzero i hi, zero_smul]).symm
  rw [hval_s]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ openCoverPartition_nonneg U i x) hsum_s
    fun i hi ↦ subset_convexHull ℝ _ ⟨i, (Finset.mem_filter_univ i).mp hi, rfl⟩

/-- General-position separation for `Metric.openCoverNerveMap`: if $U$ has multiplicity at most
$k + 1$ and mesh $< \delta$, and $p : \mathrm{Fin}\,r \to \mathbb{R}^{2k+1}$ is in general
position, then $\mathrm{dist}(x, y) \ge \delta$ implies $\nu_{U, p}(x) \neq \nu_{U, p}(y)$. -/
theorem openCoverNerveMap_ne_of_dist_ge {r k : ℕ} {U : Fin r → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ)
    (hU_mult : ∀ z : X, {i : Fin r | z ∈ U i}.ncard ≤ k + 1) {δ : ℝ}
    (hU_mesh : ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, dist u v < δ)
    {p : Fin r → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : EuclideanSpace.InGeneralPosition p)
    {x y : X} (hxy : δ ≤ dist x y) :
    openCoverNerveMap U p x ≠ openCoverNerveMap U p y := by
  classical
  let sx : Finset (Fin r) := Finset.univ.filter (fun i ↦ x ∈ U i)
  let sy : Finset (Fin r) := Finset.univ.filter (fun i ↦ y ∈ U i)
  have hsx_coe : (sx : Set (Fin r)) = {i : Fin r | x ∈ U i} := by ext i; simp [sx]
  have hsy_coe : (sy : Set (Fin r)) = {i : Fin r | y ∈ U i} := by ext i; simp [sy]
  have hsx_card : sx.card ≤ k + 1 := by rw [← Set.ncard_coe_finset, hsx_coe]; exact hU_mult x
  have hsy_card : sy.card ≤ k + 1 := by rw [← Set.ncard_coe_finset, hsy_coe]; exact hU_mult y
  have hdisj : Disjoint sx sy := Finset.disjoint_left.mpr fun i hix hiy ↦
    (hU_mesh i x ((Finset.mem_filter_univ i).mp hix)
      y ((Finset.mem_filter_univ i).mp hiy)).not_ge hxy
  have hx_mem : openCoverNerveMap U p x ∈ convexHull ℝ (p '' (sx : Set (Fin r))) := by
    rw [hsx_coe]; exact openCoverNerveMap_mem_convexHull hU_open hU_cov p x
  have hy_mem : openCoverNerveMap U p y ∈ convexHull ℝ (p '' (sy : Set (Fin r))) := by
    rw [hsy_coe]; exact openCoverNerveMap_mem_convexHull hU_open hU_cov p y
  exact fun heq ↦ Set.disjoint_left.mp
    (hp.disjoint_convexHull_of_disjoint hsx_card hsy_card hdisj) hx_mem (heq ▸ hy_mem)

end NerveMap

section DeltaInjectiveSet

/-- The $\delta$-injective set $\mathcal{G}_\delta \subseteq C_b(X, \mathbb{R}^{2k+1})$ consisting
of bounded continuous maps separating all pairs of points at distance at least $\delta$. -/
@[expose] def deltaInjectiveSet (X : Type*) [PseudoMetricSpace X] (k : ℕ) (δ : ℝ) :
    Set (X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1))) :=
  {f | ∀ x₁ x₂ : X, δ ≤ dist x₁ x₂ → f x₁ ≠ f x₂}

/-- Definitional formula for `Metric.deltaInjectiveSet`. -/
theorem deltaInjectiveSet_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) (δ : ℝ) :
    deltaInjectiveSet X k δ =
      {f | ∀ x₁ x₂ : X, δ ≤ dist x₁ x₂ → f x₁ ≠ f x₂} := rfl

/-- Membership characterization of `Metric.deltaInjectiveSet`. -/
@[grind =] theorem mem_deltaInjectiveSet_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    {δ : ℝ} {f : X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1))} :
    f ∈ deltaInjectiveSet X k δ ↔
      ∀ x₁ x₂ : X, δ ≤ dist x₁ x₂ → f x₁ ≠ f x₂ := Iff.rfl

/-- On a compact pseudometric space $X$, `Metric.deltaInjectiveSet X k δ` is open in
`X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1))`. -/
theorem isOpen_deltaInjectiveSet (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    (k : ℕ) (δ : ℝ) : IsOpen (deltaInjectiveSet X k δ) := by
  rw [Metric.isOpen_iff]; intro f hf
  let K : Set (X × X) := {q : X × X | δ ≤ dist q.1 q.2}
  have hK_comp : IsCompact K := (isClosed_le continuous_const continuous_dist).isCompact
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun g _ x₁ x₂ hdist ↦ ?_⟩
    have hmem : (x₁, x₂) ∈ K := hdist; rw [hK_emp] at hmem; exact hmem.elim
  · have hcont : ContinuousOn (fun q : X × X ↦ ‖f q.1 - f q.2‖) K :=
      (continuous_norm.comp ((f.continuous.comp continuous_fst).sub
        (f.continuous.comp continuous_snd))).continuousOn
    obtain ⟨q₀, hq₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    have hη_pos : 0 < ‖f q₀.1 - f q₀.2‖ := norm_sub_pos_iff.mpr (hf q₀.1 q₀.2 hq₀K)
    refine ⟨‖f q₀.1 - f q₀.2‖ / 2, half_pos hη_pos,
      fun g hg x₁ x₂ hdist heq ↦ ?_⟩
    have hdgf : dist g f < ‖f q₀.1 - f q₀.2‖ / 2 := Metric.mem_ball.mp hg
    have hlow : ‖f q₀.1 - f q₀.2‖ ≤ ‖f x₁ - f x₂‖ :=
      isMinOn_iff.mp hmin (x₁, x₂) hdist
    have hd₁ : ‖g x₁ - f x₁‖ < ‖f q₀.1 - f q₀.2‖ / 2 := by
      rw [← dist_eq_norm]; exact (BoundedContinuousFunction.dist_coe_le_dist x₁).trans_lt hdgf
    have hd₂ : ‖g x₂ - f x₂‖ < ‖f q₀.1 - f q₀.2‖ / 2 := by
      rw [← dist_eq_norm]; exact (BoundedContinuousFunction.dist_coe_le_dist x₂).trans_lt hdgf
    have htri : ‖f x₁ - f x₂‖ ≤ ‖f x₁ - g x₁‖ + ‖g x₂ - f x₂‖ :=
      calc ‖f x₁ - f x₂‖ = ‖(f x₁ - g x₁) + (g x₂ - f x₂)‖ := by
            rw [heq]; abel_nf
        _ ≤ ‖f x₁ - g x₁‖ + ‖g x₂ - f x₂‖ := norm_add_le _ _
    rw [norm_sub_rev (f x₁) (g x₁)] at htri; linarith

/-- On a compact pseudometric space $X$ satisfying `HasCoveringDimLE X k`,
`Metric.deltaInjectiveSet X k δ` is dense in
`X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1))` for every $\delta > 0$. -/
theorem dense_deltaInjectiveSet {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) {δ : ℝ} (hδ : 0 < δ) :
    Dense (deltaInjectiveSet X k δ) := by
  rw [Metric.dense_iff]; intro f ε hε
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨f, Metric.mem_ball_self hε, fun x₁ ↦ hX.elim x₁⟩
  · obtain ⟨δ₁, hδ₁_pos, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
    obtain ⟨r, U, hU_open, hU_cov, hU_mult, hU_diam⟩ :=
      hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hdim (min δ δ₁)
        (lt_min hδ hδ₁_pos)
    classical
    let p₀ : Fin r → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
      fun i ↦ if h : (U i).Nonempty then f h.some else f hX.some
    obtain ⟨p, hp_gp, hp_dist⟩ :=
      EuclideanSpace.exists_inGeneralPosition_dist_lt p₀ (by positivity : 0 < ε / 3)
    have hp_bound : ∀ i : Fin r, ∀ y ∈ U i, ‖p i - f y‖ ≤ 2 * ε / 3 :=
      fun i y hy ↦ by
      have hne : (U i).Nonempty := ⟨y, hy⟩
      have hp₀_eq : p₀ i = f hne.some := by simp [p₀, hne]
      have hd_y : dist hne.some y < δ₁ :=
        (hU_diam i hne.some hne.some_mem y hy).trans_le (min_le_right _ _)
      have hfp₀ : ‖p₀ i - f y‖ < ε / 3 := by
        rw [hp₀_eq, ← dist_eq_norm]; exact huc hd_y
      have hpp₀ : ‖p i - p₀ i‖ < ε / 3 := by rw [← dist_eq_norm]; exact hp_dist i
      calc ‖p i - f y‖ = ‖(p i - p₀ i) + (p₀ i - f y)‖ := by abel_nf
        _ ≤ ‖p i - p₀ i‖ + ‖p₀ i - f y‖ := norm_add_le _ _
        _ ≤ 2 * ε / 3 := by linarith
    let g : X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1)) := BoundedContinuousFunction.mkOfCompact
      ⟨openCoverNerveMap U p, continuous_openCoverNerveMap hU_open hU_cov p⟩
    have hg_dist : dist g f < ε :=
      ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ 2 * ε / 3)).mpr fun x ↦ by
        rw [dist_eq_norm]; exact norm_openCoverNerveMap_sub_le hU_open hU_cov hp_bound x
      ).trans_lt (by linarith)
    exact ⟨g, Metric.mem_ball.mpr hg_dist, fun x₁ x₂ hdist ↦ openCoverNerveMap_ne_of_dist_ge
      hU_open hU_cov hU_mult (fun i u hu v hv ↦ (hU_diam i u hu v hv).trans_le (min_le_left _ _))
      hp_gp hdist⟩

/-- Positive `[Nontrivial]` witness on `[0, 1]`: `deltaInjectiveSet (Icc (0 : ℝ) 1) 0 (1 / 2)` is
nonempty. -/
theorem exists_mem_deltaInjectiveSet_Icc :
    ∃ f : Icc (0 : ℝ) 1 →ᵇ EuclideanSpace ℝ (Fin 1),
      f ∈ deltaInjectiveSet (Icc (0 : ℝ) 1) 0 (1 / 2) := by
  refine ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℝ)),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_subtypeVal)⟩,
    fun x₁ x₂ hdist heq ↦ ?_⟩
  have hx : x₁ = x₂ := Subtype.ext (congr_fun (congr_arg WithLp.ofLp heq) 0)
  subst hx; simp at hdist; linarith

/-- Negative `[Nontrivial]` witness on `[0, 1]`: the zero constant map does not belong to
`deltaInjectiveSet (Icc (0 : ℝ) 1) 0 (1 / 2)`. -/
theorem exists_notMem_deltaInjectiveSet_Icc :
    ∃ f : Icc (0 : ℝ) 1 →ᵇ EuclideanSpace ℝ (Fin 1),
      f ∉ deltaInjectiveSet (Icc (0 : ℝ) 1) 0 (1 / 2) := by
  refine ⟨BoundedContinuousFunction.const (Icc (0 : ℝ) 1) 0, fun hf ↦ ?_⟩
  have hdist : (1 / 2 : ℝ) ≤ dist (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
      ⟨1, zero_le_one, le_rfl⟩ := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num
  exact hf _ _ hdist rfl

end DeltaInjectiveSet
end Metric
end OpenCoverNerveMapAndDeltaInjective

section NobelingPontryaginTheorem

/-- **Compact Nöbeling–Pontryagin $\varepsilon$-approximation theorem**: if $X$ is a compact
metrizable space with `HasCoveringDimLE X k`, then every continuous map
$f_0 : X \to \mathbb{R}^{2k+1}$ and $\varepsilon > 0$ admit a closed topological embedding
$f : X \to \mathbb{R}^{2k+1}$ satisfying $\|f(x) - f_0(x)\| < \varepsilon$ for all $x \in X$. -/
theorem HasCoveringDimLE.exists_isClosedEmbedding_norm_sub_lt {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) {f₀ : X → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hf₀ : Continuous f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * k + 1)),
      IsClosedEmbedding f ∧ ∀ x : X, ‖f x - f₀ x‖ < ε := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hd : Dense (⋂ n : ℕ, Metric.deltaInjectiveSet X k (((n : ℝ) + 1)⁻¹)) :=
    dense_iInter_of_isOpen_nat
      (fun n ↦ Metric.isOpen_deltaInjectiveSet X k (((n : ℝ) + 1)⁻¹))
      (fun n ↦ Metric.dense_deltaInjectiveSet hdim (by positivity))
  let F₀ : X →ᵇ EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    BoundedContinuousFunction.mkOfCompact ⟨f₀, hf₀⟩
  obtain ⟨F, hF_ball, hF_inter⟩ :=
    hd.inter_open_nonempty (Metric.ball F₀ ε) Metric.isOpen_ball (Metric.nonempty_ball.mpr hε)
  have hF_inj : Function.Injective F := fun x₁ x₂ heq ↦ by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    rw [one_div] at hn
    exact mem_iInter.mp hF_inter n x₁ x₂ hn.le heq
  refine ⟨F, F.continuous.isClosedEmbedding hF_inj, fun x ↦ ?_⟩
  rw [← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (Metric.mem_ball.mp hF_ball)

/-- **Compact Nöbeling–Pontryagin embedding theorem**: every compact metrizable space $X$ with
`HasCoveringDimLE X k` admits a closed topological embedding into
`EuclideanSpace ℝ (Fin (2 * k + 1))`. -/
theorem HasCoveringDimLE.exists_isClosedEmbedding_euclideanSpace {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * k + 1)), IsClosedEmbedding f :=
  let ⟨f, hf, _⟩ :=
    hdim.exists_isClosedEmbedding_norm_sub_lt (f₀ := fun _ ↦ 0) continuous_const zero_lt_one
  ⟨f, hf⟩

/-- **Nöbeling–Pontryagin embedding theorem**: every separable metrizable space $X$ with
`HasCoveringDimLE X k` admits a topological embedding into
`EuclideanSpace ℝ (Fin (2 * k + 1))`. -/
theorem HasCoveringDimLE.exists_isEmbedding_euclideanSpace {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * k + 1)), IsEmbedding f := by
  obtain ⟨Z, hZM, hZC, j, hj_emb, -, hZ_dim⟩ :=
    exists_compactMetric_denseEmbedding_hasCoveringDimLE hdim
  obtain ⟨g, hg⟩ := hZ_dim.exists_isClosedEmbedding_euclideanSpace
  exact ⟨g ∘ j, hg.isEmbedding.comp hj_emb⟩

end NobelingPontryaginTheorem

section StereographicAndSphereDimension

/-- The north pole $e_0 = (1, 0, \dots, 0)$ of the unit sphere $S^n \subseteq \mathbb{R}^{n+1}$. -/
@[expose] noncomputable def sphereNorthPole (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional formula for `sphereNorthPole`. -/
theorem sphereNorthPole_def (n : ℕ) :
    sphereNorthPole n = ⟨EuclideanSpace.single 0 1, by simp⟩ := rfl

/-- Underlying Euclidean vector of `sphereNorthPole n` is `EuclideanSpace.single 0 1`. -/
@[simp, grind =] theorem sphereNorthPole_coe (n : ℕ) :
    (sphereNorthPole n : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1 := rfl

private lemma sphere_apply_zero_sq_add_sum_succ_sq {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (x.val 0) ^ 2 + ∑ i : Fin n, (x.val i.succ) ^ 2 = 1 := by
  have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hsq : ∑ j : Fin (n + 1), (x.val j) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
  rwa [Fin.sum_univ_succ] at hsq

private lemma sphere_eq_northPole_iff {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x = sphereNorthPole n ↔ x.val 0 = 1 := by
  refine ⟨fun h ↦ by subst h; simp, fun hx0 ↦ Subtype.ext <| PiLp.ext <|
    Fin.cases (by simp [hx0]) fun i ↦ ?_⟩
  have hsum : ∑ j : Fin n, (x.val j.succ) ^ 2 = 0 := by
    linarith [sphere_apply_zero_sq_add_sum_succ_sq x, show (x.val 0) ^ 2 = 1 by rw [hx0]; ring]
  have hi0 : (x.val i.succ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  simp [sq_eq_zero_iff.mp hi0]

private lemma one_sub_apply_zero_pos_of_ne_northPole {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hx : x ≠ sphereNorthPole n) :
    0 < 1 - x.val 0 := by
  have hne : x.val 0 ≠ 1 := sphere_eq_northPole_iff.not.mp hx
  have hle : (x.val 0) ^ 2 ≤ 1 := by
    have hnonneg : 0 ≤ ∑ i : Fin n, (x.val i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [sphere_apply_zero_sq_add_sum_succ_sq x]
  exact sub_pos.mpr (lt_of_le_of_ne (by nlinarith) hne)

/-- For every $y \in \mathbb{R}^n$, the inverse stereographic vector
$\bigl(\frac{\|y\|^2 - 1}{\|y\|^2 + 1}, \frac{2 y}{\|y\|^2 + 1}\bigr)$ has unit Euclidean norm. -/
theorem invStereographicAux_mem_sphere {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (Fin.cons ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))
      (fun i : Fin n ↦ 2 * y i / (‖y‖ ^ 2 + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))
      (fun i : Fin n ↦ 2 * y i / (‖y‖ ^ 2 + 1)))
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have hsum : ∑ i : Fin n, (v i.succ) ^ 2 = 4 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 1) ^ 2 := by
      nth_rw 1 [EuclideanSpace.real_norm_sq_eq y]; rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (2 * y i / (‖y‖ ^ 2 + 1)) ^ 2 = 4 * (y i) ^ 2 / (‖y‖ ^ 2 + 1) ^ 2
      rw [div_pow, mul_pow]; norm_num
    have hv0 : v 0 = (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := rfl
    rw [hv0, hsum]; field_simp; ring
  nlinarith [norm_nonneg v]

/-- Explicit inverse stereographic projection $\mathbb{R}^n \to S^n$ from the north pole
$e_0 = (1, 0, \dots, 0)$, sending $y \in \mathbb{R}^n$ to
$\bigl(\frac{\|y\|^2 - 1}{\|y\|^2 + 1}, \frac{2 y}{\|y\|^2 + 1}\bigr) \in S^n$. -/
@[expose] noncomputable def invStereographic (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.cons ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))
    (fun i : Fin n ↦ 2 * y i / (‖y‖ ^ 2 + 1))), invStereographicAux_mem_sphere y⟩

/-- Definitional formula for `invStereographic`. -/
theorem invStereographic_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    invStereographic n y = ⟨WithLp.toLp 2 (Fin.cons ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))
      (fun i : Fin n ↦ 2 * y i / (‖y‖ ^ 2 + 1))), invStereographicAux_mem_sphere y⟩ := rfl

/-- Zeroth coordinate of `invStereographic n y`. -/
@[simp, grind =] theorem invStereographic_coe_zero (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (invStereographic n y : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := rfl

/-- Successor coordinate `i.succ` of `invStereographic n y`. -/
@[simp, grind =] theorem invStereographic_coe_succ (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (invStereographic n y : EuclideanSpace ℝ (Fin (n + 1))) i.succ =
      2 * y i / (‖y‖ ^ 2 + 1) := rfl

/-- Inverse stereographic projection avoids `sphereNorthPole n`. -/
theorem invStereographic_ne_sphereNorthPole (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    invStereographic n y ≠ sphereNorthPole n := by
  rw [ne_eq, sphere_eq_northPole_iff, invStereographic_coe_zero]
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  exact fun h ↦ by have := (div_eq_one_iff_eq hd.ne').mp h; linarith

/-- Inverse stereographic projection `invStereographic n` is continuous for every
$n \in \mathbb{N}$. -/
@[continuity, fun_prop]
theorem continuous_invStereographic (n : ℕ) : Continuous (invStereographic n) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)) _
  exact Fin.cases (((continuous_norm.pow 2).sub continuous_const).div
      ((continuous_norm.pow 2).add continuous_const) fun _ ↦ by positivity)
    fun i ↦ (continuous_const.mul (PiLp.continuous_apply 2 _ i)).div
      ((continuous_norm.pow 2).add continuous_const) fun _ ↦ by positivity

/-- Explicit homeomorphism between `EuclideanSpace ℝ (Fin n)` and the punctured unit sphere
$S^n \setminus \{e_0\}$ induced by inverse stereographic projection. -/
@[expose] noncomputable def invStereographicHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ
      ({sphereNorthPole n}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) where
  toFun y := ⟨invStereographic n y, invStereographic_ne_sphereNorthPole n y⟩
  invFun x := WithLp.toLp 2 fun i : Fin n ↦ x.val.val i.succ / (1 - x.val.val 0)
  left_inv y := by
    ext i; have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
    change (2 * y i / (‖y‖ ^ 2 + 1)) / (1 - (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) = y i
    field_simp; ring
  right_inv x := by
    ext1; ext1
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ x.val.val i.succ / (1 - x.val.val 0)
    have hpos : 0 < 1 - x.val.val 0 := one_sub_apply_zero_pos_of_ne_northPole x.property
    have hne : 1 - x.val.val 0 ≠ 0 := hpos.ne'
    have hy_sq : ‖y‖ ^ 2 = (1 + x.val.val 0) / (1 - x.val.val 0) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum :
          ∑ i : Fin n, (y i) ^ 2 =
              (∑ i : Fin n, (x.val.val i.succ) ^ 2) / (1 - x.val.val 0) ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (x.val.val i.succ / (1 - x.val.val 0)) ^ 2 =
            (x.val.val i.succ) ^ 2 / (1 - x.val.val 0) ^ 2
        rw [div_pow]
      have hnum : ∑ i : Fin n, (x.val.val i.succ) ^ 2 = 1 - (x.val.val 0) ^ 2 := by
        linarith [sphere_apply_zero_sq_add_sum_succ_sq x.val]
      rw [hsum, hnum]; field_simp; ring
    have hd : ‖y‖ ^ 2 + 1 = 2 / (1 - x.val.val 0) := by rw [hy_sq]; field_simp; ring
    refine PiLp.ext (Fin.cases ?_ fun i ↦ ?_)
    · change (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) = x.val.val 0; rw [hd, hy_sq]; field_simp; ring
    · change 2 * (x.val.val i.succ / (1 - x.val.val 0)) / (‖y‖ ^ 2 + 1) = x.val.val i.succ
      rw [hd]; field_simp
  continuous_toFun := (continuous_invStereographic n).subtype_mk _
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hval : Continuous (fun x : ({sphereNorthPole n}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ↦ x.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact ((PiLp.continuous_apply 2 _ i.succ).comp hval).div
      (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp hval))
      fun x ↦ (one_sub_apply_zero_pos_of_ne_northPole x.property).ne'

/-- Coercion of `invStereographicHomeomorph n y` to the unit sphere equals
`invStereographic n y`. -/
@[simp, grind =] theorem coe_invStereographicHomeomorph_apply (n : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (invStereographicHomeomorph n y :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = invStereographic n y := rfl

/-- Coordinate evaluation of `(invStereographicHomeomorph n).symm`. -/
@[simp, grind =] theorem invStereographicHomeomorph_symm_apply (n : ℕ)
    (x : ({sphereNorthPole n}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (i : Fin n) :
    (invStereographicHomeomorph n).symm x i = x.val.val i.succ / (1 - x.val.val 0) := rfl

/-- Inverse stereographic projection `invStereographic n` is an open topological embedding of
`EuclideanSpace ℝ (Fin n)` into $S^n$. -/
theorem isOpenEmbedding_invStereographic (n : ℕ) : IsOpenEmbedding (invStereographic n) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (invStereographicHomeomorph n).isOpenEmbedding

/-- The range of `invStereographic n` is the punctured sphere $\{e_0\}^c \subseteq S^n$. -/
@[simp, grind =] theorem range_invStereographic (n : ℕ) :
    range (invStereographic n) = {sphereNorthPole n}ᶜ := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact invStereographic_ne_sphereNorthPole n y,
    fun hx ↦ ⟨(invStereographicHomeomorph n).symm ⟨x, hx⟩,
      congr_arg Subtype.val ((invStereographicHomeomorph n).apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Every compact metrizable space $X$ with `HasCoveringDimLE X k` admits a closed topological
embedding into the $(2k + 1)$-sphere $S^{2k+1} \subseteq \mathbb{R}^{2k+2}$. -/
theorem HasCoveringDimLE.exists_isClosedEmbedding_sphere {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1,
      IsClosedEmbedding f := by
  obtain ⟨g, hg⟩ := hdim.exists_isClosedEmbedding_euclideanSpace
  exact ⟨invStereographic (2 * k + 1) ∘ g,
    ((continuous_invStereographic (2 * k + 1)).comp hg.continuous).isClosedEmbedding
      ((isOpenEmbedding_invStereographic (2 * k + 1)).injective.comp hg.injective)⟩

/-- Every separable metrizable space $X$ with `HasCoveringDimLE X k` admits a topological embedding
into the $(2k + 1)$-sphere $S^{2k+1} \subseteq \mathbb{R}^{2k+2}$. -/
theorem HasCoveringDimLE.exists_isEmbedding_sphere {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1, IsEmbedding f := by
  obtain ⟨g, hg⟩ := hdim.exists_isEmbedding_euclideanSpace
  exact ⟨invStereographic (2 * k + 1) ∘ g,
    (isOpenEmbedding_invStereographic (2 * k + 1)).isEmbedding.comp hg⟩

/-- Exact Lebesgue covering dimension of the Euclidean unit sphere: $\dim(S^k) = k$ for every
$k \in \mathbb{N}$. -/
@[simp, grind =_] theorem coveringDim_sphere (k : ℕ) :
    coveringDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) = k := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  have hF_closed : IsClosed ({sphereNorthPole k} : Set S) := isClosed_singleton
  rw [coveringDim_eq_max_of_isClosed hF_closed]
  have h0 : coveringDim ({sphereNorthPole k} : Set S) = 0 :=
    coveringDim_eq_zero_of_finite_of_t1Space ({sphereNorthPole k} : Set S)
  have hk : coveringDim ({sphereNorthPole k}ᶜ : Set S) = k :=
    (invStereographicHomeomorph k).symm.coveringDim_congr.trans (coveringDim_euclideanSpace k)
  rw [h0, hk]
  exact max_eq_right (by exact_mod_cast Nat.zero_le k)

/-- For every $k \in \mathbb{N}$, the unit $k$-sphere $S^k \subseteq \mathbb{R}^{k+1}$ satisfies
`HasCoveringDimLE` at $k$. -/
theorem hasCoveringDimLE_sphere (k : ℕ) :
    HasCoveringDimLE (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) k :=
  coveringDim_le_iff.mp (coveringDim_sphere k).le

/-- For every $k \in \mathbb{N}$, the unit $k$-sphere $S^k \subseteq \mathbb{R}^{k+1}$ does not
satisfy `HasCoveringDimLT` at $k$. -/
theorem not_hasCoveringDimLT_sphere (k : ℕ) :
    ¬ HasCoveringDimLT (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) k :=
  coveringDim_lt_iff.not.mp (by simp [coveringDim_sphere])

/-- The $0$-sphere $S^0 \subseteq \mathbb{R}^1$ has Lebesgue covering dimension $0$. -/
theorem coveringDim_sphere_zero :
    coveringDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by simp

/-- No map from the two-point $0$-sphere $S^0 \subseteq \mathbb{R}^1$ into $\mathbb{R}^0$ is
injective, witnessing sharpness of the Nöbeling–Pontryagin bound $2k + 1$ at $k = 0$. -/
theorem not_exists_injective_sphere_zero_euclideanZero :
    ¬ ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 0),
      Function.Injective f := by
  rintro ⟨f, hf⟩
  let ppos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := sphereNorthPole 0
  let pneg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hsub : f ppos = f pneg := PiLp.ext fun i ↦ i.elim0
  have hne : ppos ≠ pneg := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp (congr_arg Subtype.val h)) 0
    simp [ppos, pneg] at h0; linarith
  exact hne (hf hsub)

/-- The $0$-sphere $S^0 \subseteq \mathbb{R}^1$ does not embed topologically into $\mathbb{R}^0$,
showing that the target dimension $2k + 1$ in the Nöbeling–Pontryagin theorem is sharp at
$k = 0$. -/
theorem not_exists_isEmbedding_sphere_zero_euclideanZero :
    ¬ ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 0),
      IsEmbedding f :=
  fun ⟨f, hf⟩ ↦ not_exists_injective_sphere_zero_euclideanZero ⟨f, hf.injective⟩

end StereographicAndSphereDimension

section MostowEquivariantEmbedding

/-- The orthogonal left-regular representation space $V_{G, \alpha} := \ell^2(G \times \alpha,
\mathbb{R})$ modeled on `EuclideanSpace ℝ (G × α)`, carrying the isometric left-regular
$G$-action $(g \cdot v)(h, i) = v(g^{-1} h, i)$. -/
@[expose] def MostowRegularSpace (G : Type u) (α : Type v) : Type (max u v) :=
  EuclideanSpace ℝ (G × α)

namespace MostowRegularSpace

/-- Coordinate evaluation on `MostowRegularSpace G α`. -/
instance instCoeFun (G α : Type*) :
    CoeFun (MostowRegularSpace G α) (fun _ ↦ G × α → ℝ) where
  coe v := WithLp.ofLp (p := 2) (V := G × α → ℝ) v

/-- Constructs a vector in `MostowRegularSpace G α` from a coordinate function
`G × α → ℝ`. -/
@[expose] def ofFn {G α : Type*} (f : G × α → ℝ) : MostowRegularSpace G α := WithLp.toLp 2 f

/-- Definitional formula for `MostowRegularSpace.ofFn`. -/
theorem ofFn_def {G α : Type*} (f : G × α → ℝ) : ofFn f = WithLp.toLp 2 f := rfl

/-- Coordinate evaluation of `MostowRegularSpace.ofFn`. -/
@[simp, grind =] theorem ofFn_apply {G α : Type*} (f : G × α → ℝ) (p : G × α) :
    ofFn f p = f p := rfl

/-- Extensionality for `MostowRegularSpace G α` via coordinates on `G × α`. -/
@[ext] protected theorem ext {G α : Type*} {v w : MostowRegularSpace G α} (h : ∀ p, v p = w p) :
    v = w := WithLp.ofLp_injective 2 (funext h)

/-- Normed additive commutative group structure on `MostowRegularSpace G α`. -/
noncomputable instance instNormedAddCommGroup (G α : Type*) [Fintype G] [Fintype α] :
    NormedAddCommGroup (MostowRegularSpace G α) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (G × α)))

/-- Real inner product space structure on `MostowRegularSpace G α`. -/
noncomputable instance instInnerProductSpace (G α : Type*) [Fintype G] [Fintype α] :
    InnerProductSpace ℝ (MostowRegularSpace G α) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (G × α)))

/-- Finite-dimensionality of `MostowRegularSpace G α` for finite `G` and `α`. -/
instance instFiniteDimensional (G α : Type*) [Fintype G] [Fintype α] :
    FiniteDimensional ℝ (MostowRegularSpace G α) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (G × α)))

/-- Completeness of `MostowRegularSpace G α` for finite `G` and `α`. -/
instance instCompleteSpace (G α : Type*) [Fintype G] [Fintype α] :
    CompleteSpace (MostowRegularSpace G α) :=
  inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (G × α)))

/-- Second-countability of `MostowRegularSpace G α` for finite `G` and `α`. -/
instance instSecondCountableTopology (G α : Type*) [Fintype G] [Fintype α] :
    SecondCountableTopology (MostowRegularSpace G α) :=
  inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (G × α)))

/-- Tietze extension property on `MostowRegularSpace G α` for finite `G` and `α`. -/
instance instTietzeExtension (G α : Type*) [Fintype G] [Fintype α] :
    TietzeExtension.{w} (MostowRegularSpace G α) :=
  inferInstanceAs (TietzeExtension.{w} (EuclideanSpace ℝ (G × α)))

/-- Left-regular group action $(g \cdot v)(h, i) = v(g^{-1} h, i)$ of `G` on
`MostowRegularSpace G α`. -/
instance instMulAction (G α : Type*) [Group G] :
    MulAction G (MostowRegularSpace G α) where
  smul g v := ofFn fun p ↦ v (g⁻¹ * p.1, p.2)
  one_smul v := MostowRegularSpace.ext fun p ↦ by change v (1⁻¹ * p.1, p.2) = v p; simp
  mul_smul g₁ g₂ v := MostowRegularSpace.ext fun p ↦ by
    change v ((g₁ * g₂)⁻¹ * p.1, p.2) = v (g₂⁻¹ * (g₁⁻¹ * p.1), p.2)
    simp [mul_inv_rev, mul_assoc]

/-- Coordinate evaluation of the left-regular `G`-action on `MostowRegularSpace G α`. -/
@[simp, grind =] theorem smul_apply {G α : Type*} [Group G] (g : G) (v : MostowRegularSpace G α)
    (p : G × α) : (g • v) p = v (g⁻¹ * p.1, p.2) := rfl

/-- Coordinate evaluation of the left-regular action at an explicit pair `(h, i)`. -/
theorem smul_apply_mk {G α : Type*} [Group G] (g h : G) (v : MostowRegularSpace G α) (i : α) :
    (g • v) (h, i) = v (g⁻¹ * h, i) := rfl

/-- Coordinate evaluation of `0 : MostowRegularSpace G α`. -/
@[simp, grind =] theorem zero_apply {G α : Type*} [Fintype G] [Fintype α] (p : G × α) :
    (0 : MostowRegularSpace G α) p = 0 := rfl

/-- Coordinate evaluation of vector addition in `MostowRegularSpace G α`. -/
@[simp, grind =] theorem add_apply {G α : Type*} [Fintype G] [Fintype α]
    (v w : MostowRegularSpace G α) (p : G × α) : (v + w) p = v p + w p := rfl

/-- Coordinate evaluation of real scalar multiplication in `MostowRegularSpace G α`. -/
@[simp, grind =] theorem real_smul_apply {G α : Type*} [Fintype G] [Fintype α] (c : ℝ)
    (v : MostowRegularSpace G α) (p : G × α) : (c • v) p = c * v p := rfl

/-- Distributive left-regular action of `G` on `MostowRegularSpace G α`. -/
instance instDistribMulAction (G α : Type*) [Group G] [Fintype G] [Fintype α] :
    DistribMulAction G (MostowRegularSpace G α) where
  smul_zero _ := MostowRegularSpace.ext fun _ ↦ rfl
  smul_add _ _ _ := MostowRegularSpace.ext fun _ ↦ rfl

/-- Commutativity of the left-regular `G`-action with real scalar multiplication on
`MostowRegularSpace G α`. -/
instance instSMulCommClass (G α : Type*) [Group G] [Fintype G] [Fintype α] :
    SMulCommClass G ℝ (MostowRegularSpace G α) where
  smul_comm _ _ _ := MostowRegularSpace.ext fun _ ↦ rfl

end MostowRegularSpace

/-- Each $g \in G$ acts on `MostowRegularSpace G α` as a real linear isometry equivalence. -/
@[expose]
noncomputable def mostowRegularActionEquiv {G α : Type*} [Group G] [Fintype G] [Fintype α]
    (g : G) : MostowRegularSpace G α ≃ₗᵢ[ℝ] MostowRegularSpace G α :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.mulLeft g).prodCongr (Equiv.refl α))

/-- Definitional formula for `mostowRegularActionEquiv`. -/
theorem mostowRegularActionEquiv_def {G α : Type*} [Group G] [Fintype G] [Fintype α] (g : G) :
    mostowRegularActionEquiv (α := α) g =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((Equiv.mulLeft g).prodCongr (Equiv.refl α)) := rfl

/-- `mostowRegularActionEquiv g` evaluates as left-regular scalar multiplication by `g`. -/
@[simp, grind =] theorem mostowRegularActionEquiv_apply {G α : Type*} [Group G] [Fintype G]
    [Fintype α] (g : G) (v : MostowRegularSpace G α) :
    mostowRegularActionEquiv g v = g • v := MostowRegularSpace.ext fun _ ↦ rfl

/-- Inverse of `mostowRegularActionEquiv g` is `mostowRegularActionEquiv g⁻¹`. -/
@[simp, grind =] theorem mostowRegularActionEquiv_symm {G α : Type*} [Group G] [Fintype G]
    [Fintype α] (g : G) :
    (mostowRegularActionEquiv (α := α) g).symm = mostowRegularActionEquiv g⁻¹ :=
  LinearIsometryEquiv.ext fun v ↦ (mostowRegularActionEquiv g).symm_apply_eq.mpr (by simp)

/-- `mostowRegularActionEquiv 1` is the identity linear isometry equivalence. -/
@[simp] theorem mostowRegularActionEquiv_one {G α : Type*} [Group G] [Fintype G] [Fintype α] :
    mostowRegularActionEquiv (G := G) (α := α) 1 =
      LinearIsometryEquiv.refl ℝ (MostowRegularSpace G α) := by ext v p; simp

/-- Group homomorphism law for `mostowRegularActionEquiv`. -/
theorem mostowRegularActionEquiv_mul {G α : Type*} [Group G] [Fintype G] [Fintype α]
    (g₁ g₂ : G) :
    mostowRegularActionEquiv (α := α) (g₁ * g₂) =
      (mostowRegularActionEquiv g₂).trans (mostowRegularActionEquiv g₁) := by
  ext v p; simp [mul_smul]

namespace MostowRegularSpace

/-- Isometric action instance for `G` on `MostowRegularSpace G α` (also providing
`ContinuousConstSMul G (MostowRegularSpace G α)`). -/
instance instIsIsometricSMul (G α : Type*) [Group G] [Fintype G] [Fintype α] :
    IsIsometricSMul G (MostowRegularSpace G α) where
  isometry_smul g := (mostowRegularActionEquiv g).isometry

end MostowRegularSpace

/-- Every $g \in G$ preserves the Euclidean norm on `MostowRegularSpace G α`. -/
@[simp, grind =] theorem MostowRegularSpace.norm_smul {G α : Type*} [Group G] [Fintype G]
    [Fintype α] (g : G) (v : MostowRegularSpace G α) : ‖g • v‖ = ‖v‖ :=
  (mostowRegularActionEquiv g).norm_map v

/-- Canonical linear isometry equivalence identifying `MostowRegularSpace G α` with
`EuclideanSpace ℝ (Fin (Fintype.card G * Fintype.card α))`. -/
@[expose]
noncomputable def mostowRegularSpaceEquivEuclidean (G α : Type*) [Fintype G] [Fintype α] :
    MostowRegularSpace G α ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card G * Fintype.card α)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Fintype.equivFin (G × α)).trans (finCongr (Fintype.card_prod G α)))

/-- Definitional formula for `mostowRegularSpaceEquivEuclidean`. -/
theorem mostowRegularSpaceEquivEuclidean_def (G α : Type*) [Fintype G] [Fintype α] :
    mostowRegularSpaceEquivEuclidean G α = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Fintype.equivFin (G × α)).trans (finCongr (Fintype.card_prod G α))) := rfl

/-- Coordinate evaluation of `mostowRegularSpaceEquivEuclidean`. -/
@[simp] theorem mostowRegularSpaceEquivEuclidean_apply (G α : Type*) [Fintype G] [Fintype α]
    (v : MostowRegularSpace G α) (j : Fin (Fintype.card G * Fintype.card α)) :
    mostowRegularSpaceEquivEuclidean G α v j =
      v (((Fintype.equivFin (G × α)).trans (finCongr (Fintype.card_prod G α))).symm j) := rfl

/-- Exact covering dimension of `MostowRegularSpace G α`:
$\dim(V_{G, \alpha}) = |G| \cdot |\alpha|$. -/
@[simp, grind =_] theorem coveringDim_mostowRegularSpace (G α : Type*) [Fintype G] [Fintype α] :
    coveringDim (MostowRegularSpace G α) = (Fintype.card G * Fintype.card α : ℕ) :=
  (mostowRegularSpaceEquivEuclidean G α).toHomeomorph.coveringDim_congr.trans
    (coveringDim_euclideanSpace _)

/-- `MostowRegularSpace G α` has Lebesgue covering dimension at most $|G| \cdot |\alpha|$. -/
theorem hasCoveringDimLE_mostowRegularSpace (G α : Type*) [Fintype G] [Fintype α] :
    HasCoveringDimLE (MostowRegularSpace G α) (Fintype.card G * Fintype.card α) :=
  coveringDim_le_iff.mp (coveringDim_mostowRegularSpace G α).le

/-- The orbit-coinduced map $\Phi_{G, f} : X_0 \to V_{G, \alpha}$ associated to a $G$-set $X_0$ and
a map $f : X_0 \to \ell^2(\alpha, \mathbb{R})$, defined by $\Phi_{G, f}(x)(h, i) = f(h^{-1} \cdot
x)_i$. -/
@[expose] def mostowCoinducedMap (G : Type*) [Group G] {α X₀ : Type*} [MulAction G X₀]
    (f : X₀ → EuclideanSpace ℝ α) (x : X₀) : MostowRegularSpace G α :=
  MostowRegularSpace.ofFn fun p ↦ f (p.1⁻¹ • x) p.2

/-- Definitional formula for `mostowCoinducedMap`. -/
theorem mostowCoinducedMap_def (G : Type*) [Group G] {α X₀ : Type*} [MulAction G X₀]
    (f : X₀ → EuclideanSpace ℝ α) (x : X₀) :
    mostowCoinducedMap G f x = MostowRegularSpace.ofFn fun p ↦ f (p.1⁻¹ • x) p.2 := rfl

/-- Coordinate evaluation of `mostowCoinducedMap`. -/
@[simp, grind =] theorem mostowCoinducedMap_apply (G : Type*) [Group G] {α X₀ : Type*}
    [MulAction G X₀] (f : X₀ → EuclideanSpace ℝ α) (x : X₀) (p : G × α) :
    mostowCoinducedMap G f x p = f (p.1⁻¹ • x) p.2 := rfl

/-- Coordinate evaluation of `mostowCoinducedMap` at an explicit pair `(h, i)`. -/
theorem mostowCoinducedMap_apply_mk (G : Type*) [Group G] {α X₀ : Type*} [MulAction G X₀]
    (f : X₀ → EuclideanSpace ℝ α) (x : X₀) (h : G) (i : α) :
    mostowCoinducedMap G f x (h, i) = f (h⁻¹ • x) i := rfl

/-- For every $G$-set $X_0$ and map $f : X_0 \to \ell^2(\alpha, \mathbb{R})$, the coinduced map
`mostowCoinducedMap G f` is $G$-equivariant. -/
@[simp, grind =] theorem mostowCoinducedMap_smul {G α X₀ : Type*} [Group G] [MulAction G X₀]
    (f : X₀ → EuclideanSpace ℝ α) (g : G) (x : X₀) :
    mostowCoinducedMap G f (g • x) = g • mostowCoinducedMap G f x := by
  ext p; simp [mul_inv_rev, mul_smul]

/-- When $G$ and $\alpha$ are finite and $G$ acts continuously on $X_0$, `mostowCoinducedMap G f`
is continuous whenever $f$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_mostowCoinducedMap {G α X₀ : Type*} [Group G] [Fintype G] [Fintype α]
    [TopologicalSpace X₀] [MulAction G X₀] [ContinuousConstSMul G X₀]
    {f : X₀ → EuclideanSpace ℝ α} (hf : Continuous f) :
    Continuous (mostowCoinducedMap G f) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun p ↦
    (PiLp.continuous_apply 2 _ p.2).comp (hf.comp (continuous_const_smul p.1⁻¹))

/-- If $f : X_0 \to \ell^2(\alpha, \mathbb{R})$ is a topological embedding on a continuous finite
$G$-space $X_0$, then `mostowCoinducedMap G f` is a topological embedding into
`MostowRegularSpace G α`. -/
theorem isEmbedding_mostowCoinducedMap {G α X₀ : Type*} [Group G] [Fintype G] [Fintype α]
    [TopologicalSpace X₀] [MulAction G X₀] [ContinuousConstSMul G X₀]
    {f : X₀ → EuclideanSpace ℝ α} (hf : IsEmbedding f) :
    IsEmbedding (mostowCoinducedMap G f) := by
  let π₁ : MostowRegularSpace G α → EuclideanSpace ℝ α :=
    fun v ↦ WithLp.toLp 2 fun i ↦ v (1, i)
  have hπ₁_cont : Continuous π₁ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (1, i))
  have hcomp : π₁ ∘ mostowCoinducedMap G f = f := by
    ext x i; change mostowCoinducedMap G f x (1, i) = f x i; simp
  have hInd : IsInducing (π₁ ∘ mostowCoinducedMap G f) := by rw [hcomp]; exact hf.isInducing
  have hInj : Injective (π₁ ∘ mostowCoinducedMap G f) := by rw [hcomp]; exact hf.injective
  exact ⟨.of_comp (continuous_mostowCoinducedMap hf.continuous) hπ₁_cont hInd,
    Injective.of_comp (f := π₁) hInj⟩

/-- On a compact $G$-space $X_0$, if $f : X_0 \to \ell^2(\alpha, \mathbb{R})$ is a topological
embedding, then `mostowCoinducedMap G f` is a closed topological embedding into
`MostowRegularSpace G α`. -/
theorem isClosedEmbedding_mostowCoinducedMap {G α X₀ : Type*} [Group G] [Fintype G] [Fintype α]
    [TopologicalSpace X₀] [CompactSpace X₀] [MulAction G X₀] [ContinuousConstSMul G X₀]
    {f : X₀ → EuclideanSpace ℝ α} (hf : IsEmbedding f) :
    IsClosedEmbedding (mostowCoinducedMap G f) :=
  let hemb := isEmbedding_mostowCoinducedMap (G := G) hf
  hemb.continuous.isClosedEmbedding hemb.injective

/-- **Finite-group Mostow equivariant embedding theorem**: every separable metrizable $G$-space
$X_0$ (for a finite group $G$ acting continuously) with `HasCoveringDimLE X₀ k` admits a
$G$-equivariant topological embedding into `MostowRegularSpace G (Fin (2 * k + 1))`. -/
theorem HasCoveringDimLE.exists_equivariant_isEmbedding {G X₀ : Type*} [Group G] [Fintype G]
    [TopologicalSpace X₀] [MetrizableSpace X₀] [SeparableSpace X₀] [MulAction G X₀]
    [ContinuousConstSMul G X₀] {k : ℕ} (hdim : HasCoveringDimLE X₀ k) :
    ∃ Φ : X₀ → MostowRegularSpace G (Fin (2 * k + 1)),
      (∀ (g : G) (x : X₀), Φ (g • x) = g • Φ x) ∧ IsEmbedding Φ := by
  obtain ⟨f, hf⟩ := hdim.exists_isEmbedding_euclideanSpace
  exact ⟨mostowCoinducedMap G f, mostowCoinducedMap_smul f, isEmbedding_mostowCoinducedMap hf⟩

/-- **Compact finite-group Mostow equivariant embedding theorem**: every compact metrizable
$G$-space $X_0$ (for a finite group $G$ acting continuously) with `HasCoveringDimLE X₀ k` admits a
closed $G$-equivariant topological embedding into `MostowRegularSpace G (Fin (2 * k + 1))`. -/
theorem HasCoveringDimLE.exists_equivariant_isClosedEmbedding {G X₀ : Type*} [Group G] [Fintype G]
    [TopologicalSpace X₀] [MetrizableSpace X₀] [CompactSpace X₀] [MulAction G X₀]
    [ContinuousConstSMul G X₀] {k : ℕ} (hdim : HasCoveringDimLE X₀ k) :
    ∃ Φ : X₀ → MostowRegularSpace G (Fin (2 * k + 1)),
      (∀ (g : G) (x : X₀), Φ (g • x) = g • Φ x) ∧ IsClosedEmbedding Φ := by
  obtain ⟨f, hf⟩ := hdim.exists_isClosedEmbedding_euclideanSpace
  exact ⟨mostowCoinducedMap G f, mostowCoinducedMap_smul f,
    isClosedEmbedding_mostowCoinducedMap hf.isEmbedding⟩

/-- **Finite-group Mostow–Tietze extension theorem**: if $s$ is a closed subset of a normal space
$X$ such that $s$ is separable metrizable with `HasCoveringDimLE s k` and carries a continuous
action of a finite group $G$, then there exists a continuous ambient map
$\varphi : X \to V_{G, \{0, \dots, 2k\}}$ whose restriction to $s$ is a $G$-equivariant topological
embedding. -/
theorem HasCoveringDimLE.exists_continuous_extension_equivariant_isEmbedding {G X : Type*}
    [Group G] [Fintype G] [TopologicalSpace X] [NormalSpace X] {s : Set X} (hs : IsClosed s)
    [MetrizableSpace s] [SeparableSpace s] [MulAction G s] [ContinuousConstSMul G s] {k : ℕ}
    (hdim : HasCoveringDimLE s k) :
    ∃ φ : X → MostowRegularSpace G (Fin (2 * k + 1)),
      Continuous φ ∧ IsEmbedding (s.domRestrict φ) ∧
        ∀ (g : G) (x : s), φ (g • x).val = g • φ x.val := by
  obtain ⟨Φ, hΦ_eq, hΦ_emb⟩ := hdim.exists_equivariant_isEmbedding (G := G)
  obtain ⟨φ, hφ_rest⟩ := ContinuousMap.exists_restrict_eq hs ⟨Φ, hΦ_emb.continuous⟩
  have hrest : s.domRestrict φ = Φ :=
    funext fun x ↦ congr_fun (congr_arg DFunLike.coe hφ_rest) x
  refine ⟨φ, φ.continuous, hrest ▸ hΦ_emb, fun g x ↦ ?_⟩
  change s.domRestrict φ (g • x) = g • s.domRestrict φ x
  rw [hrest, hΦ_eq]

/-- Nontriviality witness: `Equiv.Perm (Fin 2)` acts non-trivially on the $2$-dimensional Hilbert
space `MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1)`. -/
theorem exists_smul_ne_perm_fin_two :
    ∃ (g : Equiv.Perm (Fin 2)) (v : MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1)),
      g • v ≠ v := by
  classical
  let v : MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1) :=
    MostowRegularSpace.ofFn fun p ↦ if p.1 = 1 then 1 else 0
  refine ⟨Equiv.swap 0 1, v, fun h ↦ ?_⟩
  have heval : (Equiv.swap (0 : Fin 2) 1 • v) (1, 0) = v (1, 0) :=
    congr_fun
      (congr_arg (fun w : MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1) ↦ (w : _ → ℝ)) h)
      (1, 0)
  have hne : (Equiv.swap (0 : Fin 2) 1)⁻¹ * 1 ≠ 1 := by decide
  change (if (Equiv.swap (0 : Fin 2) 1)⁻¹ * 1 = 1 then (1 : ℝ) else 0) =
    (if (1 : Equiv.Perm (Fin 2)) = 1 then (1 : ℝ) else 0) at heval
  rw [ite_eq_right hne, ite_eq_left rfl] at heval; norm_num at heval

/-- Active `[Nontrivial]` witness for `HasCoveringDimLE.exists_equivariant_isEmbedding` with the
nontrivial finite group `Equiv.Perm (Fin 2)` acting on
`MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1)`. -/
theorem exists_equivariant_isEmbedding_perm_fin_two :
    ∃ Φ : MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1) →
        MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 5),
      (∀ (g : Equiv.Perm (Fin 2)) (x : MostowRegularSpace (Equiv.Perm (Fin 2)) (Fin 1)),
        Φ (g • x) = g • Φ x) ∧ IsEmbedding Φ := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) * Fintype.card (Fin 1) = 2 := by decide
  exact (hcard ▸ hasCoveringDimLE_mostowRegularSpace
    (Equiv.Perm (Fin 2)) (Fin 1)).exists_equivariant_isEmbedding

end MostowEquivariantEmbedding
