module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg

/-!
# Metric Negative Type: Distance Operators, $p$-Negative Type, and Supremal Exponent

This module develops the foundational linear-algebraic and metric-geometric theory of $p$-negative
type and strict $p$-negative type on pseudometric and metric spaces:

1. **Zero-sum Euclidean geometry (`EuclideanSpace.allOnes`, `EuclideanSpace.zeroSumSubmodule`,
   `EuclideanSpace.extendZero`)**: the all-ones vector $\mathbf{1}$, the zero-sum hyperplane
   $F_0 = \{\xi \in \mathbb{R}^\iota \mid \sum_i \xi_i = 0\} = (\mathbb{R}\mathbf{1})^\perp$, and
   decidable-equality-free zero-extension from finite subsets $s \subseteq \alpha$ to $\alpha$.
2. **Metric $p$-th powers and distance operators (`Metric.distPow`, `Metric.distMatrix`,
   `Metric.pDistMatrix`, `Metric.pDistLin`)**: the distance-geometry power $d(x, y)^p$ with the
   convention $0^0 = 0$, the distance matrices $D$ and $D_p$, the Euclidean linear operator
   $\xi \mapsto D_p \xi$ without `[DecidableEq X]`, symmetry, joint continuity of
   $(p, \xi) \mapsto \langle D_p \xi, \xi \rangle$, and restriction compatibility along
   `EuclideanSpace.extendZero`.
3. **$p$-negative type, strict $p$-negative type, and supremal negative type
   (`Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `Metric.supremalPNegativeType`)**:
   finite-subset and finite-space characterizations, equivalence with conditional negative
   definiteness (`TauCeti.IsConditionallyNegDef`), isometric pullback and equivalence invariance,
   $0$-negative type ($- \lVert\xi\rVert^2$ identity), pair-difference vectors
   (`Metric.pairZeroSumVec`), two-point spaces (`Fin 2` and `Fintype.card X ≤ 2`), and the supremal
   exponent $\wp(X) \in [0, \infty]$.

## Main declarations

* `EuclideanSpace.allOnes`, `EuclideanSpace.zeroSumSubmodule`,
  `EuclideanSpace.zeroSumSubmodule_eq_span_allOnes_orthogonal`, `EuclideanSpace.extendZero`.
* `Metric.distPow`, `Metric.distMatrix`, `Metric.pDistMatrix`, `Metric.pDistLin`,
  `Metric.isSymmetric_pDistLin`.
* `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`,
  `Metric.isPNegativeType_fintype_iff`, `Metric.isStrictPNegativeType_fintype_iff`,
  `Metric.isPNegativeType_iff_isConditionallyNegDef`.
* `Metric.inner_pDistLin_zero`, `Metric.isStrictPNegativeType_zero`, `Metric.isPNegativeType_zero`,
  `Metric.pairZeroSumVec`, `Metric.inner_pDistLin_pairZeroSumVec`,
  `Metric.discreteMetricSpace`, `Metric.inner_pDistLin_fin_two`,
  `Metric.isStrictPNegativeType_fin_two`, `Metric.isStrictPNegativeType_of_card_le_two`.
* `Metric.supremalPNegativeType`, `Metric.bddAbove_isPNegativeType_iff_ne_top`,
  `Metric.toReal_supremalPNegativeType_eq_sSup`, `Metric.supremalPNegativeType_fin_two`,
  `Metric.supremalPNegativeType_of_card_le_two`.

## References

* Ian Doust, Anthony Weston, *Polygonal equalities and $p$-negative type*, arXiv:2404.06658
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Euclidean All-Ones Vector, Zero-Sum Hyperplane, and Zero-Extension -/

namespace EuclideanSpace

section AllOnes

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^\iota$ with every coordinate equal to $1$. -/
noncomputable def allOnes (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `EuclideanSpace.allOnes`. -/
theorem allOnes_def (ι : Type*) : allOnes ι = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

/-- Every coordinate of `EuclideanSpace.allOnes ι` equals $1$. -/
@[simp, grind =]
theorem ofLp_allOnes_apply {ι : Type*} (i : ι) : (allOnes ι).ofLp i = 1 := by rfl

/-- Inner product of $\xi \in \mathbb{R}^\iota$ with $\mathbf{1}$ on the right equals the
coordinate sum $\sum_i \xi_i$. -/
theorem inner_allOnes_right {ι : Type*} [Fintype ι] (ξ : EuclideanSpace ℝ ι) :
    ⟪ξ, allOnes ι⟫_ℝ = ∑ i, ξ.ofLp i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Inner product of $\mathbf{1}$ on the left with $\xi \in \mathbb{R}^\iota$ equals the
coordinate sum $\sum_i \xi_i$. -/
theorem inner_allOnes_left {ι : Type*} [Fintype ι] (ξ : EuclideanSpace ℝ ι) :
    ⟪allOnes ι, ξ⟫_ℝ = ∑ i, ξ.ofLp i := by
  rw [real_inner_comm, inner_allOnes_right]

end AllOnes

section ZeroSumSubmodule

/-- The zero-sum hyperplane $F_0 = \{\xi \in \mathbb{R}^\iota \mid \sum_{i \in \iota} \xi_i = 0\}$
as an $\mathbb{R}$-submodule of `EuclideanSpace ℝ ι`. -/
noncomputable def zeroSumSubmodule (ι : Type*) [Fintype ι] :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {ξ | ∑ i : ι, ξ.ofLp i = 0}
  add_mem' {ξ η} hξ hη := by
    have hξ' : ∑ i : ι, ξ.ofLp i = 0 := hξ
    have hη' : ∑ i : ι, η.ofLp i = 0 := hη
    change ∑ i : ι, (ξ + η).ofLp i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hξ', hη', add_zero]
  zero_mem' := by simp
  smul_mem' c {ξ} hξ := by
    have hξ' : ∑ i : ι, ξ.ofLp i = 0 := hξ
    change ∑ i : ι, (c • ξ).ofLp i = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hξ', mul_zero]

/-- Definitional unfolding of `EuclideanSpace.zeroSumSubmodule`. -/
theorem zeroSumSubmodule_def (ι : Type*) [Fintype ι] :
    zeroSumSubmodule ι =
      { carrier := {ξ | ∑ i : ι, ξ.ofLp i = 0}
        add_mem' := fun {ξ η} hξ hη ↦ by
          have hξ' : ∑ i : ι, ξ.ofLp i = 0 := hξ; have hη' : ∑ i : ι, η.ofLp i = 0 := hη
          change ∑ i : ι, (ξ + η).ofLp i = 0
          simp only [PiLp.add_apply, Finset.sum_add_distrib, hξ', hη', add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {ξ} hξ ↦ by
          have hξ' : ∑ i : ι, ξ.ofLp i = 0 := hξ; change ∑ i : ι, (c • ξ).ofLp i = 0
          simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hξ', mul_zero] } := by rfl

section Fintype
variable {ι : Type*} [Fintype ι]

/-- Membership in `EuclideanSpace.zeroSumSubmodule ι` is vanishing of the coordinate sum. -/
@[simp, grind =]
theorem mem_zeroSumSubmodule_iff {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ zeroSumSubmodule ι ↔ ∑ i : ι, ξ.ofLp i = 0 := by rfl

/-- Orthogonality characterization: $\xi \in F_0$ if and only if
$\langle \xi, \mathbf{1} \rangle = 0$. -/
theorem mem_zeroSumSubmodule_iff_inner_allOnes {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ zeroSumSubmodule ι ↔ ⟪ξ, allOnes ι⟫_ℝ = 0 := by
  rw [mem_zeroSumSubmodule_iff, inner_allOnes_right]

/-- The zero-sum hyperplane $F_0$ is the orthogonal complement of $\mathbb{R} \mathbf{1}$. -/
theorem zeroSumSubmodule_eq_span_allOnes_orthogonal :
    zeroSumSubmodule ι = (Submodule.span ℝ {allOnes ι})ᗮ := by
  ext ξ
  rw [mem_zeroSumSubmodule_iff_inner_allOnes, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- When $\iota$ has at most one element, the zero-sum hyperplane $F_0$ is trivial. -/
theorem zeroSumSubmodule_eq_bot_of_subsingleton [Subsingleton ι] :
    zeroSumSubmodule ι = ⊥ := by
  ext ξ
  rw [mem_zeroSumSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  rwa [WithLp.ofLp_zero, Pi.zero_apply, ← Fintype.sum_subsingleton (fun j ↦ ξ.ofLp j) i]

end Fintype

end ZeroSumSubmodule

section ExtendZero

/-- Zero-extension of $\xi \in \mathbb{R}^s$ from a finite subset $s \subseteq \alpha$ to
$\mathbb{R}^\alpha$, defined classically without requiring `[DecidableEq α]`. -/
noncomputable def extendZero {α : Type*} (s : Finset α) (ξ : EuclideanSpace ℝ s) :
    EuclideanSpace ℝ α := by
  classical
  exact WithLp.toLp 2 fun x ↦ if hx : x ∈ s then ξ.ofLp ⟨x, hx⟩ else 0

/-- Evaluation of `EuclideanSpace.extendZero s ξ` at an element $x \in s$. -/
@[simp, grind =]
theorem ofLp_extendZero_of_mem {α : Type*} {s : Finset α} (ξ : EuclideanSpace ℝ s) {x : α}
    (hx : x ∈ s) : (extendZero s ξ).ofLp x = ξ.ofLp ⟨x, hx⟩ := by
  unfold extendZero; classical simp [hx]

/-- Evaluation of `EuclideanSpace.extendZero s ξ` at an element $x \notin s$. -/
@[simp, grind =]
theorem ofLp_extendZero_of_notMem {α : Type*} {s : Finset α} (ξ : EuclideanSpace ℝ s) {x : α}
    (hx : x ∉ s) : (extendZero s ξ).ofLp x = 0 := by
  unfold extendZero; classical simp [hx]

/-- Zero-extension preserves the zero vector. -/
@[simp, grind =]
theorem extendZero_zero {α : Type*} (s : Finset α) :
    extendZero s (0 : EuclideanSpace ℝ s) = 0 := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

/-- Zero-extension distributes over addition. -/
@[simp, grind =]
theorem extendZero_add {α : Type*} (s : Finset α) (ξ η : EuclideanSpace ℝ s) :
    extendZero s (ξ + η) = extendZero s ξ + extendZero s η := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

/-- Zero-extension commutes with scalar multiplication. -/
@[simp, grind =]
theorem extendZero_smul {α : Type*} (s : Finset α) (c : ℝ) (ξ : EuclideanSpace ℝ s) :
    extendZero s (c • ξ) = c • extendZero s ξ := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

/-- Zero-extension vanishes if and only if the original vector vanishes. -/
@[simp, grind =]
theorem extendZero_eq_zero_iff {α : Type*} (s : Finset α) (ξ : EuclideanSpace ℝ s) :
    extendZero s ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, extendZero_zero]⟩
  ext ⟨x, hx⟩
  simpa [hx] using congr_fun (congr_arg WithLp.ofLp h) x

/-- Coordinate sum of `EuclideanSpace.extendZero s ξ` over a finite ambient type $\alpha$. -/
theorem sum_extendZero {α : Type*} [Fintype α] (s : Finset α) (ξ : EuclideanSpace ℝ s) :
    ∑ x : α, (extendZero s ξ).ofLp x = ∑ x : s, ξ.ofLp x := by
  classical
  have hsub : ∑ x ∈ s, (extendZero s ξ).ofLp x = ∑ x : α, (extendZero s ξ).ofLp x :=
    Finset.sum_subset s.subset_univ fun x _ hx ↦ ofLp_extendZero_of_notMem ξ hx
  rw [← hsub, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  exact Finset.sum_congr rfl fun x _ ↦ ofLp_extendZero_of_mem ξ x.property

/-- Zero-extension preserves membership in `EuclideanSpace.zeroSumSubmodule`. -/
@[grind =]
theorem extendZero_mem_zeroSumSubmodule_iff {α : Type*} [Fintype α] (s : Finset α)
    (ξ : EuclideanSpace ℝ s) :
    extendZero s ξ ∈ zeroSumSubmodule α ↔ ξ ∈ zeroSumSubmodule s := by
  rw [mem_zeroSumSubmodule_iff, mem_zeroSumSubmodule_iff, sum_extendZero]

/-- Zero-extension is an isometry for the Euclidean $\ell^2$ norm. -/
@[simp, grind =]
theorem norm_extendZero {α : Type*} [Fintype α] (s : Finset α) (ξ : EuclideanSpace ℝ s) :
    ‖extendZero s ξ‖ = ‖ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  classical
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hsub : ∑ x ∈ s, ((extendZero s ξ).ofLp x) ^ 2 = ∑ x : α, ((extendZero s ξ).ofLp x) ^ 2 :=
    Finset.sum_subset s.subset_univ fun x _ hx ↦ by simp [ofLp_extendZero_of_notMem ξ hx]
  rw [← hsub, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ofLp_extendZero_of_mem ξ x.property]

end ExtendZero

end EuclideanSpace

/-! ### Metric $p$-th Power, Distance Matrices, and Euclidean Operator `pDistLin` -/

namespace Metric

section DistPow

/-- The metric $p$-th power $d(x, y)^p$ with the distance-geometry convention $0^0 = 0$: equal to
$0$ when $\mathrm{dist}(x, y) = 0$ and $\mathrm{dist}(x, y)^p$ otherwise. -/
noncomputable def distPow (p : ℝ) {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  if dist x y = 0 then 0 else dist x y ^ p

/-- Definitional unfolding of `Metric.distPow`. -/
theorem distPow_def (p : ℝ) {X : Type*} [PseudoMetricSpace X] (x y : X) :
    distPow p x y = if dist x y = 0 then 0 else dist x y ^ p := by rfl

section PseudoMetricSpace
variable {X : Type*} [PseudoMetricSpace X]

/-- `Metric.distPow p` vanishes on the diagonal for every exponent $p \in \mathbb{R}$. -/
@[simp, grind =]
theorem distPow_self (p : ℝ) (x : X) : distPow p x x = 0 := by simp [distPow_def]

/-- `Metric.distPow p x y` vanishes whenever $\mathrm{dist}(x, y) = 0$. -/
theorem distPow_eq_zero_of_dist_eq_zero {p : ℝ} {x y : X} (h : dist x y = 0) :
    distPow p x y = 0 := by simp [distPow_def, h]

/-- When $\mathrm{dist}(x, y) \neq 0$, `Metric.distPow p x y` agrees with `dist x y ^ p`. -/
theorem distPow_of_dist_ne_zero {p : ℝ} {x y : X} (h : dist x y ≠ 0) :
    distPow p x y = dist x y ^ p := by simp [distPow_def, h]

/-- For $p > 0$, `Metric.distPow p x y` agrees unconditionally with `dist x y ^ p`. -/
theorem distPow_of_pos {p : ℝ} (hp : 0 < p) (x y : X) : distPow p x y = dist x y ^ p := by
  by_cases h : dist x y = 0
  · rw [distPow_eq_zero_of_dist_eq_zero h, h, Real.zero_rpow hp.ne']
  · exact distPow_of_dist_ne_zero h

/-- At $p = 1$, `Metric.distPow 1 x y` recovers $\mathrm{dist}(x, y)$. -/
@[simp, grind =]
theorem distPow_one (x y : X) : distPow 1 x y = dist x y := by
  rw [distPow_of_pos one_pos, Real.rpow_one]

/-- Symmetry of `Metric.distPow` in the spatial arguments. -/
theorem distPow_comm (p : ℝ) (x y : X) : distPow p x y = distPow p y x := by
  simp only [distPow_def, dist_comm]

/-- Nonnegativity of `Metric.distPow p x y` for all $p \in \mathbb{R}$ and $x, y \in X$. -/
theorem distPow_nonneg (p : ℝ) (x y : X) : 0 ≤ distPow p x y := by
  rw [distPow_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg dist_nonneg p

/-- Iterated power law $(d(x, y)^p)^\alpha = d(x, y)^{p \alpha}$ for $\alpha > 0$ and arbitrary
$p \in \mathbb{R}$. -/
theorem distPow_rpow (p : ℝ) {α : ℝ} (hα : 0 < α) (x y : X) :
    distPow p x y ^ α = distPow (p * α) x y := by
  by_cases h : dist x y = 0
  · rw [distPow_eq_zero_of_dist_eq_zero h, distPow_eq_zero_of_dist_eq_zero h,
      Real.zero_rpow hα.ne']
  · rw [distPow_of_dist_ne_zero h, distPow_of_dist_ne_zero h, ← Real.rpow_mul dist_nonneg]

/-- Squaring `Metric.distPow (p / 2) x y` recovers `Metric.distPow p x y`. -/
theorem distPow_div_two_sq (p : ℝ) (x y : X) :
    distPow (p / 2) x y ^ 2 = distPow p x y := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, distPow_rpow (p / 2) two_pos,
    div_mul_cancel₀ _ two_ne_zero]

/-- For fixed $x, y \in X$, the map $p \mapsto \mathrm{distPow}\ p\ x\ y$ is continuous on all of
$\mathbb{R}$ (being identically $0$ when $\mathrm{dist}(x, y) = 0$). -/
theorem continuous_distPow_left (x y : X) : Continuous (fun p : ℝ ↦ distPow p x y) := by
  by_cases h : dist x y = 0
  · simpa only [distPow_eq_zero_of_dist_eq_zero h] using continuous_const
  · simpa only [distPow_of_dist_ne_zero h] using
      continuous_const.rpow continuous_id' fun _ ↦ Or.inl h

end PseudoMetricSpace

section MetricSpace
variable {X : Type*} [MetricSpace X]

/-- In a metric space, `Metric.distPow p x y = dist x y ^ p` for distinct points $x \neq y$. -/
theorem distPow_of_ne (p : ℝ) {x y : X} (h : x ≠ y) : distPow p x y = dist x y ^ p :=
  distPow_of_dist_ne_zero (dist_ne_zero.mpr h)

/-- In a metric space, `Metric.distPow 0 x y = 1` for distinct points $x \neq y$. -/
theorem distPow_zero_of_ne {x y : X} (h : x ≠ y) : distPow 0 x y = 1 := by
  rw [distPow_of_ne 0 h, Real.rpow_zero]

/-- In a metric space, `Metric.distPow p x y > 0` for distinct points $x \neq y$. -/
theorem distPow_pos_of_ne (p : ℝ) {x y : X} (h : x ≠ y) : 0 < distPow p x y := by
  rw [distPow_of_ne p h]
  exact Real.rpow_pos_of_pos (dist_pos.mpr h) p

end MetricSpace

/-- Isometries preserve `Metric.distPow` for every exponent $p \in \mathbb{R}$. -/
theorem _root_.Isometry.distPow_comp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (p : ℝ) (x y : X) :
    distPow p (f x) (f y) = distPow p x y := by
  simp only [distPow_def, hf.dist_eq]

end DistPow

section DistMatrices

/-- The distance matrix $D = (\mathrm{dist}(x, y))_{x, y \in X}$ of a pseudometric space $X$. -/
noncomputable def distMatrix (X : Type*) [PseudoMetricSpace X] : Matrix X X ℝ :=
  Matrix.of dist

/-- Definitional unfolding of `Metric.distMatrix`. -/
theorem distMatrix_def (X : Type*) [PseudoMetricSpace X] : distMatrix X = Matrix.of dist := by rfl

/-- Entrywise evaluation of `Metric.distMatrix`. -/
@[simp, grind =]
theorem distMatrix_apply {X : Type*} [PseudoMetricSpace X] (x y : X) :
    distMatrix X x y = dist x y := by rfl

/-- The distance matrix `Metric.distMatrix X` is symmetric. -/
theorem isSymm_distMatrix (X : Type*) [PseudoMetricSpace X] : (distMatrix X).IsSymm :=
  Matrix.IsSymm.ext fun x y ↦ dist_comm y x

/-- The $p$-distance matrix $D_p = (d(x, y)^p)_{x, y \in X}$ of a pseudometric space $X$. -/
noncomputable def pDistMatrix (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Matrix X X ℝ :=
  Matrix.of (distPow p)

/-- Definitional unfolding of `Metric.pDistMatrix`. -/
theorem pDistMatrix_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    pDistMatrix p X = Matrix.of (distPow p) := by rfl

/-- Entrywise evaluation of `Metric.pDistMatrix`. -/
@[simp, grind =]
theorem pDistMatrix_apply {X : Type*} [PseudoMetricSpace X] (p : ℝ) (x y : X) :
    pDistMatrix p X x y = distPow p x y := by rfl

/-- At $p = 1$, the $p$-distance matrix recovers `Metric.distMatrix`. -/
@[simp, grind =]
theorem pDistMatrix_one (X : Type*) [PseudoMetricSpace X] : pDistMatrix 1 X = distMatrix X := by
  ext x y; simp

/-- The $p$-distance matrix `Metric.pDistMatrix p X` is symmetric for every $p \in \mathbb{R}$. -/
theorem isSymm_pDistMatrix (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    (pDistMatrix p X).IsSymm :=
  Matrix.IsSymm.ext fun x y ↦ distPow_comm p y x

end DistMatrices

section PDistLin

/-- The Euclidean linear operator $\xi \mapsto D_p \xi$ on `EuclideanSpace ℝ X` associated with
`Metric.pDistMatrix p X`, constructed without `[DecidableEq X]`. -/
noncomputable def pDistLin (p : ℝ) (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X :=
  ((WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap.comp (pDistMatrix p X).mulVecLin).comp
    (WithLp.linearEquiv 2 ℝ (X → ℝ)).toLinearMap

/-- Definitional unfolding of `Metric.pDistLin`. -/
theorem pDistLin_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    pDistLin p X =
      ((WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap.comp (pDistMatrix p X).mulVecLin).comp
        (WithLp.linearEquiv 2 ℝ (X → ℝ)).toLinearMap := by rfl

section Fintype
variable {X : Type*} [PseudoMetricSpace X] [Fintype X]

/-- Coordinatewise evaluation of `Metric.pDistLin p X ξ`. -/
@[simp, grind =]
theorem ofLp_pDistLin_apply (p : ℝ) (ξ : EuclideanSpace ℝ X) (x : X) :
    (pDistLin p X ξ).ofLp x = ∑ y : X, distPow p x y * ξ.ofLp y := by
  simp [pDistLin_def, Matrix.mulVec, dotProduct]

/-- When `[DecidableEq X]` is available, `Metric.pDistLin p X` agrees with
`Matrix.toEuclideanLin (pDistMatrix p X)`. -/
theorem pDistLin_eq_toEuclideanLin [DecidableEq X] (p : ℝ) :
    pDistLin p X = Matrix.toEuclideanLin (pDistMatrix p X) := by rfl

/-- Bilinear expansion of $\langle D_p \xi, \eta \rangle$ over $X \times X$. -/
theorem inner_pDistLin_eq_sum (p : ℝ) (ξ η : EuclideanSpace ℝ X) :
    ⟪pDistLin p X ξ, η⟫_ℝ = ∑ x : X, ∑ y : X, distPow p x y * ξ.ofLp y * η.ofLp x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_trivial, ofLp_pDistLin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Quadratic form expansion $\langle D_p \xi, \xi \rangle = \sum_{x, y} d(x, y)^p \xi_x \xi_y$. -/
theorem inner_pDistLin_self (p : ℝ) (ξ : EuclideanSpace ℝ X) :
    ⟪pDistLin p X ξ, ξ⟫_ℝ = ∑ x : X, ∑ y : X, distPow p x y * ξ.ofLp x * ξ.ofLp y := by
  rw [inner_pDistLin_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Self-adjointness of `Metric.pDistLin p X` with respect to the Euclidean inner product. -/
theorem inner_pDistLin_left_eq_right (p : ℝ) (ξ η : EuclideanSpace ℝ X) :
    ⟪pDistLin p X ξ, η⟫_ℝ = ⟪ξ, pDistLin p X η⟫_ℝ := by
  rw [inner_pDistLin_eq_sum, real_inner_comm, inner_pDistLin_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    rw [distPow_comm p y x]; ring

/-- `Metric.pDistLin p X` is a symmetric linear operator on `EuclideanSpace ℝ X`. -/
theorem isSymmetric_pDistLin (p : ℝ) : (pDistLin p X).IsSymmetric :=
  inner_pDistLin_left_eq_right p

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of $p \mapsto \langle D_p \xi, \xi \rangle$ on $\mathbb{R}$ for fixed
$\xi \in \mathbb{R}^X$. -/
theorem continuous_inner_pDistLin_self_left (ξ : EuclideanSpace ℝ X) :
    Continuous (fun p : ℝ ↦ ⟪pDistLin p X ξ, ξ⟫_ℝ) := by
  simp_rw [inner_pDistLin_self]
  exact continuous_sum _ fun x _ ↦ continuous_sum _ fun y _ ↦
    ((continuous_distPow_left x y).mul continuous_const).mul continuous_const

/-- Restriction identity: evaluating $\langle D_p \tilde{\xi}, \tilde{\xi} \rangle$ on the
zero-extension $\tilde{\xi} = \mathrm{extendZero}(s, \xi)$ recovers the subspace quadratic form
$\langle D_p \xi, \xi \rangle$ on $s$. -/
theorem inner_pDistLin_extendZero (s : Finset X) (p : ℝ) (ξ : EuclideanSpace ℝ s) :
    ⟪pDistLin p X (EuclideanSpace.extendZero s ξ), EuclideanSpace.extendZero s ξ⟫_ℝ =
      ⟪pDistLin p s ξ, ξ⟫_ℝ := by
  classical
  let extξ := EuclideanSpace.extendZero s ξ
  rw [inner_pDistLin_self, inner_pDistLin_self]
  have hsub₁ : (∑ x ∈ s, ∑ y : X, distPow p x y * extξ.ofLp x * extξ.ofLp y) =
      ∑ x : X, ∑ y : X, distPow p x y * extξ.ofLp x * extξ.ofLp y :=
    Finset.sum_subset s.subset_univ fun x _ hx ↦ by
      simp [extξ, EuclideanSpace.ofLp_extendZero_of_notMem ξ hx]
  rw [← hsub₁, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub₂ : (∑ y ∈ s, distPow p x.val y * extξ.ofLp x.val * extξ.ofLp y) =
      ∑ y : X, distPow p x.val y * extξ.ofLp x.val * extξ.ofLp y :=
    Finset.sum_subset s.subset_univ fun y _ hy ↦ by
      simp [extξ, EuclideanSpace.ofLp_extendZero_of_notMem ξ hy]
  rw [← hsub₂, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [extξ, EuclideanSpace.ofLp_extendZero_of_mem ξ x.property,
    EuclideanSpace.ofLp_extendZero_of_mem ξ y.property]; rfl

end Fintype

/-- Joint continuity of the quadratic form $(p, \xi) \mapsto \langle D_p \xi, \xi \rangle$ on
$\mathbb{R} \times \mathbb{R}^X$. -/
theorem continuous_pDistQuad (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ ⟪pDistLin q.1 X q.2, q.2⟫_ℝ) := by
  simp_rw [inner_pDistLin_self]
  refine continuous_sum _ fun x _ ↦ continuous_sum _ fun y _ ↦ ?_
  have hx : Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ q.2.ofLp x) :=
    (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) x).comp continuous_snd
  have hy : Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ q.2.ofLp y) :=
    (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) y).comp continuous_snd
  exact (((continuous_distPow_left x y).comp continuous_fst).mul hx).mul hy

end PDistLin

/-! ### $p$-Negative Type and Strict $p$-Negative Type -/

section NegativeType

/-- A pseudometric space $X$ is of **$p$-negative type** if every finite subset $s \subseteq X$
and every zero-sum vector $\xi \in F_0(s)$ satisfy $\langle D_p \xi, \xi \rangle \le 0$. -/
def IsPNegativeType (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
    ξ ∈ EuclideanSpace.zeroSumSubmodule s → ⟪pDistLin p s ξ, ξ⟫_ℝ ≤ 0

/-- A pseudometric space $X$ is of **strict $p$-negative type** if every finite subset
$s \subseteq X$ and every nonzero zero-sum vector $\xi \in F_0(s) \setminus \{0\}$ satisfy
$\langle D_p \xi, \xi \rangle < 0$. -/
def IsStrictPNegativeType (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
    ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 → ⟪pDistLin p s ξ, ξ⟫_ℝ < 0

/-- Definitional unfolding of `Metric.IsPNegativeType`. -/
theorem isPNegativeType_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsPNegativeType p X =
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ⟪pDistLin p s ξ, ξ⟫_ℝ ≤ 0 := by rfl

/-- Characterization of `Metric.IsPNegativeType` over finite subsets. -/
@[simp, grind =]
theorem isPNegativeType_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsPNegativeType p X ↔
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ⟪pDistLin p s ξ, ξ⟫_ℝ ≤ 0 := by rfl

/-- Definitional unfolding of `Metric.IsStrictPNegativeType`. -/
theorem isStrictPNegativeType_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsStrictPNegativeType p X =
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 → ⟪pDistLin p s ξ, ξ⟫_ℝ < 0 := by rfl

/-- Characterization of `Metric.IsStrictPNegativeType` over finite subsets. -/
@[simp, grind =]
theorem isStrictPNegativeType_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsStrictPNegativeType p X ↔
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 → ⟪pDistLin p s ξ, ξ⟫_ℝ < 0 := by rfl

/-- Strict $p$-negative type implies $p$-negative type. -/
theorem IsStrictPNegativeType.isPNegativeType {p : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsStrictPNegativeType p X) : IsPNegativeType p X := fun s ξ hξ ↦ by
  rcases eq_or_ne ξ 0 with rfl | hne
  · simp
  · exact (h s ξ hξ hne).le

/-- On a finite pseudometric space $X$, $p$-negative type is equivalent to
$\langle D_p \xi, \xi \rangle \le 0$ for all $\xi \in F_0(X)$. -/
theorem isPNegativeType_fintype_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] [Fintype X] :
    IsPNegativeType p X ↔
      ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0 := by
  refine ⟨fun h ξ hξ ↦ ?_, fun h s ξ hξ ↦ ?_⟩
  · let ξ' : EuclideanSpace ℝ (Finset.univ : Finset X) := WithLp.toLp 2 fun x ↦ ξ.ofLp x.val
    have hext : EuclideanSpace.extendZero Finset.univ ξ' = ξ := by
      ext x; exact EuclideanSpace.ofLp_extendZero_of_mem ξ' (Finset.mem_univ x)
    have hξ' : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Finset.univ : Finset X) := by
      rwa [← EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff, hext]
    simpa only [← inner_pDistLin_extendZero Finset.univ p ξ', hext] using h Finset.univ ξ' hξ'
  · rw [← inner_pDistLin_extendZero s p ξ]
    exact h _ ((EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff s ξ).mpr hξ)

/-- On a finite pseudometric space $X$, strict $p$-negative type is equivalent to
$\langle D_p \xi, \xi \rangle < 0$ for all nonzero $\xi \in F_0(X)$. -/
theorem isStrictPNegativeType_fintype_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] [Fintype X] :
    IsStrictPNegativeType p X ↔
      ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 → ⟪pDistLin p X ξ, ξ⟫_ℝ < 0 := by
  refine ⟨fun h ξ hξ hne ↦ ?_, fun h s ξ hξ hne ↦ ?_⟩
  · let ξ' : EuclideanSpace ℝ (Finset.univ : Finset X) := WithLp.toLp 2 fun x ↦ ξ.ofLp x.val
    have hext : EuclideanSpace.extendZero Finset.univ ξ' = ξ := by
      ext x; exact EuclideanSpace.ofLp_extendZero_of_mem ξ' (Finset.mem_univ x)
    have hξ' : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Finset.univ : Finset X) := by
      rwa [← EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff, hext]
    have hne' : ξ' ≠ 0 := fun h0 ↦ hne (by rw [← hext, h0, EuclideanSpace.extendZero_zero])
    simpa only [← inner_pDistLin_extendZero Finset.univ p ξ', hext] using
      h Finset.univ ξ' hξ' hne'
  · rw [← inner_pDistLin_extendZero s p ξ]
    exact h _ ((EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff s ξ).mpr hξ)
      ((EuclideanSpace.extendZero_eq_zero_iff s ξ).not.mpr hne)

/-- A pseudometric space $X$ has $p$-negative type if and only if the kernel
$(x, y) \mapsto \mathrm{distPow}\ p\ x\ y$ is conditionally negative definite
(`TauCeti.IsConditionallyNegDef`). -/
theorem isPNegativeType_iff_isConditionallyNegDef {p : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsPNegativeType p X ↔ TauCeti.IsConditionallyNegDef (distPow p (X := X)) := by
  refine ⟨fun h ↦ TauCeti.isConditionallyNegDef_iff.mpr ⟨distPow_comm p, fun n x c hc ↦ ?_⟩,
    fun hK s ξ hξ ↦ ?_⟩
  · classical
    let s : Finset X := Finset.univ.image x
    let g : X → ℝ := fun z ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z), c i
    let ξ : EuclideanSpace ℝ s := WithLp.toLp 2 fun u : s ↦ g u.val
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ s := fun i _ ↦
      Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff]; change ∑ u : s, g u.val = 0
      rw [s.sum_coe_sort g, Finset.sum_fiberwise_of_maps_to hmaps c, hc]
    have hquad : ⟪pDistLin p s ξ, ξ⟫_ℝ = ∑ i, ∑ j, c i * c j * distPow p (x i) (x j) := by
      rw [inner_pDistLin_self]
      have hstep : ∀ u : s, (∑ v : s, distPow p u v * ξ.ofLp u * ξ.ofLp v) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = u.val),
            ∑ j : Fin n, c i * c j * distPow p (x i) (x j) := fun u ↦ by
        have hv : (∑ v : s, distPow p u v * ξ.ofLp u * ξ.ofLp v) =
            g u.val * ∑ z ∈ s, distPow p u.val z * g z := by
          change (∑ v : s, distPow p u.val v.val * g u.val * g v.val) = _
          rw [s.sum_coe_sort (fun z ↦ distPow p u.val z * g u.val * g z), Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        have hz : (∑ z ∈ s, distPow p u.val z * g z) =
            ∑ j : Fin n, c j * distPow p u.val (x j) := by
          have hcongr : ∀ z ∈ s, distPow p u.val z * g z =
              ∑ j ∈ Finset.univ.filter (fun j ↦ x j = z), c j * distPow p u.val (x j) :=
                  fun z _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]; ring
          rw [Finset.sum_congr rfl hcongr]
          exact Finset.sum_fiberwise_of_maps_to hmaps fun j ↦ c j * distPow p u.val (x j)
        rw [hv, hz, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum, ← (Finset.mem_filter.mp hi).2]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hstep]
      rw [s.sum_coe_sort (fun z ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
        ∑ j : Fin n, c i * c j * distPow p (x i) (x j))]
      exact Finset.sum_fiberwise_of_maps_to hmaps fun i ↦
        ∑ j : Fin n, c i * c j * distPow p (x i) (x j)
    exact hquad ▸ h s ξ hξ
  · rw [inner_pDistLin_self]
    refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_).trans_le
      (hK.sum_nonpos Subtype.val (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ))
    change distPow p x.val y.val * ξ.ofLp x * ξ.ofLp y =
        ξ.ofLp x * ξ.ofLp y * distPow p x.val y.val; ring

/-- Pullback of $p$-negative type along an isometry between pseudometric spaces. -/
theorem _root_.Isometry.isPNegativeType {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hY : IsPNegativeType p Y) : IsPNegativeType p X := by
  rw [isPNegativeType_iff_isConditionallyNegDef] at hY ⊢
  exact (hY.comp f).congr fun x y ↦ hf.distPow_comp p x y

private lemma isStrictPNegativeType_of_isometry_injective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hinj : Function.Injective f) {p : ℝ}
    (hY : IsStrictPNegativeType p Y) : IsStrictPNegativeType p X := by
  intro s ξ hξ hne
  let emb : X ↪ Y := ⟨f, hinj⟩; let t : Finset Y := s.map emb
  let e : s ≃ t := Equiv.ofBijective (fun x ↦ ⟨f x.val, Finset.mem_map_of_mem emb x.property⟩)
    ⟨fun a b hab ↦ Subtype.ext <| hinj <| Subtype.ext_iff.mp hab, fun y ↦ by
      rcases Finset.mem_map.mp y.property with ⟨x, hx, hfx⟩; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let η : EuclideanSpace ℝ t := WithLp.toLp 2 (ξ.ofLp ∘ e.symm)
  have hη : η ∈ EuclideanSpace.zeroSumSubmodule t := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
    exact (Fintype.sum_equiv e.symm η.ofLp ξ.ofLp fun _ ↦ rfl).trans
      (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)
  have hη_ne : η ≠ 0 := fun h0 ↦ hne <| by
    ext x; simpa [η] using congr_fun (congr_arg WithLp.ofLp h0) (e x)
  have hquad : ⟪pDistLin p s ξ, ξ⟫_ℝ = ⟪pDistLin p t η, η⟫_ℝ := by
    rw [inner_pDistLin_self, inner_pDistLin_self]
    refine Fintype.sum_equiv e _ (fun y₁ ↦ ∑ y₂ : t, distPow p y₁ y₂ * η.ofLp y₁ * η.ofLp y₂)
      fun x₁ ↦ Fintype.sum_equiv e _
        (fun y₂ ↦ distPow p (e x₁) y₂ * η.ofLp (e x₁) * η.ofLp y₂) fun x₂ ↦ ?_
    have he₁ : (e x₁ : Y) = f x₁.val := rfl; have he₂ : (e x₂ : Y) = f x₂.val := rfl
    change distPow p x₁.val x₂.val * ξ.ofLp x₁ * ξ.ofLp x₂ =
      distPow p (e x₁ : Y) (e x₂ : Y) * ξ.ofLp (e.symm (e x₁)) * ξ.ofLp (e.symm (e x₂))
    rw [he₁, he₂, hf.distPow_comp p x₁.val x₂.val, e.symm_apply_apply, e.symm_apply_apply]
  exact hquad.trans_lt (hY t η hη hη_ne)

/-- Pullback of strict $p$-negative type along an isometry from a metric space into a pseudometric
space. -/
theorem _root_.Isometry.isStrictPNegativeType {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hY : IsStrictPNegativeType p Y) :
    IsStrictPNegativeType p X :=
  isStrictPNegativeType_of_isometry_injective hf hf.injective hY

/-- Isometric equivalences preserve $p$-negative type. -/
theorem _root_.IsometryEquiv.isPNegativeType_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {p : ℝ} :
    IsPNegativeType p X ↔ IsPNegativeType p Y :=
  ⟨e.symm.isometry.isPNegativeType, e.isometry.isPNegativeType⟩

/-- Isometric equivalences preserve strict $p$-negative type. -/
theorem _root_.IsometryEquiv.isStrictPNegativeType_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {p : ℝ} :
    IsStrictPNegativeType p X ↔ IsStrictPNegativeType p Y :=
  ⟨isStrictPNegativeType_of_isometry_injective e.symm.isometry e.symm.injective,
    isStrictPNegativeType_of_isometry_injective e.isometry e.injective⟩

/-- Every subsingleton pseudometric space has strict $p$-negative type for all
$p \in \mathbb{R}$. -/
theorem isStrictPNegativeType_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    (p : ℝ) : IsStrictPNegativeType p X := fun _ _ hξ hne ↦ by
  rw [EuclideanSpace.zeroSumSubmodule_eq_bot_of_subsingleton, Submodule.mem_bot] at hξ
  exact (hne hξ).elim

/-- Every subsingleton pseudometric space has $p$-negative type for all $p \in \mathbb{R}$. -/
theorem isPNegativeType_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    (p : ℝ) : IsPNegativeType p X :=
  (isStrictPNegativeType_of_subsingleton p).isPNegativeType

/-- On any finite metric space $X$ and any zero-sum vector $\xi \in F_0(X)$, the $0$-distance
quadratic form equals $-\lVert\xi\rVert^2$. -/
theorem inner_pDistLin_zero {X : Type*} [MetricSpace X] [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) : ⟪pDistLin 0 X ξ, ξ⟫_ℝ = -‖ξ‖ ^ 2 := by
  classical
  have hsum : ∑ x : X, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  rw [inner_pDistLin_self, EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ x y : X, distPow 0 x y * ξ.ofLp x * ξ.ofLp y =
      ξ.ofLp x * ξ.ofLp y - if x = y then (ξ.ofLp x) ^ 2 else 0 := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hne <;> simp [sq, distPow_zero_of_ne, *]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hprod :
      (∑ x : X, ∑ y : X, ξ.ofLp x * ξ.ofLp y) = (∑ x : X, ξ.ofLp x) * ∑ y : X, ξ.ofLp y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  simp [hprod, hsum]

/-- Every metric space has strict $0$-negative type. -/
theorem isStrictPNegativeType_zero (X : Type*) [MetricSpace X] : IsStrictPNegativeType 0 X :=
  fun _ _ hξ hne ↦ by
    rw [inner_pDistLin_zero hξ]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Every pseudometric space has $0$-negative type (factored through its metric separation
quotient). -/
theorem isPNegativeType_zero (X : Type*) [PseudoMetricSpace X] : IsPNegativeType 0 X :=
  (Isometry.of_dist_eq (SeparationQuotient.dist_mk (α := X))).isPNegativeType
    (isStrictPNegativeType_zero (SeparationQuotient X)).isPNegativeType

end NegativeType

/-! ### Pair Difference Vectors and Two-Point Metric Spaces -/

section PairAndFinTwo

/-- The pair zero-sum vector $e_{x_1} - e_{x_2} \in \mathbb{R}^X$: equal to $1$ at $x_1$, $-1$ at
$x_2$, and $0$ elsewhere when $x_1 \neq x_2$ (and $0$ when $x_1 = x_2$), defined classically
without requiring `[DecidableEq X]`. -/
noncomputable def pairZeroSumVec {X : Type*} (x₁ x₂ : X) : EuclideanSpace ℝ X := by
  classical
  exact WithLp.toLp 2 fun x ↦ (if x = x₁ then (1 : ℝ) else 0) - (if x = x₂ then (1 : ℝ) else 0)

/-- When $x_1 = x_2$, `Metric.pairZeroSumVec x₁ x₁` is zero. -/
@[simp, grind =]
theorem pairZeroSumVec_self {X : Type*} (x : X) : pairZeroSumVec x x = 0 := by
  unfold pairZeroSumVec; classical ext y; simp

/-- Coordinate of `Metric.pairZeroSumVec x₁ x₂` at $x_1$ when $x_1 \neq x_2$. -/
@[simp, grind =]
theorem ofLp_pairZeroSumVec_left {X : Type*} {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    (pairZeroSumVec x₁ x₂).ofLp x₁ = 1 := by
  unfold pairZeroSumVec; classical simp [h]

/-- Coordinate of `Metric.pairZeroSumVec x₁ x₂` at $x_2$ when $x_1 \neq x_2$. -/
@[simp, grind =]
theorem ofLp_pairZeroSumVec_right {X : Type*} {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    (pairZeroSumVec x₁ x₂).ofLp x₂ = -1 := by
  unfold pairZeroSumVec; classical simp [Ne.symm h]

/-- Coordinate of `Metric.pairZeroSumVec x₁ x₂` away from $\{x_1, x_2\}$. -/
@[simp, grind =]
theorem ofLp_pairZeroSumVec_of_ne {X : Type*} {x₁ x₂ x : X} (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂) :
    (pairZeroSumVec x₁ x₂).ofLp x = 0 := by
  unfold pairZeroSumVec; classical simp [hx₁, hx₂]

/-- `Metric.pairZeroSumVec x₁ x₂` lies in `EuclideanSpace.zeroSumSubmodule X`. -/
theorem pairZeroSumVec_mem_zeroSumSubmodule {X : Type*} [Fintype X] (x₁ x₂ : X) :
    pairZeroSumVec x₁ x₂ ∈ EuclideanSpace.zeroSumSubmodule X := by
  rcases eq_or_ne x₁ x₂ with rfl | h
  · simp
  · classical
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
    have hsub : ∑ x ∈ ({x₁, x₂} : Finset X), (pairZeroSumVec x₁ x₂).ofLp x =
        ∑ x : X, (pairZeroSumVec x₁ x₂).ofLp x :=
      Finset.sum_subset ({x₁, x₂} : Finset X).subset_univ fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact ofLp_pairZeroSumVec_of_ne hx.1 hx.2
    rw [← hsub, Finset.sum_pair h, ofLp_pairZeroSumVec_left h, ofLp_pairZeroSumVec_right h,
      add_neg_cancel]

/-- For distinct points $x_1 \neq x_2$, `Metric.pairZeroSumVec x₁ x₂` is nonzero. -/
theorem pairZeroSumVec_ne_zero {X : Type*} {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    pairZeroSumVec x₁ x₂ ≠ 0 := fun h0 ↦ by
  have h1 := ofLp_pairZeroSumVec_left h; rw [h0] at h1; norm_num at h1

/-- Evaluating the $p$-distance quadratic form on `Metric.pairZeroSumVec x₁ x₂` yields
$-2 \, d(x_1, x_2)^p$. -/
theorem inner_pDistLin_pairZeroSumVec {X : Type*} [PseudoMetricSpace X] [Fintype X] (p : ℝ)
    (x₁ x₂ : X) :
    ⟪pDistLin p X (pairZeroSumVec x₁ x₂), pairZeroSumVec x₁ x₂⟫_ℝ = -2 * distPow p x₁ x₂ := by
  rcases eq_or_ne x₁ x₂ with rfl | h
  · simp
  · classical
    let pair : Finset X := {x₁, x₂}
    have hnotMem : ∀ z : X, z ∉ pair → (pairZeroSumVec x₁ x₂).ofLp z = 0 := fun z hz ↦ by
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ofLp_pairZeroSumVec_of_ne hz.1 hz.2
    rw [inner_pDistLin_self]
    have hsub : (∑ x ∈ pair, ∑ y : X, distPow p x y * (pairZeroSumVec x₁ x₂).ofLp x *
        (pairZeroSumVec x₁ x₂).ofLp y) =
        ∑ x : X, ∑ y : X, distPow p x y * (pairZeroSumVec x₁ x₂).ofLp x *
          (pairZeroSumVec x₁ x₂).ofLp y :=
      Finset.sum_subset pair.subset_univ fun x _ hx ↦ by simp [hnotMem x hx]
    rw [← hsub]
    have hinner : ∀ x ∈ pair, (∑ y : X, distPow p x y * (pairZeroSumVec x₁ x₂).ofLp x *
        (pairZeroSumVec x₁ x₂).ofLp y) =
        ∑ y ∈ pair, distPow p x y * (pairZeroSumVec x₁ x₂).ofLp x *
          (pairZeroSumVec x₁ x₂).ofLp y := fun x _ ↦
      (Finset.sum_subset pair.subset_univ fun y _ hy ↦ by simp [hnotMem y hy]).symm
    rw [Finset.sum_congr rfl hinner]
    simp only [pair, Finset.sum_pair h, ofLp_pairZeroSumVec_left h, ofLp_pairZeroSumVec_right h,
      distPow_self, distPow_comm p x₂ x₁]
    ring

/-- The standard $0$–$1$ discrete metric on any discrete topological space $\alpha$, whose induced
topology is definitionally the given `[TopologicalSpace α]`. -/
@[expose, instance_reducible]
noncomputable def discreteMetricSpace (α : Type*) [TopologicalSpace α] [DiscreteTopology α] :
    MetricSpace α := by
  classical
  exact MetricSpace.ofDistTopology (fun x y : α ↦ if x = y then (0 : ℝ) else 1)
    (fun _ ↦ by simp) (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
        have hxy : x = y := by by_contra hne; simp [hne] at hy
        rwa [← hxy]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ by by_contra hne; simp [hne] at h)

/-- Distinct points have distance $1$ under `Metric.discreteMetricSpace`. -/
theorem dist_discreteMetricSpace_of_ne {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {x y : α} (h : x ≠ y) : @dist α (discreteMetricSpace α).toDist x y = 1 := by
  unfold discreteMetricSpace; classical change (if x = y then (0 : ℝ) else 1) = 1; simp [h]

/-- Two-point quadratic-form identity on `Fin 2` equipped with the $0$–$1$ discrete metric:
for every $\xi \in F_0(\mathrm{Fin}\,2)$ and $p \in \mathbb{R}$,
$\langle D_p \xi, \xi \rangle = -2 \xi_0^2$. -/
theorem inner_pDistLin_fin_two (p : ℝ) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin 2)) :
    let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
    ⟪pDistLin p (Fin 2) ξ, ξ⟫_ℝ = -2 * (ξ.ofLp 0) ^ 2 := by
  dsimp only; let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
  have hsum : ξ.ofLp 0 + ξ.ofLp 1 = 0 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have h1 : ξ.ofLp 1 = -ξ.ofLp 0 := eq_neg_of_add_eq_zero_right hsum
  have hd : dist (0 : Fin 2) 1 = 1 := dist_discreteMetricSpace_of_ne (by decide)
  have hdp : distPow p (0 : Fin 2) 1 = 1 := by
    rw [distPow_of_dist_ne_zero (by rw [hd]; exact one_ne_zero), hd, Real.one_rpow]
  rw [inner_pDistLin_self, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [distPow_self, distPow_comm p (1 : Fin 2) 0, hdp, h1]; ring

/-- `Fin 2` equipped with the $0$–$1$ discrete metric has strict $p$-negative type for all
$p \in \mathbb{R}$. -/
theorem isStrictPNegativeType_fin_two (p : ℝ) :
    let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
    IsStrictPNegativeType p (Fin 2) := by
  dsimp only; let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
  rw [isStrictPNegativeType_fintype_iff]
  intro ξ hξ hne
  have hsum : ξ.ofLp 0 + ξ.ofLp 1 = 0 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have h1 : ξ.ofLp 1 = -ξ.ofLp 0 := eq_neg_of_add_eq_zero_right hsum
  have h0_ne : ξ.ofLp 0 ≠ 0 := fun h0 ↦ hne <| by ext i; fin_cases i <;> simp [h0, h1]
  have hquad : ⟪pDistLin p (Fin 2) ξ, ξ⟫_ℝ = -2 * (ξ.ofLp 0) ^ 2 := inner_pDistLin_fin_two p hξ
  have hsq_pos : 0 < (ξ.ofLp 0) ^ 2 := sq_pos_of_ne_zero h0_ne
  rw [hquad]; linarith

/-- Every finite metric space with at most $2$ points has strict $p$-negative type for all
$p \in \mathbb{R}$. -/
theorem isStrictPNegativeType_of_card_le_two {X : Type*} [MetricSpace X] [Fintype X]
    (hX : Fintype.card X ≤ 2) (p : ℝ) : IsStrictPNegativeType p X := by
  rcases le_or_gt (Fintype.card X) 1 with h1 | h2
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h1
    exact isStrictPNegativeType_of_subsingleton p
  · have hcard : Fintype.card X = 2 := by omega
    let e : Fin 2 ≃ X := (Fintype.equivFinOfCardEq hcard).symm
    rw [isStrictPNegativeType_fintype_iff]; intro ξ hξ hne
    have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) = 0 := by
      have h0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rwa [← e.sum_comp (fun x ↦ ξ.ofLp x), Fin.sum_univ_two] at h0
    have h1 : ξ.ofLp (e 1) = -ξ.ofLp (e 0) := eq_neg_of_add_eq_zero_right hsum
    have h0_ne : ξ.ofLp (e 0) ≠ 0 := fun h0 ↦ hne <| by
      ext x; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [h0, h1]
    have hquad : ⟪pDistLin p X ξ, ξ⟫_ℝ = -2 * distPow p (e 0) (e 1) * (ξ.ofLp (e 0)) ^ 2 := by
      rw [inner_pDistLin_self, ← e.sum_comp (fun x ↦ ∑ y : X, distPow p x y * ξ.ofLp x * ξ.ofLp y),
        Fin.sum_univ_two]
      simp_rw [← e.sum_comp (fun y ↦ distPow p _ y * _ * ξ.ofLp y), Fin.sum_univ_two]
      simp only [distPow_self, distPow_comm p (e 1) (e 0), h1]; ring
    have hd_pos : 0 < distPow p (e 0) (e 1) := distPow_pos_of_ne p (e.injective.ne (by decide))
    have hsq_pos : 0 < (ξ.ofLp (e 0)) ^ 2 := sq_pos_of_ne_zero h0_ne
    rw [hquad]; nlinarith

end PairAndFinTwo

/-! ### Supremal $p$-Negative Type $\wp(X) \in [0, \infty]$ -/

section SupremalPNegativeType

/-- The supremal $p$-negative type $\wp(X) \in [0, \infty]$ of a pseudometric space $X$: the
supremum in $\mathbb{R}_{\ge 0}^\infty$ of all $p \ge 0$ such that $X$ has $p$-negative type. -/
noncomputable def supremalPNegativeType (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X})

/-- Definitional unfolding of `Metric.supremalPNegativeType`. -/
theorem supremalPNegativeType_def (X : Type*) [PseudoMetricSpace X] :
    supremalPNegativeType X =
      sSup (ENNReal.ofReal '' {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X}) := by rfl

/-- If $X$ has $p$-negative type, then $\mathrm{ofReal}(p) \le \wp(X)$. -/
theorem le_supremalPNegativeType_of_isPNegativeType {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : IsPNegativeType p X) : ENNReal.ofReal p ≤ supremalPNegativeType X := by
  rcases le_or_gt 0 p with hp | hp
  · exact le_sSup ⟨p, ⟨hp, h⟩, rfl⟩
  · simp [ENNReal.ofReal_of_nonpos hp.le]

/-- Above $\wp(X)$, the space $X$ fails to have $p$-negative type. -/
theorem not_isPNegativeType_of_supremalPNegativeType_lt {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (h : supremalPNegativeType X < ENNReal.ofReal p) : ¬ IsPNegativeType p X :=
  fun hp ↦ h.not_ge (le_supremalPNegativeType_of_isPNegativeType hp)

/-- The set of nonnegative $p$-negative-type exponents of $X$ is bounded above in $\mathbb{R}$ if
and only if $\wp(X) \neq \infty$. -/
theorem bddAbove_isPNegativeType_iff_ne_top {X : Type*} [PseudoMetricSpace X] :
    BddAbove {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} ↔ supremalPNegativeType X ≠ ⊤ := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hne ↦ ⟨(supremalPNegativeType X).toReal, fun p hp ↦ ?_⟩⟩
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top (sSup_le ?_)
    rintro _ ⟨p, hp, rfl⟩; exact ENNReal.ofReal_le_ofReal (hM hp)
  · exact (ENNReal.ofReal_le_iff_le_toReal hne).mp
      (le_supremalPNegativeType_of_isPNegativeType hp.2)

/-- `ENNReal.toReal (supremalPNegativeType X)` coincides with the real `sSup` of
$\{p \ge 0 \mid X \text{ has } p\text{-negative type}\}$ (both vanishing when $\wp(X) = \infty$).
-/
theorem toReal_supremalPNegativeType_eq_sSup (X : Type*) [PseudoMetricSpace X] :
    (supremalPNegativeType X).toReal = sSup {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} := by
  set S : Set ℝ := {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, isPNegativeType_zero X⟩
  by_cases htop : supremalPNegativeType X = ⊤
  · have hnbdd : ¬ BddAbove S := by rwa [bddAbove_isPNegativeType_iff_ne_top, not_not]
    rw [htop, ENNReal.toReal_top, Real.sSup_of_not_bddAbove hnbdd]
  · have hbdd : BddAbove S := bddAbove_isPNegativeType_iff_ne_top.mpr htop
    refine le_antisymm ?_ (csSup_le hS_ne fun p hp ↦ ?_)
    · have h0 : 0 ≤ sSup S := le_csSup hbdd ⟨le_rfl, isPNegativeType_zero X⟩
      have hle : supremalPNegativeType X ≤ ENNReal.ofReal (sSup S) := by
        refine sSup_le ?_; rintro _ ⟨p, hp, rfl⟩; exact ENNReal.ofReal_le_ofReal (le_csSup hbdd hp)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal h0)
    · exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_supremalPNegativeType_of_isPNegativeType hp.2)

/-- When $\wp(X) < \infty$, `ENNReal.ofReal (supremalPNegativeType X).toReal` recovers $\wp(X)$. -/
theorem ofReal_toReal_supremalPNegativeType {X : Type*} [PseudoMetricSpace X]
    (h : supremalPNegativeType X ≠ ⊤) :
    ENNReal.ofReal (supremalPNegativeType X).toReal = supremalPNegativeType X :=
  ENNReal.ofReal_toReal h

/-- Contravariant monotonicity of $\wp$ along isometric embeddings: if $X$ embeds isometrically
into $Y$, then $\wp(Y) \le \wp(X)$. -/
theorem _root_.Isometry.supremalPNegativeType_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    supremalPNegativeType Y ≤ supremalPNegativeType X := by
  refine sSup_le ?_; rintro _ ⟨p, ⟨hp, hY⟩, rfl⟩
  exact le_sSup ⟨p, ⟨hp, hf.isPNegativeType hY⟩, rfl⟩

/-- Isometric equivalences preserve the supremal $p$-negative type $\wp$. -/
theorem _root_.IsometryEquiv.supremalPNegativeType_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    supremalPNegativeType X = supremalPNegativeType Y :=
  le_antisymm e.symm.isometry.supremalPNegativeType_le e.isometry.supremalPNegativeType_le

/-- Every subsingleton pseudometric space has supremal $p$-negative type $\wp(X) = \infty$. -/
@[simp, grind =]
theorem supremalPNegativeType_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    supremalPNegativeType X = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      le_supremalPNegativeType_of_isPNegativeType (isPNegativeType_of_subsingleton (r : ℝ))

/-- Every finite metric space with at most $2$ points has supremal $p$-negative type
$\wp(X) = \infty$. -/
theorem supremalPNegativeType_of_card_le_two {X : Type*} [MetricSpace X] [Fintype X]
    (hX : Fintype.card X ≤ 2) : supremalPNegativeType X = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      le_supremalPNegativeType_of_isPNegativeType
        (isStrictPNegativeType_of_card_le_two hX (r : ℝ)).isPNegativeType

/-- `Fin 2` equipped with the $0$–$1$ discrete metric has supremal $p$-negative type
$\wp(\mathrm{Fin}\,2) = \infty$. -/
theorem supremalPNegativeType_fin_two :
    let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
    supremalPNegativeType (Fin 2) = ⊤ := by
  dsimp only; let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
  exact supremalPNegativeType_of_card_le_two (by simp)

end SupremalPNegativeType

end Metric
