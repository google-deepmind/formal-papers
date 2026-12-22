module

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality

/-!
# Coercive Variational Inequalities and Affine Subspace Strong Monotonicity

This module develops finite-dimensional coercive variational inequality existence on unbounded
closed convex domains, unconditional unique solvability for continuous strongly monotone operators
without Lipschitz assumptions, and the exact direction-subspace characterization of strong
monotonicity for affine operators on convex sets:

1. **Coercive Hartman–Stampacchia theorem on closed convex sets**: local-to-global convex segment
   lifting from truncated ball domains `K ∩ Metric.closedBall u₀ R` when a solution lies strictly
   inside the open ball (`isVariationalInequalitySol_of_inter_closedBall`), a priori norm-radius
   localization under exterior radial coercivity
   (`norm_sub_le_of_isVariationalInequalitySol_of_coercive_radius`), sphere-coercive existence in
   finite-dimensional real inner product spaces
   (`exists_isVariationalInequalitySol_of_sphere_coercive`,
   `exists_isVariationalInequalitySol_of_sphere_coercive_of_continuousOn`), and exterior
   radius-coercive existence (`exists_isVariationalInequalitySol_of_coercive_radius`).
2. **Unconditional unique solvability for continuous strongly monotone VIs**: every continuous
   `α`-strongly monotone (`0 < α`) operator on a nonempty closed convex subset of a
   finite-dimensional real inner product space admits a unique variational inequality solution
   (`existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`,
   `viSolSet_eq_singleton_of_continuousOn_stronglyMonotone`) without requiring Lipschitz
   continuity, with the a priori bound `‖yStar - u₀‖ ≤ ‖G u₀‖ / α` for all `u₀ ∈ K`
   (`norm_sub_le_div_of_isVariationalInequalitySol_of_stronglyMonotone`, valid in any real inner
   product space without continuity or finite-dimensionality), together with fixed-domain and
   moving-domain parametric extensions
   (`exists_isUniqueParametricVISol_of_continuousOn_stronglyMonotone`,
   `existsUnique_isParametricVISol_of_continuousOn_stronglyMonotone`,
   `forall_existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`,
   `existsUnique_forall_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`).
3. **Subspace characterization of affine strong monotonicity on convex sets**: in any real vector
   space, the direction subspace `(affineSpan ℝ K).direction` of a convex set `K` consists precisely
   of `0` together with positive scalings `t • (u - v)` (`0 < t`, `u, v ∈ K`)
   (`mem_direction_affineSpan_iff_exists_pos_smul_sub`). In finite-dimensional real inner product
   spaces, an affine operator `y ↦ L y + c` admits a modulus `0 < α` of strong monotonicity on a
   convex set `K` if and only if `L` is strictly positive definite on `(affineSpan ℝ K).direction`
   (`exists_pos_isStronglyMonotoneOperatorOn_affine_iff`,
   `exists_pos_isStronglyMonotoneOperatorOn_affine_iff_inner_right`), specializing to global
   positive definiteness when `affineSpan ℝ K = ⊤` or `(interior K).Nonempty` and to Euclidean
   matrix-vector operators `y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q`.
4. **Nontrivial separation witnesses**: on `EuclideanSpace ℝ (Fin 2)`, the cubic operator
   `planarCubic y = y + ‖y‖ ^ 2 • y` is continuous and `1`-strongly monotone on `Set.univ`, fails
   global `L`-Lipschitz continuity for every `L : ℝ≥0`, yet admits a unique variational inequality
   solution on `Set.univ`; on the two-link flow simplex
   `twoLinkSimplex = {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1}`, the symmetric indefinite matrix
   `twoLinkIndefiniteMatrix = Matrix.of ![![1, -2], ![-2, 1]]` satisfies
   `dotProduct ![1, 1] (twoLinkIndefiniteMatrix *ᵥ ![1, 1]) = -2 < 0` (failing monotonicity on
   `Set.univ`) while defining a `3`-strongly monotone operator on `twoLinkSimplex` with unique
   solution `(1 / 2, 1 / 2)`.

## Main declarations

- `GameTheory.isVariationalInequalitySol_of_inter_closedBall`,
  `GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_coercive_radius`,
  `GameTheory.norm_sub_le_div_of_isVariationalInequalitySol_of_stronglyMonotone`,
  `GameTheory.exists_isVariationalInequalitySol_of_sphere_coercive`,
  `GameTheory.exists_isVariationalInequalitySol_of_sphere_coercive_of_continuousOn`,
  `GameTheory.exists_isVariationalInequalitySol_of_coercive_radius`: local-to-global lifting and
  coercive Hartman–Stampacchia existence on closed convex sets.
- `GameTheory.existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`,
  `GameTheory.viSolSet_eq_singleton_of_continuousOn_stronglyMonotone`,
  `GameTheory.exists_isUniqueParametricVISol_of_continuousOn_stronglyMonotone`,
  `GameTheory.existsUnique_isParametricVISol_of_continuousOn_stronglyMonotone`,
  `GameTheory.forall_existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`,
  `GameTheory.existsUnique_forall_isVariationalInequalitySol_of_continuousOn_stronglyMonotone`:
  unconditional unique solvability for continuous strongly monotone VIs and parametric families.
- `GameTheory.mem_direction_affineSpan_iff_exists_pos_smul_sub`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_affine_iff`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_affine_iff_inner_right`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_affineSpan_eq_top`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_interior_nonempty`,
  `GameTheory.existsUnique_isVariationalInequalitySol_affine_of_direction_pos`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff_of_affineSpan_eq_top`,
  `GameTheory.exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff_of_interior_nonempty`,
  `GameTheory.existsUnique_isVariationalInequalitySol_mulVec_of_direction_pos`: exact affine
  direction-subspace characterization of strong monotonicity and Euclidean matrix specializations.
- `GameTheory.planarCubic`, `GameTheory.planarCubic_def`, `GameTheory.planarCubic_apply`,
  `GameTheory.planarCubic_zero`, `GameTheory.continuous_planarCubic`,
  `GameTheory.isStronglyMonotoneOperatorOn_planarCubic`,
  `GameTheory.not_lipschitzWith_planarCubic`,
  `GameTheory.not_lipschitzOnWith_univ_planarCubic`,
  `GameTheory.existsUnique_isVariationalInequalitySol_univ_planarCubic_sub`,
  `GameTheory.existsUnique_isVariationalInequalitySol_univ_planarCubic`,
  `GameTheory.twoLinkSimplex`, `GameTheory.twoLinkSimplex_def`,
  `GameTheory.mem_twoLinkSimplex_iff`, `GameTheory.nonempty_twoLinkSimplex`,
  `GameTheory.isClosed_twoLinkSimplex`, `GameTheory.convex_twoLinkSimplex`,
  `GameTheory.twoLinkIndefiniteMatrix`, `GameTheory.twoLinkIndefiniteMatrix_def`,
  `GameTheory.isSymm_twoLinkIndefiniteMatrix`,
  `GameTheory.dotProduct_ones_twoLinkIndefiniteMatrix`,
  `GameTheory.not_isMonotoneOperatorOn_univ_twoLinkIndefiniteMatrix`,
  `GameTheory.isStronglyMonotoneOperatorOn_twoLinkSimplex_twoLinkIndefiniteMatrix`,
  `GameTheory.isVariationalInequalitySol_twoLinkSimplex_twoLinkIndefiniteMatrix_iff`: concrete
  separation witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Louis Shuo Wang, *Introduction to Mathematical Programming with Equilibrium Constraints
  (MPECs) and Bilevel Optimization*, arXiv:2605.00386 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix NNReal

namespace GameTheory

/-! ### Coercive Hartman–Stampacchia Theorem on Unbounded Closed Convex Sets -/

section CoerciveLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local-to-global lifting for variational inequalities on convex sets: if `K` is convex and
`yStar` solves the truncated variational inequality on `K ∩ Metric.closedBall u₀ R` while lying
strictly inside the open ball (`‖yStar - u₀‖ < R`), then `yStar` solves `VI(K, G)` on all of `K`. -/
theorem isVariationalInequalitySol_of_inter_closedBall {K : Set E} (hconv : Convex ℝ K)
    {u₀ : E} {R : ℝ} {G : E → E} {yStar : E}
    (hy : IsVariationalInequalitySol (K ∩ Metric.closedBall u₀ R) G yStar)
    (hlt : ‖yStar - u₀‖ < R) :
    IsVariationalInequalitySol K G yStar := by
  refine ⟨hy.mem.1, fun v hv ↦ ?_⟩
  set δ := R - ‖yStar - u₀‖
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hden : 0 < ‖v - yStar‖ + 1 := by linarith [norm_nonneg (v - yStar)]
  set t := min (1 / 2 : ℝ) (δ / (‖v - yStar‖ + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hden)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_div : t ≤ δ / (‖v - yStar‖ + 1) := min_le_right _ _
  set z := (1 - t) • yStar + t • v
  have hzK : z ∈ K :=
    hconv hy.mem.1 hv (by linarith) ht_pos.le (sub_add_cancel 1 t)
  have hz_sub : z - yStar = t • (v - yStar) := by
    dsimp only [z]
    module
  have hz_ball : z ∈ Metric.closedBall u₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show z - u₀ = (z - yStar) + (yStar - u₀) by abel, hz_sub]
    have hmul : t * ‖v - yStar‖ ≤ δ := by
      have h1 : t * (‖v - yStar‖ + 1) ≤ δ := (le_div_iff₀ hden).mp ht_le_div
      linarith [ht_pos]
    calc ‖t • (v - yStar) + (yStar - u₀)‖
        ≤ ‖t • (v - yStar)‖ + ‖yStar - u₀‖ := norm_add_le _ _
      _ = t * ‖v - yStar‖ + ‖yStar - u₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ δ + ‖yStar - u₀‖ := by linarith
      _ = R := sub_add_cancel R ‖yStar - u₀‖
  have hvi := hy.inner_nonneg ⟨hzK, hz_ball⟩
  rw [hz_sub, real_inner_smul_right] at hvi
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi

/-- A priori norm-radius localization: if `u₀ ∈ K` and `0 < inner ℝ (G y) (y - u₀)` whenever
`y ∈ K` satisfies `R < ‖y - u₀‖`, then every solution `yStar` of `VI(K, G)` satisfies
`‖yStar - u₀‖ ≤ R`. -/
theorem norm_sub_le_of_isVariationalInequalitySol_of_coercive_radius {K : Set E} {u₀ : E}
    (hu₀ : u₀ ∈ K) {R : ℝ} {G : E → E}
    (hcoerc : ∀ y ∈ K, R < ‖y - u₀‖ → 0 < inner ℝ (G y) (y - u₀)) {yStar : E}
    (hy : IsVariationalInequalitySol K G yStar) :
    ‖yStar - u₀‖ ≤ R := by
  by_contra! hgt
  have hpos := hcoerc yStar hy.mem hgt
  have hnonneg := hy.inner_nonneg hu₀
  rw [show u₀ - yStar = -(yStar - u₀) by abel, inner_neg_right] at hnonneg
  linarith

private lemma inner_pos_of_stronglyMonotone_of_div_lt {K : Set E} {α : ℝ} (hα : 0 < α)
    {G : E → E} (hstrong : IsStronglyMonotoneOperatorOn K α G) {u₀ : E} (hu₀ : u₀ ∈ K)
    {y : E} (hy : y ∈ K) (hgt : ‖G u₀‖ / α < ‖y - u₀‖) :
    0 < inner ℝ (G y) (y - u₀) := by
  have hR : 0 ≤ ‖G u₀‖ / α := div_nonneg (norm_nonneg _) hα.le
  have hd_pos : 0 < ‖y - u₀‖ := lt_of_le_of_lt hR hgt
  have hgt_mul : ‖G u₀‖ < α * ‖y - u₀‖ := by
    have h1 := (div_lt_iff₀ hα).mp hgt
    linarith
  have hstr := hstrong y hy u₀ hu₀
  rw [inner_sub_left] at hstr
  have hcs : -inner ℝ (G u₀) (y - u₀) ≤ ‖G u₀‖ * ‖y - u₀‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-G u₀) (y - u₀)
  have hprod : 0 < (α * ‖y - u₀‖ - ‖G u₀‖) * ‖y - u₀‖ :=
    mul_pos (sub_pos.mpr hgt_mul) hd_pos
  nlinarith

/-- A priori norm bound for strongly monotone variational inequalities: if `G` is `α`-strongly
monotone on `K` with `0 < α`, `u₀ ∈ K`, and `yStar` solves `VI(K, G)`, then
`‖yStar - u₀‖ ≤ ‖G u₀‖ / α`. -/
theorem norm_sub_le_div_of_isVariationalInequalitySol_of_stronglyMonotone {K : Set E} {u₀ : E}
    (hu₀ : u₀ ∈ K) {α : ℝ} (hα : 0 < α) {G : E → E}
    (hstrong : IsStronglyMonotoneOperatorOn K α G) {yStar : E}
    (hy : IsVariationalInequalitySol K G yStar) :
    ‖yStar - u₀‖ ≤ ‖G u₀‖ / α :=
  norm_sub_le_of_isVariationalInequalitySol_of_coercive_radius hu₀
    (fun _ hyK hgt ↦ inner_pos_of_stronglyMonotone_of_div_lt hα hstrong hu₀ hyK hgt) hy

end CoerciveLocalization

section CoerciveHartmanStampacchia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Coercive Hartman–Stampacchia theorem (sphere coercivity)**: if `K` is a closed convex subset
of a finite-dimensional real inner product space `E`, `u₀ ∈ K`, `0 < R`, `G : E → E` is continuous
on `K ∩ Metric.closedBall u₀ R`, and `0 < inner ℝ (G y) (y - u₀)` for every `y ∈ K` with
`‖y - u₀‖ = R`, then there exists `yStar` solving `VI(K, G)` with `‖yStar - u₀‖ < R`. -/
theorem exists_isVariationalInequalitySol_of_sphere_coercive {K : Set E} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {u₀ : E} (hu₀ : u₀ ∈ K) {R : ℝ} (hR : 0 < R) {G : E → E}
    (hG : ContinuousOn G (K ∩ Metric.closedBall u₀ R))
    (hcoerc : ∀ y ∈ K, ‖y - u₀‖ = R → 0 < inner ℝ (G y) (y - u₀)) :
    ∃ yStar, IsVariationalInequalitySol K G yStar ∧ ‖yStar - u₀‖ < R := by
  have hu₀_mem : u₀ ∈ K ∩ Metric.closedBall u₀ R := ⟨hu₀, Metric.mem_closedBall_self hR.le⟩
  have hcomp : IsCompact (K ∩ Metric.closedBall u₀ R) :=
    (isCompact_closedBall u₀ R).inter_left hclosed
  have hconv_inter : Convex ℝ (K ∩ Metric.closedBall u₀ R) :=
    hconv.inter (convex_closedBall u₀ R)
  obtain ⟨yStar, hyStar⟩ :=
    exists_isVariationalInequalitySol_of_compact_convex ⟨u₀, hu₀_mem⟩ hcomp hconv_inter hG
  have hle : ‖yStar - u₀‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hyStar.mem.2
  have hne : ‖yStar - u₀‖ ≠ R := by
    intro heq
    have hpos := hcoerc yStar hyStar.mem.1 heq
    have hnonneg := hyStar.inner_nonneg hu₀_mem
    rw [show u₀ - yStar = -(yStar - u₀) by abel, inner_neg_right] at hnonneg
    linarith
  have hlt : ‖yStar - u₀‖ < R := lt_of_le_of_ne hle hne
  exact ⟨yStar, isVariationalInequalitySol_of_inter_closedBall hconv hyStar hlt, hlt⟩

/-- Sphere-coercive Hartman–Stampacchia existence under continuity of `G` on `K`. -/
theorem exists_isVariationalInequalitySol_of_sphere_coercive_of_continuousOn {K : Set E}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {u₀ : E} (hu₀ : u₀ ∈ K) {R : ℝ} (hR : 0 < R)
    {G : E → E} (hG : ContinuousOn G K)
    (hcoerc : ∀ y ∈ K, ‖y - u₀‖ = R → 0 < inner ℝ (G y) (y - u₀)) :
    ∃ yStar, IsVariationalInequalitySol K G yStar ∧ ‖yStar - u₀‖ < R :=
  exists_isVariationalInequalitySol_of_sphere_coercive hclosed hconv hu₀ hR
    (hG.mono Set.inter_subset_left) hcoerc

/-- **Coercive Hartman–Stampacchia theorem (exterior radius coercivity)**: if `K` is a closed convex
subset of a finite-dimensional real inner product space `E`, `u₀ ∈ K`, `0 ≤ R`, `G : E → E` is
continuous on `K`, and `0 < inner ℝ (G y) (y - u₀)` whenever `y ∈ K` satisfies `R < ‖y - u₀‖`, then
there exists `yStar` solving `VI(K, G)` with `‖yStar - u₀‖ ≤ R`. -/
theorem exists_isVariationalInequalitySol_of_coercive_radius {K : Set E} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {u₀ : E} (hu₀ : u₀ ∈ K) {R : ℝ} (hR : 0 ≤ R) {G : E → E}
    (hG : ContinuousOn G K)
    (hcoerc : ∀ y ∈ K, R < ‖y - u₀‖ → 0 < inner ℝ (G y) (y - u₀)) :
    ∃ yStar, IsVariationalInequalitySol K G yStar ∧ ‖yStar - u₀‖ ≤ R := by
  have hR1 : 0 < R + 1 := by linarith
  obtain ⟨yStar, hyStar, -⟩ :=
    exists_isVariationalInequalitySol_of_sphere_coercive_of_continuousOn hclosed hconv hu₀ hR1 hG
      fun y hy heq ↦ hcoerc y hy (by linarith)
  exact ⟨yStar, hyStar,
    norm_sub_le_of_isVariationalInequalitySol_of_coercive_radius hu₀ hcoerc hyStar⟩

end CoerciveHartmanStampacchia

/-! ### Unconditional Unique Solvability for Continuous Strongly Monotone VIs -/

section ContinuousStronglyMonotoneVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unconditional unique solvability for continuous strongly monotone VIs**: in any
finite-dimensional real inner product space `E`, if `K` is nonempty, closed, and convex, `0 < α`,
`G : E → E` is continuous on `K`, and `G` is `α`-strongly monotone on `K`, then `VI(K, G)` admits a
unique solution (without any Lipschitz continuity assumption on `G`). -/
theorem existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone {K : Set E}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α)
    {G : E → E} (hG : ContinuousOn G K) (hstrong : IsStronglyMonotoneOperatorOn K α G) :
    ∃! yStar, IsVariationalInequalitySol K G yStar := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨yStar, hyStar, -⟩ :=
    exists_isVariationalInequalitySol_of_coercive_radius hclosed hconv hu₀
      (div_nonneg (norm_nonneg (G u₀)) hα.le) hG
      (fun _ hy hgt ↦ inner_pos_of_stronglyMonotone_of_div_lt hα hstrong hu₀ hy hgt)
  exact ⟨yStar, hyStar, fun z hz ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      (hstrong.isStrictlyMonotoneOperatorOn hα) hz hyStar⟩

/-- Under `ContinuousOn G K` and `IsStronglyMonotoneOperatorOn K α G` (`0 < α`) on a nonempty closed
convex subset `K` of a finite-dimensional real inner product space, `viSolSet K G` is a singleton
`{yStar}`. -/
theorem viSolSet_eq_singleton_of_continuousOn_stronglyMonotone {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α) {G : E → E}
    (hG : ContinuousOn G K) (hstrong : IsStronglyMonotoneOperatorOn K α G) :
    ∃ yStar, viSolSet K G = {yStar} := by
  obtain ⟨yStar, hy, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne hclosed hconv hα
      hG hstrong
  exact ⟨yStar, viSolSet_eq_singleton_iff.mpr ⟨hy, huniq⟩⟩

/-- Existence of a unique parametric VI solution map `IsUniqueParametricVISol K F yStar` on a
nonempty closed convex subset `K` of finite-dimensional `E` when every `F x` is continuous and
strongly monotone on `K` (allowing `x`-dependent strong monotonicity moduli `0 < α_x`). -/
theorem exists_isUniqueParametricVISol_of_continuousOn_stronglyMonotone {X : Type*} {K : Set E}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) {F : X → E → E}
    (hcont : ∀ x, ContinuousOn (F x) K)
    (hstrong : ∀ x, ∃ α > 0, IsStronglyMonotoneOperatorOn K α (F x)) :
    ∃ yStar : X → E, IsUniqueParametricVISol K F yStar := by
  rw [isUniqueParametricVISol_iff_existsUnique]
  intro x
  obtain ⟨α, hα, hstr⟩ := hstrong x
  exact existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne hclosed hconv
    hα (hcont x) hstr

/-- Unique existence of a parametric VI solution map `yStar : X → E` on a fixed nonempty closed
convex subset `K` of finite-dimensional `E` when each `F x` is continuous and strongly monotone on
`K` (without Lipschitz hypotheses). -/
theorem existsUnique_isParametricVISol_of_continuousOn_stronglyMonotone {X : Type*} {K : Set E}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) {F : X → E → E}
    (hcont : ∀ x, ContinuousOn (F x) K)
    (hstrong : ∀ x, ∃ α > 0, IsStronglyMonotoneOperatorOn K α (F x)) :
    ∃! yStar : X → E, IsParametricVISol K F yStar :=
  exists_isUniqueParametricVISol_iff_existsUnique_isParametricVISol.mp
    (exists_isUniqueParametricVISol_of_continuousOn_stronglyMonotone hne hclosed hconv hcont
      hstrong)

/-- Pointwise unique solvability for a moving closed convex feasible set `C : X → Set E` and
parametric operator `F : X → E → E` in finite-dimensional `E` under continuity and pointwise strong
monotonicity. -/
theorem forall_existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone
    {X : Type*} {C : X → Set E} (hne : ∀ x, (C x).Nonempty) (hclosed : ∀ x, IsClosed (C x))
    (hconv : ∀ x, Convex ℝ (C x)) {F : X → E → E} (hcont : ∀ x, ContinuousOn (F x) (C x))
    (hstrong : ∀ x, ∃ α > 0, IsStronglyMonotoneOperatorOn (C x) α (F x)) (x : X) :
    ∃! y, IsVariationalInequalitySol (C x) (F x) y := by
  obtain ⟨α, hα, hstr⟩ := hstrong x
  exact existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone (hne x)
    (hclosed x) (hconv x) hα (hcont x) hstr

/-- Unique selection map `yStar : X → E` solving the moving-set parametric variational inequality
`VI(C x, F x)` for every `x : X` in finite-dimensional `E` under continuity and pointwise strong
monotonicity. -/
theorem existsUnique_forall_isVariationalInequalitySol_of_continuousOn_stronglyMonotone
    {X : Type*} {C : X → Set E} (hne : ∀ x, (C x).Nonempty) (hclosed : ∀ x, IsClosed (C x))
    (hconv : ∀ x, Convex ℝ (C x)) {F : X → E → E} (hcont : ∀ x, ContinuousOn (F x) (C x))
    (hstrong : ∀ x, ∃ α > 0, IsStronglyMonotoneOperatorOn (C x) α (F x)) :
    ∃! yStar : X → E, ∀ x, IsVariationalInequalitySol (C x) (F x) (yStar x) := by
  have hall := fun x ↦
    forall_existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne hclosed
      hconv hcont hstrong x
  exact ⟨fun x ↦ (hall x).choose, fun x ↦ (hall x).choose_spec.1,
    fun yAlt hyAlt ↦ funext fun x ↦ (hall x).choose_spec.2 (yAlt x) (hyAlt x)⟩

end ContinuousStronglyMonotoneVI

/-! ### Subspace Characterization of Affine Strong Monotonicity on Convex Sets -/

section AffineDirectionVectorSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In any real vector space `V`, for a convex subset `K : Set V`, a vector `w : V` belongs to the
direction subspace `(affineSpan ℝ K).direction` if and only if either `w = 0` or `w = t • (u - v)`
for some `0 < t` and `u, v ∈ K`. -/
theorem mem_direction_affineSpan_iff_exists_pos_smul_sub {K : Set V} (hK : Convex ℝ K) {w : V} :
    w ∈ (affineSpan ℝ K).direction ↔
      (w = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ u ∈ K, ∃ v ∈ K, w = t • (u - v)) := by
  rw [direction_affineSpan]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · let S : Submodule ℝ V :=
      { carrier := {z : V | z = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ u ∈ K, ∃ v ∈ K, z = t • (u - v)}
        zero_mem' := Or.inl rfl
        add_mem' := by
          intro x y hx hy
          rcases hx with rfl | ⟨t₁, ht₁, u₁, hu₁, v₁, hv₁, rfl⟩
          · simpa only [zero_add] using hy
          · rcases hy with rfl | ⟨t₂, ht₂, u₂, hu₂, v₂, hv₂, rfl⟩
            · exact Or.inr ⟨t₁, ht₁, u₁, hu₁, v₁, hv₁, by simp only [add_zero]⟩
            · set T := t₁ + t₂
              have hT : 0 < T := add_pos ht₁ ht₂
              have ha : 0 ≤ t₁ / T := div_nonneg ht₁.le hT.le
              have hb : 0 ≤ t₂ / T := div_nonneg ht₂.le hT.le
              have hab : t₁ / T + t₂ / T = 1 := by rw [← add_div, div_self hT.ne']
              refine Or.inr ⟨T, hT, (t₁ / T) • u₁ + (t₂ / T) • u₂, hK hu₁ hu₂ ha hb hab,
                (t₁ / T) • v₁ + (t₂ / T) • v₂, hK hv₁ hv₂ ha hb hab, ?_⟩
              have hTa : t₁ = T * (t₁ / T) := (mul_div_cancel₀ t₁ hT.ne').symm
              have hTb : t₂ = T * (t₂ / T) := (mul_div_cancel₀ t₂ hT.ne').symm
              calc t₁ • (u₁ - v₁) + t₂ • (u₂ - v₂)
                  = (T * (t₁ / T)) • (u₁ - v₁) + (T * (t₂ / T)) • (u₂ - v₂) := by
                    rw [← hTa, ← hTb]
                _ = T • ((t₁ / T) • u₁ + (t₂ / T) • u₂ - ((t₁ / T) • v₁ + (t₂ / T) • v₂)) := by
                    module
        smul_mem' := by
          intro c x hx
          rcases hx with rfl | ⟨t, ht, u, hu, v, hv, rfl⟩
          · exact Or.inl (smul_zero c)
          · rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
            · refine Or.inr ⟨(-c) * t, mul_pos (neg_pos.mpr hc_neg) ht, v, hv, u, hu, ?_⟩
              module
            · exact Or.inl (zero_smul ℝ _)
            · exact Or.inr ⟨c * t, mul_pos hc_pos ht, u, hu, v, hv, smul_smul c t (u - v)⟩ }
    have hle : vectorSpan ℝ K ≤ S := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨u, hu, v, hv, rfl⟩
      exact Or.inr ⟨1, one_pos, u, hu, v, hv, (one_smul ℝ (u - v)).symm⟩
    exact hle hw
  · rintro (rfl | ⟨t, -, u, hu, v, hv, rfl⟩)
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ hu hv)

end AffineDirectionVectorSpace

section FiniteDimensionalAffineStrongMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Subspace characterization of affine strong monotonicity**: in a finite-dimensional real inner
product space `E`, for any convex set `K`, linear map `L : E →ₗ[ℝ] E`, and translation `c : E`, the
affine operator `y ↦ L y + c` is `α`-strongly monotone on `K` for some `0 < α` if and only if
`0 < inner ℝ (L w) w` for every nonzero `w ∈ (affineSpan ℝ K).direction`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_affine_iff {K : Set E} (hK : Convex ℝ K)
    (L : E →ₗ[ℝ] E) (c : E) :
    (∃ α : ℝ, 0 < α ∧ IsStronglyMonotoneOperatorOn K α (fun y ↦ L y + c)) ↔
      ∀ w ∈ (affineSpan ℝ K).direction, w ≠ 0 → 0 < inner ℝ (L w) w := by
  refine ⟨fun ⟨α, hα, hstrong⟩ w hw hw_ne ↦ ?_, fun hpos ↦ ?_⟩
  · rcases (mem_direction_affineSpan_iff_exists_pos_smul_sub hK).mp hw with
      rfl | ⟨t, ht, u, hu, v, hv, rfl⟩
    · exact absurd rfl hw_ne
    · have huv_ne : u - v ≠ 0 := fun h0 ↦ hw_ne (by simp [h0])
      have hstr := hstrong u hu v hv
      rw [show (L u + c) - (L v + c) = L (u - v) by rw [map_sub]; abel] at hstr
      have huv_pos : 0 < inner ℝ (L (u - v)) (u - v) :=
        lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr huv_ne))) hstr
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      exact mul_pos ht (mul_pos ht huv_pos)
  · let W : Submodule ℝ E := (affineSpan ℝ K).direction
    let S : Set E := (W : Set E) ∩ Metric.sphere 0 1
    by_cases hS : S.Nonempty
    · have hcomp : IsCompact S :=
        (isCompact_sphere (0 : E) 1).inter_left W.isClosed_of_finiteDimensional
      have hq_cont : Continuous (fun w : E ↦ inner ℝ (L w) w) :=
        L.continuous_of_finiteDimensional.inner continuous_id
      obtain ⟨w₀, hw₀S, hw₀_min⟩ := hcomp.exists_isMinOn hS hq_cont.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀S.2
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
      refine ⟨inner ℝ (L w₀) w₀, hpos w₀ hw₀S.1 hw₀_ne, fun u hu v hv ↦ ?_⟩
      rw [show (L u + c) - (L v + c) = L (u - v) by rw [map_sub]; abel]
      set d := u - v
      rcases eq_or_ne d 0 with hd0 | hd_ne
      · simp [hd0]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hdW : d ∈ W := by
          rw [show W = vectorSpan ℝ K from direction_affineSpan ℝ K]
          exact vsub_mem_vectorSpan ℝ hu hv
        set e := (‖d‖⁻¹) • d
        have heS : e ∈ S := by
          refine ⟨W.smul_mem ‖d‖⁻¹ hdW, ?_⟩
          simp only [e, mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
        have hmin : inner ℝ (L w₀) w₀ ≤ inner ℝ (L e) e := isMinOn_iff.mp hw₀_min e heS
        have heval : inner ℝ (L e) e = (‖d‖ ^ 2)⁻¹ * inner ℝ (L d) d := by
          dsimp only [e]
          rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow]
        rw [heval] at hmin
        have hd2_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
        calc inner ℝ (L w₀) w₀ * ‖d‖ ^ 2
            ≤ ((‖d‖ ^ 2)⁻¹ * inner ℝ (L d) d) * ‖d‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin hd2_pos.le
          _ = inner ℝ (L d) d := by field_simp [hd2_pos.ne']
    · refine ⟨1, one_pos, fun u hu v hv ↦ ?_⟩
      have huv_zero : u - v = 0 := by
        by_contra huv_ne
        have hd_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr huv_ne
        have hdW : u - v ∈ W := by
          rw [show W = vectorSpan ℝ K from direction_affineSpan ℝ K]
          exact vsub_mem_vectorSpan ℝ hu hv
        refine hS ⟨(‖u - v‖⁻¹) • (u - v), W.smul_mem ‖u - v‖⁻¹ hdW, ?_⟩
        simp only [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
      rw [show (L u + c) - (L v + c) = L (u - v) by rw [map_sub]; abel, huv_zero]
      simp

/-- Symmetric inner-product variant of `exists_pos_isStronglyMonotoneOperatorOn_affine_iff` written
with `inner ℝ w (L w)`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_affine_iff_inner_right {K : Set E}
    (hK : Convex ℝ K) (L : E →ₗ[ℝ] E) (c : E) :
    (∃ α : ℝ, 0 < α ∧ IsStronglyMonotoneOperatorOn K α (fun y ↦ L y + c)) ↔
      ∀ w ∈ (affineSpan ℝ K).direction, w ≠ 0 → 0 < inner ℝ w (L w) := by
  rw [exists_pos_isStronglyMonotoneOperatorOn_affine_iff hK]
  exact forall₂_congr fun w _ ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- When a convex set `K` spans the entire ambient space (`affineSpan ℝ K = ⊤`), `y ↦ L y + c` is
`α`-strongly monotone on `K` for some `0 < α` if and only if `0 < inner ℝ (L w) w` for every
`w ≠ 0` in `E`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_affineSpan_eq_top {K : Set E}
    (hK : Convex ℝ K) (hspan : affineSpan ℝ K = ⊤) (L : E →ₗ[ℝ] E) (c : E) :
    (∃ α : ℝ, 0 < α ∧ IsStronglyMonotoneOperatorOn K α (fun y ↦ L y + c)) ↔
      ∀ w : E, w ≠ 0 → 0 < inner ℝ (L w) w := by
  rw [exists_pos_isStronglyMonotoneOperatorOn_affine_iff hK, hspan, AffineSubspace.direction_top]
  simp

/-- When `K : Set E` has nonempty interior (`(interior K).Nonempty`), `y ↦ L y + c` is `α`-strongly
monotone on `K` for some `0 < α` if and only if `0 < inner ℝ (L w) w` for every `w ≠ 0` in `E`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_interior_nonempty {K : Set E}
    (hint : (interior K).Nonempty) (L : E →ₗ[ℝ] E) (c : E) :
    (∃ α : ℝ, 0 < α ∧ IsStronglyMonotoneOperatorOn K α (fun y ↦ L y + c)) ↔
      ∀ w : E, w ≠ 0 → 0 < inner ℝ (L w) w := by
  refine ⟨fun ⟨α, hα, hstrong⟩ w hw_ne ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set t := r / (2 * ‖w‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hw_pos)
    have hx₀K : x₀ ∈ K := hball (Metric.mem_ball_self hr)
    have huK : x₀ + t • w ∈ K := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have htw : t * ‖w‖ = r / 2 := by
        dsimp only [t]
        field_simp [hw_pos.ne']
      linarith
    have hstr := hstrong (x₀ + t • w) huK x₀ hx₀K
    have hsub : (x₀ + t • w) - x₀ = t • w := add_sub_cancel_left x₀ (t • w)
    rw [show (L (x₀ + t • w) + c) - (L x₀ + c) = L ((x₀ + t • w) - x₀) by rw [map_sub]; abel,
      hsub, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hstr
    have hlhs : 0 < α * (t * ‖w‖) ^ 2 := mul_pos hα (sq_pos_of_pos (mul_pos ht_pos hw_pos))
    have hmul : 0 < t * (t * inner ℝ (L w) w) := lt_of_lt_of_le hlhs hstr
    exact (mul_pos_iff_of_pos_left ht_pos).mp ((mul_pos_iff_of_pos_left ht_pos).mp hmul)
  · have hspan_univ : affineSpan ℝ (Set.univ : Set E) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ subset_affineSpan ℝ _ (Set.mem_univ x)
    obtain ⟨α, hα, hstrong_univ⟩ :=
      (exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_affineSpan_eq_top convex_univ
        hspan_univ L c).mpr hpos
    exact ⟨α, hα, fun x _ y _ ↦ hstrong_univ x (Set.mem_univ x) y (Set.mem_univ y)⟩

/-- Unique solvability of a finite-dimensional affine variational inequality `VI(K, y ↦ L y + c)` on
a nonempty closed convex set `K` whenever `0 < inner ℝ (L w) w` for every nonzero
`w ∈ (affineSpan ℝ K).direction`. -/
theorem existsUnique_isVariationalInequalitySol_affine_of_direction_pos {K : Set E}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) (L : E →ₗ[ℝ] E) (c : E)
    (hpos : ∀ w ∈ (affineSpan ℝ K).direction, w ≠ 0 → 0 < inner ℝ (L w) w) :
    ∃! yStar, IsVariationalInequalitySol K (fun y ↦ L y + c) yStar := by
  obtain ⟨α, hα, hstrong⟩ :=
    (exists_pos_isStronglyMonotoneOperatorOn_affine_iff hconv L c).mpr hpos
  have hcont : ContinuousOn (fun y ↦ L y + c) K :=
    (L.continuous_of_finiteDimensional.add continuous_const).continuousOn
  exact existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone hne hclosed hconv
    hα hcont hstrong

end FiniteDimensionalAffineStrongMonotonicity

section EuclideanMatrixAffine

variable {ι : Type*} [Fintype ι]

private def mulVecLinearMap (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun y := WithLp.toLp 2 (M *ᵥ WithLp.ofLp y)
  map_add' x y := by
    ext i
    exact congrFun (Matrix.mulVec_add M (WithLp.ofLp x) (WithLp.ofLp y)) i
  map_smul' r x := by
    ext i
    exact congrFun (Matrix.mulVec_smul M r (WithLp.ofLp x)) i

private lemma mulVecLinearMap_apply (M : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    mulVecLinearMap M y = WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) :=
  rfl

private lemma inner_toLp_mulVec_eq_dotProduct (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    inner ℝ (WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)) w =
      dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ ((M *ᵥ WithLp.ofLp w) i) (w i) = w i * (M *ᵥ WithLp.ofLp w) i
  simp only [RCLike.inner_apply, conj_trivial]

/-- **Euclidean matrix subspace strong monotonicity characterization**: on `EuclideanSpace ℝ ι`
(`[Fintype ι]`), for any convex set `K`, matrix `M : Matrix ι ι ℝ`, and vector
`q : EuclideanSpace ℝ ι`, the affine operator `y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q` is
`α`-strongly monotone on `K` for some `0 < α` if and only if
`0 < dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w)` for every nonzero
`w ∈ (affineSpan ℝ K).direction`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff {K : Set (EuclideanSpace ℝ ι)}
    (hK : Convex ℝ K) (M : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    (∃ α : ℝ, 0 < α ∧
        IsStronglyMonotoneOperatorOn K α (fun y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q)) ↔
      ∀ w ∈ (affineSpan ℝ K).direction, w ≠ 0 →
        0 < dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w) := by
  simpa only [mulVecLinearMap_apply, inner_toLp_mulVec_eq_dotProduct] using
    exists_pos_isStronglyMonotoneOperatorOn_affine_iff hK (mulVecLinearMap M) q

/-- Full-affine-span specialization of `exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff_of_affineSpan_eq_top
    {K : Set (EuclideanSpace ℝ ι)} (hK : Convex ℝ K) (hspan : affineSpan ℝ K = ⊤)
    (M : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    (∃ α : ℝ, 0 < α ∧
        IsStronglyMonotoneOperatorOn K α (fun y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q)) ↔
      ∀ w : EuclideanSpace ℝ ι, w ≠ 0 →
        0 < dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w) := by
  simpa only [mulVecLinearMap_apply, inner_toLp_mulVec_eq_dotProduct] using
    exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_affineSpan_eq_top hK hspan
      (mulVecLinearMap M) q

/-- Nonempty-interior specialization of `exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff`. -/
theorem exists_pos_isStronglyMonotoneOperatorOn_mulVec_iff_of_interior_nonempty
    {K : Set (EuclideanSpace ℝ ι)} (hint : (interior K).Nonempty) (M : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) :
    (∃ α : ℝ, 0 < α ∧
        IsStronglyMonotoneOperatorOn K α (fun y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q)) ↔
      ∀ w : EuclideanSpace ℝ ι, w ≠ 0 →
        0 < dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w) := by
  simpa only [mulVecLinearMap_apply, inner_toLp_mulVec_eq_dotProduct] using
    exists_pos_isStronglyMonotoneOperatorOn_affine_iff_of_interior_nonempty hint
      (mulVecLinearMap M) q

/-- Unique solvability of the Euclidean affine matrix VI
`VI(K, y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q)` on a nonempty closed convex set `K` whenever
`M` is strictly positive definite on `(affineSpan ℝ K).direction`. -/
theorem existsUnique_isVariationalInequalitySol_mulVec_of_direction_pos
    {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (M : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι)
    (hpos : ∀ w ∈ (affineSpan ℝ K).direction, w ≠ 0 →
      0 < dotProduct (WithLp.ofLp w) (M *ᵥ WithLp.ofLp w)) :
    ∃! yStar,
      IsVariationalInequalitySol K (fun y ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) + q) yStar := by
  simpa only [mulVecLinearMap_apply] using
    existsUnique_isVariationalInequalitySol_affine_of_direction_pos hne hclosed hconv
      (mulVecLinearMap M) q fun w hw hw_ne ↦ by
        rw [mulVecLinearMap_apply, inner_toLp_mulVec_eq_dotProduct]
        exact hpos w hw hw_ne

end EuclideanMatrixAffine

/-! ### Concrete Separation Witnesses -/

section SeparationWitnesses

/-- The cubic operator `y ↦ y + ‖y‖ ^ 2 • y` on `EuclideanSpace ℝ (Fin 2)`, which is continuous and
`1`-strongly monotone on `Set.univ` yet not globally Lipschitz for any constant. -/
@[expose]
noncomputable def planarCubic (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  y + ‖y‖ ^ 2 • y

/-- Definitional equality for `GameTheory.planarCubic`. -/
theorem planarCubic_def (y : EuclideanSpace ℝ (Fin 2)) :
    planarCubic y = y + ‖y‖ ^ 2 • y :=
  rfl

@[simp, grind =]
theorem planarCubic_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarCubic y i = y i + ‖y‖ ^ 2 * y i :=
  rfl

@[simp]
theorem planarCubic_zero : planarCubic 0 = 0 := by
  simp [planarCubic]

/-- Continuity of `GameTheory.planarCubic` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarCubic : Continuous planarCubic :=
  continuous_id.add ((continuous_norm.pow 2).smul continuous_id)

/-- `GameTheory.planarCubic` is `1`-strongly monotone on every subset `K` of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isStronglyMonotoneOperatorOn_planarCubic (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStronglyMonotoneOperatorOn K 1 planarCubic := by
  intro x _ y _
  have hsplit : planarCubic x - planarCubic y = (x - y) + (‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y) := by
    simp only [planarCubic]
    abel
  rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, one_mul]
  have hcub : 0 ≤ inner ℝ (‖x‖ ^ 2 • x - ‖y‖ ^ 2 • y) (x - y) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hmul : (‖x‖ ^ 2 + ‖y‖ ^ 2) * inner ℝ x y ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hfac : ‖x‖ ^ 2 * ‖x‖ ^ 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 * ‖y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) := by ring
    have hnonneg : 0 ≤ (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  linarith

/-- `GameTheory.planarCubic` is not globally `L`-Lipschitz for any `L : ℝ≥0`. -/
theorem not_lipschitzWith_planarCubic (L : ℝ≥0) : ¬ LipschitzWith L planarCubic := by
  intro hlip
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set r : ℝ := (L : ℝ) + 1
  have hr_pos : 0 < r := by positivity
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hlip) (r • e₀) 0
  rw [planarCubic_zero, dist_zero_right, dist_zero_right] at hdist
  have hnorm_re : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
  have hnorm_cub : ‖planarCubic (r • e₀)‖ = r + r ^ 3 := by
    have hval : planarCubic (r • e₀) = (r + r ^ 3) • e₀ := by
      rw [planarCubic_def, hnorm_re]
      module
    rw [hval, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  rw [hnorm_cub, hnorm_re] at hdist
  have hL_eq : (L : ℝ) = r - 1 := by dsimp only [r]; ring
  rw [hL_eq] at hdist
  nlinarith [sq_nonneg r]

/-- `GameTheory.planarCubic` is not `L`-Lipschitz on `Set.univ` for any `L : ℝ≥0`. -/
theorem not_lipschitzOnWith_univ_planarCubic (L : ℝ≥0) :
    ¬ LipschitzOnWith L planarCubic Set.univ :=
  fun h ↦ not_lipschitzWith_planarCubic L (lipschitzOnWith_univ.mp h)

/-- Despite failing global Lipschitz continuity, for every target `c : EuclideanSpace ℝ (Fin 2)` the
shifted cubic operator `y ↦ planarCubic y - c` admits a unique variational inequality solution on
`Set.univ`. -/
theorem existsUnique_isVariationalInequalitySol_univ_planarCubic_sub
    (c : EuclideanSpace ℝ (Fin 2)) :
    ∃! yStar, IsVariationalInequalitySol Set.univ (fun y ↦ planarCubic y - c) yStar := by
  refine existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone
    ⟨0, Set.mem_univ 0⟩ isClosed_univ convex_univ one_pos
    (continuous_planarCubic.sub continuous_const).continuousOn fun x hx y hy ↦ ?_
  rw [show (planarCubic x - c) - (planarCubic y - c) = planarCubic x - planarCubic y by abel]
  exact isStronglyMonotoneOperatorOn_planarCubic Set.univ x hx y hy

/-- `GameTheory.planarCubic` admits a unique variational inequality solution on `Set.univ`. -/
theorem existsUnique_isVariationalInequalitySol_univ_planarCubic :
    ∃! yStar, IsVariationalInequalitySol Set.univ planarCubic yStar := by
  simpa only [sub_zero] using existsUnique_isVariationalInequalitySol_univ_planarCubic_sub 0

/-- Two-link unit flow simplex `{y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def twoLinkSimplex : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1}

/-- Definitional equality for `GameTheory.twoLinkSimplex`. -/
theorem twoLinkSimplex_def :
    twoLinkSimplex = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1} :=
  rfl

@[simp, grind =]
theorem mem_twoLinkSimplex_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ twoLinkSimplex ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 :=
  Iff.rfl

/-- `GameTheory.twoLinkSimplex` is nonempty. -/
theorem nonempty_twoLinkSimplex : twoLinkSimplex.Nonempty :=
  ⟨WithLp.toLp 2 ![1, 0], by norm_num [twoLinkSimplex]⟩

/-- `GameTheory.twoLinkSimplex` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_twoLinkSimplex : IsClosed twoLinkSimplex := by
  have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_le continuous_const hc0).inter <|
    (isClosed_le continuous_const hc1).inter (isClosed_eq (hc0.add hc1) continuous_const)

/-- `GameTheory.twoLinkSimplex` is convex over `ℝ`. -/
theorem convex_twoLinkSimplex : Convex ℝ twoLinkSimplex := by
  intro x ⟨hx0, hx1, hxsum⟩ y ⟨hy0, hy1, hysum⟩ a b ha hb hab
  refine ⟨show 0 ≤ a * x 0 + b * y 0 by positivity,
    show 0 ≤ a * x 1 + b * y 1 by positivity, ?_⟩
  change a * x 0 + b * y 0 + (a * x 1 + b * y 1) = 1
  calc a * x 0 + b * y 0 + (a * x 1 + b * y 1)
      = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
    _ = a * 1 + b * 1 := by rw [hxsum, hysum]
    _ = 1 := by linarith

/-- Symmetric indefinite `2 × 2` matrix `Matrix.of ![![1, -2], ![-2, 1]]` for the two-link flow
separation witness. -/
@[expose]
def twoLinkIndefiniteMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -2], ![-2, 1]]

/-- Definitional equality for `GameTheory.twoLinkIndefiniteMatrix`. -/
theorem twoLinkIndefiniteMatrix_def :
    twoLinkIndefiniteMatrix = Matrix.of ![![(1 : ℝ), -2], ![-2, 1]] :=
  rfl

/-- `GameTheory.twoLinkIndefiniteMatrix` is symmetric. -/
theorem isSymm_twoLinkIndefiniteMatrix : twoLinkIndefiniteMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Along `![1, 1]`, `twoLinkIndefiniteMatrix` has strictly negative quadratic form `-2 < 0`. -/
theorem dotProduct_ones_twoLinkIndefiniteMatrix :
    dotProduct ![(1 : ℝ), 1] (twoLinkIndefiniteMatrix *ᵥ ![(1 : ℝ), 1]) = -2 := by
  norm_num [twoLinkIndefiniteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Because `dotProduct ![1, 1] (twoLinkIndefiniteMatrix *ᵥ ![1, 1]) = -2 < 0`, the linear operator
`y ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y)` is not monotone on `Set.univ`. -/
theorem not_isMonotoneOperatorOn_univ_twoLinkIndefiniteMatrix :
    ¬ IsMonotoneOperatorOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y)) := by
  intro hmono
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hm := hmono v (Set.mem_univ v) 0 (Set.mem_univ 0)
  dsimp only at hm
  have hzero :
      WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) = 0 :=
    (mulVecLinearMap twoLinkIndefiniteMatrix).map_zero
  rw [hzero, sub_zero, sub_zero] at hm
  have heval : inner ℝ (WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp v)) v = -2 := by
    rw [inner_toLp_mulVec_eq_dotProduct]
    exact dotProduct_ones_twoLinkIndefiniteMatrix
  linarith

/-- Despite being indefinite on `EuclideanSpace ℝ (Fin 2)`, the linear operator induced by
`twoLinkIndefiniteMatrix` is `3`-strongly monotone on `twoLinkSimplex`. -/
theorem isStronglyMonotoneOperatorOn_twoLinkSimplex_twoLinkIndefiniteMatrix :
    IsStronglyMonotoneOperatorOn twoLinkSimplex 3
      (fun y ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y)) := by
  intro x hx y hy
  have hd1 : x 1 - y 1 = -(x 0 - y 0) := by linarith [hx.2.2, hy.2.2]
  have hnorm_sq : ‖x - y‖ ^ 2 = 2 * (x 0 - y 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 2 * (x 0 - y 0) ^ 2
    rw [hd1]
    ring
  have hsub : WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp x) -
      WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y) =
      WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (x - y)) :=
    ((mulVecLinearMap twoLinkIndefiniteMatrix).map_sub x y).symm
  have hinner : inner ℝ
      (WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp x) -
        WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y)) (x - y) =
      6 * (x 0 - y 0) ^ 2 := by
    rw [hsub, inner_toLp_mulVec_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    change (x 0 - y 0) * ((twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (x - y)) 0) +
      (x 1 - y 1) * ((twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (x - y)) 1) = 6 * (x 0 - y 0) ^ 2
    have hm0 : (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (x - y)) 0 =
        1 * (x 0 - y 0) + (-2) * (x 1 - y 1) := by
      simp [twoLinkIndefiniteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp (x - y)) 1 =
        (-2) * (x 0 - y 0) + 1 * (x 1 - y 1) := by
      simp [twoLinkIndefiniteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm0, hm1, hd1]
    ring
  rw [hnorm_sq, hinner]
  linarith

/-- On `twoLinkSimplex`, the variational inequality for
`y ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp y)` has unique solution `(1 / 2, 1 / 2)`.
-/
theorem isVariationalInequalitySol_twoLinkSimplex_twoLinkIndefiniteMatrix_iff
    {y : EuclideanSpace ℝ (Fin 2)} :
    IsVariationalInequalitySol twoLinkSimplex
        (fun z ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp z)) y ↔
      y = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  let yHalf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hyHalf : IsVariationalInequalitySol twoLinkSimplex
      (fun z ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp z)) yHalf := by
    refine ⟨by norm_num [yHalf, twoLinkSimplex], fun z ⟨_, _, hzsum⟩ ↦ ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hm0 : (twoLinkIndefiniteMatrix *ᵥ ![(1 / 2 : ℝ), 1 / 2]) 0 = -1 / 2 := by
      norm_num [twoLinkIndefiniteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : (twoLinkIndefiniteMatrix *ᵥ ![(1 / 2 : ℝ), 1 / 2]) 1 = -1 / 2 := by
      norm_num [twoLinkIndefiniteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change 0 ≤ inner ℝ ((twoLinkIndefiniteMatrix *ᵥ ![(1 / 2 : ℝ), 1 / 2]) 0) (z 0 - 1 / 2) +
      inner ℝ ((twoLinkIndefiniteMatrix *ᵥ ![(1 / 2 : ℝ), 1 / 2]) 1) (z 1 - 1 / 2)
    rw [hm0, hm1]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  have hstrict : IsStrictlyMonotoneOperatorOn twoLinkSimplex
      (fun z ↦ WithLp.toLp 2 (twoLinkIndefiniteMatrix *ᵥ WithLp.ofLp z)) :=
    isStronglyMonotoneOperatorOn_twoLinkSimplex_twoLinkIndefiniteMatrix.isStrictlyMonotoneOperatorOn
      (by norm_num)
  refine ⟨fun hy ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hy hyHalf, ?_⟩
  rintro rfl
  exact hyHalf

end SeparationWitnesses

end GameTheory
