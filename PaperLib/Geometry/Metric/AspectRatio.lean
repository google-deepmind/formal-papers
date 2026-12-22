module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Finite Metric Aspect Ratio, Fréchet Embeddings, and Hilbert-Space Flattening

This module develops quantitative invariants, canonical model spaces, and general Hilbert-space
dimension reduction for finite metric geometry under standard Lean axioms:

1. **Minimum Pairwise Separation, Diameter, and Aspect Ratio**: for a finite metric space `X`
   (`[MetricSpace X] [Fintype X]`), `Metric.minPairDist X`, `Metric.maxPairDist X`, and
   `Metric.aspectRatio X = Metric.maxPairDist X / Metric.minPairDist X`, together with positivity,
   extremal attainment, pairwise bounds, equilateral characterization of unit aspect ratio,
   isometric invariance (`X ≃ᵢ Y`), and stability under bi-Lipschitz equivalences.
2. **Fréchet Isometric Embedding into Supremum Spaces**: the canonical distance-profile map
   `Metric.frechetEmbedding X : X → (X → ℝ)` sending `x` to `fun z ↦ dist x z`, its injectivity on
   arbitrary metric spaces, and its exact isometric embedding property on finite pseudometric
   spaces into `X → ℝ` and `Fin (Fintype.card X) → ℝ`.
3. **The 4-Vertex Star Metric $K_{1,3}$ and Sharp Hilbert-Space Distortion $2 / \sqrt{3}$**:
   the 4-point star metric space `Metric.StarFour`, its exact pairwise invariants
   (`minPairDist = 1`, `maxPairDist = 2`, `aspectRatio = 2`), the universal lower bound
   `2 / Real.sqrt 3 ≤ D` for every bi-Lipschitz embedding into any real inner product space, and
   the matching planar realization `Metric.starFourPlanarEmbedding` achieving distortion
   `2 / Real.sqrt 3` in `EuclideanSpace ℝ (Fin 2)`.
4. **Standard Basis Equilateral Simplex and 1D Threshold**: the orthonormal basis simplex
   `Metric.equilateralBasis k i : EuclideanSpace ℝ (Fin k)` of side length $\sqrt{2}$, isometric
   embeddability of every metric space of cardinality at most `2` into `EuclideanSpace ℝ (Fin 1)`,
   and the sharp distortion lower bound `2 ≤ D` (hence isometric impossibility) for the 3-point
   equilateral simplex in `EuclideanSpace ℝ (Fin 1)`.
5. **Relative-Error Rescaling, Zero-Padding, and Hilbert-Space Johnson–Lindenstrauss Flattening**:
   conversion from `(1 ± ε)` relative distance bounds to non-contracting `(1 + δ)` bi-Lipschitz
   distortion, isometric coordinate zero-padding `Metric.euclideanZeroPad`, finite-span linear
   isometric reduction from arbitrary real inner product spaces, and the universe-polymorphic
   Hilbert-space Johnson–Lindenstrauss theorem `Metric.johnson_lindenstrauss` with its
   non-contracting corollary `Metric.exists_jl_isBiLipschitzDistortion_of_le`.

## Main declarations

- `Metric.univ_offDiag_nonempty`, `Metric.minPairDist`, `Metric.maxPairDist`,
  `Metric.aspectRatio`, `Metric.minPairDist_def`, `Metric.maxPairDist_def`,
  `Metric.aspectRatio_def`, `Metric.exists_ne_dist_eq_minPairDist`,
  `Metric.exists_ne_dist_eq_maxPairDist`, `Metric.aspectRatio_le_of_bounds`,
  `Metric.aspectRatio_eq_one_iff`, `IsometryEquiv.minPairDist_eq`,
  `IsometryEquiv.maxPairDist_eq`, `IsometryEquiv.aspectRatio_eq`,
  `Metric.IsBiLipschitzDistortion.aspectRatio_equiv_le`: finite metric spread invariants,
  attainment, equilateral characterization, and invariance.
- `Metric.frechetEmbedding`, `Metric.frechetEmbedding_def`, `Metric.frechetEmbedding_apply`,
  `Metric.frechetEmbedding_injective`, `Metric.dist_frechetEmbedding`,
  `Metric.isometry_frechetEmbedding`, `Metric.exists_isometry_pi_fin`: Fréchet distance-profile
  embedding into supremum function spaces.
- `Metric.StarFour`, `Metric.starFourDist`,
  `Metric.two_div_sqrt_three_le_of_isBiLipschitzDistortion_starFour`,
  `Metric.not_isBiLipschitzDistortion_starFour_of_lt`,
  `Metric.not_isBiLipschitzDistortion_one_starFour`,
  `Metric.not_exists_euclidean_isBiLipschitzDistortion_starFour_of_lt`,
  `Metric.starFourPlanarEmbedding`, `Metric.isBiLipschitzDistortion_starFourPlanarEmbedding`:
  the 4-vertex star metric $K_{1,3}$ and its sharp $2 / \sqrt{3}$ Hilbert-space distortion.
- `Metric.equilateralBasis`, `Metric.dist_equilateralBasis_of_ne`,
  `Metric.exists_isometry_euclidean_fin_one_of_card_le_two`,
  `Metric.exists_euclidean_fin_one_isBiLipschitzDistortion_one_of_card_le_two`,
  `Metric.two_le_of_isBiLipschitzDistortion_equilateral_fin_three_dim_one`,
  `Metric.not_exists_isometry_equilateral_fin_three_dim_one`: equilateral basis simplex and 1D
  embeddability threshold.
- `Metric.isBiLipschitzDistortion_of_two_sided_rel_error`,
  `Metric.noncontracting_smul_of_two_sided_rel_error`, `Metric.two_sided_eps_div_two_add_eps`,
  `Metric.euclideanZeroPad`, `Metric.euclideanZeroPad_apply`,
  `Metric.exists_linearMap_euclidean_isometry_of_fintype`, `Metric.johnson_lindenstrauss`,
  `Metric.exists_jl_isBiLipschitzDistortion_of_le`: relative-error rescaling, Euclidean
  zero-padding, and general Hilbert-space Johnson–Lindenstrauss flattening.

## References

* Vishesh Jain, Duan Tu, *On graphically local versions of metric embeddings*, arXiv:2608.15779
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set
open scoped RealInnerProductSpace

namespace Metric

/-! ### 1. Minimum Pairwise Separation, Diameter, and Aspect Ratio -/

section AspectRatio

/-- For any finite nontrivial type `X`, the off-diagonal `Finset.univ.offDiag` of `X × X` is
nonempty. -/
theorem univ_offDiag_nonempty (X : Type*) [Fintype X] [Nontrivial X] :
    by classical exact (Finset.univ.offDiag : Finset (X × X)).Nonempty := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩⟩

/-- The minimum pairwise distance $\min_{x \neq y} d_X(x, y)$ of a finite metric space `X` over
its off-diagonal pairs when `X` is nontrivial, and `0` when `X` has at most one element. -/
noncomputable def minPairDist (X : Type*) [MetricSpace X] [Fintype X] : ℝ := by
  classical
  exact if h : Nontrivial X then
    Finset.univ.offDiag.inf' (@univ_offDiag_nonempty X _ h) (fun p ↦ dist p.1 p.2)
  else 0

/-- The maximum pairwise distance $\max_{x \neq y} d_X(x, y)$ (diameter) of a finite metric space
`X` over its off-diagonal pairs when `X` is nontrivial, and `0` when `X` has at most one
element. -/
noncomputable def maxPairDist (X : Type*) [MetricSpace X] [Fintype X] : ℝ := by
  classical
  exact if h : Nontrivial X then
    Finset.univ.offDiag.sup' (@univ_offDiag_nonempty X _ h) (fun p ↦ dist p.1 p.2)
  else 0

/-- The aspect ratio (spread) $\Phi(X) = \max_{x \neq y} d_X(x, y) / \min_{x \neq y} d_X(x, y)$
of a finite metric space `X`. -/
noncomputable def aspectRatio (X : Type*) [MetricSpace X] [Fintype X] : ℝ :=
  maxPairDist X / minPairDist X

/-- Definitional unfolding of `Metric.minPairDist`. -/
theorem minPairDist_def (X : Type*) [MetricSpace X] [Fintype X] :
    minPairDist X =
      by
        classical
        exact if h : Nontrivial X then
          Finset.univ.offDiag.inf' (@univ_offDiag_nonempty X _ h) (fun p ↦ dist p.1 p.2)
        else 0 := by
  rfl

/-- Definitional unfolding of `Metric.maxPairDist`. -/
theorem maxPairDist_def (X : Type*) [MetricSpace X] [Fintype X] :
    maxPairDist X =
      by
        classical
        exact if h : Nontrivial X then
          Finset.univ.offDiag.sup' (@univ_offDiag_nonempty X _ h) (fun p ↦ dist p.1 p.2)
        else 0 := by
  rfl

/-- Definitional unfolding of `Metric.aspectRatio`. -/
@[grind =]
theorem aspectRatio_def (X : Type*) [MetricSpace X] [Fintype X] :
    aspectRatio X = maxPairDist X / minPairDist X := by
  rfl

variable {X : Type*} [MetricSpace X] [Fintype X]

omit [MetricSpace X] in
private lemma mk_mem_univ_offDiag {x y : X} (hxy : x ≠ y) :
    by classical exact (x, y) ∈ (Finset.univ.offDiag : Finset (X × X)) := by
  classical
  exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩

/-- On a subsingleton finite metric space, `Metric.minPairDist` is `0`. -/
@[simp]
theorem minPairDist_of_subsingleton [Subsingleton X] : minPairDist X = 0 := by
  have h : ¬ Nontrivial X := not_nontrivial_iff_subsingleton.mpr ‹Subsingleton X›
  simp [minPairDist_def, h]

/-- On a subsingleton finite metric space, `Metric.maxPairDist` is `0`. -/
@[simp]
theorem maxPairDist_of_subsingleton [Subsingleton X] : maxPairDist X = 0 := by
  have h : ¬ Nontrivial X := not_nontrivial_iff_subsingleton.mpr ‹Subsingleton X›
  simp [maxPairDist_def, h]

/-- On a subsingleton finite metric space, `Metric.aspectRatio` is `0`. -/
@[simp]
theorem aspectRatio_of_subsingleton [Subsingleton X] : aspectRatio X = 0 := by
  simp [aspectRatio_def]

/-- On a nontrivial finite metric space, the minimum pairwise distance is strictly positive. -/
theorem minPairDist_pos [hnt : Nontrivial X] : 0 < minPairDist X := by
  classical
  simp only [minPairDist_def, hnt, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun _ hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2

/-- The minimum pairwise distance of a finite metric space is always nonnegative. -/
theorem minPairDist_nonneg : 0 ≤ minPairDist X := by
  by_cases h : Nontrivial X
  · exact (minPairDist_pos (X := X)).le
  · simp [minPairDist_def, h]

/-- For any two distinct points `x ≠ y` in a finite metric space `X`,
`Metric.minPairDist X ≤ dist x y`. -/
theorem minPairDist_le_dist {x y : X} (hxy : x ≠ y) : minPairDist X ≤ dist x y := by
  classical
  have hnt : Nontrivial X := ⟨⟨x, y, hxy⟩⟩
  simp only [minPairDist_def, hnt, ↓reduceDIte]
  exact Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) (mk_mem_univ_offDiag hxy)

/-- If `m ≤ dist x y` for all distinct points `x ≠ y` of a nontrivial finite metric space `X`,
then `m ≤ Metric.minPairDist X`. -/
theorem le_minPairDist_of_forall [hnt : Nontrivial X] {m : ℝ}
    (h : ∀ x y : X, x ≠ y → m ≤ dist x y) : m ≤ minPairDist X := by
  classical
  simp only [minPairDist_def, hnt, ↓reduceDIte]
  exact Finset.le_inf' _ _ fun p hp ↦ h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

/-- On a nontrivial finite metric space, there exist distinct points achieving
`Metric.minPairDist X`. -/
theorem exists_ne_dist_eq_minPairDist [hnt : Nontrivial X] :
    ∃ x y : X, x ≠ y ∧ dist x y = minPairDist X := by
  classical
  obtain ⟨p, hp, hpeq⟩ :=
    Finset.exists_mem_eq_inf' (@univ_offDiag_nonempty X _ hnt) (fun q : X × X ↦ dist q.1 q.2)
  exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, by simp [minPairDist_def, hnt, hpeq]⟩

/-- On a nontrivial finite metric space, the maximum pairwise distance is strictly positive. -/
theorem maxPairDist_pos [hnt : Nontrivial X] : 0 < maxPairDist X := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  simp only [maxPairDist_def, hnt, ↓reduceDIte]
  exact (dist_pos.mpr hxy).trans_le
    (Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (mk_mem_univ_offDiag hxy))

/-- The maximum pairwise distance of a finite metric space is always nonnegative. -/
theorem maxPairDist_nonneg : 0 ≤ maxPairDist X := by
  by_cases h : Nontrivial X
  · exact (maxPairDist_pos (X := X)).le
  · simp [maxPairDist_def, h]

/-- Every pairwise distance `dist x y` in a finite metric space `X` is bounded above by
`Metric.maxPairDist X`. -/
theorem dist_le_maxPairDist (x y : X) : dist x y ≤ maxPairDist X := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simpa using maxPairDist_nonneg (X := X)
  · have hnt : Nontrivial X := ⟨⟨x, y, hxy⟩⟩
    simp only [maxPairDist_def, hnt, ↓reduceDIte]
    exact Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (mk_mem_univ_offDiag hxy)

/-- In any finite metric space `X`, `Metric.minPairDist X ≤ Metric.maxPairDist X`. -/
theorem minPairDist_le_maxPairDist : minPairDist X ≤ maxPairDist X := by
  by_cases h : Nontrivial X
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact (minPairDist_le_dist hxy).trans (dist_le_maxPairDist x y)
  · simp [minPairDist_def, maxPairDist_def, h]

/-- If `0 ≤ M` and `dist x y ≤ M` for all distinct points `x ≠ y` in a finite metric space `X`,
then `Metric.maxPairDist X ≤ M`. -/
theorem maxPairDist_le_of_forall {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : X, x ≠ y → dist x y ≤ M) : maxPairDist X ≤ M := by
  classical
  by_cases hnt : Nontrivial X
  · simp only [maxPairDist_def, hnt, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun p hp ↦ h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  · simpa [maxPairDist_def, hnt] using hM

/-- On a nontrivial finite metric space, there exist distinct points achieving
`Metric.maxPairDist X`. -/
theorem exists_ne_dist_eq_maxPairDist [hnt : Nontrivial X] :
    ∃ x y : X, x ≠ y ∧ dist x y = maxPairDist X := by
  classical
  obtain ⟨p, hp, hpeq⟩ :=
    Finset.exists_mem_eq_sup' (@univ_offDiag_nonempty X _ hnt) (fun q : X × X ↦ dist q.1 q.2)
  exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, by simp [maxPairDist_def, hnt, hpeq]⟩

/-- On a nontrivial finite metric space, the aspect ratio is at least `1`. -/
theorem one_le_aspectRatio [Nontrivial X] : 1 ≤ aspectRatio X := by
  rw [aspectRatio_def, one_le_div (minPairDist_pos (X := X))]
  exact minPairDist_le_maxPairDist

/-- On a nontrivial finite metric space, the aspect ratio is strictly positive. -/
theorem aspectRatio_pos [Nontrivial X] : 0 < aspectRatio X :=
  zero_lt_one.trans_le one_le_aspectRatio

/-- The aspect ratio of a finite metric space is always nonnegative. -/
theorem aspectRatio_nonneg : 0 ≤ aspectRatio X :=
  div_nonneg maxPairDist_nonneg minPairDist_nonneg

/-- Upper bound on the aspect ratio of a nontrivial finite metric space from uniform positive
lower and upper bounds `m ≤ dist x y ≤ M` on distinct pairs. -/
theorem aspectRatio_le_of_bounds [Nontrivial X] {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x y : X, x ≠ y → m ≤ dist x y) (hhi : ∀ x y : X, x ≠ y → dist x y ≤ M) :
    aspectRatio X ≤ M / m := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hM : 0 ≤ M := hm.le.trans ((hlo x y hxy).trans (hhi x y hxy))
  rw [aspectRatio_def]
  exact div_le_div₀ hM (maxPairDist_le_of_forall hM hhi) hm (le_minPairDist_of_forall hlo)

/-- Equilateral characterization of unit aspect ratio: a nontrivial finite metric space `X` has
`Metric.aspectRatio X = 1` if and only if there exists `r > 0` such that `dist x y = r` for all
`x ≠ y`. -/
theorem aspectRatio_eq_one_iff [Nontrivial X] :
    aspectRatio X = 1 ↔ ∃ r : ℝ, 0 < r ∧ ∀ x y : X, x ≠ y → dist x y = r := by
  constructor
  · intro h1
    have hpos : 0 < minPairDist X := minPairDist_pos
    have heq : maxPairDist X = minPairDist X :=
      (div_eq_one_iff_eq hpos.ne').mp (by rwa [aspectRatio_def] at h1)
    exact ⟨minPairDist X, hpos, fun x y hxy ↦
      le_antisymm (heq ▸ dist_le_maxPairDist x y) (minPairDist_le_dist hxy)⟩
  · rintro ⟨r, hr, hdist⟩
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
    have hmin : minPairDist X = r := le_antisymm
      ((minPairDist_le_dist hxy₀).trans_eq (hdist x₀ y₀ hxy₀))
      (le_minPairDist_of_forall fun x y hxy ↦ (hdist x y hxy).ge)
    have hmax : maxPairDist X = r := le_antisymm
      (maxPairDist_le_of_forall hr.le fun x y hxy ↦ (hdist x y hxy).le)
      ((hdist x₀ y₀ hxy₀).symm.trans_le (dist_le_maxPairDist x₀ y₀))
    rw [aspectRatio_def, hmin, hmax, div_self hr.ne']

/-- Distortion multiplication bound for `Metric.aspectRatio` across a bijection `e : X ≃ Y`
between finite metric spaces: if `e` has bi-Lipschitz distortion at most `D`, then
`Metric.aspectRatio Y ≤ D * Metric.aspectRatio X`. -/
theorem IsBiLipschitzDistortion.aspectRatio_equiv_le {Y : Type*} [MetricSpace Y] [Fintype Y]
    {D : ℝ} {e : X ≃ Y} (he : IsBiLipschitzDistortion D e) :
    aspectRatio Y ≤ D * aspectRatio X := by
  by_cases hX : Nontrivial X
  · have hY : Nontrivial Y := e.symm.nontrivial
    have hD0 : 0 ≤ D := zero_le_one.trans he.one_le
    obtain ⟨c, hc, h⟩ := he
    have hmin : c * minPairDist X ≤ minPairDist Y := by
      refine le_minPairDist_of_forall fun y₁ y₂ hy ↦ ?_
      have hx : e.symm y₁ ≠ e.symm y₂ := e.symm.injective.ne hy
      have hlo := (h (e.symm y₁) (e.symm y₂)).1
      simp only [Equiv.apply_symm_apply] at hlo
      exact (mul_le_mul_of_nonneg_left (minPairDist_le_dist hx) hc.le).trans hlo
    have hDc_nonneg : 0 ≤ D * c * maxPairDist X :=
      mul_nonneg (mul_nonneg hD0 hc.le) maxPairDist_nonneg
    have hmax : maxPairDist Y ≤ D * c * maxPairDist X := by
      refine maxPairDist_le_of_forall hDc_nonneg fun y₁ y₂ _ ↦ ?_
      have hhi := (h (e.symm y₁) (e.symm y₂)).2
      simp only [Equiv.apply_symm_apply] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_left (dist_le_maxPairDist _ _) (mul_nonneg hD0 hc.le))
    have hcmin : 0 < c * minPairDist X := mul_pos hc (minPairDist_pos (X := X))
    rw [aspectRatio_def, aspectRatio_def]
    calc maxPairDist Y / minPairDist Y
        ≤ (D * c * maxPairDist X) / (c * minPairDist X) :=
          div_le_div₀ hDc_nonneg hmax hcmin hmin
      _ = D * (maxPairDist X / minPairDist X) := by field_simp
  · have hXs : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    have hYs : Subsingleton Y := e.symm.subsingleton
    simp

end AspectRatio

end Metric

namespace IsometryEquiv

section AspectRatioInvariance

variable {X Y : Type*} [MetricSpace X] [Fintype X] [MetricSpace Y] [Fintype Y]

/-- Isometric equivalences preserve `Metric.minPairDist`. -/
theorem minPairDist_eq (e : X ≃ᵢ Y) : Metric.minPairDist Y = Metric.minPairDist X := by
  by_cases hX : Nontrivial X
  · have hY : Nontrivial Y := e.symm.toEquiv.nontrivial
    refine le_antisymm ?_ ?_
    · refine Metric.le_minPairDist_of_forall fun x₁ x₂ hx ↦ ?_
      rw [← e.dist_eq x₁ x₂]
      exact Metric.minPairDist_le_dist (e.injective.ne hx)
    · refine Metric.le_minPairDist_of_forall fun y₁ y₂ hy ↦ ?_
      rw [← e.symm.dist_eq y₁ y₂]
      exact Metric.minPairDist_le_dist (e.symm.injective.ne hy)
  · have hY : ¬ Nontrivial Y := fun hY ↦ hX e.toEquiv.nontrivial
    simp [Metric.minPairDist_def, hX, hY]

/-- Isometric equivalences preserve `Metric.maxPairDist`. -/
theorem maxPairDist_eq (e : X ≃ᵢ Y) : Metric.maxPairDist Y = Metric.maxPairDist X := by
  refine le_antisymm ?_ ?_
  · refine Metric.maxPairDist_le_of_forall Metric.maxPairDist_nonneg fun y₁ y₂ _ ↦ ?_
    rw [← e.symm.dist_eq y₁ y₂]
    exact Metric.dist_le_maxPairDist (e.symm y₁) (e.symm y₂)
  · refine Metric.maxPairDist_le_of_forall Metric.maxPairDist_nonneg fun x₁ x₂ _ ↦ ?_
    rw [← e.dist_eq x₁ x₂]
    exact Metric.dist_le_maxPairDist (e x₁) (e x₂)

/-- Isometric equivalences preserve `Metric.aspectRatio`. -/
theorem aspectRatio_eq (e : X ≃ᵢ Y) : Metric.aspectRatio Y = Metric.aspectRatio X := by
  simp only [Metric.aspectRatio_def, e.maxPairDist_eq, e.minPairDist_eq]

end AspectRatioInvariance

end IsometryEquiv

namespace Metric

/-! ### 2. Fréchet Isometric Embedding into Supremum Spaces -/

section FrechetEmbedding

/-- The canonical Fréchet distance-profile embedding of a pseudometric space `X` into the
function space `X → ℝ`, sending `x : X` to `fun z ↦ dist x z`. When `[Fintype X]`, `X → ℝ`
carries the $\ell_\infty$ supremum metric and `Metric.frechetEmbedding X` is an exact isometry. -/
def frechetEmbedding (X : Type*) [PseudoMetricSpace X] : X → (X → ℝ) :=
  fun x z ↦ dist x z

/-- Definitional unfolding of `Metric.frechetEmbedding`. -/
theorem frechetEmbedding_def (X : Type*) [PseudoMetricSpace X] :
    frechetEmbedding X = fun x z ↦ dist x z := by
  rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Evaluation of `Metric.frechetEmbedding` at a point `x` and coordinate `z`. -/
@[simp, grind =]
theorem frechetEmbedding_apply (x z : X) : frechetEmbedding X x z = dist x z := by
  rfl

/-- Coordinatewise reverse-triangle bound for `Metric.frechetEmbedding`. -/
theorem abs_frechetEmbedding_sub_le (x y z : X) :
    |frechetEmbedding X x z - frechetEmbedding X y z| ≤ dist x y :=
  abs_dist_sub_le x y z

/-- For a finite pseudometric space `X`, the $\ell_\infty$ distance between the Fréchet profiles
of `x` and `y` in `X → ℝ` equals `dist x y`. -/
@[simp]
theorem dist_frechetEmbedding [Fintype X] (x y : X) :
    dist (frechetEmbedding X x) (frechetEmbedding X y) = dist x y := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro z
    simpa [Real.dist_eq] using abs_dist_sub_le x y z
  · have hle := dist_le_pi_dist (frechetEmbedding X x) (frechetEmbedding X y) y
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := x) (y := y))] using hle

/-- The Fréchet embedding `Metric.frechetEmbedding X : X → (X → ℝ)` of a finite pseudometric
space into $\ell_\infty(X)$ is an isometry. -/
theorem isometry_frechetEmbedding [Fintype X] : Isometry (frechetEmbedding X) :=
  Isometry.of_dist_eq dist_frechetEmbedding

end PseudoMetric

/-- Every finite pseudometric space `X` embeds isometrically into the finite-dimensional
$\ell_\infty$ space `Fin (Fintype.card X) → ℝ`. -/
theorem exists_isometry_pi_fin (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    ∃ f : X → (Fin (Fintype.card X) → ℝ), Isometry f := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨fun x i ↦ dist x (e i), Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_⟩
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    simpa [Real.dist_eq] using abs_dist_sub_le x y (e i)
  · have hle :=
      dist_le_pi_dist (fun i : Fin (Fintype.card X) ↦ dist x (e i))
        (fun i : Fin (Fintype.card X) ↦ dist y (e i)) (e.symm y)
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := x) (y := y))] using hle

/-- On any metric space `X` (not necessarily finite), `Metric.frechetEmbedding X` is injective. -/
theorem frechetEmbedding_injective (X : Type*) [MetricSpace X] :
    Injective (frechetEmbedding X) := by
  intro x y hxy
  have hy := congrFun hxy y
  simp only [frechetEmbedding_apply, dist_self] at hy
  exact dist_eq_zero.mp hy

end FrechetEmbedding

/-! ### 3. The 4-Vertex Star Metric $K_{1,3}$ and Sharp Hilbert-Space Distortion $2 / \sqrt{3}$ -/

section StarFour

/-- The 4-vertex star metric space $K_{1,3}$, with center vertex `⟨0⟩` and three leaf vertices
`⟨1⟩`, `⟨2⟩`, `⟨3⟩`. -/
@[ext]
structure StarFour where
  /-- The underlying vertex index in `Fin 4` (`0` for the center, `1, 2, 3` for the leaves). -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical equivalence between `Metric.StarFour` and `Fin 4`. -/
def StarFour.equivFin4 : StarFour ≃ Fin 4 where
  toFun := StarFour.val
  invFun := StarFour.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Metric.StarFour.equivFin4`. -/
@[simp]
theorem StarFour.equivFin4_apply (x : StarFour) : StarFour.equivFin4 x = x.val := by
  rfl

/-- Evaluation of `Metric.StarFour.equivFin4.symm`. -/
@[simp]
theorem StarFour.equivFin4_symm_apply (i : Fin 4) : StarFour.equivFin4.symm i = ⟨i⟩ := by
  rfl

/-- Finite enumeration instance on `Metric.StarFour` via `Fin 4`. -/
instance instFintypeStarFour : Fintype StarFour :=
  Fintype.ofEquiv (Fin 4) StarFour.equivFin4.symm

/-- `Metric.StarFour` has cardinality `4`. -/
@[simp]
theorem StarFour.card : Fintype.card StarFour = 4 := by
  rw [Fintype.card_congr StarFour.equivFin4, Fintype.card_fin]

/-- `Metric.StarFour` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialStarFour : Nontrivial StarFour :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- The shortest-path graph distance on the 4-vertex star $K_{1,3}$: `0` on the diagonal, `1`
between the center vertex `⟨0⟩` and any leaf, and `2` between any two distinct leaves. -/
def starFourDist (x y : StarFour) : ℝ :=
  if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2

private lemma one_le_starFourDist_of_ne {x y : StarFour} (hxy : x ≠ y) :
    1 ≤ starFourDist x y := by
  dsimp [starFourDist]
  split_ifs <;> first | contradiction | norm_num

private lemma starFourDist_le_two (x y : StarFour) : starFourDist x y ≤ 2 := by
  dsimp [starFourDist]
  split_ifs <;> norm_num

private lemma starFourDist_nonneg (x y : StarFour) : 0 ≤ starFourDist x y := by
  dsimp [starFourDist]
  split_ifs <;> norm_num

/-- Metric space structure on `Metric.StarFour` induced by the shortest-path star distance
`Metric.starFourDist`. -/
instance instMetricSpaceStarFour : MetricSpace StarFour where
  dist := starFourDist
  dist_self x := by simp [starFourDist]
  dist_comm x y := by
    dsimp [starFourDist]
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [hxy, Ne.symm hxy, ↓reduceIte, or_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [starFourDist, ↓reduceIte]
      exact add_nonneg (starFourDist_nonneg x y) (starFourDist_nonneg y x)
    · by_cases hxy : x = y
      · subst hxy; simp [starFourDist]
      · by_cases hyz : y = z
        · subst hyz; simp [starFourDist]
        · calc starFourDist x z ≤ 2 := starFourDist_le_two x z
            _ = 1 + 1 := by norm_num
            _ ≤ starFourDist x y + starFourDist y z :=
                add_le_add (one_le_starFourDist_of_ne hxy) (one_le_starFourDist_of_ne hyz)
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    linarith [one_le_starFourDist_of_ne hxy]

/-- Definitional formula for the metric on `Metric.StarFour`. -/
theorem dist_starFour_def (x y : StarFour) :
    dist x y = if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2 := by
  rfl

/-- Distance from any leaf `x` (`x.val ≠ 0`) to the center vertex `⟨0⟩` in `Metric.StarFour` is
`1`. -/
@[simp]
theorem dist_starFour_zero_right {x : StarFour} (hx : x.val ≠ 0) :
    dist x ⟨0⟩ = 1 := by
  have hne : x ≠ ⟨0⟩ := fun h ↦ hx (congrArg StarFour.val h)
  simp [dist_starFour_def, hne]

/-- Distance from the center vertex `⟨0⟩` to any leaf `x` (`x.val ≠ 0`) in `Metric.StarFour` is
`1`. -/
@[simp]
theorem dist_starFour_zero_left {x : StarFour} (hx : x.val ≠ 0) :
    dist (⟨0⟩ : StarFour) x = 1 := by
  rw [dist_comm, dist_starFour_zero_right hx]

/-- Distance between any two distinct leaves `x ≠ y` (`x.val ≠ 0`, `y.val ≠ 0`) in
`Metric.StarFour` is `2`. -/
@[simp]
theorem dist_starFour_leaves {x y : StarFour} (hxy : x ≠ y) (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    dist x y = 2 := by
  simp [dist_starFour_def, hxy, hx, hy]

/-- The minimum pairwise distance of `Metric.StarFour` is `1`. -/
@[simp]
theorem minPairDist_starFour : minPairDist StarFour = 1 := by
  refine le_antisymm ?_ (le_minPairDist_of_forall fun _ _ hxy ↦ one_le_starFourDist_of_ne hxy)
  have h1 : dist (⟨1⟩ : StarFour) ⟨0⟩ = 1 := dist_starFour_zero_right (by decide)
  exact h1 ▸ minPairDist_le_dist (by decide : (⟨1⟩ : StarFour) ≠ ⟨0⟩)

/-- The maximum pairwise distance of `Metric.StarFour` is `2`. -/
@[simp]
theorem maxPairDist_starFour : maxPairDist StarFour = 2 := by
  refine le_antisymm
    (maxPairDist_le_of_forall (by norm_num) fun x y _ ↦ starFourDist_le_two x y) ?_
  have h2 : dist (⟨1⟩ : StarFour) ⟨2⟩ = 2 :=
    dist_starFour_leaves (by decide) (by decide) (by decide)
  exact h2 ▸ dist_le_maxPairDist (⟨1⟩ : StarFour) ⟨2⟩

/-- The aspect ratio of `Metric.StarFour` is `2`. -/
@[simp]
theorem aspectRatio_starFour : aspectRatio StarFour = 2 := by
  simp [aspectRatio_def]

/-- Three-vector parallelogram–variance identity in a real inner product space:
$\|v_1 - v_2\|^2 + \|v_1 - v_3\|^2 + \|v_2 - v_3\|^2 + \|v_1 + v_2 + v_3\|^2
= 3(\|v_1\|^2 + \|v_2\|^2 + \|v_3\|^2)$. -/
theorem norm_sub_sq_sum_add_norm_add_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v₁ v₂ v₃ : E) :
    ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 + ‖v₂ - v₃‖ ^ 2 + ‖v₁ + v₂ + v₃‖ ^ 2 =
      3 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
  rw [norm_sub_sq_real v₁ v₂, norm_sub_sq_real v₁ v₃, norm_sub_sq_real v₂ v₃,
    norm_add_sq_real (v₁ + v₂) v₃, norm_add_sq_real v₁ v₂, inner_add_left]
  ring

/-- Sharp Hilbert-space distortion lower bound for the 4-vertex star $K_{1,3}$: every embedding
`f : StarFour → E` into a real inner product space `E` with bi-Lipschitz distortion at most `D`
satisfies `2 / Real.sqrt 3 ≤ D`. -/
theorem two_div_sqrt_three_le_of_isBiLipschitzDistortion_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} {f : StarFour → E} (hf : IsBiLipschitzDistortion D f) :
    2 / Real.sqrt 3 ≤ D := by
  have hD0 : 0 ≤ D := zero_le_one.trans hf.one_le
  obtain ⟨r, hr, h⟩ := hf
  have hDr : 0 ≤ D * r := mul_nonneg hD0 hr.le
  have h2r : 0 ≤ 2 * r := by positivity
  have hv (i : StarFour) (hi : i.val ≠ 0) : ‖f i - f ⟨0⟩‖ ^ 2 ≤ (D * r) ^ 2 := by
    have hhi := (h i ⟨0⟩).2
    rw [dist_eq_norm, dist_starFour_zero_right hi, mul_one] at hhi
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hDr] using hhi)
  have hdiff (i j : StarFour) (hij : i ≠ j) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
      (2 * r) ^ 2 ≤ ‖(f i - f ⟨0⟩) - (f j - f ⟨0⟩)‖ ^ 2 := by
    have hlo := (h i j).1
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right (f i) (f j) (f ⟨0⟩),
      dist_starFour_leaves hij hi hj] at hlo
    have hlo' : 2 * r ≤ ‖(f i - f ⟨0⟩) - (f j - f ⟨0⟩)‖ := by linarith
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg h2r] using hlo')
  have hid := norm_sub_sq_sum_add_norm_add_sq (f ⟨1⟩ - f ⟨0⟩) (f ⟨2⟩ - f ⟨0⟩) (f ⟨3⟩ - f ⟨0⟩)
  have h_ineq : r ^ 2 * 4 ≤ r ^ 2 * (3 * D ^ 2) := by
    linarith [hv ⟨1⟩ (by decide), hv ⟨2⟩ (by decide), hv ⟨3⟩ (by decide),
      hdiff ⟨1⟩ ⟨2⟩ (by decide) (by decide) (by decide),
      hdiff ⟨1⟩ ⟨3⟩ (by decide) (by decide) (by decide),
      hdiff ⟨2⟩ ⟨3⟩ (by decide) (by decide) (by decide),
      sq_nonneg ‖(f ⟨1⟩ - f ⟨0⟩) + (f ⟨2⟩ - f ⟨0⟩) + (f ⟨3⟩ - f ⟨0⟩)‖]
  have h43 : 4 ≤ 3 * D ^ 2 := le_of_mul_le_mul_left h_ineq (sq_pos_of_pos hr)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  rw [← Real.sqrt_sq hD0, ← Real.sqrt_mul (sq_nonneg D),
    Real.le_sqrt (by norm_num) (by positivity)]
  linarith

/-- No map `f : StarFour → E` into a real inner product space can have bi-Lipschitz distortion
strictly less than `2 / Real.sqrt 3`. -/
theorem not_isBiLipschitzDistortion_starFour_of_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} (hD : D < 2 / Real.sqrt 3) (f : StarFour → E) :
    ¬ IsBiLipschitzDistortion D f :=
  fun hf ↦ hD.not_ge (two_div_sqrt_three_le_of_isBiLipschitzDistortion_starFour hf)

/-- The 4-vertex star metric space `Metric.StarFour` admits no distortion-`1` (similarity)
embedding into any real inner product space `E`. -/
theorem not_isBiLipschitzDistortion_one_starFour
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : StarFour → E) :
    ¬ IsBiLipschitzDistortion 1 f := by
  refine not_isBiLipschitzDistortion_starFour_of_lt ?_ f
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
  have hlt : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- No 4-point star metric `Metric.StarFour` embeds into any finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin m)` with bi-Lipschitz distortion strictly less than `2 / Real.sqrt 3`. -/
theorem not_exists_euclidean_isBiLipschitzDistortion_starFour_of_lt
    (m : ℕ) {D : ℝ} (hD : D < 2 / Real.sqrt 3) :
    ¬ ∃ f : StarFour → EuclideanSpace ℝ (Fin m), IsBiLipschitzDistortion D f := by
  rintro ⟨f, hf⟩
  exact not_isBiLipschitzDistortion_starFour_of_lt hD f hf

/-- Optimal planar realization of `Metric.StarFour` in `EuclideanSpace ℝ (Fin 2)`, sending the
center `⟨0⟩` to `(0, 0)` and the three leaves `⟨1⟩, ⟨2⟩, ⟨3⟩` to the cube roots of unity
`(1, 0)`, `(-1/2, √3/2)`, and `(-1/2, -√3/2)`. -/
noncomputable def starFourPlanarEmbedding (x : StarFour) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 <|
    match x.val with
    | 0 => fun _ ↦ 0
    | 1 => fun i ↦ if i = 0 then 1 else 0
    | 2 => fun i ↦ if i = 0 then -1 / 2 else Real.sqrt 3 / 2
    | 3 => fun i ↦ if i = 0 then -1 / 2 else -Real.sqrt 3 / 2

/-- Coordinate evaluation of `Metric.starFourPlanarEmbedding`. -/
@[simp]
theorem starFourPlanarEmbedding_apply (x : StarFour) (i : Fin 2) :
    starFourPlanarEmbedding x i =
      (match x.val with
        | 0 => 0
        | 1 => if i = 0 then 1 else 0
        | 2 => if i = 0 then -1 / 2 else Real.sqrt 3 / 2
        | 3 => if i = 0 then -1 / 2 else -Real.sqrt 3 / 2) := by
  rcases x with ⟨⟨v, hv⟩⟩
  interval_cases v <;> rfl

private lemma dist_sq_starFourPlanarEmbedding (x y : StarFour) :
    dist (starFourPlanarEmbedding x) (starFourPlanarEmbedding y) ^ 2 =
      if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 3 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases x with ⟨⟨vx, hx⟩⟩
  rcases y with ⟨⟨vy, hy⟩⟩
  interval_cases vx <;> interval_cases vy <;>
    simp [starFourPlanarEmbedding_apply] <;> nlinarith [hs]

/-- Sharpness of `2 / Real.sqrt 3`: the planar realization `Metric.starFourPlanarEmbedding` of
`Metric.StarFour` into `EuclideanSpace ℝ (Fin 2)` achieves exact bi-Lipschitz distortion
`2 / Real.sqrt 3`. -/
theorem isBiLipschitzDistortion_starFourPlanarEmbedding :
    IsBiLipschitzDistortion (2 / Real.sqrt 3) starFourPlanarEmbedding := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_le_two : Real.sqrt 3 ≤ 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)).trans_eq h4
  refine IsBiLipschitzDistortion.of_dist_bounds (a := Real.sqrt 3 / 2) (b := 1)
    (by positivity) (by field_simp; linarith) fun x y ↦ ?_
  have hd_sq := dist_sq_starFourPlanarEmbedding x y
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h0 : x.val = 0 ∨ y.val = 0
    · have hd1 : dist (starFourPlanarEmbedding x) (starFourPlanarEmbedding y) = 1 := by
        rw [← Real.sqrt_sq dist_nonneg, hd_sq]; simp [hxy, h0]
      have hstar1 : dist x y = 1 := by simp [dist_starFour_def, hxy, h0]
      rw [hd1, hstar1]; exact ⟨by linarith, by norm_num⟩
    · have hd3 : dist (starFourPlanarEmbedding x) (starFourPlanarEmbedding y) = Real.sqrt 3 := by
        rw [← Real.sqrt_sq dist_nonneg, hd_sq]; simp [hxy, h0]
      have hstar2 : dist x y = 2 := by simp [dist_starFour_def, hxy, h0]
      rw [hd3, hstar2]; exact ⟨by linarith, by linarith⟩

end StarFour

/-! ### 4. Standard Basis Equilateral Simplex and 1D Threshold -/

section EquilateralSimplex

/-- The `i`-th standard orthonormal basis point $e_i \in \mathbb{R}^k$ in
`EuclideanSpace ℝ (Fin k)`, whose image forms a $k$-vertex regular equilateral simplex of side
length $\sqrt{2}$. -/
noncomputable def equilateralBasis (k : ℕ) (i : Fin k) : EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single i 1

/-- Definitional unfolding of `Metric.equilateralBasis`. -/
theorem equilateralBasis_def (k : ℕ) (i : Fin k) :
    equilateralBasis k i = EuclideanSpace.single i 1 := by
  rfl

/-- The distance from any standard basis point `Metric.equilateralBasis k i` to itself is `0`. -/
theorem dist_equilateralBasis_self (k : ℕ) (i : Fin k) :
    dist (equilateralBasis k i) (equilateralBasis k i) = 0 :=
  dist_self _

/-- Any two distinct standard basis points `Metric.equilateralBasis k i` and
`Metric.equilateralBasis k j` (`i ≠ j`) in `EuclideanSpace ℝ (Fin k)` have Euclidean distance
`Real.sqrt 2`. -/
theorem dist_equilateralBasis_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    dist (equilateralBasis k i) (equilateralBasis k j) = Real.sqrt 2 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_eq_norm]
  congr 1
  have hinner :
      ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)),
        EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [hij.symm]
  rw [equilateralBasis_def, equilateralBasis_def, norm_sub_sq_real,
    PiLp.norm_single, PiLp.norm_single, hinner]
  norm_num

/-- Every finite metric space `X` of cardinality at most `2` embeds isometrically into the
1-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isometry_euclidean_fin_one_of_card_le_two {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 2) :
    ∃ f : X → EuclideanSpace ℝ (Fin 1), Isometry f := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    refine ⟨fun x ↦ EuclideanSpace.single 0 (dist x x₀), Isometry.of_dist_eq fun x y ↦ ?_⟩
    have hdist :
        dist (EuclideanSpace.single (0 : Fin 1) (dist x x₀) : EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) (dist y x₀)) = |dist x x₀ - dist y x₀| := by
      rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
    rw [hdist]
    classical
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hxx₀ : x = x₀
      · subst hxx₀; simp [dist_comm]
      · by_cases hyx₀ : y = x₀
        · subst hyx₀; simp
        · exfalso
          have hsub : ({x₀, x, y} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
          have hx₀_not : x₀ ∉ ({x, y} : Finset X) := by simp [Ne.symm hxx₀, Ne.symm hyx₀]
          have hx_not : x ∉ ({y} : Finset X) := by simp [hxy]
          rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_insert_of_notMem hx_not,
            Finset.card_singleton] at hsub
          omega
  · rw [not_nonempty_iff] at hne
    exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-- Every finite metric space `X` of cardinality at most `2` admits a bi-Lipschitz embedding of
distortion `1` into `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_euclidean_fin_one_isBiLipschitzDistortion_one_of_card_le_two
    {X : Type*} [MetricSpace X] [Fintype X] (hcard : Fintype.card X ≤ 2) :
    ∃ f : X → EuclideanSpace ℝ (Fin 1), IsBiLipschitzDistortion 1 f := by
  obtain ⟨f, hf⟩ := exists_isometry_euclidean_fin_one_of_card_le_two hcard
  exact ⟨f, hf.isBiLipschitzDistortion⟩

/-- Helper: in 1-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`, the distance between `u`
and `v` equals `|u 0 - v 0|`. -/
private lemma dist_euclidean_fin_one (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = |u 0 - v 0| := by
  have hsingle : u - v = EuclideanSpace.single 0 (u 0 - v 0) := by
    ext i; rw [Subsingleton.elim i 0]; simp
  rw [dist_eq_norm, hsingle, PiLp.norm_single, Real.norm_eq_abs]

/-- Sharp 1-dimensional distortion lower bound for the 3-point equilateral simplex: any map
`f : Fin 3 → EuclideanSpace ℝ (Fin 1)` satisfying two-sided distance bounds with lower scale
`c > 0` and upper scale `D * c` against `Metric.equilateralBasis 3` has distortion `2 ≤ D`. -/
theorem two_le_of_isBiLipschitzDistortion_equilateral_fin_three_dim_one
    {c D : ℝ} (hc : 0 < c) {f : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ i j : Fin 3,
      c * dist (equilateralBasis 3 i) (equilateralBasis 3 j) ≤ dist (f i) (f j) ∧
      dist (f i) (f j) ≤ D * c * dist (equilateralBasis 3 i) (equilateralBasis 3 j)) :
    2 ≤ D := by
  have hs2 : 0 < c * Real.sqrt 2 := mul_pos hc (Real.sqrt_pos.mpr (by norm_num))
  have h01 := hf 0 1
  have h12 := hf 1 2
  have h02 := hf 0 2
  rw [dist_equilateralBasis_of_ne (by decide), dist_euclidean_fin_one] at h01 h12 h02
  set a : ℝ := f 0 0
  set b : ℝ := f 1 0
  set d : ℝ := f 2 0
  have hcol : 2 * (c * Real.sqrt 2) ≤ D * (c * Real.sqrt 2) := by
    rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
      rcases abs_cases (b - d) with ⟨hbd, _⟩ | ⟨hbd, _⟩ <;>
      rcases abs_cases (a - d) with ⟨had, _⟩ | ⟨had, _⟩ <;>
      rw [hab] at h01 <;> rw [hbd] at h12 <;> rw [had] at h02 <;> linarith
  exact le_of_mul_le_mul_right hcol hs2

/-- The 3-point equilateral simplex `{e₀, e₁, e₂} ⊂ ℝ³` of side length $\sqrt{2}$ does not embed
isometrically into the 1-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_exists_isometry_equilateral_fin_three_dim_one :
    ¬ ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 1),
      ∀ i j : Fin 3, dist (f i) (f j) = dist (equilateralBasis 3 i) (equilateralBasis 3 j) := by
  rintro ⟨f, hf⟩
  have h2 : (2 : ℝ) ≤ 1 :=
    two_le_of_isBiLipschitzDistortion_equilateral_fin_three_dim_one (f := f) zero_lt_one fun i j ↦
      ⟨by linarith [hf i j], by linarith [hf i j]⟩
  norm_num at h2

end EquilateralSimplex

/-! ### 5. Two-Sided Relative Error, Non-Contracting Rescaling, and Euclidean Zero-Padding -/

section RelativeErrorAndPadding

/-- If `f : X → Y` between pseudometric spaces satisfies two-sided relative distance bounds
`(1 - ε) * dist x y ≤ dist (f x) (f y) ≤ (1 + ε) * dist x y` with `ε < 1`, then `f` has
scale-invariant bi-Lipschitz distortion at most `(1 + ε) / (1 - ε)`. -/
theorem isBiLipschitzDistortion_of_two_sided_rel_error
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {ε : ℝ} (hε₁ : ε < 1)
    (hf : ∀ x y : X,
      (1 - ε) * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ (1 + ε) * dist x y) :
    IsBiLipschitzDistortion ((1 + ε) / (1 - ε)) f :=
  IsBiLipschitzDistortion.of_dist_bounds (sub_pos.mpr hε₁) le_rfl hf

/-- Rescaling a map `f : X → V` into a real normed space that satisfies two-sided relative error
`(1 - ε) * dist x y ≤ dist (f x) (f y) ≤ (1 + ε) * dist x y` (`ε < 1`) by `(1 - ε)⁻¹` yields a
non-contracting map `g x = (1 - ε)⁻¹ • f x` with upper expansion `(1 + ε) / (1 - ε)` and
bi-Lipschitz distortion at most `(1 + ε) / (1 - ε)`. -/
theorem noncontracting_smul_of_two_sided_rel_error
    {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {ε : ℝ} (hε₁ : ε < 1)
    (hf : ∀ x y : X,
      (1 - ε) * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ (1 + ε) * dist x y) :
    (∀ x y : X,
      dist x y ≤ dist ((1 - ε)⁻¹ • f x) ((1 - ε)⁻¹ • f y) ∧
      dist ((1 - ε)⁻¹ • f x) ((1 - ε)⁻¹ • f y) ≤ ((1 + ε) / (1 - ε)) * dist x y) ∧
    IsBiLipschitzDistortion ((1 + ε) / (1 - ε)) (fun x ↦ (1 - ε)⁻¹ • f x) := by
  have hsub : 0 < 1 - ε := sub_pos.mpr hε₁
  have hinv : 0 < (1 - ε)⁻¹ := inv_pos.mpr hsub
  have hbounds :
      ∀ x y : X,
        dist x y ≤ dist ((1 - ε)⁻¹ • f x) ((1 - ε)⁻¹ • f y) ∧
        dist ((1 - ε)⁻¹ • f x) ((1 - ε)⁻¹ • f y) ≤ ((1 + ε) / (1 - ε)) * dist x y := by
    intro x y
    have hdist :
        dist ((1 - ε)⁻¹ • f x) ((1 - ε)⁻¹ • f y) = (1 - ε)⁻¹ * dist (f x) (f y) := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hinv, ← dist_eq_norm]
    rw [hdist]
    obtain ⟨hlo, hhi⟩ := hf x y
    exact ⟨(le_inv_mul_iff₀ hsub).mpr hlo, by
      rw [inv_mul_eq_div, div_le_iff₀ hsub, div_mul_eq_mul_div, div_mul_cancel₀ _ hsub.ne']
      exact hhi⟩
  refine ⟨hbounds, ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := hbounds x y
  simpa using ⟨hlo, hhi⟩

/-- Calibration identity for converting target multiplicative distortion `1 + δ` (`0 < δ ≤ 1`)
into two-sided relative error `ε = δ / (2 + δ)`: we have `0 < ε < 1 / 2`,
`(1 + ε) / (1 - ε) = 1 + δ`, and `ε⁻¹ ≤ 3 * δ⁻¹`. -/
theorem two_sided_eps_div_two_add_eps {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    0 < δ / (2 + δ) ∧
    δ / (2 + δ) < 1 / 2 ∧
    (1 + δ / (2 + δ)) / (1 - δ / (2 + δ)) = 1 + δ ∧
    (δ / (2 + δ))⁻¹ ≤ 3 * δ⁻¹ := by
  have hden : 0 < 2 + δ := by linarith
  refine ⟨div_pos hδ₀ hden, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  · have hsub : 1 - δ / (2 + δ) = 2 / (2 + δ) := by field_simp; ring
    have hadd : 1 + δ / (2 + δ) = (2 + 2 * δ) / (2 + δ) := by field_simp; ring
    rw [hadd, hsub, div_div_div_cancel_right₀ hden.ne']
    ring
  · rw [inv_div]
    calc (2 + δ) / δ ≤ 3 / δ := div_le_div_of_nonneg_right (by linarith) hδ₀.le
      _ = 3 * δ⁻¹ := div_eq_mul_inv 3 δ

private lemma sum_sq_zero_pad {m₀ : ℕ} (v : EuclideanSpace ℝ (Fin m₀)) :
    ∀ {m : ℕ} (_ : m₀ ≤ m),
      (∑ j : Fin m, (if h : j.val < m₀ then v ⟨j.val, h⟩ else (0 : ℝ)) ^ 2) =
        ∑ i : Fin m₀, (v i) ^ 2 := by
  intro m hle
  induction m, hle using Nat.le_induction with
  | base =>
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.isLt, ↓reduceDIte]
  | succ m hle ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last m).val < m₀ := by simp [Fin.last, Nat.not_lt.mpr hle]
    have hcast :
        (∑ i : Fin m, (if h : (i.castSucc).val < m₀ then v ⟨(i.castSucc).val, h⟩ else 0) ^ 2) =
          ∑ i : Fin m, (if h : i.val < m₀ then v ⟨i.val, h⟩ else 0) ^ 2 := rfl
    simp only [hcast, ih, hlast, ↓reduceDIte]
    ring

/-- Isometric linear zero-padding embedding
`EuclideanSpace ℝ (Fin m₀) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)` for `m₀ ≤ m`, extending a vector in
`ℝ^{m₀}` by zeros in coordinates `m₀ ≤ j < m`. -/
noncomputable def euclideanZeroPad {m₀ m : ℕ} (hle : m₀ ≤ m) :
    EuclideanSpace ℝ (Fin m₀) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 fun j ↦ if h : j.val < m₀ then v ⟨j.val, h⟩ else 0
  map_add' u v := by
    ext j
    change (if h : j.val < m₀ then (u + v) ⟨j.val, h⟩ else 0) =
      (if h : j.val < m₀ then u ⟨j.val, h⟩ else 0) +
      (if h : j.val < m₀ then v ⟨j.val, h⟩ else 0)
    split_ifs with h <;> simp
  map_smul' c v := by
    ext j
    change (if h : j.val < m₀ then (c • v) ⟨j.val, h⟩ else 0) =
      c * (if h : j.val < m₀ then v ⟨j.val, h⟩ else 0)
    split_ifs with h <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa [Real.norm_eq_abs, sq_abs] using sum_sq_zero_pad v hle

/-- Coordinate evaluation of `Metric.euclideanZeroPad`. -/
@[simp, grind =]
theorem euclideanZeroPad_apply {m₀ m : ℕ} (hle : m₀ ≤ m)
    (v : EuclideanSpace ℝ (Fin m₀)) (j : Fin m) :
    euclideanZeroPad hle v j = if h : j.val < m₀ then v ⟨j.val, h⟩ else 0 := by
  rfl

end RelativeErrorAndPadding

/-! ### 6. General Hilbert-Space Johnson–Lindenstrauss Flattening -/

section JohnsonLindenstrauss

/-- **Finite-Configuration Linear Isometric Reduction from Hilbert Space**:
for any finite family `ι : X → E` in an arbitrary (possibly infinite-dimensional or non-complete)
real inner product space `E`, there exist a finite dimension `d ≤ Fintype.card X` and a linear map
`ψ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)` preserving all pairwise distances and norms on `ι(X)`. -/
theorem exists_linearMap_euclidean_isometry_of_fintype
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [Fintype X] (ι : X → E) :
    ∃ (d : ℕ) (ψ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
      d ≤ Fintype.card X ∧
      (∀ x : X, ‖ψ (ι x)‖ = ‖ι x‖) ∧
      (∀ x y : X, dist (ψ (ι x)) (ψ (ι y)) = dist (ι x) (ι y)) := by
  classical
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range ι)
  have _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range ι)
  let d : ℕ := Module.finrank ℝ U
  have hrange : (Finset.univ.image ι : Set E) = Set.range ι := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hd_le : d ≤ Fintype.card X := by
    calc d = Module.finrank ℝ (Submodule.span ℝ (Finset.univ.image ι : Set E)) := by
          dsimp [d, U]; rw [hrange]
      _ ≤ (Finset.univ.image ι).card := finrank_span_finset_le_card _
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card X := Finset.card_univ
  let b : OrthonormalBasis (Fin d) ℝ U := stdOrthonormalBasis ℝ U
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  let ψ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.repr.toLinearEquiv.toLinearMap.comp (U.projectionOnto V hUV)
  have hψ_eq : ∀ x : X, ψ (ι x) = b.repr ⟨ι x, Submodule.subset_span ⟨x, rfl⟩⟩ := fun x ↦ by
    dsimp [ψ]
    rw [U.projectionOnto_apply_of_mem_left hUV (Submodule.subset_span ⟨x, rfl⟩)]
  refine ⟨d, ψ, hd_le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hψ_eq x, b.repr.norm_map]; rfl
  · rw [hψ_eq x, hψ_eq y, b.repr.dist_map]; rfl

/-- **Hilbert-Space Johnson–Lindenstrauss Flattening Theorem**:
for any finite family `ι : X → E` in a real inner product space `E` and any `0 < ε < 1 / 2`,
there exists a linear map `L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m₀)` with
`m₀ = ⌈12 * ε⁻¹ ^ 2 * Real.log (Fintype.card X)⌉` preserving all pairwise distances on `ι(X)`
within a multiplicative factor `1 ± ε`. -/
theorem johnson_lindenstrauss
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [Fintype X] (ι : X → E)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Nat.ceil (12 * ε⁻¹ ^ 2 * Real.log (Fintype.card X)))),
      ∀ x y : X,
        (1 - ε) * dist (ι x) (ι y) ≤ dist (L (ι x)) (L (ι y)) ∧
        dist (L (ι x)) (L (ι y)) ≤ (1 + ε) * dist (ι x) (ι y) := by
  set M : ℕ := Fintype.card X
  set m₀ : ℕ := Nat.ceil (12 * ε⁻¹ ^ 2 * Real.log (M : ℝ))
  by_cases hM : M ≤ 1
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hM
    exact ⟨0, fun x y ↦ by rw [hsub.elim x y]; simp⟩
  · push Not at hM
    obtain ⟨d, ψ, -, -, hψ_dist⟩ := exists_linearMap_euclidean_isometry_of_fintype ι
    let eX : Fin M ≃ X := (Fintype.equivFin X).symm
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
    have hden_ge : ε ^ 2 / 3 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by nlinarith [sq_pos_of_pos hε₀]
    have hk : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (m₀ : ℝ) := by
      calc 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3)
          ≤ 4 * Real.log (M : ℝ) / (ε ^ 2 / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 12 * ε⁻¹ ^ 2 * Real.log (M : ℝ) := by field_simp; ring
        _ ≤ (m₀ : ℝ) := Nat.le_ceil _
    obtain ⟨φ, hφ⟩ :=
      ProbabilityTheory.exists_linearMap_johnsonLindenstrauss (M := M) (n := d) (k := m₀)
        (by omega) hε₀ (by linarith) hk (fun i ↦ ψ (ι (eX i)))
    refine ⟨φ.comp ψ, fun x y ↦ ?_⟩
    obtain ⟨hlo_sq, hhi_sq⟩ := hφ (eX.symm x) (eX.symm y)
    simp only [Equiv.apply_symm_apply] at hlo_sq hhi_sq
    rw [← dist_eq_norm, ← dist_eq_norm, hψ_dist x y] at hlo_sq hhi_sq
    have hd_nonneg : 0 ≤ dist (ι x) (ι y) := dist_nonneg
    have hL_nonneg : 0 ≤ dist (φ (ψ (ι x))) (φ (ψ (ι y))) := dist_nonneg
    change (1 - ε) * dist (ι x) (ι y) ≤ dist (φ (ψ (ι x))) (φ (ψ (ι y))) ∧
      dist (φ (ψ (ι x))) (φ (ψ (ι y))) ≤ (1 + ε) * dist (ι x) (ι y)
    have h1_sub : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
    have h1_add : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith [sq_pos_of_pos hε₀]
    have hsq_lo : ((1 - ε) * dist (ι x) (ι y)) ^ 2 ≤ dist (φ (ψ (ι x))) (φ (ψ (ι y))) ^ 2 := by
      calc ((1 - ε) * dist (ι x) (ι y)) ^ 2
          = (1 - ε) ^ 2 * dist (ι x) (ι y) ^ 2 := mul_pow _ _ 2
        _ ≤ (1 - ε) * dist (ι x) (ι y) ^ 2 := mul_le_mul_of_nonneg_right h1_sub (sq_nonneg _)
        _ ≤ dist (φ (ψ (ι x))) (φ (ψ (ι y))) ^ 2 := hlo_sq
    have hsq_hi : dist (φ (ψ (ι x))) (φ (ψ (ι y))) ^ 2 ≤ ((1 + ε) * dist (ι x) (ι y)) ^ 2 := by
      calc dist (φ (ψ (ι x))) (φ (ψ (ι y))) ^ 2
          ≤ (1 + ε) * dist (ι x) (ι y) ^ 2 := hhi_sq
        _ ≤ (1 + ε) ^ 2 * dist (ι x) (ι y) ^ 2 := mul_le_mul_of_nonneg_right h1_add (sq_nonneg _)
        _ = ((1 + ε) * dist (ι x) (ι y)) ^ 2 := (mul_pow _ _ 2).symm
    have hlo_nonneg : 0 ≤ (1 - ε) * dist (ι x) (ι y) := mul_nonneg (by linarith) hd_nonneg
    have hhi_nonneg : 0 ≤ (1 + ε) * dist (ι x) (ι y) := mul_nonneg (by linarith) hd_nonneg
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Non-Contracting Johnson–Lindenstrauss `(1 + δ)`-Distortion Embedding into `ℝ^m`**:
for any finite family `ι : X → E` in a real inner product space `E`, any `0 < δ ≤ 1`, and any
target dimension `m ≥ ⌈12 * (δ / (2 + δ))⁻¹ ^ 2 * Real.log (Fintype.card X)⌉`, there exists a map
`f : X → EuclideanSpace ℝ (Fin m)` satisfying
`dist (ι x) (ι y) ≤ dist (f x) (f y) ≤ (1 + δ) * dist (ι x) (ι y)` for all `x, y : X`; moreover,
whenever `X` carries a pseudometric and `ι` is an isometry, `f` has bi-Lipschitz distortion at
most `1 + δ`. -/
theorem exists_jl_isBiLipschitzDistortion_of_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [Fintype X] (ι : X → E)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {m : ℕ} (hm : Nat.ceil (12 * (δ / (2 + δ))⁻¹ ^ 2 * Real.log (Fintype.card X)) ≤ m) :
    ∃ f : X → EuclideanSpace ℝ (Fin m),
      (∀ x y : X,
        dist (ι x) (ι y) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (1 + δ) * dist (ι x) (ι y)) ∧
      (∀ [PseudoMetricSpace X], Isometry ι → IsBiLipschitzDistortion (1 + δ) f) := by
  obtain ⟨hε₀, hε₁, hratio, -⟩ := two_sided_eps_div_two_add_eps hδ₀ hδ₁
  obtain ⟨L, hL⟩ := johnson_lindenstrauss ι hε₀ hε₁
  let pad := euclideanZeroPad hm
  let g : X → EuclideanSpace ℝ (Fin m) := fun x ↦ (1 - δ / (2 + δ))⁻¹ • pad (L (ι x))
  have hpad :
      ∀ x y : X,
        (1 - δ / (2 + δ)) * dist (ι x) (ι y) ≤ dist (pad (L (ι x))) (pad (L (ι y))) ∧
        dist (pad (L (ι x))) (pad (L (ι y))) ≤ (1 + δ / (2 + δ)) * dist (ι x) (ι y) :=
    fun x y ↦ by simpa [pad, LinearIsometry.dist_map] using hL x y
  have hsub : 0 < 1 - δ / (2 + δ) := by linarith
  have hinv : 0 < (1 - δ / (2 + δ))⁻¹ := inv_pos.mpr hsub
  have hg :
      ∀ x y : X,
        dist (ι x) (ι y) ≤ dist (g x) (g y) ∧
        dist (g x) (g y) ≤ (1 + δ) * dist (ι x) (ι y) := by
    intro x y
    have hdist :
        dist (g x) (g y) = (1 - δ / (2 + δ))⁻¹ * dist (pad (L (ι x))) (pad (L (ι y))) := by
      dsimp [g]
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hinv, ← dist_eq_norm]
    rw [hdist, ← hratio]
    obtain ⟨hlo, hhi⟩ := hpad x y
    exact ⟨(le_inv_mul_iff₀ hsub).mpr hlo, by
      rw [inv_mul_eq_div, div_le_iff₀ hsub, div_mul_eq_mul_div, div_mul_cancel₀ _ hsub.ne']
      exact hhi⟩
  refine ⟨g, hg, fun hι ↦ ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := hg x y
  rw [hι.dist_eq x y] at hlo hhi
  simpa using ⟨hlo, hhi⟩

end JohnsonLindenstrauss

end Metric
