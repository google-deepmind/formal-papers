module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov

/-!
# Kolmogorov $n$-Widths of Subsets of Normed Spaces

This module develops worst-case subspace approximation error `Metric.worstApproxError` and the
Kolmogorov $n$-width `Metric.kolmogorovWidth` of subsets of seminormed vector spaces, together with
orthogonal-projection formulas and finite-snapshot root-mean-square (RMS) upper bounds in inner
product spaces, a bridge to `TauCeti`'s operator Kolmogorov numbers
`ContinuousLinearMap.kolmogorovNumber`, exact unit-ball widths over complete densely normed fields,
and concrete witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Metric.worstApproxError`, `Metric.worstApproxError_def`,
  `Metric.bddAbove_image_infDist_of_isBounded`, `Metric.worstApproxError_nonneg`,
  `Metric.worstApproxError_le`, `Metric.infDist_le_worstApproxError`,
  `Metric.worstApproxError_le_iff`, `Metric.worstApproxError_empty`,
  `Metric.worstApproxError_bot`, `Metric.worstApproxError_top`,
  `Metric.worstApproxError_eq_zero_of_subset`, `Metric.worstApproxError_mono_set`,
  `Metric.worstApproxError_anti_subspace`, `Metric.infDist_smul_submodule`,
  `Metric.worstApproxError_smul`, `Metric.infDist_map_clm_le`,
  `Metric.worstApproxError_image_clm_le`: worst-case subspace approximation error calculus.
* `Metric.infDist_eq_norm_sub_starProjection`,
  `Metric.infDist_eq_norm_orthogonal_starProjection`,
  `Metric.worstApproxError_eq_sSup_norm_sub_starProjection`,
  `Metric.worstApproxError_eq_sSup_norm_orthogonal_starProjection`,
  `Metric.worstApproxError_range_le_sqrt_sum_norm_sub_starProjection_sq`: Hilbert-space
  orthogonal-projection distance identities and finite-snapshot RMS bound.
* `Metric.kolmogorovWidth`, `Metric.kolmogorovWidth_def`, `Metric.kolmogorovWidth_nonneg`,
  `Metric.kolmogorovWidth_le_worstApproxError`, `Metric.le_kolmogorovWidth_iff`,
  `Metric.kolmogorovWidth_le_of_forall_infDist_le`, `Metric.kolmogorovWidth_empty`,
  `Metric.kolmogorovWidth_antitone`, `Metric.kolmogorovWidth_mono_set`,
  `Metric.kolmogorovWidth_zero`, `Metric.kolmogorovWidth_eq_zero_of_subset_subspace`,
  `Metric.kolmogorovWidth_eq_zero_of_finrank_le`, `Metric.kolmogorovWidth_smul`,
  `Metric.kolmogorovWidth_image_clm_le`: Kolmogorov $n$-width calculus.
* `Metric.worstApproxError_image_closedBall_eq_norm_mkQL_comp`,
  `Metric.kolmogorovWidth_image_closedBall_eq_kolmogorovNumber`,
  `Metric.kolmogorovWidth_closedBall_zero_one`, `Metric.kolmogorovWidth_closedBall_zero`:
  operator Kolmogorov number bridge and closed-ball widths.
* `Metric.kolmogorovWidth_range_le_sqrt_sum_norm_sub_starProjection_sq`:
  Hilbert-space finite-snapshot RMS upper bound on `Metric.kolmogorovWidth`.
* `Metric.kolmogorovWidth_euclideanTwo_closedBall_zero`,
  `Metric.kolmogorovWidth_euclideanTwo_closedBall_one`,
  `Metric.kolmogorovWidth_euclideanTwo_closedBall_two`,
  `Metric.kolmogorovWidth_euclideanTwo_unitSegment_zero`,
  `Metric.kolmogorovWidth_euclideanTwo_unitSegment_one`: nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open scoped NNReal Pointwise

namespace Metric

/-! ### Worst-Case Subspace Approximation Error -/

section WorstApproxErrorSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Worst-case approximation error of a subset `S : Set E` by a submodule `V : Submodule 𝕜 E`,
defined as the supremum of point-to-subspace distances `Metric.infDist x (V : Set E)` over `x ∈ S`.
Because `sSup` on `ℝ` defaults to `0` on empty or unbounded sets, quantitative lemmas carry explicit
`S.Nonempty` and `BddAbove` (or `Bornology.IsBounded S`) hypotheses. -/
noncomputable def worstApproxError (S : Set E) (V : Submodule 𝕜 E) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x (V : Set E)) '' S)

/-- Definitional formula for `Metric.worstApproxError`. -/
theorem worstApproxError_def (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxError S V = sSup ((fun x ↦ Metric.infDist x (V : Set E)) '' S) :=
  rfl

/-- On any bounded subset `S : Set E`, the distances `Metric.infDist x (V : Set E)` are bounded
above for every submodule `V : Submodule 𝕜 E`. -/
theorem bddAbove_image_infDist_of_isBounded {S : Set E} (hS : Bornology.IsBounded S)
    (V : Submodule 𝕜 E) :
    BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxC : dist x 0 ≤ C := by
    simpa [Metric.mem_closedBall] using hC hx
  exact (Metric.infDist_le_dist_of_mem (V.zero_mem : (0 : E) ∈ (V : Set E))).trans hxC

/-- The worst-case approximation error is always nonnegative. -/
theorem worstApproxError_nonneg (S : Set E) (V : Submodule 𝕜 E) :
    0 ≤ worstApproxError S V :=
  Real.sSup_nonneg <| by
    rintro _ ⟨x, -, rfl⟩
    exact Metric.infDist_nonneg

/-- A nonnegative uniform bound on point-to-subspace distances over `S` bounds
`Metric.worstApproxError S V`. -/
theorem worstApproxError_le {S : Set E} {V : Submodule 𝕜 E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist x (V : Set E) ≤ r) :
    worstApproxError S V ≤ r :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Every element of `S` has distance to `V` at most `Metric.worstApproxError S V`, provided the
distance image is bounded above. -/
theorem infDist_le_worstApproxError {S : Set E} {V : Submodule 𝕜 E}
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S)) {x : E} (hx : x ∈ S) :
    Metric.infDist x (V : Set E) ≤ worstApproxError S V :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `Metric.worstApproxError S V` for nonempty subsets with
bounded distance image. -/
theorem worstApproxError_le_iff {S : Set E} {V : Submodule 𝕜 E} (hS : S.Nonempty)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S)) {r : ℝ} :
    worstApproxError S V ≤ r ↔ ∀ x ∈ S, Metric.infDist x (V : Set E) ≤ r := by
  rw [worstApproxError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

@[simp]
theorem worstApproxError_empty (V : Submodule 𝕜 E) :
    worstApproxError (∅ : Set E) V = 0 := by
  simp [worstApproxError_def]

@[simp]
theorem worstApproxError_bot (S : Set E) :
    worstApproxError S (⊥ : Submodule 𝕜 E) = sSup (norm '' S) := by
  simp [worstApproxError_def, Metric.infDist_singleton, dist_zero_right]

/-- If `S ⊆ V`, then the worst-case approximation error of `S` by `V` vanishes. -/
theorem worstApproxError_eq_zero_of_subset {S : Set E} {V : Submodule 𝕜 E}
    (h : S ⊆ (V : Set E)) :
    worstApproxError S V = 0 :=
  le_antisymm
    (worstApproxError_le le_rfl fun _ hx ↦ (Metric.infDist_zero_of_mem (h hx)).le)
    (worstApproxError_nonneg S V)

@[simp]
theorem worstApproxError_top (S : Set E) :
    worstApproxError S (⊤ : Submodule 𝕜 E) = 0 :=
  worstApproxError_eq_zero_of_subset fun _ _ ↦ trivial

/-- Worst-case approximation error is monotone in the approximated set `S`, provided the larger set
has bounded distance image. -/
theorem worstApproxError_mono_set {S₁ S₂ : Set E} {V : Submodule 𝕜 E} (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S₂)) :
    worstApproxError S₁ V ≤ worstApproxError S₂ V :=
  worstApproxError_le (worstApproxError_nonneg S₂ V) fun _ hx ↦
    infDist_le_worstApproxError hbdd (hsub hx)

/-- Worst-case approximation error is antitone in the approximating subspace `V`, provided the
smaller subspace has bounded distance image. -/
theorem worstApproxError_anti_subspace {S : Set E} {V₁ V₂ : Submodule 𝕜 E} (hV : V₁ ≤ V₂)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V₁ : Set E)) '' S)) :
    worstApproxError S V₂ ≤ worstApproxError S V₁ :=
  worstApproxError_le (worstApproxError_nonneg S V₁) fun _ hx ↦
    (Metric.infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩).trans
      (infDist_le_worstApproxError hbdd hx)

end WorstApproxErrorSemiring

section WorstApproxErrorNormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma infDist_smul_submodule_le (c : 𝕜) (x : E) (V : Submodule 𝕜 E) :
    Metric.infDist (c • x) (V : Set E) ≤ ‖c‖ * Metric.infDist x (V : Set E) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infDist_zero_of_mem V.zero_mem]
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    conv_rhs => rw [Metric.infDist_eq_iInf]
    have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
    rw [← div_le_iff₀' hcnorm]
    refine le_ciInf fun v ↦ ?_
    rw [div_le_iff₀' hcnorm]
    calc
      Metric.infDist (c • x) (V : Set E)
          ≤ dist (c • x) (c • (v : E)) :=
            Metric.infDist_le_dist_of_mem (V.smul_mem c v.property)
      _ = ‖c‖ * dist x (v : E) := by
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]

/-- Scaling a vector scales its distance to a submodule by `‖c‖`. -/
theorem infDist_smul_submodule (c : 𝕜) (x : E) (V : Submodule 𝕜 E) :
    Metric.infDist (c • x) (V : Set E) = ‖c‖ * Metric.infDist x (V : Set E) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infDist_zero_of_mem V.zero_mem]
  · refine le_antisymm (infDist_smul_submodule_le c x V) ?_
    have hinv := infDist_smul_submodule_le c⁻¹ (c • x) V
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc
      ‖c‖ * Metric.infDist x (V : Set E)
          ≤ ‖c‖ * (‖c‖⁻¹ * Metric.infDist (c • x) (V : Set E)) :=
            mul_le_mul_of_nonneg_left hinv hcnorm.le
      _ = Metric.infDist (c • x) (V : Set E) := by
            rw [← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

/-- Scaling a set by `c : 𝕜` scales its worst-case approximation error by `‖c‖`. -/
theorem worstApproxError_smul (c : 𝕜) (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxError (c • S) V = ‖c‖ * worstApproxError S V := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ (V : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [worstApproxError_eq_zero_of_subset hsub]
  · rw [worstApproxError_def, worstApproxError_def, ← smul_eq_mul,
      ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Metric.infDist x (V : Set E), ⟨x, hx, rfl⟩, (infDist_smul_submodule c x V).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, infDist_smul_submodule c x V⟩

end WorstApproxErrorNormedField

section WorstApproxErrorCLM

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` scales point-to-subspace distances by at
most `‖T‖`. -/
theorem infDist_map_clm_le (T : E →L[𝕜] F) (x : E) (V : Submodule 𝕜 E) :
    Metric.infDist (T x) (V.map T.toLinearMap : Set F) ≤
      ‖T‖ * Metric.infDist x (V : Set E) := by
  by_cases hT : ‖T‖ = 0
  · have hzero : ‖T x‖ = 0 :=
      le_antisymm ((T.le_opNorm x).trans (by simp [hT])) (norm_nonneg _)
    have hle : Metric.infDist (T x) (V.map T.toLinearMap : Set F) ≤ 0 := by
      calc
        Metric.infDist (T x) (V.map T.toLinearMap : Set F)
            ≤ dist (T x) 0 := Metric.infDist_le_dist_of_mem (V.map T.toLinearMap).zero_mem
        _ = ‖T x‖ := dist_zero_right _
        _ = 0 := hzero
    simpa [hT] using hle
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    conv_rhs => rw [Metric.infDist_eq_iInf]
    have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
    rw [← div_le_iff₀' hTpos]
    refine le_ciInf fun v ↦ ?_
    rw [div_le_iff₀' hTpos]
    calc
      Metric.infDist (T x) (V.map T.toLinearMap : Set F)
          ≤ dist (T x) (T v) :=
            Metric.infDist_le_dist_of_mem ⟨v.val, v.property, rfl⟩
      _ = ‖T (x - v)‖ := by rw [dist_eq_norm, ← map_sub]
      _ ≤ ‖T‖ * dist x (v : E) := by
            rw [dist_eq_norm]
            exact T.le_opNorm _

/-- Pushing a set `S` and approximating subspace `V` forward along a continuous linear operator
`T : E →L[𝕜] F` scales the worst-case approximation error by at most `‖T‖`. -/
theorem worstApproxError_image_clm_le (T : E →L[𝕜] F) {S : Set E} {V : Submodule 𝕜 E}
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S)) :
    worstApproxError (T '' S) (V.map T.toLinearMap) ≤ ‖T‖ * worstApproxError S V := by
  refine worstApproxError_le (mul_nonneg (norm_nonneg T) (worstApproxError_nonneg S V)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (infDist_map_clm_le T x V).trans
    (mul_le_mul_of_nonneg_left (infDist_le_worstApproxError hbdd hx) (norm_nonneg T))

end WorstApproxErrorCLM

section WorstApproxErrorInnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an inner product space, the distance from `x` to a subspace `V` with orthogonal projection
equals the norm of the residual `x - V.starProjection x`. -/
theorem infDist_eq_norm_sub_starProjection (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    (x : E) :
    Metric.infDist x (V : Set E) = ‖x - V.starProjection x‖ := by
  rw [← V.dist_starProjection_eq_infDist x, dist_eq_norm]

/-- In an inner product space, the distance from `x` to a subspace `V` with orthogonal projection
equals `‖Vᗮ.starProjection x‖`. -/
theorem infDist_eq_norm_orthogonal_starProjection (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    (x : E) :
    Metric.infDist x (V : Set E) = ‖Vᗮ.starProjection x‖ := by
  rw [infDist_eq_norm_sub_starProjection V x, V.starProjection_orthogonal_val x]

/-- Orthogonal-projection residual formula for `Metric.worstApproxError` in an inner product
space. -/
theorem worstApproxError_eq_sSup_norm_sub_starProjection (S : Set E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    worstApproxError S V = sSup ((fun x ↦ ‖x - V.starProjection x‖) '' S) := by
  simp_rw [worstApproxError_def, infDist_eq_norm_sub_starProjection]

/-- Orthogonal-complement projection formula for `Metric.worstApproxError` in an inner product
space. -/
theorem worstApproxError_eq_sSup_norm_orthogonal_starProjection (S : Set E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    worstApproxError S V = sSup ((fun x ↦ ‖Vᗮ.starProjection x‖) '' S) := by
  simp_rw [worstApproxError_def, infDist_eq_norm_orthogonal_starProjection]

/-- Finite-snapshot root-mean-square (RMS) upper bound on `Metric.worstApproxError` in an inner
product space: the worst-case projection residual over a finite indexed family `u : ι → E` is
bounded by the $\ell^2$ norm of all projection residuals. -/
theorem worstApproxError_range_le_sqrt_sum_norm_sub_starProjection_sq {ι : Type*} [Fintype ι]
    (u : ι → E) (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] :
    worstApproxError (Set.range u) V ≤
      Real.sqrt (∑ k, ‖u k - V.starProjection (u k)‖ ^ 2) := by
  refine worstApproxError_le (Real.sqrt_nonneg _) ?_
  rintro _ ⟨k, rfl⟩
  rw [infDist_eq_norm_sub_starProjection V (u k), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j - V.starProjection (u j)‖) (Finset.mem_univ k))

end WorstApproxErrorInnerProduct

/-! ### Kolmogorov $n$-Width of a Subset -/

section KolmogorovWidthSemiring

/-- The Kolmogorov $n$-width of a subset `S : Set E` over a scalar semiring `𝕜`: the infimum of
the worst-case approximation error `Metric.worstApproxError S V` over all `𝕜`-submodules `V ≤ E`
of rank at most `n` for which the distances `Metric.infDist x V` (`x ∈ S`) are bounded above. -/
noncomputable def kolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
    BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r }

/-- Definitional formula for `Metric.kolmogorovWidth`. -/
theorem kolmogorovWidth_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidth 𝕜 S n =
      sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r } :=
  rfl

private lemma bddBelow_kolmogorovWidthSet (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧ worstApproxError S V = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨V, -, -, rfl⟩
  exact worstApproxError_nonneg S V

/-- The Kolmogorov $n$-width is always nonnegative. -/
theorem kolmogorovWidth_nonneg (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ kolmogorovWidth 𝕜 S n :=
  Real.sInf_nonneg <| by
    rintro _ ⟨V, -, -, rfl⟩
    exact worstApproxError_nonneg S V

section ImplicitScalar

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Every admissible subspace `V` of rank at most `n` with bounded distance image gives an upper
bound on `Metric.kolmogorovWidth 𝕜 S n`. -/
theorem kolmogorovWidth_le_worstApproxError {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S)) :
    kolmogorovWidth 𝕜 S n ≤ worstApproxError S V :=
  csInf_le (bddBelow_kolmogorovWidthSet 𝕜 S n) ⟨V, hV, hbdd, rfl⟩

/-- If a subspace `V` of rank at most `n` approximates every `x ∈ S` within a nonnegative tolerance
`r`, then `Metric.kolmogorovWidth 𝕜 S n ≤ r`. -/
theorem kolmogorovWidth_le_of_forall_infDist_le {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist x (V : Set E) ≤ r) :
    kolmogorovWidth 𝕜 S n ≤ r := by
  have hbdd : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) :=
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  exact (kolmogorovWidth_le_worstApproxError hV hbdd).trans (worstApproxError_le hr h)

/-- If `S` is contained in a subspace `V` of rank at most `n`, then `Metric.kolmogorovWidth 𝕜 S n`
vanishes. -/
theorem kolmogorovWidth_eq_zero_of_subset_subspace {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) (hsub : S ⊆ (V : Set E)) :
    kolmogorovWidth 𝕜 S n = 0 :=
  le_antisymm
    (kolmogorovWidth_le_of_forall_infDist_le hV le_rfl
      fun _ hx ↦ (Metric.infDist_zero_of_mem (hsub hx)).le)
    (kolmogorovWidth_nonneg 𝕜 S n)

end ImplicitScalar

end KolmogorovWidthSemiring

section KolmogorovWidthNontrivialSemiring

private lemma nonempty_kolmogorovWidthSet_of_isBounded (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) :
    { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) ∧
        worstApproxError S V = r }.Nonempty :=
  ⟨worstApproxError S (⊥ : Submodule 𝕜 E), ⊥, by simp,
    bddAbove_image_infDist_of_isBounded hS ⊥, rfl⟩

/-- Lower-bound characterization of `Metric.kolmogorovWidth 𝕜 S n` on any bounded subset `S`: a
real number `r` lies below `d_n(S)` if and only if it lies below `Metric.worstApproxError S V` for
every subspace `V` of rank at most `n`. -/
theorem le_kolmogorovWidth_iff {𝕜 E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S)
    {n : ℕ} {r : ℝ} :
    r ≤ kolmogorovWidth 𝕜 S n ↔
      ∀ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n → r ≤ worstApproxError S V := by
  rw [kolmogorovWidth_def,
    le_csInf_iff (bddBelow_kolmogorovWidthSet 𝕜 S n)
      (nonempty_kolmogorovWidthSet_of_isBounded 𝕜 hS n)]
  constructor
  · intro h V hV
    exact h (worstApproxError S V) ⟨V, hV, bddAbove_image_infDist_of_isBounded hS V, rfl⟩
  · rintro h _ ⟨V, hV, -, rfl⟩
    exact h V hV

@[simp]
theorem kolmogorovWidth_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    kolmogorovWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    (kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 E)) (by simp) le_rfl (by simp))
    (kolmogorovWidth_nonneg 𝕜 ∅ n)

/-- On any bounded subset `S`, the Kolmogorov $n$-width is antitone (nonincreasing) in `n`. -/
theorem kolmogorovWidth_antitone (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (kolmogorovWidth 𝕜 S) := by
  intro m n hmn
  refine (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_
  exact kolmogorovWidth_le_worstApproxError
    (hV.trans (by exact_mod_cast hmn)) (bddAbove_image_infDist_of_isBounded hS V)

/-- Kolmogorov $n$-width is monotone under subset inclusion when the larger set is bounded. -/
theorem kolmogorovWidth_mono_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    kolmogorovWidth 𝕜 S₁ n ≤ kolmogorovWidth 𝕜 S₂ n := by
  have hS₁ : Bornology.IsBounded S₁ := hS₂.subset hsub
  refine (le_kolmogorovWidth_iff hS₂).mpr fun V hV ↦ ?_
  exact (kolmogorovWidth_le_worstApproxError hV (bddAbove_image_infDist_of_isBounded hS₁ V)).trans
    (worstApproxError_mono_set hsub (bddAbove_image_infDist_of_isBounded hS₂ V))

end KolmogorovWidthNontrivialSemiring

section KolmogorovWidthDivisionRing

/-- On any bounded subset `S`, the $0$-th Kolmogorov width equals the supremum norm
`sSup (norm '' S)`. -/
theorem kolmogorovWidth_zero (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    kolmogorovWidth 𝕜 S 0 = sSup (norm '' S) := by
  refine le_antisymm ?_ ((le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_)
  · simpa [worstApproxError_bot] using
      kolmogorovWidth_le_worstApproxError (V := (⊥ : Submodule 𝕜 E)) (by simp)
        (bddAbove_image_infDist_of_isBounded hS ⊥)
  · have hbot : V = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV)
    subst hbot
    simp [worstApproxError_bot]

/-- In a finite-dimensional space of dimension at most `n`, every subset has vanishing Kolmogorov
$n$-width. -/
theorem kolmogorovWidth_eq_zero_of_finrank_le (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [Module.Finite 𝕜 E] (S : Set E) {n : ℕ}
    (hdim : Module.finrank 𝕜 E ≤ n) :
    kolmogorovWidth 𝕜 S n = 0 := by
  have htop : Module.rank 𝕜 (⊤ : Submodule 𝕜 E) ≤ n := by
    rw [rank_top, ← Module.finrank_eq_rank]
    exact_mod_cast hdim
  exact kolmogorovWidth_eq_zero_of_subset_subspace htop fun _ _ ↦ trivial

end KolmogorovWidthDivisionRing

section KolmogorovWidthNormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma isBounded_smul_set (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (c • S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖c‖ * max C 0)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 := by
    have hx' : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    exact hx'.trans (le_max_left _ _)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
  exact mul_le_mul_of_nonneg_left hxC (norm_nonneg c)

private lemma kolmogorovWidth_smul_le (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 (c • S) n ≤ ‖c‖ * kolmogorovWidth 𝕜 S n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [kolmogorovWidth_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) hsub]
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← div_le_iff₀' hcnorm]
    refine (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_
    rw [div_le_iff₀' hcnorm, ← worstApproxError_smul c S V]
    exact kolmogorovWidth_le_worstApproxError hV
      (bddAbove_image_infDist_of_isBounded (isBounded_smul_set c hS) V)

/-- Scaling a bounded set `S` by `c : 𝕜` scales its Kolmogorov $n$-width by `‖c‖`. -/
theorem kolmogorovWidth_smul (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidth 𝕜 (c • S) n = ‖c‖ * kolmogorovWidth 𝕜 S n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [kolmogorovWidth_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) hsub]
  · refine le_antisymm (kolmogorovWidth_smul_le c hS n) ?_
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := kolmogorovWidth_smul_le c⁻¹ (isBounded_smul_set c hS) n
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    calc
      ‖c‖ * kolmogorovWidth 𝕜 S n
          ≤ ‖c‖ * (‖c‖⁻¹ * kolmogorovWidth 𝕜 (c • S) n) :=
            mul_le_mul_of_nonneg_left hinv hcnorm.le
      _ = kolmogorovWidth 𝕜 (c • S) n := by
            rw [← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

end KolmogorovWidthNormedField

section KolmogorovWidthCLM

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` to a bounded subset `S` scales its
Kolmogorov $n$-width by at most `‖T‖`. -/
theorem kolmogorovWidth_image_clm_le (T : E →L[𝕜] F) {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) :
    kolmogorovWidth 𝕜 (T '' S) n ≤ ‖T‖ * kolmogorovWidth 𝕜 S n := by
  by_cases hT : ‖T‖ = 0
  · have hzero : ∀ y ∈ T '' S, Metric.infDist y ((⊥ : Submodule 𝕜 F) : Set F) ≤ 0 := by
      rintro _ ⟨x, -, rfl⟩
      rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]
      exact (T.le_opNorm x).trans (by simp [hT])
    simpa [hT] using
      kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 F)) (by simp) le_rfl hzero
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    have hTS : Bornology.IsBounded (T '' S) := T.lipschitzWith.isBounded_image hS
    rw [← div_le_iff₀' hTpos]
    refine (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_
    rw [div_le_iff₀' hTpos]
    let W : Submodule 𝕜 F := V.map T.toLinearMap
    have hW : Module.rank 𝕜 W ≤ n := by
      have h := (lift_rank_map_le T.toLinearMap V).trans (Cardinal.lift_le.mpr hV)
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using h
    exact (kolmogorovWidth_le_worstApproxError hW (bddAbove_image_infDist_of_isBounded hTS W)).trans
      (worstApproxError_image_clm_le T (bddAbove_image_infDist_of_isBounded hS V))

end KolmogorovWidthCLM

/-! ### Bridge to Operator Kolmogorov Numbers and Unit-Ball Widths -/

section OperatorBridge

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over a densely normed field, the worst-case approximation error of the image of the closed unit
ball under `T : E →L[𝕜] F` by a subspace `V ≤ F` equals the operator norm `‖V.mkQL ∘L T‖`. -/
theorem worstApproxError_image_closedBall_eq_norm_mkQL_comp (T : E →L[𝕜] F) (V : Submodule 𝕜 F) :
    worstApproxError (T '' Metric.closedBall 0 1) V = ‖V.mkQL ∘L T‖ := by
  have hTS : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
    T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  have hbdd := bddAbove_image_infDist_of_isBounded hTS V
  refine le_antisymm ?_ ?_
  · refine worstApproxError_le (norm_nonneg _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc
      Metric.infDist (T x) (V : Set F) = ‖(V.mkQL ∘L T) x‖ := by
        simpa [ContinuousLinearMap.comp_apply] using (V.norm_mkQL_apply (T x)).symm
      _ ≤ ‖V.mkQL ∘L T‖ * ‖x‖ := (V.mkQL ∘L T).le_opNorm x
      _ ≤ ‖V.mkQL ∘L T‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
      _ = ‖V.mkQL ∘L T‖ := mul_one _
  · refine le_of_forall_lt fun r hr ↦ ?_
    by_cases hr0 : r < 0
    · exact hr0.trans_le (worstApproxError_nonneg _ _)
    · push Not at hr0
      have hnot : ¬ ∀ y : E, ‖(V.mkQL ∘L T) y‖ ≤ r * ‖y‖ := fun h ↦
        hr.not_ge (ContinuousLinearMap.opNorm_le_bound _ hr0 h)
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      have hfy_pos : 0 < ‖(V.mkQL ∘L T) y‖ :=
        lt_of_le_of_lt (mul_nonneg hr0 (norm_nonneg y)) hy
      have hy_pos : 0 < ‖y‖ := by
        by_contra hy0
        have hy_eq : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
        have hfy_le : ‖(V.mkQL ∘L T) y‖ ≤ 0 := by
          simpa [hy_eq] using (V.mkQL ∘L T).le_opNorm y
        exact hfy_pos.not_ge hfy_le
      have hdiv : r / ‖(V.mkQL ∘L T) y‖ < 1 / ‖y‖ := by
        rw [div_lt_div_iff₀ hfy_pos hy_pos, one_mul]
        exact hy
      obtain ⟨k, hk1, hk2⟩ := NormedField.exists_lt_norm_lt 𝕜 (div_nonneg hr0 hfy_pos.le) hdiv
      have hky_mem : k • y ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
        exact ((lt_div_iff₀ hy_pos).mp (by simpa [one_div] using hk2)).le
      have hr_lt : r < Metric.infDist (T (k • y)) (V : Set F) := by
        have hmk : Metric.infDist (T (k • y)) (V : Set F) = ‖k‖ * ‖(V.mkQL ∘L T) y‖ := by
          rw [← V.norm_mkQL_apply (T (k • y)), ← ContinuousLinearMap.comp_apply,
            map_smul, norm_smul]
        rw [hmk]
        exact (div_lt_iff₀ hfy_pos).mp hk1
      exact hr_lt.trans_le (infDist_le_worstApproxError hbdd ⟨k • y, hky_mem, rfl⟩)

/-- **Operator Kolmogorov number bridge**: over any densely normed field `𝕜`, the Kolmogorov
$n$-width of `T '' Metric.closedBall 0 1` coincides with `TauCeti`'s operator Kolmogorov number
`(T.kolmogorovNumber n : ℝ)`. -/
theorem kolmogorovWidth_image_closedBall_eq_kolmogorovNumber (T : E →L[𝕜] F) (n : ℕ) :
    kolmogorovWidth 𝕜 (T '' Metric.closedBall 0 1) n = (T.kolmogorovNumber n : ℝ) := by
  have hTS : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
    T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  refine le_antisymm ?_ ?_
  · let c : ℝ≥0 := ⟨kolmogorovWidth 𝕜 (T '' Metric.closedBall 0 1) n,
      kolmogorovWidth_nonneg 𝕜 _ n⟩
    change (c : ℝ) ≤ (T.kolmogorovNumber n : ℝ)
    rw [NNReal.coe_le_coe, ContinuousLinearMap.le_kolmogorovNumber_iff]
    intro V hV
    rw [← NNReal.coe_le_coe]
    change kolmogorovWidth 𝕜 (T '' Metric.closedBall 0 1) n ≤ ‖V.mkQL ∘L T‖
    rw [← worstApproxError_image_closedBall_eq_norm_mkQL_comp T V]
    exact kolmogorovWidth_le_worstApproxError hV (bddAbove_image_infDist_of_isBounded hTS V)
  · refine (le_kolmogorovWidth_iff hTS).mpr fun V hV ↦ ?_
    rw [worstApproxError_image_closedBall_eq_norm_mkQL_comp T V]
    exact_mod_cast T.kolmogorovNumber_le hV

end OperatorBridge

section ClosedBallWidth

/-- Over a complete densely normed field, the Kolmogorov $n$-width of the closed unit ball equals
`1` strictly below `Module.rank 𝕜 E` and `0` from `Module.rank 𝕜 E` onwards. -/
theorem kolmogorovWidth_closedBall_zero_one (𝕜 : Type*) {E : Type*} [DenselyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    kolmogorovWidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  have himg : (ContinuousLinearMap.id 𝕜 E) '' Metric.closedBall (0 : E) 1 =
      Metric.closedBall (0 : E) 1 := by
    simp
  rw [← himg, kolmogorovWidth_image_closedBall_eq_kolmogorovNumber,
    ContinuousLinearMap.kolmogorovNumber_id]
  split_ifs <;> simp

/-- Over a complete densely normed `ℝ`-algebra `𝕜`, the Kolmogorov $n$-width of a centered closed
ball of radius `r ≥ 0` equals `r` strictly below `Module.rank 𝕜 E` and `0` from `Module.rank 𝕜 E`
onwards. -/
theorem kolmogorovWidth_closedBall_zero (𝕜 : Type*) {E : Type*} [DenselyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    kolmogorovWidth 𝕜 (Metric.closedBall (0 : E) r) n =
      if (n : Cardinal) < Module.rank 𝕜 E then r else 0 := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hsub : Metric.closedBall (0 : E) 0 ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      intro x hx
      simpa using hx
    rw [kolmogorovWidth_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) hsub]
    split_ifs <;> rfl
  · have hball : Metric.closedBall (0 : E) r =
        (algebraMap ℝ 𝕜 r) • Metric.closedBall (0 : E) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨(algebraMap ℝ 𝕜 r)⁻¹ • x, ?_, smul_inv_smul₀ (by simp [hrpos.ne']) x⟩
        rw [norm_smul, norm_inv, norm_algebraMap', Real.norm_of_nonneg hrpos.le]
        exact (inv_mul_le_iff₀ hrpos).mpr (by simpa using hx)
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg hrpos.le]
        exact (mul_le_mul_of_nonneg_left hy hrpos.le).trans_eq (mul_one r)
    rw [hball, kolmogorovWidth_smul (algebraMap ℝ 𝕜 r) Metric.isBounded_closedBall n,
      norm_algebraMap', Real.norm_of_nonneg hrpos.le, kolmogorovWidth_closedBall_zero_one]
    split_ifs <;> simp

end ClosedBallWidth

/-! ### Hilbert-Space Finite-Snapshot RMS Bound -/

section HilbertSnapshotRMS

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Hilbert-space finite-snapshot RMS bound**: for any finite family `u : ι → E` and any subspace
`V` of rank at most `n` admitting an orthogonal projection, `Metric.kolmogorovWidth 𝕜 (Set.range u)
n` is bounded above by the $\ell^2$ root-sum-of-squares of the projection residuals. -/
theorem kolmogorovWidth_range_le_sqrt_sum_norm_sub_starProjection_sq {ι : Type*} [Fintype ι]
    (u : ι → E) {n : ℕ} {V : Submodule 𝕜 E} [V.HasOrthogonalProjection]
    (hV : Module.rank 𝕜 V ≤ n) :
    kolmogorovWidth 𝕜 (Set.range u) n ≤
      Real.sqrt (∑ k, ‖u k - V.starProjection (u k)‖ ^ 2) :=
  (kolmogorovWidth_le_worstApproxError hV
      (bddAbove_image_infDist_of_isBounded (Set.finite_range u).isBounded V)).trans
    (worstApproxError_range_le_sqrt_sum_norm_sub_starProjection_sq u V)

end HilbertSnapshotRMS

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanTwoWitnesses

private lemma rank_euclideanSpace_fin_two :
    Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has $0$-width equal to `1`. -/
theorem kolmogorovWidth_euclideanTwo_closedBall_zero :
    kolmogorovWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
  rw [kolmogorovWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]
  norm_num

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has $1$-width equal to `1`. -/
theorem kolmogorovWidth_euclideanTwo_closedBall_one :
    kolmogorovWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [kolmogorovWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]
  norm_num

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has $2$-width equal to `0`. -/
theorem kolmogorovWidth_euclideanTwo_closedBall_two :
    kolmogorovWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  rw [kolmogorovWidth_closedBall_zero_one, rank_euclideanSpace_fin_two]
  norm_num

/-- The unit segment from `0` to `e₀` in `EuclideanSpace ℝ (Fin 2)` has $0$-width equal to `1`
(in particular strictly positive). -/
theorem kolmogorovWidth_euclideanTwo_unitSegment_zero :
    kolmogorovWidth ℝ
        (segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1)) 0 = 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_le : ∀ x ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) e₀, ‖x‖ ≤ 1 := by
    intro x hx
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp only [zero_add, sub_zero, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2
  have hbdd : Bornology.IsBounded (segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) e₀) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset
      fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le x hx
  rw [kolmogorovWidth_zero ℝ hbdd]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨x, hx, rfl⟩
    exact hnorm_le x hx
  · have hbdd_norm : BddAbove (norm '' segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) e₀) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hnorm_le x hx⟩
    exact he₀.symm.le.trans (le_csSup hbdd_norm ⟨e₀, right_mem_segment ℝ 0 e₀, rfl⟩)

/-- The unit segment from `0` to `e₀` in `EuclideanSpace ℝ (Fin 2)` has $1$-width equal to `0`. -/
theorem kolmogorovWidth_euclideanTwo_unitSegment_one :
    kolmogorovWidth ℝ
        (segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1)) 1 = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have hV : Module.rank ℝ V ≤ 1 := by
    simpa [V] using (rank_span_le (R := ℝ) ({e₀} : Set (EuclideanSpace ℝ (Fin 2))))
  have hsub :
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) e₀ ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, -, rfl⟩
    simpa [zero_add, sub_zero] using V.smul_mem t (Submodule.subset_span (Set.mem_singleton e₀))
  exact kolmogorovWidth_eq_zero_of_subset_subspace hV hsub

end EuclideanTwoWitnesses

end Metric
