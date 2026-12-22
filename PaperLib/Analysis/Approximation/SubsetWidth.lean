module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

import PaperLib.Analysis.Approximation.MuntzSzasz
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# Subset $m$-Widths, Gram-Determinant Volume Bounds, and Low-Rank Eigenvalue Traces

This module defines the subset $m$-width `Metric.subsetWidth` ($\tau_m(S; \mathbb{K})$) of a subset
of a seminormed module—the infimum worst-case approximation error using spans of at most $m$ points
chosen from $S$ itself—together with its basic calculus, linear isometric invariance, and comparison
with `Metric.kolmogorovWidth`. It also develops Hilbert-space Gram-determinant and low-rank trace
tools over `RCLike` scalars (linear-span dimension drop from vanishing $m \times m$ Gram
determinants, recursive Gram-determinant distance splitting, adjugate inverse-Gram trace bounds,
and eigenvalue tail bounds against orthogonal-complement projection traces), and shows a strict
separation witness $d_1(A) < \tau_1(A)$ on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Metric.subsetWidth`, `Metric.subsetWidth_def`, `Metric.subsetWidth_nonneg`,
  `Metric.subsetWidth_le_worstApproxError`, `Metric.subsetWidth_le_of_forall_infDist_le`,
  `Metric.subsetWidth_eq_zero_of_subset_span`, `Metric.le_subsetWidth_iff`,
  `Metric.subsetWidth_empty`, `Metric.subsetWidth_antitone`, `Metric.subsetWidth_zero`,
  `Metric.subsetWidth_smul`, `Metric.kolmogorovWidth_le_subsetWidth`,
  `Metric.subsetWidth_eq_sInf_set`, `Metric.subsetWidth_image_linearIsometryEquiv`,
  `Metric.kolmogorovWidth_image_linearIsometryEquiv`: subset $m$-width definition, calculus,
  set-cardinality equivalence, and linear isometric invariance.
* `Submodule.exists_finset_card_lt_subset_span_of_det_gram_eq_zero`,
  `Matrix.re_det_gram_snoc`, `Matrix.re_trace_inv_gram_mul_re_det_le`,
  `Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues`,
  `Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues_fin`: Gram-determinant span selection,
  determinant splitting, inverse-Gram trace bounds, and inverse-eigenvalue formulas.
* `LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub`,
  `LinearMap.re_trace_rangeRestrict_starProjection_eq_sum_infDist_sq`,
  `LinearMap.IsSymmetric.sum_eigenvalues_tail_le_sum_infDist_sq`,
  `LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub_fin`,
  `LinearMap.re_trace_adjoint_starProjection_eq_sum_infDist_sq`: low-rank projection trace
  bounds on tail eigenvalues of $T^* T$.
* `Metric.kolmogorovWidth_euclideanTwo_unitBasis_le`,
  `Metric.subsetWidth_euclideanTwo_unitBasis`,
  `Metric.kolmogorovWidth_lt_subsetWidth_euclideanTwo_unitBasis`: strict separation witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Sebastian Neumayer, Tino Ullrich, *A sharp bound for sampling widths in the uniform norm:
  kernel $D$-optimal designs and oversampling*, arXiv:2609.15556 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped NNReal Pointwise InnerProductSpace

namespace Metric

/-! ### Subset $m$-Width of a Subset -/

section SubsetWidthSemiring

/-- The subset $m$-width $\tau_m(S; \mathbb{K})$ of a subset `S : Set E` over a scalar semiring
`𝕜`: the infimum of `Metric.worstApproxError S (Submodule.span 𝕜 (T : Set E))` over all finite
subsets `T : Finset E` contained in `S` of cardinality at most `m` whose point-to-span distances
on `S` are bounded above. -/
noncomputable def subsetWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧
    BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) ∧
    worstApproxError S (Submodule.span 𝕜 (T : Set E)) = r }

/-- Definitional formula for `Metric.subsetWidth`. -/
theorem subsetWidth_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) :
    subsetWidth 𝕜 S m =
      sInf { r : ℝ | ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧
        BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) ∧
        worstApproxError S (Submodule.span 𝕜 (T : Set E)) = r } :=
  rfl

private lemma bddBelow_subsetWidthSet (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) :
    BddBelow { r : ℝ | ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧
      BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) ∧
      worstApproxError S (Submodule.span 𝕜 (T : Set E)) = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, -, -, -, rfl⟩
  exact worstApproxError_nonneg S _

private lemma nonempty_subsetWidthSet_of_isBounded (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) (m : ℕ) :
    { r : ℝ | ∃ T : Finset E, (T : Set E) ⊆ S ∧ T.card ≤ m ∧
      BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) ∧
      worstApproxError S (Submodule.span 𝕜 (T : Set E)) = r }.Nonempty :=
  ⟨worstApproxError S (Submodule.span 𝕜 ((∅ : Finset E) : Set E)), ∅, by simp, by simp,
    bddAbove_image_infDist_of_isBounded hS _, rfl⟩

/-- The subset $m$-width is always nonnegative. -/
theorem subsetWidth_nonneg (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) :
    0 ≤ subsetWidth 𝕜 S m :=
  Real.sInf_nonneg <| by
    rintro _ ⟨T, -, -, -, rfl⟩
    exact worstApproxError_nonneg S _

section ImplicitScalar

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Every admissible finite subset `T ⊆ S` of cardinality at most `m` with bounded distance image
bounds `Metric.subsetWidth 𝕜 S m` from above. -/
theorem subsetWidth_le_worstApproxError {S : Set E} {m : ℕ} {T : Finset E}
    (hTS : (T : Set E) ⊆ S) (hcard : T.card ≤ m)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S)) :
    subsetWidth 𝕜 S m ≤ worstApproxError S (Submodule.span 𝕜 (T : Set E)) :=
  csInf_le (bddBelow_subsetWidthSet 𝕜 S m) ⟨T, hTS, hcard, hbdd, rfl⟩

/-- If the span of a finite subset `T ⊆ S` of cardinality at most `m` approximates every `x ∈ S`
within a nonnegative tolerance `r`, then `Metric.subsetWidth 𝕜 S m ≤ r`. -/
theorem subsetWidth_le_of_forall_infDist_le {S : Set E} {m : ℕ} {T : Finset E}
    (hTS : (T : Set E) ⊆ S) (hcard : T.card ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E) ≤ r) :
    subsetWidth 𝕜 S m ≤ r := by
  have hbdd : BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) :=
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  exact (subsetWidth_le_worstApproxError hTS hcard hbdd).trans (worstApproxError_le hr h)

/-- If `S` is contained in the span of a finite subset `T ⊆ S` of cardinality at most `m`, then
`Metric.subsetWidth 𝕜 S m` vanishes. -/
theorem subsetWidth_eq_zero_of_subset_span {S : Set E} {m : ℕ} {T : Finset E}
    (hTS : (T : Set E) ⊆ S) (hcard : T.card ≤ m)
    (hsub : S ⊆ (Submodule.span 𝕜 (T : Set E) : Set E)) :
    subsetWidth 𝕜 S m = 0 :=
  le_antisymm
    (subsetWidth_le_of_forall_infDist_le hTS hcard le_rfl
      fun _ hx ↦ (Metric.infDist_zero_of_mem (hsub hx)).le)
    (subsetWidth_nonneg 𝕜 S m)

/-- Lower-bound characterization of `Metric.subsetWidth 𝕜 S m` on any bounded subset `S`: a real
number `r` lies below `τ_m(S)` if and only if it lies below
`Metric.worstApproxError S (Submodule.span 𝕜 (T : Set E))` for every `T ⊆ S` with `T.card ≤ m`. -/
theorem le_subsetWidth_iff {S : Set E} (hS : Bornology.IsBounded S) {m : ℕ} {r : ℝ} :
    r ≤ subsetWidth 𝕜 S m ↔
      ∀ T : Finset E, (T : Set E) ⊆ S → T.card ≤ m →
        r ≤ worstApproxError S (Submodule.span 𝕜 (T : Set E)) := by
  rw [subsetWidth_def,
    le_csInf_iff (bddBelow_subsetWidthSet 𝕜 S m)
      (nonempty_subsetWidthSet_of_isBounded 𝕜 hS m)]
  constructor
  · intro h T hTS hcard
    exact h (worstApproxError S (Submodule.span 𝕜 (T : Set E)))
      ⟨T, hTS, hcard, bddAbove_image_infDist_of_isBounded hS _, rfl⟩
  · rintro h _ ⟨T, hTS, hcard, -, rfl⟩
    exact h T hTS hcard

end ImplicitScalar

@[simp]
theorem subsetWidth_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (m : ℕ) :
    subsetWidth 𝕜 (∅ : Set E) m = 0 :=
  le_antisymm
    (subsetWidth_le_of_forall_infDist_le (T := (∅ : Finset E)) (by simp) (by simp) le_rfl
      (by simp))
    (subsetWidth_nonneg 𝕜 ∅ m)

/-- On any bounded subset `S`, the subset $m$-width is antitone (nonincreasing) in `m`. -/
theorem subsetWidth_antitone (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (subsetWidth 𝕜 S) := by
  intro m n hmn
  refine (le_subsetWidth_iff hS).mpr fun T hTS hcard ↦ ?_
  exact subsetWidth_le_worstApproxError hTS (hcard.trans hmn)
    (bddAbove_image_infDist_of_isBounded hS _)

/-- On any bounded subset `S`, the $0$-th subset width equals `sSup (norm '' S)`. -/
theorem subsetWidth_zero (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    subsetWidth 𝕜 S 0 = sSup (norm '' S) := by
  refine le_antisymm ?_ ((le_subsetWidth_iff hS).mpr fun T _ hcard ↦ ?_)
  · simpa [worstApproxError_bot] using
      subsetWidth_le_worstApproxError (T := (∅ : Finset E)) (by simp) (by simp)
        (bddAbove_image_infDist_of_isBounded hS _)
  · have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hT
    simp [worstApproxError_bot]

/-- Equivalence between `Metric.subsetWidth` and the infimum over finite `Set E` subsets of `S`
of `ncard` at most `m`. -/
theorem subsetWidth_eq_sInf_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (m : ℕ) :
    subsetWidth 𝕜 S m =
      sInf { r : ℝ | ∃ S₀ : Set E, S₀ ⊆ S ∧ S₀.Finite ∧ S₀.ncard ≤ m ∧
        BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 S₀ : Set E)) '' S) ∧
        worstApproxError S (Submodule.span 𝕜 S₀) = r } := by
  rw [subsetWidth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨T, hTS, hcard, hbdd, rfl⟩
    exact ⟨(T : Set E), hTS, T.finite_toSet, by simpa [Set.ncard_coe_finset] using hcard, hbdd,
      rfl⟩
  · rintro ⟨S₀, hsub, hfin, hcard, hbdd, rfl⟩
    refine ⟨hfin.toFinset, by simpa using hsub, ?_, by simpa using hbdd, by simp⟩
    simpa [← Set.ncard_eq_toFinset_card _ hfin] using hcard

end SubsetWidthSemiring

section SubsetWidthComparison

/-- Over any semiring with the strong rank condition, `Metric.kolmogorovWidth 𝕜 S m` is at most
`Metric.subsetWidth 𝕜 S m` for every bounded set `S`. -/
theorem kolmogorovWidth_le_subsetWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [StrongRankCondition 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (m : ℕ) :
    kolmogorovWidth 𝕜 S m ≤ subsetWidth 𝕜 S m := by
  refine (le_subsetWidth_iff hS).mpr fun T _ hcard ↦ ?_
  have hrank : Module.rank 𝕜 (Submodule.span 𝕜 (T : Set E)) ≤ m :=
    (rank_span_finset_le T).trans (Nat.cast_le.mpr hcard)
  exact kolmogorovWidth_le_worstApproxError hrank (bddAbove_image_infDist_of_isBounded hS _)

end SubsetWidthComparison

section SubsetWidthNormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma isBounded_smul_set' (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (c • S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖c‖ * max C 0)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 := by
    have hx' : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    exact hx'.trans (le_max_left _ _)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
  exact mul_le_mul_of_nonneg_left hxC (norm_nonneg c)

private lemma span_smul_set_eq {c : 𝕜} (hc : c ≠ 0) (s : Set E) :
    Submodule.span 𝕜 (c • s) = Submodule.span 𝕜 s := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  · intro x hx
    rw [← inv_smul_smul₀ hc x]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨x, hx, rfl⟩)

private lemma subsetWidth_zero_smul (S : Set E) (m : ℕ) :
    subsetWidth 𝕜 ((0 : 𝕜) • S) m = 0 :=
  subsetWidth_eq_zero_of_subset_span (T := (∅ : Finset E)) (by simp) (by simp)
    (by rintro _ ⟨x, -, rfl⟩; simp)

private lemma subsetWidth_smul_le (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (m : ℕ) :
    subsetWidth 𝕜 (c • S) m ≤ ‖c‖ * subsetWidth 𝕜 S m := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [subsetWidth_zero_smul]
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← div_le_iff₀' hcnorm]
    refine (le_subsetWidth_iff hS).mpr fun T hTS hcard ↦ ?_
    rw [div_le_iff₀' hcnorm, ← worstApproxError_smul c S (Submodule.span 𝕜 (T : Set E))]
    let T' : Finset E := T.image (c • ·)
    have hT'sub : (T' : Set E) ⊆ c • S := by
      rw [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hTS hx, rfl⟩
    have hspan : Submodule.span 𝕜 (T' : Set E) = Submodule.span 𝕜 (T : Set E) := by
      rw [Finset.coe_image]; exact span_smul_set_eq hc (T : Set E)
    rw [← hspan]
    exact subsetWidth_le_worstApproxError hT'sub (Finset.card_image_le.trans hcard)
      (bddAbove_image_infDist_of_isBounded (isBounded_smul_set' c hS) _)

/-- Scaling a bounded set `S` by `c : 𝕜` scales its subset $m$-width by `‖c‖`. -/
theorem subsetWidth_smul (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S) (m : ℕ) :
    subsetWidth 𝕜 (c • S) m = ‖c‖ * subsetWidth 𝕜 S m := by
  by_cases hc : c = 0
  · subst hc; simp [subsetWidth_zero_smul]
  · refine le_antisymm (subsetWidth_smul_le c hS m) ?_
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := subsetWidth_smul_le c⁻¹ (isBounded_smul_set' c hS) m
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    calc ‖c‖ * subsetWidth 𝕜 S m
        ≤ ‖c‖ * (‖c‖⁻¹ * subsetWidth 𝕜 (c • S) m) :=
          mul_le_mul_of_nonneg_left hinv hcnorm.le
      _ = subsetWidth 𝕜 (c • S) m := by rw [← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

end SubsetWidthNormedField

section IsometryInvariance

private lemma image_infDist_map_linearIsometryEquiv {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (V : Submodule 𝕜 E) :
    (fun y ↦ Metric.infDist y (V.map (e : E →ₗ[𝕜] F) : Set F)) '' (e '' S) =
      (fun x ↦ Metric.infDist x (V : Set E)) '' S := by
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    change Metric.infDist x (V : Set E) = Metric.infDist (e x) (e '' (V : Set E))
    exact (Metric.infDist_image e.isometry).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
    change Metric.infDist (e x) (e '' (V : Set E)) = Metric.infDist x (V : Set E)
    exact Metric.infDist_image e.isometry

private lemma worstApproxError_image_linearIsometryEquiv {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxError (e '' S) (V.map (e : E →ₗ[𝕜] F)) = worstApproxError S V := by
  rw [worstApproxError_def, worstApproxError_def, image_infDist_map_linearIsometryEquiv]

private lemma bddAbove_image_infDist_image_linearIsometryEquiv_iff {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (V : Submodule 𝕜 E) :
    BddAbove ((fun y ↦ Metric.infDist y (V.map (e : E →ₗ[𝕜] F) : Set F)) '' (e '' S)) ↔
      BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) := by
  rw [image_infDist_map_linearIsometryEquiv]

/-- Subset $m$-width is invariant under linear isometric equivalences. -/
theorem subsetWidth_image_linearIsometryEquiv {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (m : ℕ) :
    subsetWidth 𝕜 (e '' S) m = subsetWidth 𝕜 S m := by
  classical
  rw [subsetWidth_def, subsetWidth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨T', hT'S, hcard, hbdd, rfl⟩
    let T : Finset E := T'.image e.symm
    have hT_sub : (T : Set E) ⊆ S := by
      rw [Finset.coe_image]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hT'S hy
      simpa [← hxy] using hx
    have hT_card : T.card ≤ m := Finset.card_image_le.trans hcard
    have hmap : (Submodule.span 𝕜 (T : Set E)).map (e : E →ₗ[𝕜] F) =
        Submodule.span 𝕜 (T' : Set F) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, T]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hbdd' :
        BddAbove ((fun x ↦ Metric.infDist x (Submodule.span 𝕜 (T : Set E) : Set E)) '' S) := by
      rw [← bddAbove_image_infDist_image_linearIsometryEquiv_iff e S _, hmap]
      exact hbdd
    refine ⟨T, hT_sub, hT_card, hbdd', ?_⟩
    rw [← worstApproxError_image_linearIsometryEquiv e S _, hmap]
  · rintro ⟨T, hTS, hcard, hbdd, rfl⟩
    let T' : Finset F := T.image e
    have hT'_sub : (T' : Set F) ⊆ e '' S := by
      rw [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hTS hx, rfl⟩
    have hT'_card : T'.card ≤ m := Finset.card_image_le.trans hcard
    have hmap : (Submodule.span 𝕜 (T : Set E)).map (e : E →ₗ[𝕜] F) =
        Submodule.span 𝕜 (T' : Set F) := by
      rw [Submodule.map_span, Finset.coe_image]
      rfl
    have hbdd' :
        BddAbove ((fun y ↦ Metric.infDist y (Submodule.span 𝕜 (T' : Set F) : Set F)) ''
          (e '' S)) := by
      rw [← hmap, bddAbove_image_infDist_image_linearIsometryEquiv_iff]
      exact hbdd
    refine ⟨T', hT'_sub, hT'_card, hbdd', ?_⟩
    rw [← hmap, worstApproxError_image_linearIsometryEquiv]

/-- Kolmogorov $n$-width is invariant under linear isometric equivalences. -/
theorem kolmogorovWidth_image_linearIsometryEquiv {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (n : ℕ) :
    kolmogorovWidth 𝕜 (e '' S) n = kolmogorovWidth 𝕜 S n := by
  rw [kolmogorovWidth_def, kolmogorovWidth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨W, hWrank, hbdd, rfl⟩
    let V : Submodule 𝕜 E := W.map (e.symm : F →ₗ[𝕜] E)
    have hmap : V.map (e : E →ₗ[𝕜] F) = W := by
      ext y
      simp only [V, Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hVrank : Module.rank 𝕜 V ≤ n := by
      have h := (lift_rank_map_le (e.symm : F →ₗ[𝕜] E) W).trans (Cardinal.lift_le.mpr hWrank)
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using h
    have hbdd' : BddAbove ((fun x ↦ Metric.infDist x (V : Set E)) '' S) := by
      rw [← bddAbove_image_infDist_image_linearIsometryEquiv_iff e S V, hmap]
      exact hbdd
    refine ⟨V, hVrank, hbdd', ?_⟩
    rw [← worstApproxError_image_linearIsometryEquiv e S V, hmap]
  · rintro ⟨V, hVrank, hbdd, rfl⟩
    let W : Submodule 𝕜 F := V.map (e : E →ₗ[𝕜] F)
    have hWrank : Module.rank 𝕜 W ≤ n := by
      have h := (lift_rank_map_le (e : E →ₗ[𝕜] F) V).trans (Cardinal.lift_le.mpr hVrank)
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using h
    have hbdd' : BddAbove ((fun y ↦ Metric.infDist y (W : Set F)) '' (e '' S)) :=
      (bddAbove_image_infDist_image_linearIsometryEquiv_iff e S V).mpr hbdd
    exact ⟨W, hWrank, hbdd', worstApproxError_image_linearIsometryEquiv e S V⟩

end IsometryInvariance

end Metric

/-! ### Hilbert-Space Gram & Low-Rank Trace Tools -/

section HilbertGramTools

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If every $m$-tuple from a subset `A ⊆ H` (`0 < m`) has zero Gram determinant, then `A` lies in
the span of a finite subset `S ⊆ A` of cardinality strictly less than `m`. -/
theorem Submodule.exists_finset_card_lt_subset_span_of_det_gram_eq_zero
    {A : Set H} {m : ℕ} (hm : 0 < m)
    (hdet : ∀ a : Fin m → H, (∀ i, a i ∈ A) → RCLike.re (Matrix.gram 𝕜 a).det = 0) :
    ∃ S : Finset H, (S : Set H) ⊆ A ∧ S.card < m ∧
      A ⊆ (Submodule.span 𝕜 (S : Set H) : Set H) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ a : Fin k → H, (∀ i, a i ∈ A) ∧ LinearIndependent 𝕜 a
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
  have hnotPm : ¬ P m := by
    rintro ⟨a, haA, ha⟩
    have hpos := Matrix.re_det_gram_pos_of_linearIndependent ha
    linarith [hdet a haA]
  let k₀ : ℕ := Nat.findGreatest P (m - 1)
  have hk₀_le : k₀ ≤ m - 1 := Nat.findGreatest_le (m - 1)
  have hk₀_spec : P k₀ := Nat.findGreatest_spec (Nat.zero_le (m - 1)) hP0
  have hnotP_succ : ¬ P (k₀ + 1) := by
    by_cases hlt : k₀ < m - 1
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) (Nat.succ_le_of_lt hlt)
    · have hkm : k₀ + 1 = m := by omega
      rwa [hkm]
  obtain ⟨a, haA, ha_ind⟩ := hk₀_spec
  let S : Finset H := Finset.univ.image a
  refine ⟨S, ?_, ?_, fun w hwA ↦ ?_⟩
  · simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_subset_iff]
    exact haA
  · exact (Finset.card_image_le.trans (Finset.card_fin k₀).le).trans_lt (by omega)
  · by_contra hw_notMem
    have hrange : (S : Set H) = Set.range a := by simp [S]
    rw [SetLike.mem_coe, hrange] at hw_notMem
    let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range a)
    have hdiff_ne : w - (W.starProjection w : H) ≠ 0 := by
      intro hzero
      apply hw_notMem
      rw [sub_eq_zero.mp hzero]
      exact W.starProjection_apply_mem w
    let a' : Fin (k₀ + 1) → H := Fin.snoc a w
    have hsnoc_pos : 0 < RCLike.re (Matrix.gram 𝕜 a').det := by
      rw [Matrix.det_gram_snoc, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero,
        sub_zero]
      exact mul_pos (Matrix.re_det_gram_pos_of_linearIndependent ha_ind)
        (pow_pos (norm_pos_iff.mpr hdiff_ne) 2)
    have hsnoc_ne : (Matrix.gram 𝕜 a').det ≠ 0 := fun h ↦ by simp [h] at hsnoc_pos
    have hsnoc_ind : LinearIndependent 𝕜 a' := Matrix.linearIndependent_of_det_gram_ne_zero hsnoc_ne
    have hsnoc_mem : ∀ i : Fin (k₀ + 1), a' i ∈ A := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [a'] using haA j
      · simpa [a'] using hwA
    exact hnotP_succ ⟨a', hsnoc_mem, hsnoc_ind⟩

/-- Real-part multiplicative Gram determinant identity:
`re (det G(v_0, ..., v_{m-1}, w)) = re (det G(v)) * infDist w (span (range v)) ^ 2`. -/
theorem Matrix.re_det_gram_snoc {m : ℕ} (v : Fin m → H) (w : H) :
    RCLike.re (Matrix.gram 𝕜 (Fin.snoc v w)).det =
      RCLike.re (Matrix.gram 𝕜 v).det *
        Metric.infDist w (Submodule.span 𝕜 (Set.range v) : Set H) ^ 2 := by
  rw [Matrix.det_gram_snoc, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero,
    Matrix.infDist_span_range_eq_norm_sub_starProjection]

/-- Adjugate inverse-Gram trace bound: for a linearly independent tuple `v : Fin (m + 1) → H` whose
codimension-1 sub-Gram determinants have real part at most `Δ`,
`re (tr (G(v)⁻¹)) * re (det G(v)) ≤ (m + 1) * Δ`. -/
theorem Matrix.re_trace_inv_gram_mul_re_det_le {m : ℕ} {v : Fin (m + 1) → H}
    (hv : LinearIndependent 𝕜 v) {Δ : ℝ}
    (hΔ : ∀ j : Fin (m + 1), RCLike.re (Matrix.gram 𝕜 (v ∘ j.succAbove)).det ≤ Δ) :
    RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace * RCLike.re (Matrix.gram 𝕜 v).det ≤
      ((m + 1 : ℕ) : ℝ) * Δ := by
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.gram 𝕜 v
  have hdet_pos : 0 < RCLike.re G.det := Matrix.re_det_gram_pos_of_linearIndependent hv
  have hdet_ne : G.det ≠ 0 := fun h ↦ by simp [G, h] at hdet_pos
  have htrace_mul : G⁻¹.trace * G.det = G.adjugate.trace := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ hdet_ne, one_mul]
  have hre_lhs : RCLike.re G⁻¹.trace * RCLike.re G.det = RCLike.re (G⁻¹.trace * G.det) := by
    conv_rhs => rw [← Matrix.ofReal_re_det_gram v]
    rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]
  have hadj_diag (j : Fin (m + 1)) :
      G.adjugate j j = (Matrix.gram 𝕜 (v ∘ j.succAbove)).det := by
    dsimp only [G]
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,
      show (Matrix.gram 𝕜 v).submatrix j.succAbove j.succAbove = Matrix.gram 𝕜 (v ∘ j.succAbove)
        from rfl]
    have hpow : (-1 : 𝕜) ^ (j + j : ℕ) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [hpow, one_mul]
  rw [hre_lhs, htrace_mul, Matrix.trace, map_sum]
  calc
    ∑ j : Fin (m + 1), RCLike.re (G.adjugate.diag j)
        = ∑ j : Fin (m + 1), RCLike.re (Matrix.gram 𝕜 (v ∘ j.succAbove)).det := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.diag_apply, hadj_diag]
    _ ≤ ∑ _j : Fin (m + 1), Δ := Finset.sum_le_sum fun j _ ↦ hΔ j
    _ = ((m + 1 : ℕ) : ℝ) * Δ := by simp

end HilbertGramTools

section TraceAndEigenvalues

variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma rangeRestrict_adjoint_inner_eq (f : E →ₗ[𝕜] H) (x y : E) :
    ⟪x, (f.rangeRestrict.adjoint ∘ₗ f.rangeRestrict) y⟫_𝕜 = ⟪f x, f y⟫_𝕜 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

/-- Linking `(Matrix.gram 𝕜 v)⁻¹.trace` to `∑ i, (hA.eigenvalues hdim i)⁻¹` for any linearly
independent family `v : Fin m → H` realized as `v j = T (b j)` in an orthonormal basis `b` of `E`,
with `A = T.toLinearMap.rangeRestrict.adjoint ∘ₗ T.toLinearMap.rangeRestrict` (so no
finite-dimensionality of `H` is needed). -/
theorem Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues {m : ℕ} (hdim : Module.finrank 𝕜 E = m)
    (b : OrthonormalBasis (Fin m) 𝕜 E) (T : E →L[𝕜] H) {v : Fin m → H}
    (hv : LinearIndependent 𝕜 v) (hTv : ∀ j, T (b j) = v j) :
    let T₀ := T.toLinearMap.rangeRestrict
    let hA : (T₀.adjoint ∘ₗ T₀).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
    (∀ i, 0 < hA.eigenvalues hdim i) ∧
      RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace = ∑ i, (hA.eigenvalues hdim i)⁻¹ := by
  classical
  let T₀ := T.toLinearMap.rangeRestrict
  let A : E →ₗ[𝕜] E := T₀.adjoint ∘ₗ T₀
  have hA : A.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
  have hTinj : Function.Injective T := by
    change Function.Injective T.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [← b.sum_repr x]
    have hsum : ∑ i, b.repr x i • v i = 0 := by
      have h0 : T x = 0 := hx
      rw [← b.sum_repr x, map_sum] at h0
      simpa only [map_smul, hTv] using h0
    have hcoeff := (Fintype.linearIndependent_iff.mp hv) (fun i ↦ b.repr x i) hsum
    simp [hcoeff]
  have heig_pos : ∀ i, 0 < hA.eigenvalues hdim i := by
    intro i
    let u := hA.eigenvectorBasis hdim i
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 : ‖u‖ = 1 := (hA.eigenvectorBasis hdim).norm_eq_one i
      simp [h0] at h1
    have hTu_ne : T u ≠ 0 := fun h0 ↦ hu_ne (hTinj (h0.trans (map_zero T).symm))
    have hnorm_pos : 0 < ‖T u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hTu_ne) 2
    have heig_eq : (hA.eigenvalues hdim i : 𝕜) = ((‖T u‖ ^ 2 : ℝ) : 𝕜) := by
      have h1 : ⟪u, A u⟫_𝕜 = (hA.eigenvalues hdim i : 𝕜) := by
        rw [hA.apply_eigenvectorBasis hdim i, inner_smul_right,
          (hA.eigenvectorBasis hdim).inner_eq_one i, mul_one]
      have h2 : ⟪u, A u⟫_𝕜 = ((‖T u‖ ^ 2 : ℝ) : 𝕜) := by
        rw [rangeRestrict_adjoint_inner_eq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
        rfl
      exact h1.symm.trans h2
    have heig_re := congrArg RCLike.re heig_eq
    simp only [RCLike.ofReal_re] at heig_re
    linarith
  refine ⟨heig_pos, ?_⟩
  let u := hA.eigenvectorBasis hdim
  let Ainv : E →ₗ[𝕜] E := Matrix.toLin u.toBasis u.toBasis
    (Matrix.diagonal fun i ↦ (hA.eigenvalues hdim i : 𝕜)⁻¹)
  have hmul : A * Ainv = 1 := by
    apply u.toBasis.ext
    intro i
    rw [mul_apply_eq_comp, one_apply_eq_self, OrthonormalBasis.coe_toBasis]
    have hAinv_i : Ainv (u i) = (hA.eigenvalues hdim i : 𝕜)⁻¹ • u i := by
      simp [Ainv]
    rw [hAinv_i, map_smul, hA.apply_eigenvectorBasis hdim i, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (heig_pos i).ne'), one_smul]
  have hgram_eq : LinearMap.toMatrixOrthonormal b A = Matrix.gram 𝕜 v := by
    ext i j
    rw [LinearMap.toMatrixOrthonormal_apply_apply, rangeRestrict_adjoint_inner_eq,
      Matrix.gram_apply, ContinuousLinearMap.coe_coe, hTv i, hTv j]
  have hgram_mul : Matrix.gram 𝕜 v * LinearMap.toMatrixOrthonormal b Ainv = 1 := by
    rw [← hgram_eq, ← map_mul (LinearMap.toMatrixOrthonormal b), hmul, map_one]
  have hgram_inv : (Matrix.gram 𝕜 v)⁻¹ = LinearMap.toMatrixOrthonormal b Ainv :=
    Matrix.inv_eq_right_inv hgram_mul
  have htrace : (Matrix.gram 𝕜 v)⁻¹.trace = ∑ i, ((hA.eigenvalues hdim i)⁻¹ : 𝕜) := by
    rw [hgram_inv]
    change (LinearMap.toMatrix b.toBasis b.toBasis Ainv).trace = _
    rw [← LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis Ainv,
      LinearMap.trace_eq_matrix_trace 𝕜 u.toBasis Ainv]
    simp [Ainv, LinearMap.toMatrix_toLin]
  rw [htrace]
  simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_sum, RCLike.ofReal_re]

private lemma rangeRestrict_adjoint_comp_self_eq [FiniteDimensional 𝕜 H] (T : E →L[𝕜] H) :
    T.toLinearMap.rangeRestrict.adjoint ∘ₗ T.toLinearMap.rangeRestrict =
      T.toLinearMap.adjoint ∘ₗ T.toLinearMap := by
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [rangeRestrict_adjoint_inner_eq, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    ContinuousLinearMap.coe_coe]

/-- Finite-dimensional `H` version of `Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues`, using
`T.toLinearMap.adjoint ∘ₗ T.toLinearMap` directly. -/
theorem Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues_fin [FiniteDimensional 𝕜 H] {m : ℕ}
    (hdim : Module.finrank 𝕜 E = m) (b : OrthonormalBasis (Fin m) 𝕜 E) (T : E →L[𝕜] H)
    {v : Fin m → H} (hv : LinearIndependent 𝕜 v) (hTv : ∀ j, T (b j) = v j) :
    let hA : (T.toLinearMap.adjoint ∘ₗ T.toLinearMap).IsSymmetric :=
      LinearMap.isSymmetric_adjoint_comp_self T.toLinearMap
    (∀ i, 0 < hA.eigenvalues hdim i) ∧
      RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace = ∑ i, (hA.eigenvalues hdim i)⁻¹ := by
  simpa only [rangeRestrict_adjoint_comp_self_eq T] using
    Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues hdim b T hv hTv

/-- Companion trace formula in any orthonormal basis `b : OrthonormalBasis (Fin (m + 1)) 𝕜 E`:
`re (tr (P₀† P₀)) = ∑ j, infDist (T (b j)) V ^ 2`, where `P₀` is the range-restricted composition
`Vᗮ.starProjection ∘ T`. -/
theorem LinearMap.re_trace_rangeRestrict_starProjection_eq_sum_infDist_sq {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) 𝕜 E) (T : E →L[𝕜] H) (V : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 V] :
    let P₀ := ((Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap).rangeRestrict
    RCLike.re ((P₀.adjoint ∘ₗ P₀).trace 𝕜 E) =
      ∑ j : Fin (m + 1), Metric.infDist (T (b j)) (V : Set H) ^ 2 := by
  have := FiniteDimensional.completeSpace 𝕜 V
  dsimp only
  let P₀ := ((Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap).rangeRestrict
  rw [LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq P₀ b, RCLike.ofReal_re]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖Vᗮ.starProjection (T (b j))‖ ^ 2 = _
  rw [Metric.infDist_eq_norm_orthogonal_starProjection]

private lemma trace_eq_sum_subspace_add_orthogonal (A : E →ₗ[𝕜] E) (hA : A.IsSymmetric)
    (K : Submodule 𝕜 E) :
    let bK := stdOrthonormalBasis 𝕜 K
    let bKperp := stdOrthonormalBasis 𝕜 Kᗮ
    RCLike.re (A.trace 𝕜 E) =
      (∑ j : Fin (Module.finrank 𝕜 K), RCLike.re ⟪(bK j : E), A (bK j : E)⟫_𝕜) +
        ∑ k : Fin (Module.finrank 𝕜 Kᗮ), RCLike.re ⟪A (bKperp k : E), (bKperp k : E)⟫_𝕜 := by
  have := FiniteDimensional.completeSpace 𝕜 K
  intro bK bKperp
  let v : Fin (Module.finrank 𝕜 K) ⊕ Fin (Module.finrank 𝕜 Kᗮ) → E :=
    Sum.elim (fun j ↦ (bK j : E)) (fun k ↦ (bKperp k : E))
  have hv_orth : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    rintro (j₁ | k₁) (j₂ | k₂)
    · simp only [v, Sum.elim_inl, Sum.inl.injEq]
      exact (orthonormal_iff_ite.mp bK.orthonormal) j₁ j₂
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (bKperp k₂).property (bK j₁ : E) (bK j₁).property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.mpr ((bKperp k₁).property (bK j₂ : E) (bK j₂).property)
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]
      exact (orthonormal_iff_ite.mp bKperp.orthonormal) k₁ k₂
  have hv_span : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    intro x _
    have hx : x = (K.starProjection x : E) + (Kᗮ.starProjection x : E) := by
      rw [K.starProjection_orthogonal_val, add_sub_cancel]
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · have hs := congrArg Subtype.val (bK.sum_repr (K.orthogonalProjectionOnto x))
      rw [Submodule.coe_sum] at hs
      simp only [SetLike.val_smul, Submodule.coe_orthogonalProjectionOnto_apply] at hs
      rw [← hs]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    · have hs := congrArg Subtype.val (bKperp.sum_repr (Kᗮ.orthogonalProjectionOnto x))
      rw [Submodule.coe_sum] at hs
      simp only [SetLike.val_smul, Submodule.coe_orthogonalProjectionOnto_apply] at hs
      rw [← hs]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
  let bAll := OrthonormalBasis.mk hv_orth hv_span
  rw [LinearMap.trace_eq_sum_inner A bAll, map_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [bAll, OrthonormalBasis.coe_mk, v]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [bAll, OrthonormalBasis.coe_mk, v, Sum.elim_inr]
    rw [hA (bKperp k : E) (bKperp k : E)]

/-- Low-rank projection trace bound on the tail eigenvalues of `T† T` in an arbitrary inner product
space `H` (without finite-dimensionality of `H`): for `dim E = m + 1` and `dim V ≤ n`,
`∑_{i ≥ n} λ_i(T† T) ≤ re (tr (P₀† P₀))` where `P₀` is the range-restricted composition
`Vᗮ.starProjection ∘ T`. -/
theorem LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub {m n : ℕ}
    (hdim : Module.finrank 𝕜 E = m + 1) (T : E →L[𝕜] H) (V : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 V] (hV : Module.finrank 𝕜 V ≤ n) :
    let T₀ := T.toLinearMap.rangeRestrict
    let hA : (T₀.adjoint ∘ₗ T₀).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
    let P₀ := ((Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap).rangeRestrict
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), hA.eigenvalues hdim i ≤
      RCLike.re ((P₀.adjoint ∘ₗ P₀).trace 𝕜 E) := by
  have := FiniteDimensional.completeSpace 𝕜 V
  dsimp only
  let T₀ := T.toLinearMap.rangeRestrict
  let A : E →ₗ[𝕜] E := T₀.adjoint ∘ₗ T₀
  have hA : A.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
  let P₀ := ((Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap).rangeRestrict
  let projT : E →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ T.toLinearMap
  let K : Submodule 𝕜 E := LinearMap.ker projT
  have hK_orth_le : Module.finrank 𝕜 Kᗮ ≤ n := by
    have h1 := K.finrank_add_finrank_orthogonal
    have h2 := projT.finrank_range_add_finrank_ker
    have h3 : Module.finrank 𝕜 (LinearMap.range projT) ≤ Module.finrank 𝕜 V :=
      Submodule.finrank_le (LinearMap.range projT)
    change Module.finrank 𝕜 (LinearMap.range projT) + Module.finrank 𝕜 K = Module.finrank 𝕜 E at h2
    omega
  let bK := stdOrthonormalBasis 𝕜 K
  let bKperp := stdOrthonormalBasis 𝕜 Kᗮ
  let w : Fin (Module.finrank 𝕜 Kᗮ) → E := fun j ↦ (bKperp j : E)
  have hw_orth : Orthonormal 𝕜 w := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp bKperp.orthonormal) i j
  have hky : ∑ k : Fin (Module.finrank 𝕜 Kᗮ), RCLike.re ⟪A (w k), w k⟫_𝕜 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < Module.finrank 𝕜 Kᗮ),
        hA.eigenvalues hdim j := by
    simpa [Fintype.card_fin] using hA.sum_re_inner_apply_self_le_sum_eigenvalues hdim hw_orth
  have hApos : LinearMap.IsPositive A := LinearMap.isPositive_adjoint_comp_self T₀
  have hhead_le :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < Module.finrank 𝕜 Kᗮ),
        hA.eigenvalues hdim j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < n),
        hA.eigenvalues hdim j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans_le hK_orth_le)
      (fun j _ _ ↦ hApos.nonneg_eigenvalues hdim j)
  have htrace_split := trace_eq_sum_subspace_add_orthogonal A hA K
  have htrace_eig : RCLike.re (A.trace 𝕜 E) = ∑ i : Fin (m + 1), hA.eigenvalues hdim i :=
    hA.re_trace_eq_sum_eigenvalues hdim
  have hsplit_eig :
      ∑ i : Fin (m + 1), hA.eigenvalues hdim i =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < n), hA.eigenvalues hdim j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)),
            hA.eigenvalues hdim i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 1) ↦ (i : ℕ) < n)]
    congr 2
    ext i
    simp [not_lt]
  have htail_le_K :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), hA.eigenvalues hdim i ≤
        ∑ j : Fin (Module.finrank 𝕜 K), RCLike.re ⟪(bK j : E), A (bK j : E)⟫_𝕜 := by
    dsimp only [w] at hky
    have h1 := hky.trans hhead_le
    linarith
  have hK_eq_P :
      ∑ j : Fin (Module.finrank 𝕜 K), RCLike.re ⟪(bK j : E), A (bK j : E)⟫_𝕜 =
        ∑ j : Fin (Module.finrank 𝕜 K), ‖P₀ (bK j : E)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem : (bK j : E) ∈ K := (bK j).property
    have hzero : V.starProjection (T (bK j : E)) = 0 := by
      have hk : projT (bK j : E) = 0 := hmem
      change V.orthogonalProjectionOnto (T (bK j : E)) = 0 at hk
      rw [Submodule.starProjection_apply, hk, Submodule.coe_zero]
    have hproj : (P₀ (bK j : E) : H) = T (bK j : E) := by
      change Vᗮ.starProjection (T (bK j : E)) = T (bK j : E)
      rw [Submodule.starProjection_orthogonal_val, hzero, sub_zero]
    have hinner : RCLike.re ⟪(bK j : E), A (bK j : E)⟫_𝕜 = ‖T (bK j : E)‖ ^ 2 := by
      rw [rangeRestrict_adjoint_inner_eq, ContinuousLinearMap.coe_coe, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hinner, ← hproj]
    rfl
  let bE : OrthonormalBasis (Fin (m + 1)) 𝕜 E := (stdOrthonormalBasis 𝕜 E).reindex (finCongr hdim)
  have hbK_orth : Orthonormal 𝕜 (fun j : Fin (Module.finrank 𝕜 K) ↦ (bK j : E)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp bK.orthonormal) i j
  have hsum_le_P₀ :=
    LinearMap.sum_sq_norm_apply_orthonormal_le P₀ bE hbK_orth
  have hP₀_trace :
      ∑ k : Fin (m + 1), ‖P₀ (bE k)‖ ^ 2 = RCLike.re ((P₀.adjoint ∘ₗ P₀).trace 𝕜 E) := by
    rw [LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq P₀ bE, RCLike.ofReal_re]
  exact htail_le_K.trans (by rw [hK_eq_P]; exact hsum_le_P₀.trans_eq hP₀_trace)

/-- Direct orthonormal-basis bound on the tail eigenvalues of `T† T` in an arbitrary inner product
space `H`: for `dim E = m + 1`, `dim V ≤ n`, and any orthonormal basis `b` of `E`,
`∑_{i ≥ n} λ_i(T† T) ≤ ∑ j, infDist (T (b j)) V ^ 2`. -/
theorem LinearMap.IsSymmetric.sum_eigenvalues_tail_le_sum_infDist_sq {m n : ℕ}
    (hdim : Module.finrank 𝕜 E = m + 1) (b : OrthonormalBasis (Fin (m + 1)) 𝕜 E)
    (T : E →L[𝕜] H) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V]
    (hV : Module.finrank 𝕜 V ≤ n) :
    let T₀ := T.toLinearMap.rangeRestrict
    let hA : (T₀.adjoint ∘ₗ T₀).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), hA.eigenvalues hdim i ≤
      ∑ j : Fin (m + 1), Metric.infDist (T (b j)) (V : Set H) ^ 2 := by
  rw [← LinearMap.re_trace_rangeRestrict_starProjection_eq_sum_infDist_sq b T V]
  exact LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub hdim T V hV

private lemma rangeRestrict_adjoint_comp_starProjection_eq [FiniteDimensional 𝕜 H]
    (T : E →L[𝕜] H) (V : Submodule 𝕜 H) :
    let P₀ := ((Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap).rangeRestrict
    P₀.adjoint ∘ₗ P₀ =
      T.toLinearMap.adjoint ∘ₗ (Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ T.toLinearMap := by
  have := FiniteDimensional.completeSpace 𝕜 V
  dsimp only
  ext x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [rangeRestrict_adjoint_inner_eq, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, LinearMap.adjoint_inner_right,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem _)]
  rfl

/-- Finite-dimensional `H` companion trace formula:
`re ((T† ∘ Vᗮ.starProjection ∘ T).trace) = ∑ j, infDist (T (b j)) V ^ 2`. -/
theorem LinearMap.re_trace_adjoint_starProjection_eq_sum_infDist_sq [FiniteDimensional 𝕜 H]
    {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) 𝕜 E) (T : E →L[𝕜] H) (V : Submodule 𝕜 H) :
    RCLike.re ((T.toLinearMap.adjoint ∘ₗ (Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ
        T.toLinearMap).trace 𝕜 E) =
      ∑ j : Fin (m + 1), Metric.infDist (T (b j)) (V : Set H) ^ 2 := by
  rw [← rangeRestrict_adjoint_comp_starProjection_eq T V]
  exact LinearMap.re_trace_rangeRestrict_starProjection_eq_sum_infDist_sq b T V

/-- Finite-dimensional `H` version of `LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub`,
stated directly with `T.toLinearMap.adjoint`. -/
theorem LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub_fin [FiniteDimensional 𝕜 H]
    {m n : ℕ} (hdim : Module.finrank 𝕜 E = m + 1) (T : E →L[𝕜] H) (V : Submodule 𝕜 H)
    (hV : Module.finrank 𝕜 V ≤ n) :
    let hA : (T.toLinearMap.adjoint ∘ₗ T.toLinearMap).IsSymmetric :=
      LinearMap.isSymmetric_adjoint_comp_self T.toLinearMap
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), hA.eigenvalues hdim i ≤
      RCLike.re ((T.toLinearMap.adjoint ∘ₗ (Vᗮ.starProjection : H →ₗ[𝕜] H) ∘ₗ
        T.toLinearMap).trace 𝕜 E) := by
  have heig :
      (LinearMap.isSymmetric_adjoint_comp_self T.toLinearMap.rangeRestrict).eigenvalues hdim =
        (LinearMap.isSymmetric_adjoint_comp_self T.toLinearMap).eigenvalues hdim :=
    LinearMap.IsSymmetric.eigenvalues_congr (rangeRestrict_adjoint_comp_self_eq T) _ _ hdim
  dsimp only
  rw [← rangeRestrict_adjoint_comp_starProjection_eq T V, ← heig]
  exact LinearMap.IsSymmetric.sum_eigenvalues_tail_le_re_trace_sub hdim T V hV

end TraceAndEigenvalues

/-! ### Strict Separation Witness on `EuclideanSpace ℝ (Fin 2)` -/

namespace Metric

section EuclideanTwoSeparation

private lemma isBounded_euclideanTwo_unitBasis :
    Bornology.IsBounded
      ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (Set.Finite.insert _ (Set.finite_singleton _)).isBounded

private lemma one_le_infDist_single_span_single {i j : Fin 2} (hij : i ≠ j) :
    (1 : ℝ) ≤ Metric.infDist (EuclideanSpace.single i (1 : ℝ))
      (Submodule.span ℝ ({EuclideanSpace.single j (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun v hv ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [dist_eq_norm]
  have hcoord : (1 : ℝ) = |(EuclideanSpace.single i (1 : ℝ) -
      c • EuclideanSpace.single j (1 : ℝ)) i| := by
    simp [PiLp.sub_apply, PiLp.smul_apply, hij.symm]
  nth_rw 1 [hcoord]
  exact PiLp.norm_apply_le
    (EuclideanSpace.single i (1 : ℝ) - c • EuclideanSpace.single j (1 : ℝ)) i

/-- The two standard basis vectors in `EuclideanSpace ℝ (Fin 2)` have Kolmogorov $1$-width at most
`1 / Real.sqrt 2`. -/
theorem kolmogorovWidth_euclideanTwo_unitBasis_le :
    kolmogorovWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1 ≤
      1 / Real.sqrt 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀ + e₁}
  have hV : Module.rank ℝ V ≤ 1 := by
    simpa [V] using (rank_span_le (R := ℝ) ({e₀ + e₁} : Set (EuclideanSpace ℝ (Fin 2))))
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (e₀ + e₁)
  have hmid : mid ∈ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
    V.smul_mem (1 / 2) (Submodule.subset_span (Set.mem_singleton _))
  have hdist (k : Fin 2) :
      Metric.infDist (EuclideanSpace.single k 1) (V : Set (EuclideanSpace ℝ (Fin 2))) ≤
        1 / Real.sqrt 2 := by
    refine (Metric.infDist_le_dist_of_mem hmid).trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(EuclideanSpace.single k (1 : ℝ) - mid) i‖ ^ 2 = 1 / 2 := by
      fin_cases k <;>
      · rw [Fin.sum_univ_two]
        simp only [mid, e₀, e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        norm_num
    rw [hsum, one_div, Real.sqrt_inv, ← one_div]
  refine kolmogorovWidth_le_of_forall_infDist_le hV (by positivity) ?_
  rintro x (rfl | rfl)
  · exact hdist 0
  · exact hdist 1

/-- The two standard basis vectors in `EuclideanSpace ℝ (Fin 2)` have subset $1$-width equal to
`1`. -/
theorem subsetWidth_euclideanTwo_unitBasis :
    subsetWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1 = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
  change subsetWidth ℝ A 1 = 1
  refine le_antisymm ?_ ((le_subsetWidth_iff isBounded_euclideanTwo_unitBasis).mpr ?_)
  · refine subsetWidth_le_of_forall_infDist_le (T := {e₀}) ?_ (by simp) zero_le_one ?_
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact Set.mem_insert e₀ {e₁}
    · rintro x (rfl | rfl)
      · rw [Finset.coe_singleton]
        have hmem : e₀ ∈ (Submodule.span ℝ ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := Submodule.subset_span (Set.mem_singleton e₀)
        exact (Metric.infDist_zero_of_mem hmem).trans_le zero_le_one
      · refine (Metric.infDist_le_dist_of_mem (Submodule.zero_mem (Submodule.span ℝ
          (({e₀} : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))))).trans_eq ?_
        rw [dist_zero_right]; simp [e₁]
  · intro T hTA hcard
    have hbdd : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        BddAbove ((fun x ↦ Metric.infDist x (V : Set (EuclideanSpace ℝ (Fin 2)))) '' A) :=
      fun V ↦ bddAbove_image_infDist_of_isBounded isBounded_euclideanTwo_unitBasis V
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hT : T = ∅ := Finset.card_eq_zero.mp h0
      subst hT
      have h1_le : (1 : ℝ) ≤ Metric.infDist e₀ (Submodule.span ℝ ((∅ : Finset
          (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [Finset.coe_empty, Submodule.span_empty, Submodule.bot_coe, Metric.infDist_singleton,
          dist_zero_right]
        simp [e₀]
      exact h1_le.trans (infDist_le_worstApproxError (hbdd _) (Set.mem_insert e₀ {e₁}))
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hxA : x ∈ A := hTA (Finset.mem_singleton_self x)
      rw [Finset.coe_singleton]
      rcases hxA with rfl | rfl
      · exact (one_le_infDist_single_span_single (i := 1) (j := 0) (by decide)).trans
          (infDist_le_worstApproxError (hbdd _) (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)))
      · exact (one_le_infDist_single_span_single (i := 0) (j := 1) (by decide)).trans
          (infDist_le_worstApproxError (hbdd _) (Set.mem_insert e₀ {e₁}))

/-- Strict separation between Kolmogorov $1$-width and subset $1$-width on the standard basis pair
in `EuclideanSpace ℝ (Fin 2)`: $d_1(A) \le 1/\sqrt{2} < 1 = \tau_1(A)$. -/
theorem kolmogorovWidth_lt_subsetWidth_euclideanTwo_unitBasis :
    kolmogorovWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1 <
      subsetWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt
  calc
    kolmogorovWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1
        ≤ 1 / Real.sqrt 2 := kolmogorovWidth_euclideanTwo_unitBasis_le
    _ < 1 := hlt
    _ = subsetWidth ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) 1 :=
      subsetWidth_euclideanTwo_unitBasis.symm

end EuclideanTwoSeparation

end Metric

end
